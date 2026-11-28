"""Exact section-level reconstruction from canonical occupation receipts only.
Keep holdout fixtures out of the fit. A deficient design is never treated as closure.
"""
import json, sys, hashlib
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
D=Path(__file__).parent
FIT='123 001 012 011 111 013 112 023 113 122 134 125 114'.split()
HOLD=['124','223']
FAMILIES={'mass':(0,0,False),'y':(1,1,False),'v':(3,1,False),'tau':(-2,0,False),'beta':(0,0,False),'nu':(0,0,True),'t':(2,0,True)}
def blob(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def fmt(v):return f'{v.numerator}/{v.denominator}'
def canon(o):return (json.dumps(o,separators=(',',':'))+'\n').encode()
def read(p):return json.loads(p.read_bytes())
def load(tag):
 audit=read(D/f'full_audit_{tag}.json');assert not audit['errors'];d=tuple(map(int,tag));assert audit['diag']==list(d)
 paths={n:D/f'canonical_{tag}_{n}.json' for n in ('static','aggregate','00','11','22')}
 for n,p in paths.items():
  expect=audit['diagonal_sha'][n] if n in ('00','11','22') else audit[n+'_sha'];assert blob(p.read_bytes())==expect,(tag,n)
 st=read(paths['static']);ag=read(paths['aggregate']);ds=[read(paths[n]) for n in ('00','11','22')];assert all(x['diag']==list(d) for x in [st,ag,*ds]);assert st['sym']==ag['sym'];assert all(x['ordered']==ag['ordered'] for x in ds)
 dat={n:list(map(F,st[n])) for n in ('mass','y','v')};dat.update({n:list(map(F,ag[n])) for n in ('tau','beta')});dat['nu']=[tuple(F(x['nu'][i])*d[k] for k,x in enumerate(ds)) for i in range(len(ag['ordered']))];dat['t']=[tuple(F(x['t'][i]) for x in ds) for i in range(len(ag['ordered']))]
 return dat,st['sym'],ag['ordered'],audit

def basis(deg,tensor):
 assert deg>=0 and deg%2==0
 n=deg//2
 return [(a,b,c,j) for j in range(3 if tensor else 1) for c in range((n-j)//3+1) for b in range((n-j-3*c)//2+1) for a in [n-j-3*c-2*b] if a>=0]
def designrow(tag,terms,axis):
 g=[int(x)**2 for x in tag];s=sum(g);u=g[0]*g[1]+g[0]*g[2]+g[1]*g[2];v=g[0]*g[1]*g[2]
 return [F(s**a*u**b*v**c*(g[axis]**j if axis is not None else 1)) for a,b,c,j in terms]
def matmul(A,v):return [sum(a*b for a,b in zip(r,v)) for r in A]
@lru_cache(None)
def plan(tags,deg,tensor):
 terms=basis(deg,tensor);idx=[(tag,k) for tag in tags for k in (range(3) if tensor else [None])];A=[designrow(tag,terms,k) for tag,k in idx];m=len(A);n=len(terms)
 # Perform exact row reduction of the design and an identity matrix in parallel.
 W=[r+[F(i==j) for j in range(m)] for i,r in enumerate(A)];rank=0
 for j in range(n):
  p=next((k for k in range(rank,m) if W[k][j]),None)
  if p is None:continue
  W[p],W[rank]=W[rank],W[p];v=W[rank][j];W[rank]=[x/v for x in W[rank]]
  for k in range(m):
   if k!=rank and W[k][j]:
    v=W[k][j];W[k]=[x-v*y for x,y in zip(W[k],W[rank])]
  rank+=1
 if rank<n:return terms,idx,A,rank,None
 assert all(W[i][j]==(i==j) for i in range(n) for j in range(n));return terms,idx,A,rank,[w[n:] for w in W[:n]]
def reconstruct(tags,hold):
 assert len(set(tags))==len(tags) and set(tags)<=set(FIT);assert len(set(hold))==len(hold) and set(hold)<=set(HOLD)
 data={t:load(t) for t in tags+hold};sym,ordered=data[tags[0]][1:3];assert all(v[1:3]==(sym,ordered) for v in data.values());records={};deficient={};checks={'fit':0,'holdout':0,'parity':0};plans={}
 for name,(shift,parity,tensor) in FAMILIES.items():
  keys=ordered if name in ('beta','nu','t') else sym;records[name]=[]
  for i,(l,r) in enumerate(keys):
   d,e=int(l.split(',')[1]),int(r.split(',')[1]);deg=d+e+shift
   if (d+e)%2!=parity:
    for tag in tags+hold:
     v=data[tag][0][name][i];assert all(x==0 for x in v) if tensor else v==0,(name,l,r,tag,'parity');checks['parity']+=3 if tensor else 1
    records[name].append({'pair':[l,r],'degree':deg,'parity_zero':True});continue
   terms,idx,A,rank,left=plan(tuple(tags),deg,tensor);pkey=f'{deg}:{"tensor" if tensor else "scalar"}';plans[pkey]=[rank,len(terms)]
   if left is None:
    deficient[pkey]=deficient.get(pkey,0)+1;continue
   def value(tag,k):
    v=data[tag][0][name][i];return v[k] if tensor else v
   y=[value(t,k) for t,k in idx];coeff=matmul(left,y)
   assert matmul(A,coeff)==y,(name,l,r,'inconsistent fit');checks['fit']+=len(y)
   for tag in hold:
    for k in (range(3) if tensor else [None]):
     assert sum(a*b for a,b in zip(designrow(tag,terms,k),coeff))==value(tag,k),(name,l,r,tag,k,'holdout');checks['holdout']+=1
   records[name].append({'pair':[l,r],'degree':deg,'coefficients':[{'exponents':[a,b,c],'G_power':j,'coefficient':fmt(v)} for (a,b,c,j),v in zip(terms,coeff) if v]})
 result={'scope':'Exact fit from canonical occupation receipts; no archived kernel coefficients used in reconstruction','fit':tags,'holdouts':hold,'complete':not deficient and set(tags)==set(FIT) and set(hold)==set(HOLD),'designs':plans,'deficient_sections':deficient,'checks':checks,'records':records,'inputs':{t:blob((D/f'full_audit_{t}.json').read_bytes()) for t in data}}
 return result
if __name__=='__main__':
 tags=sys.argv[1].split(',');hold=sys.argv[2].split(',') if len(sys.argv)>2 and sys.argv[2] else []
 r=reconstruct(tags,hold);p=D/('reconstruction_'+str(len(tags))+'fit_'+str(len(hold))+'hold.json');p.write_bytes(canon(r));print(json.dumps({k:v for k,v in r.items() if k!='records'},indent=2))
