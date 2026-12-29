"""Exact integrations of the frozen section polynomials with parity-dependent widths.
The profile is the unnormalized sphere average, multiplied by one common amplitude
sqrt(b) in the pair integrals, so b must remain common to all sections.
"""
import json, sys, hashlib
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.linalg import eigh, cholesky, solve_triangular
from scipy.optimize import minimize_scalar
root=Path(sys.argv[1]).resolve()
src=root/'audit_mgf_integral.py'
assert hashlib.sha1(b'blob '+str(src.stat().st_size).encode()+b'\0'+src.read_bytes()).hexdigest()=='33ad0c17c119cc5ff61d15b29ff503a47da35541'
head,sep,tail=src.read_text().partition('blocks=defaultdict(lambda:defaultdict(F));count=0')
assert sep
oldcalc=tail[:tail.index("report={'scope'")]
# Extract the code already used for splitting the weighted forms.
split=Path(__file__).with_name('extract.py').read_text()
start=split.index('new="""')+len('new="""')
end=split.index('"""',start)
newcalc=oldcalc[:oldcalc.index(' def calc(')]+split[start:end]+oldcalc[oldcalc.index(' if count%64==0'):].replace(" if count%64==0:print('section pairs',count,flush=True)","")
# group index = 2 * archived width + degree parity
newcalc=newcalc.replace("w1,w2=int(left[0]),int(right[0]);","w1,w2=2*int(left[0])+int(left.split(',')[1])%2,2*int(right[0])+int(right.split(',')[1])%2;")
g={'__file__':str(src),'__name__':'widths','parts':defaultdict(F)}
exec(compile(head,str(src),'exec'),g)
secs=g['keys']; N=len(secs)
base=(F(29,10),F(29,10),F(87,20),F(87,20),F(29,20))
def compute(params):
 a,b,c,d,lo=params
 assert min(params)>0
 g['widths']=[[v,lo] for v in (a,b,c,d)]
 g['moment'].cache_clear();g['orientation'].cache_clear()
 g.update(blocks=defaultdict(lambda:defaultdict(F)),count=0,parts=defaultdict(F))
 exec(compile(newcalc,str(src),'exec'),g)
 p=g['parts']
 return {k:[[(p[k,l,r]+p[k,r,l])/2 for r in secs] for l in secs] for k in ('M','K','L','B')}
def quad(mat,co):return sum(co[i]*x*co[j] for i,row in enumerate(mat) for j,x in enumerate(row))
def optimize(P,S):
 M0=np.array([[float(v) for v in r] for r in P['M']]); sc=np.sqrt(np.diag(M0))
 X={k:np.array([[float(v) for v in r] for r in x])/sc[:,None]/sc[None,:] for k,x in P.items()}
 ix=np.ix_(S,S)
 w=solve_triangular(cholesky(X['M'][ix],lower=True),np.eye(len(S)),lower=True)
 k,l,b=[w@X[n][ix]@w.T for n in ('K','L','B')]
 ev=lambda t:eigh(k+t*l+t*t*b,subset_by_index=[0,0],eigvals_only=True)[0]
 opt=minimize_scalar(ev,bounds=(.75,1.25),method='bounded',options={'xatol':1e-10})
 t=opt.x;lam,v=eigh(k+t*l+t*t*b,subset_by_index=[0,0])
 ww=(w.T@v[:,0])/sc[S];ww/=max(abs(ww))
 t=F(round(t*10**8),10**8)
 co=[F(0)]*N
 for j,c in zip(S,ww):co[j]=F(round(c*10**8),10**8)
 mass=quad(P['M'],co)
 value=(quad(P['K'],co)+t*quad(P['L'],co)+t*t*quad(P['B'],co))/mass
 return {'value':float(value),'exact':str(value),'scale_t':str(t),'co':[str(v) for v in co],'omitted':[secs[j] for j in range(N) if j not in S],'passes':value<F(25,66)}
baseline=json.load(open(sys.argv[2]))
P0=compute(base)
assert all(P0[k]==[[F(v) for v in row] for row in baseline['matrices'][k]] for k in P0)
print('baseline reproduces every matrix entry exactly',flush=True)
# Optimize a small rational neighbourhood. Keep b fixed in the initial experiment.
# Candidate solving is floating; the final inequality is checked with exact fractions.
seen={}
def sample(params,omit=(1,)):
 key=(tuple(params),tuple(omit))
 if key in seen:return seen[key]
 P=compute(params) if tuple(params)!=base else P0
 rec=optimize(P,[i for i in range(N) if i not in omit])
 rec['params']=[str(v) for v in params]
 seen[key]=rec
 print(rec['params'],rec['omitted'],rec['value'],rec['passes'],flush=True)
 return rec
if __name__=='__main__':
 best=sample(base)
 par=list(base)
 # 2 passes of coordinate search for the best 15-section support.
 for step in (F(1,20),F(1,10)):
  for j in range(4):
   r=[]
   for sign in (-1,1):
    v=par[:];v[j]+=sign*step
    r.append((sample(tuple(v)),v))
   r.append((best,par))
   best,par=min(r,key=lambda p:p[0]['value'])
 # Check the known best 14-section support and all 15-section deletions at the chosen widths.
 P=compute(tuple(par))
 finals=[optimize(P,[i for i in range(N) if i!=j]) for j in range(N)]
 finals.sort(key=lambda x:x['value'])
 for r in finals:r['params']=[str(v) for v in par]
 print('best15',finals[0],flush=True)
 r14=optimize(P,[i for i in range(N) if i not in (1,9)]);r14['params']=[str(v) for v in par]
 print('known14 at changed widths',r14['value'],flush=True)
 out={'baseline_verified':True,'search':list(seen.values()),'best15':finals[0],'all_drop_one_at_best_widths':finals,'known14':r14}
 Path(sys.argv[3]).write_text(json.dumps(out,indent=1)+'\n')
