"""Replay the exact split and check selected regulated witnesses; standard library only.
Usage: python replay_exact.py REPLAY_DIRECTORY witnesses.json
Pinned audit and coefficients are checked before integration.
"""
import sys,hashlib,json
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
root=Path(sys.argv[1]).resolve()
src=root/'audit_mgf_integral.py'
assert hashlib.sha1(b'blob '+str(src.stat().st_size).encode()+b'\0'+src.read_bytes()).hexdigest()=='33ad0c17c119cc5ff61d15b29ff503a47da35541'
r0=root/'audit_mgf_integral.json'
assert hashlib.sha1(b'blob '+str(r0.stat().st_size).encode()+b'\0'+r0.read_bytes()).hexdigest()=='46998a342121a658140b3131621ed99dabcf6c33'
head,sep,tail=src.read_text().partition('blocks=defaultdict(lambda:defaultdict(F));count=0')
assert sep
old=tail[:tail.index("report={'scope'")]
pre=old[:old.index(' def calc(')]
pre=pre.replace("w1,w2=int(left[0]),int(right[0]);","w1,w2=2*int(left[0])+int(left.split(',')[1])%2,2*int(right[0])+int(right.split(',')[1])%2;")
new=""" def calc(f,fac=1,tag='scalar',a=left,b=right,shift=(0,0,0),padd=0,which='common',kind='K'):
  for rr in rows(f,a,b):
   e=tuple(i+j for i,j in zip(rr['exponents'],shift));p=rr['G_power']+padd;co=F(rr['coefficient'])*fac
   if which=='mass':
    vv=co*moment(w1,w2,e,p,tag);B['mass']+=vv;parts['M',left,right]+=vv
   elif which=='aux':
    vv=co*moment(w1,w2,e,p,tag);B['aux']+=vv;parts[kind,left,right]+=vv
   else:
    vh=co*moment(w1,w2,e,p,tag);va=co*moment(w1,w2,(e[0]+1,e[1],e[2]),p,tag)
    B['H']+=vh;B['aux']+=va;parts[kind,left,right]+=va;parts['H'+kind,left,right]+=vh
 calc('mass',which='mass');calc('mass',F(1,2),'BA',padd=1);calc('mass',shift=(0,1,0),kind='B');calc('y',kind='L');calc('tau',F(1,2));calc('nu',F(-1,2),'A');calc('nu',F(-1,2),'B',a=right,b=left);calc('t',F(1,8),'B',which='aux');calc('beta',F(-1,8),which='aux');calc('v',F(-1,8),which='aux',kind='L');count+=1
"""
g={'__file__':str(src),'__name__':'exact'}
exec(compile(head,str(src),'exec'),g)
names=g['keys']; N=len(names)
base=tuple(map(F,['29/10','29/10','87/20','87/20','29/20']))
def compute(params):
 a,b,c,d,lo=params;assert min(params)>0
 g['widths']=[[v,lo] for v in (a,b,c,d)]
 g['moment'].cache_clear();g['orientation'].cache_clear()
 g.update(blocks=defaultdict(lambda:defaultdict(F)),count=0,parts=defaultdict(F))
 exec(compile(sep+pre+new,str(src),'exec'),g)
 assert g['count']==N*N
 p=g['parts']
 mats={k:[[(p[k,l,r]+p[k,r,l])/2 for r in names] for l in names] for k in ('M','K','L','B','HK','HL','HB')}
 for i,a in enumerate(names):
  for j,b in enumerate(names):
   same=(int(a.split(',')[1])+int(b.split(',')[1]))%2==0
   assert all(mats[k][i][j]==0 for k in (('L','HL') if same else ('M','K','B','HK','HB')))
 return mats
def quad(mat,c):return sum(c[i]*v*c[j] for i,row in enumerate(mat) for j,v in enumerate(row))
def evaluate(mats,c,s):
 x={k:quad(v,c) for k,v in mats.items()};M=x['M'];assert M>0
 t=s**3
 H=(x['HK']+t*x['HL']+t*t*x['HB'])/(s*s*M)
 A=(x['K']+t*x['L']+t*t*x['B'])/M
 assert A>=0 and H>=0
 return A,H,A+H/16
P0=compute(base)
ref=json.loads((root/'audit_mgf_integral.json').read_text())
# Independent regrouping by original width, also checks H.
for i,j in [(i,j) for i in range(2) for j in range(2)]:
 v=defaultdict(F)
 for (l,r),b in g['blocks'].items():
  if (l//2,r//2)==(i,j):
   for k in b:v[k]+=b[k]
 assert all(v[k]==F(ref['blocks'][f'{i},{j}'][k]) for k in ('mass','H','aux'))
A,H,q=evaluate(P0,[F(1)]*N,F(1))
assert q==F(ref['q_delta'])
print('baseline all blocks and regulated ratio: PASS',flush=True)
witnesses=json.load(open(sys.argv[2]));assert witnesses['sections']==names
for rec in witnesses['witnesses']:
 params=tuple(map(F,rec['params']));c=list(map(F,rec['co']));s=F(rec['s'])
 assert len(c)==N and s>0
 P=compute(params);A,H,q=evaluate(P,c,s)
 assert q==F(rec['q_delta']) and q<F(25,66)
 reflected=[(-v if int(n.split(',')[1])%2 else v) for v,n in zip(c,names)]
 _,_,wrong=evaluate(P,reflected,s);assert wrong>F(25,66)
 even=[v if int(n.split(',')[1])%2==0 else F(0) for v,n in zip(c,names)]
 odd=[v if int(n.split(',')[1])%2 else F(0) for v,n in zip(c,names)]
 for v in (even,odd):
  _,_,wrong=evaluate(P,v,s);assert wrong>F(25,66)
 print(rec['name'], 'A',float(A),'H',float(H),'q',float(q),'overlap',float(1-F(66,25)*q),'PASS; three parity controls rejected',flush=True)
