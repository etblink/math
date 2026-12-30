"""Radial profiles with only scalar families. Proposal search on archived coefficients, no native proof."""
from pathlib import Path
from fractions import Fraction as F
from functools import cache
import json,sys,math
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize_scalar
root=Path(sys.argv[1]).resolve()
src=root/'audit_mgf_integral.py'
scope={'__file__':str(src),'__name__':'radial'}
head=src.read_text().split('blocks=defaultdict(lambda:defaultdict(F));count=0')[0]
exec(compile(head,str(src),'exec'),scope)
names=scope['keys']; N=len(names); records=scope['records']; pe=scope['poly_expect']
@cache
def base(e,p=0):return sum(pe(e,p).values())
def deg(e,p=0):return sum((k+1)*v for k,v in enumerate(e))+p
def rows(f,l,r):return records[f][tuple(sorted((l,r))) if f in ('mass','y','v','tau') else (l,r)]
@cache
def scalar(f,l,r,shift=(0,0,0)):
  return [(deg(e), F(row['coefficient'])*base(e)) for row in rows(f,l,r) if (e:=tuple(a+b for a,b in zip(row['exponents'],shift))) is not None and row['G_power']==0]
# full grouped scalar traces from donor tensors, independent of derivative simplification
def trace(f,l,r,shift=(0,0,0)):
  res={}
  for row in rows(f,l,r):
    e=tuple(a+b for a,b in zip(row['exponents'],shift));p=row['G_power']
    d=deg(e,p);res[d]=res.get(d,F(0))+3*F(row['coefficient'])*base(e,p)
  return {k:v for k,v in res.items() if v}
def combine(seq):
  res={}
  for d,v in seq:res[d]=res.get(d,F(0))+v
  return {k:v for k,v in res.items() if v}
for l in names:
 for r in names:
  # trace nu = degree-right * mass; trace t = zero. Checks on inherited sources only.
  assert trace('nu',l,r)==combine((d,int(r.split(',')[1])*v) for d,v in scalar('mass',l,r)),(l,r,trace('nu',l,r),combine((d,int(r.split(',')[1])*v) for d,v in scalar('mass',l,r)))
  assert trace('t',l,r)=={},(l,r)
print('all 256 ordered pairs: nu Euler and t trace pass',flush=True)
@cache
def radial(f,l,r,shift,g):
 return sum(v/g**k for k,v in scalar(f,l,r,shift))
def compute(a,c,exact=False):
 ww=[a if x.startswith('0,') else c for x in names];out={k:[[0]*N for j in names] for k in ('M','K','L','B')}
 for i,l in enumerate(names):
  for j,r in enumerate(names):
   if j<i:continue
   al,ar=ww[i],ww[j];g=(al+ar)/2
   if exact:
    g=F(g)
    si,sj=math.isqrt(g.numerator),math.isqrt(g.denominator)
    assert si**2==g.numerator and sj**2==g.denominator
    vol=F(sj,si)**27
   else:vol=g**(-13.5)
   dl,dr=int(l.split(',')[1]),int(r.split(',')[1])
   s=lambda f,sh=(0,0,0):radial(f,l,r,sh,g)
   v={'M':s('mass'),'K':(al*ar*s('mass',(2,0,0))-(al*dr+ar*dl)*s('mass',(1,0,0))+s('tau',(1,0,0)))/2-(radial('beta',l,r,(0,0,0),g)+radial('beta',r,l,(0,0,0),g))/16,
      'L':s('y',(1,0,0))-s('v')/8,'B':s('mass',(1,1,0))}
   for k in out:out[k][i][j]=out[k][j][i]=v[k]*vol
 return out
def opt(a,c):
 P=compute(a,c)
 Q={k:np.asarray(v,dtype=float) for k,v in P.items()};sc=np.sqrt(np.diag(Q['M']))
 Q={k:v/sc[:,None]/sc[None,:] for k,v in Q.items()}
 # use positive eigenspace with relative tolerance; widths equal may introduce duplicate rows
 m,U=eigh(Q['M']);keep=m>1e-10
 U=U[:,keep]/np.sqrt(m[keep])
 K,L,B=[U.T@Q[k]@U for k in ('K','L','B')]
 def e(logt):t=np.exp(logt);return eigh(K+t*L+t*t*B,subset_by_index=[0,0],eigvals_only=True)[0]
 # scan broad positive dilation; refine local minima only
 grid=np.linspace(-5,5,81); best=min((e(z),z) for z in grid)
 idx=np.argmin([e(z) for z in grid]); lo,hi=grid[max(0,idx-1)],grid[min(len(grid)-1,idx+1)]
 z=minimize_scalar(e,bounds=(lo,hi),method='bounded').x;t=np.exp(z)
 val,v=eigh(K+t*L+t*t*B,subset_by_index=[0,0]);co=(U@v[:,0])/sc;co/=np.max(np.abs(co))
 return {'a':a,'c':c,'rank':int(sum(keep)),'ratio':float(val[0]),'t':float(t),'co':list(map(float,co))}
res=[]
for c in [.125,.2,.3,.5,.7,.85,1,1.2,1.5,2,3,4,5,8]:
 x=opt(1,c);res.append(x);print('c',c,'rank',x['rank'],'ratio',x['ratio'],'t',x['t'],flush=True)
Path(sys.argv[2]).write_text(json.dumps({'sections':names,'scan':res},indent=2)+'\n')
