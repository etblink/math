"""Common-profile radial enrichment: five scalar families, no t or nu in construction.
Requires frozen audited inputs; exact arithmetic for matrices and witness comparisons.
Floating eigensolver is proposal generation only. No native Lean binding here."""
from pathlib import Path
from fractions import Fraction as F
from functools import cache
from collections import defaultdict
import json,sys,math
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize_scalar
root=Path(sys.argv[1]).resolve()
src=root/'audit_mgf_integral.py'
g={'__file__':str(src),'__name__':'enriched'}
exec(compile(src.read_text().split('blocks=defaultdict(lambda:defaultdict(F));count=0')[0].replace('cap=11','cap=17'),str(src),'exec'),g)
names=g['keys'];records=g['records'];moment=g['moment'];degrees={s:int(s.split(',')[1]) for s in names}
def rows(f,l,r):
 return records[f][tuple(sorted((l,r))) if f in ('mass','y','v','tau') else (l,r)]
def addshift(e,ds,du):return (e[0]+ds,e[1]+du,e[2])
def exact_mats(a0,a1,b,basis):
 assert 0<b<=min(a0,a1)
 g['widths']=[[a0,b],[a1,b]];moment.cache_clear();g['orientation'].cache_clear()
 @cache
 def fam(f,l,r,ds=0,du=0,padd=0,kind='scalar'):
  return sum(F(row['coefficient'])*moment(degrees[l]%2,degrees[r]%2,addshift(row['exponents'],ds,du),row['G_power']+padd,kind) for row in rows(f,l,r))
 N=len(basis);out={k:[[F(0)]*N for _ in basis] for k in ('M','K','L','B')}
 for i,(l,k) in enumerate(basis):
  dl=degrees[l];a=(a0,a1)[dl%2]
  for j in range(i,N):
   r,h=basis[j];dr=degrees[r];m=k+h
   if (dl+dr)%2==0:
    m0=fam('mass',l,r,m);m1=fam('mass',l,r,m+1);m2=fam('mass',l,r,m+2)
    B1=fam('mass',l,r,m,0,1,'B');B2=fam('mass',l,r,m+1,0,1,'B')
    # -s F Delta F - 2 F x.grad F, with B^2 = (a+b) B - ab I
    profile=-(a+b)*B2+a*b*m2+9*(2*a+b)*m1+2*B1
    poly=fam('tau',l,r,m+1)+(4*k*h+2*k*dr+2*h*dl)*m0
    beta=(fam('beta',l,r,m)+fam('beta',r,l,m))/2
    v={'M':m0,'K':(poly+profile)/2-beta/8,'B':fam('mass',l,r,m+1,1),'L':F(0)}
   else:
    v={'M':F(0),'K':F(0),'B':F(0),'L':fam('y',l,r,m+1)-fam('v',l,r,m)/8}
   for n,x in v.items():out[n][i][j]=out[n][j][i]=x
 return out
# exact cross-check the unenriched matrix against original seven-family integration,
# including the independently checked t cancellation and the old nu tensor.
def check_old(a,b,P):
 for i,l in enumerate(names):
  for j,r in enumerate(names):
   def c(f,ds=0,padd=0,kind='scalar',l=l,r=r):
    return sum(F(x['coefficient'])*moment(0,0,addshift(x['exponents'],ds,0),x['G_power']+padd,kind) for x in rows(f,l,r))
   oldK=(c('mass',1,1,'BA')+c('tau',1)-c('nu',1,0,'A')-c('nu',1,0,'B',r,l))/2+(c('t',0,0,'B')-c('beta'))/8
   revK=(c('mass',1,1,'BA',r,l)+c('tau',1,0,'scalar',r,l)-c('nu',1,0,'A',r,l)-c('nu',1,0,'B'))/2+(c('t',0,0,'B',r,l)-c('beta',0,0,'scalar',r,l))/8
   assert (oldK+revK)/2==P['K'][i][j],(l,r,oldK,revK,P['K'][i][j])
 print('all 256 entries of derivative matrix agree with old seven-family integration',flush=True)
def quad(P,c):return sum(c[i]*x*c[j] for i,row in enumerate(P) for j,x in enumerate(row) if c[i] and c[j])
def opt(P,basis):
 Q={k:np.asarray(v,dtype=float) for k,v in P.items()}
 sc=np.sqrt(np.diag(Q['M']));Q={k:v/sc[:,None]/sc[None,:] for k,v in Q.items()}
 m,U=eigh(Q['M']);best=None
 for tol in [1e-8,1e-10,1e-12]:
  keep=m>tol;T=U[:,keep]/np.sqrt(m[keep])
  K,L,B=[T.T@Q[k]@T for k in ('K','L','B')]
  def e(logt):
   t=np.exp(logt);return eigh(K+t*L+t*t*B,subset_by_index=[0,0],eigvals_only=True)[0]
  grid=np.linspace(-3,3,61);idx=np.argmin([e(z) for z in grid]);lo,hi=grid[max(0,idx-1)],grid[min(len(grid)-1,idx+1)]
  z=minimize_scalar(e,bounds=(lo,hi),method='bounded').x;t=np.exp(z)
  v,c=eigh(K+t*L+t*t*B,subset_by_index=[0,0]);ww=(T@c[:,0])/sc;ww/=np.max(np.abs(ww))
  for n in [10**10,10**14]:
   cc=[F(round(x*n),n) for x in ww];s=F(round(t**(1/3)*10**8),10**8);tt=s**3
   mass=quad(P['M'],cc)
   if mass<=0:continue
   val=(quad(P['K'],cc)+tt*quad(P['L'],cc)+tt*tt*quad(P['B'],cc))/mass
   if val<0:continue
   rec={'rank':int(sum(keep)),'tol':tol,'ratio':float(val),'exact':str(val),'s':str(s),'co':list(map(str,cc)),'passes':val<F(20,47)}
   if best is None or val<F(best['exact']):best=rec
 return best
out=[]
best=None
for degmax, pairs in [
 (12,[(F(29,10),F(29,10)),(F(14,5),F(3)),(F(3),F(14,5)),(F(13,5),F(3)),(F(3),F(13,5)),(F(14,5),F(16,5)),(F(16,5),F(14,5)),(F(5,2),F(7,2)),(F(7,2),F(5,2))]),
 (14,[])]:
 if not pairs:
  p0,p1=map(F,best)
  pairs=[(p0,p1)]+[(p0+u,p1+v) for u,v in [(F(1,10),0),(-F(1,10),0),(0,F(1,10)),(0,-F(1,10)),(F(1,10),-F(1,10)),(-F(1,10),F(1,10))]]
 basis=[(l,k) for l in names for k in range((degmax-degrees[l])//2+1)]
 print('max degree',degmax,'basis',len(basis),flush=True)
 for a0,a1 in pairs:
  b=F(29,20);R=exact_mats(a0,a1,b,basis)
  x=opt(R,basis);x['a0']=str(a0);x['a1']=str(a1);x['b']=str(b);x['degmax']=degmax;x['basis']=basis;out.append(x);print(a0,a1,x['rank'],x['ratio'],x['passes'],flush=True)
  Path(sys.argv[2]).write_text(json.dumps({'scan':out,'cap':17},indent=2)+'\n')
 best=min((q for q in out if q['degmax']==degmax),key=lambda q:q['ratio'])
 best=(best['a0'],best['a1'])
