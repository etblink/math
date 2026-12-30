"""Shared mixture of two Gaussian profiles per parity. Exact rational final test."""
from pathlib import Path
from fractions import Fraction as F
from functools import cache
import json,sys
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize
# Reuse the scalar-family machinery, not the previous optimizer.
g0={'__file__':str(Path(__file__).with_name('parity_enrichment.py')),'__name__':'mixture'}
exec(compile(Path(g0['__file__']).read_text().split('out=[]\nbest=None')[0].replace('cap=17','cap=19'),g0['__file__'],'exec'),g0)
g=g0['g'];names=g0['names'];degrees=g0['degrees'];rows=g0['rows'];addshift=g0['addshift'];moment=g0['moment'];quad=g0['quad']
b=F(29,20)
A=[F(151,50),F(147,50),F(sys.argv[4]) if len(sys.argv)>4 else F(87,20),F(sys.argv[5]) if len(sys.argv)>5 else F(87,20)]  # primary even/odd, secondary even/odd
Nmax=int(sys.argv[3]) if len(sys.argv)>3 else 14
basis=[(l,k) for l in names for k in range((Nmax-degrees[l])//2+1)]
N=len(basis);g['widths']=[[a,b] for a in A];moment.cache_clear();g['orientation'].cache_clear()
@cache
def fam(f,l,r,w1,w2,ds=0,du=0,padd=0,kind='scalar'):
 return sum(F(row['coefficient'])*moment(w1,w2,addshift(row['exponents'],ds,du),row['G_power']+padd,kind) for row in rows(f,l,r))
# Components; for M,K,B use symmetric pair averages within parity, for L select actual even/odd indices.
def component(p,q):
 out={k:[[F(0)]*N for _ in basis] for k in ('M','K','L','B')}
 for i,(l,k) in enumerate(basis):
  dl=degrees[l]
  for j in range(i,N):
   r,h=basis[j];dr=degrees[r];m=k+h
   # p and q refer to the even and odd component numbers when parity differs.
   w1=2*(p if dl%2==0 else q)+dl%2 if (dl+dr)%2 else 2*p+dl%2
   w2=2*(p if dr%2==0 else q)+dr%2 if (dl+dr)%2 else 2*q+dr%2
   a,c=A[w1],A[w2]
   def f(k,ds=0,du=0,padd=0,kind='scalar',rev=False):
    return fam(k,r,l,w1,w2,ds,du,padd,kind) if rev else fam(k,l,r,w1,w2,ds,du,padd,kind)
   if (dl+dr)%2==0:
    m0=f('mass',m);m1=f('mass',m+1);m2=f('mass',m+2)
    def prof(a,kind):
     T1=f('mass',m,0,1,kind);T2=f('mass',m+1,0,1,kind)
     return -(a+b)*T2+a*b*m2+9*(2*a+b)*m1+2*T1
    profile=(prof(a,'A')+prof(c,'B'))/2
    poly=f('tau',m+1)+(4*k*h+2*k*dr+2*h*dl)*m0
    beta=(f('beta',m)+f('beta',m,rev=True))/2
    v={'M':m0,'K':(poly+profile)/2-beta/8,'B':f('mass',m+1,1),'L':F(0)}
   else:v={'M':F(0),'K':F(0),'B':F(0),'L':f('y',m+1)-f('v',m)/8}
   for n,x in v.items():out[n][i][j]=out[n][j][i]=x
 return out
R={}
for p in (0,1):
 for q in (0,1):
  R[p,q]=component(p,q);print('component',p,q,flush=True)
sc=np.sqrt(np.diag(np.array(R[0,0]['M'],float)));Q={(p,q):{k:np.array(v,float)/sc[:,None]/sc[None,:] for k,v in m.items()} for (p,q),m in R.items()}
even=np.array([degrees[l]%2==0 for l,k in basis]);masks=(even[:,None]&even[None,:],~even[:,None]&~even[None,:])
def combined(e,o):
 s=[[1,e],[1,o]]
 out={n:np.zeros((N,N)) for n in ('M','K','L','B')}
 for p,q in Q:
  for n in out:
   if n=='L':out[n]+=s[0][p]*s[1][q]*Q[p,q][n]
   else:
    for i in (0,1):out[n][masks[i]]+=s[i][p]*s[i][q]*Q[p,q][n][masks[i]]
 return out
def calc(v,ret=False):
 e,o,z=v;t=np.exp(z);X=combined(e,o);m,U=eigh(X['M']);keep=m>1e-12;U=U[:,keep]/np.sqrt(m[keep])
 Y=U.T@(X['K']+t*X['L']+t*t*X['B'])@U
 if ret:
  lam,c=eigh(Y,subset_by_index=[0,0]);w=(U@c[:,0])/sc;w/=max(abs(w));return lam[0],w
 return eigh(Y,subset_by_index=[0,0],eigvals_only=True)[0]
# deterministic bounded numeric proposal search; exact check of each chosen candidate.
out=[]
for init in [(.1,-.14,0),(.2,0,0)]:
 opt=minimize(calc,init,method='Nelder-Mead',options={'maxiter':220,'xatol':2e-5,'fatol':1e-7})
 e,o,z=opt.x; val,co=calc(opt.x,True)
 ef,of=F(round(e*10**8),10**8),F(round(o*10**8),10**8);s=F(round(np.exp(z/3)*10**8),10**8);t=s**3
 cc=[F(round(v*10**14),10**14) for v in co]
 w=[[F(1),ef],[F(1),of]]
 f={k:F(0) for k in ('M','K','L','B')}
 for p,q in R:
  for n,P in R[p,q].items():
   if n=='L':f[n]+=w[0][p]*w[1][q]*quad(P,cc)
   else:
    for i in (0,1):
     c1=[v if (degrees[l]%2==i) else 0 for (l,k),v in zip(basis,cc)]
     f[n]+=w[i][p]*w[i][q]*quad(P,c1)
 ratio=(f['K']+t*f['L']+t*t*f['B'])/f['M'];assert f['M']>0 and ratio>=0
 rec={'init':init,'even_mix':str(ef),'odd_mix':str(of),'s':str(s),'ratio':float(ratio),'exact':str(ratio),'co':list(map(str,cc)),'passes':ratio<F(20,47)}
 out.append(rec);print(rec['even_mix'],rec['odd_mix'],rec['ratio'],rec['passes'],flush=True)
 Path(sys.argv[2]).write_text(json.dumps({'basis':basis,'widths':list(map(str,A)),'scan':out},indent=2)+'\n')
 if rec['passes']:break
