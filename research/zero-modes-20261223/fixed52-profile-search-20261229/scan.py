import numpy as np, scipy.linalg as la, scipy.optimize as so
from fractions import Fraction as F
import itertools,json,sys
data=json.load(open(sys.argv[1])); names=data['sections']
Q={k:np.array([[float(F(v)) for v in row] for row in x]) for k,x in data['matrices'].items()}
M0=Q['M']; scale=np.sqrt(np.diag(M0))
for k in Q:Q[k]=Q[k]/scale[:,None]/scale[None,:]
K,L,B,M=[Q[k] for k in ('K','L','B','M')]
def opt(S, scan=201):
 ii=np.ix_(S,S); W=la.solve_triangular(la.cholesky(M[ii],lower=True),np.eye(len(S)),lower=True)
 k,l,b=[W @ x[ii] @ W.T for x in (K,L,B)]
 def ev(t):return la.eigvalsh(k+t*l+t*t*b,subset_by_index=[0,0])[0]
 tgrid=np.exp(np.linspace(-6,6,scan))
 y=[ev(t) for t in tgrid]
 opts=[(y[0],tgrid[0]),(y[-1],tgrid[-1])]
 for i in range(1,scan-1):
  if y[i]<=min(y[i-1],y[i+1]):
   r=so.minimize_scalar(ev,bounds=(tgrid[i-1],tgrid[i+1]),method='bounded',options={'xatol':1e-13})
   opts.append((r.fun,r.x))
 val,t=min(opts)
 w,V=la.eigh(k+t*l+t*t*b,subset_by_index=[0,0])
 coeff=(W.T@V[:,0])/scale[S];coeff/=np.max(abs(coeff))
 return val,t,coeff.tolist(),ev(1),opts
results=[]
for n in [16,15,14]:
 for S in itertools.combinations(range(16),n):
  val,t,coeff,old,opts=opt(list(S))
  results.append({'S':list(S),'val':val,'t':t,'coeff':coeff,'fixed':old})
 results.sort(key=lambda d:d['val']);print(n, min((x for x in results if len(x['S'])==n),key=lambda x:x['val']),flush=True)
json.dump(results,open(sys.argv[2],'w'),indent=1)
