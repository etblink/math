"""Bounded local quadratic search on the 14-section support, exact rational candidates."""
import widths as W
import numpy as np
from fractions import Fraction as F
import json,sys
from pathlib import Path
start=json.load(open(sys.argv[3]))['best14']
p=np.array([float(F(v)) for v in start['params']])
S=[i for i,v in enumerate(W.secs) if v not in start['omitted']]
seen=[]
def get(p):
 params=tuple(F(round(x*10000),10000) for x in p)
 P=W.compute(params); r=W.optimize(P,S);r['params']=[str(v) for v in params];seen.append(r)
 print(len(seen),r['params'],r['value'],r['passes'],flush=True)
 return r
best=get(p); f=best['value'];h=.01
N=len(p); eye=np.eye(N)*h
g=np.zeros(N); H=np.zeros((N,N))
plus=[]
for i in range(N):
 plus.append(get(p+eye[i])['value'])
 minus=get(p-eye[i])['value']
 g[i]=(plus[-1]-minus)/(2*h)
 H[i,i]=(plus[-1]+minus-2*f)/(h*h)
for i in range(N):
 for j in range(i):
  z=get(p+eye[i]+eye[j])['value']
  H[i,j]=H[j,i]=(z-plus[i]-plus[j]+f)/(h*h)
lam,V=np.linalg.eigh(H)
print('model gradient',g,'curvature',lam,flush=True)
step=-V@((V.T@g)/np.maximum(lam,.1))
step*=min(1,.12/max(abs(step)))
print('step',step,flush=True)
for t in (.5,1,1.5,2):
 get(p+t*step)
best=min(seen,key=lambda r:r['value'])
print('best',best,flush=True)
Path(sys.argv[4]).write_text(json.dumps({'search':seen,'best14':best},indent=1)+'\n')
