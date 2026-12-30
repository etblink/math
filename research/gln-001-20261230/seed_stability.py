"""Exact illustration of the joint symmetry defect bound on literal seed truncations.
Requires pinned moments.py and orbit_tau.py. No frozen O5 data used.
"""
import sys,json
from fractions import Fraction as F
from pathlib import Path
import numpy as np
import orbit_tau as O
from orbit_tau import M,genops,gen,gram
gt=M.pinned(Path('.'),'gamma');perm=M.tables(gt,'sourcePerm');sign=M.tables(gt,'sourceSign')
seed=M.decode(M.pinned(Path('.'),'seed'));masks=np.array(sorted(seed),dtype=np.int64);w=np.array([seed[int(m)] for m in masks],dtype=np.int64)
norm=O.N
assert gram((w,np.zeros_like(w)),(w,np.zeros_like(w)))==norm
G=np.zeros((9,16,16),dtype=np.int64)
for i in range(9):
    for s in range(16):G[i,s,perm[i][s]]=sign[i][s]
I3=np.eye(3,dtype=np.int64);I16=np.eye(16,dtype=np.int64)
ops=[]
for i in range(8):
    U,T=genops(masks,[np.kron(G[i]@G[8],I3)])
    ops.append(('spin'+str(i),len(U),T[0],16))
for a in [1,2]:
    E=np.zeros((3,3),dtype=np.int64)
    E[(a+1)%3,(a+2)%3]=1;E[(a+2)%3,(a+1)%3]=-1
    U,T=genops(masks,[np.kron(I16,E)])
    ops.append(('colour'+str(a),len(U),T[0],4))
results=[]
for cut in [0,2,4,5,6,8,10,11,13,15,18,20,24,26,39,52]:
    v=np.where(abs(w)>cut,w,0);v=(v,np.zeros_like(v))
    mass=gram(v,v);ip=gram(v,(w,np.zeros_like(w)));assert mass==ip and mass>0
    D={}
    for name,n,o,den in ops:
        b=gen(v,o,n);D[name]=F(gram(b,b),den)
    ds=sum(v for k,v in D.items() if k.startswith('spin'))
    dg=sum(v for k,v in D.items() if k.startswith('colour'))
    actual=F(ip*ip,norm*mass)
    floor=max(F(0),1-F(ds+dg,mass))
    safe=max(F(0),1-F(ds+2*dg,mass))
    assert 0<=actual<=1 and floor<=actual and safe<=floor
    if cut==0:assert ds==dg==0 and floor==1
    results.append(dict(cut=cut,support=int(np.count_nonzero(v[0])),mass=mass,spin_defect=str(ds),colour_defect=str(dg),generator_defects={k:str(v) for k,v in D.items()},actual_squared_overlap=str(actual),floor_integer_colour=str(floor),floor_general_su2=str(safe)))
# A coefficient mutation demonstrates that generator tests detect departure.
v=w.copy();v[0]+=1
assert any(gram(b,b)>0 for _,n,o,_ in ops for b in [gen((v,np.zeros_like(v)),o,n)])
print(json.dumps(dict(inputs={k:M.INPUTS[k] for k in ('gamma','seed')},seed_norm_sq=norm,truncations=results,mutation_detected=True),indent=2))
