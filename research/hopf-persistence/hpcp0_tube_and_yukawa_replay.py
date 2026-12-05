"""Exact tube geometry + 24-mode first-order selection replay (HPC-P0).
Run with Python, NumPy, SymPy. No interacting diagonalization.
"""
import numpy as np
import sympy as sp
from math import sqrt
from fractions import Fraction
from itertools import product
from functools import reduce
from collections import defaultdict

omega=sqrt(2)
for r in [32,128]:
    e=r**-1.5
    b=(7*e*e+e*(64+8*omega))/(2*omega*(1-e))
    print(r,b,2*sqrt(b))
e=Fraction(1,128)
b=(7*e**2+76*e)/((1-e)*2*Fraction(7,5))
assert b==Fraction(48675,227584) and b<Fraction(1,4)
fixtures=[(3,[[0]*8,[0]*8]),
          (3,[[1,0,0,0,0,0,0,0],[0,2,0,0,0,0,0,0]]),
          (5,[[1,2,0,0,0,0,0,0],[2,0,1,0,0,0,0,0]]),
          (3,[[3,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0]])]
for r,y in fixtures:
    Y=sp.Matrix(y)
    B=(r*sp.eye(2)).row_join(-Y).col_join((-Y.T).row_join(r*sp.eye(8)))
    j=r**6*(r*r*sp.eye(2)-Y*Y.T).det()
    assert B.det()==j and (B.T*B).det()==j*j
    print("det fixture",r,j)

# literal Pauli words from SU2RealGammaProbe.lean blob b9b8192055c70f0d001d7982669b9823c55562ed
J=np.array([[0,1],[-1,0]],dtype=int)
X=np.array([[0,1],[1,0]],dtype=int)
Z=np.diag([1,-1]); I=np.eye(2,dtype=int)
G=[reduce(np.kron,[dict(J=J,X=X,Z=Z,I=I)[x] for x in w])
   for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']]
# c modes 0..15; spectator modes 16..23. Normalized Majoranas.
def toggle(m,a,k):
    j=k if a<2 else 16+k//2
    phase=a if a<2 else k%2
    occ=(m>>j)&1
    sg=(-1)**((m&((1<<j)-1)).bit_count())
    return m^(1<<j),sg*(1j*(1-2*occ) if phase else 1)
def component(m,a,i):
    o=defaultdict(complex)
    for k,l in zip(*np.nonzero(G[i])):
        q,s=toggle(m,(a+2)%3,int(l))
        q,t=toggle(q,(a+1)%3,int(k))
        o[q]+=1j*int(G[i][k,l])*s*t
    return {q:v for q,v in o.items() if v}
def exc(q):
    return (q&255).bit_count()+8-((q>>8)&255).bit_count()
count=0; norms=set()
for m0 in range(256):
    m=(255<<8)|(m0<<16)
    for a,i in product(range(2),range(8)):
        o=component(m,a,i)
        assert o and all(exc(q)==1 for q in o)
        norms.add(sum(int(abs(v)**2) for v in o.values()))
        count+=1
assert count==4096 and norms=={16}
print("first-order components",count,"unscaled squared norms",norms)
