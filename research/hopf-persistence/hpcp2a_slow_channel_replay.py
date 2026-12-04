"""HPC-P2A: exact leading angular compressions, Gaussian form coefficients and slow controls.
Finite algebra only; not a full dynamical convergence proof.
"""
import numpy as np
import sympy as s
from itertools import product
from functools import reduce
from collections import defaultdict
from fractions import Fraction as F
J=np.array([[0,1],[-1,0]],dtype=int)
X=np.array([[0,1],[1,0]],dtype=int)
Z=np.diag([1,-1]); I=np.eye(2,dtype=int)
G=[reduce(np.kron,[dict(J=J,X=X,Z=Z,I=I)[x] for x in w]) for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']]
def t(m,a,k):
    j=k if a<2 else 16+k//2
    phase=a if a<2 else k%2
    sg=(-1)**((m&((1<<j)-1)).bit_count())
    return m^(1<<j),sg*(1j*(1-2*((m>>j)&1)) if phase else 1)
def act(m,terms):
    o=defaultdict(complex)
    for a,k,b,l,v in terms:
        q,x=t(m,b,l); q,y=t(q,a,k);o[q]+=v*x*y
    return {q:v for q,v in o.items() if v}
vac=[(255<<8)|(m<<16) for m in range(256)]
checks=0
for a in range(2):
    terms=[(a,k,2,k,1) for k in range(16)] # twice K_color
    seen=set()
    for m in vac:
        o=act(m,terms)
        assert sum(abs(v)**2 for v in o.values())==16
        assert not seen.intersection(o)
        seen.update(o)
        assert m not in o
        checks+=1
for i in range(8):
    A=G[i]@G[8]
    terms=[(a,int(k),a,int(l),int(A[k,l])) for a in range(2) for k,l in zip(*np.nonzero(A))] # 8 K_spatial charged
    seen=set()
    for m in vac:
        o=act(m,terms)
        assert sum(abs(v)**2 for v in o.values())==128
        assert not seen.intersection(o)
        seen.update(o)
        assert m not in o
        checks+=1
assert checks==2560
print('angular component and spectator masks',checks)
w=s.sqrt(2); d=16; v=1/(2*w)
m1=d*v; m2=d*(d+2)*v**2
meanD=-w*m1/2; sqD=w*w*m2/4
jac=s.simplify(-2*(m2-m1**2))
rad=s.simplify(sqD/2-meanD/2)
color=s.Rational(2*4,2); spin=s.Rational(8*2,2)
assert (m1,m2,meanD,sqD)==(4*w,36,-4,18)
assert (jac,rad,color,spin)==(-8,11,4,8)
subtotal=-9+jac+rad+color+spin
assert subtotal==6
measure=s.Rational(9,2)-s.Rational(21,2)
assert subtotal+measure==0
print('coefficients',-9,jac,rad,color,spin,subtotal,measure,'net',subtotal+measure)
for tau in [0,2,4,6]:
    a=F(4)+F(tau*tau,16); b=F(1)+F(tau*tau,4)
    print('free Gaussian',tau,a,b,a-b)
    assert (a>b)==(tau<4)
    assert (a==b)==(tau==4)
tau=s.symbols('tau',nonnegative=True)
a=4*(1+tau)**2+tau**2/16;b=1+tau**2/4
assert s.expand(a-b)==3+8*tau+s.Rational(61,16)*tau**2
print('chirped variance difference',s.expand(a-b))
