"""HPC-P2C: independent exact mixed-derivative holdouts.
Finite polynomial-Gaussian/CAR algebra, not a numerical BFSS time evolution.
"""
from fractions import Fraction as F
from itertools import product
from functools import reduce
import sympy as sp
import numpy as np
# independent radial calculation in q=omega |z|², Gaussian measure q~Gamma(8,1).
q,s=sp.symbols('q s', positive=True)
f=sp.Function('f')(s)
# D acts on p(q) exp(-q/2).
D=lambda p: sp.expand(q*sp.diff(p,q)-q*p/2)
L=lambda p: sp.diff(p,s)+D(p)/s
rad=sp.expand(-(L(L(f))+10*L(f)/s)/2- q*f/s**2)
expected=-sp.diff(f,s,2)/2+(q/2-5)*sp.diff(f,s)/s+(sp.Rational(3,2)*q-q*q/8)*f/s**2
assert sp.expand(rad-expected)==0
# E[q^k]=(8)_k
mean=lambda p: sp.expand(sum(c*sp.rf(8,k[0]) for k,c in sp.Poly(p,q).terms()))
assert sp.simplify(mean(rad)+sp.diff(f,s,2)/2+sp.diff(f,s)/s-3*f/s**2)==0
# radial off-channel derivative coefficient, K0/omega on p(q).
fast=lambda p: sp.expand(-2*q*sp.diff(p,q,2)+(2*q-16)*sp.diff(p,q))
Qrad=q/2-4
assert mean(Qrad)==0 and fast(Qrad)==2*Qrad
# Mixed radial/angular jet check: second derivative terms are scalar on vacuum,
# off-channel depends only on first derivatives and amplitude.
for sv,F0,F1,F2 in [(1,2,3,5),(2,-1,7,-3),(3,0,2,9),(5,3,-2,0)]:
 p=rad.subs({f:F0,sp.diff(f,s):F1,sp.diff(f,s,2):F2},simultaneous=True).subs(s,sv)
 # substitute derivatives first (simultaneous can replace derivative's f argument)
 p=expected.subs([(sp.diff(f,s,2),F2),(sp.diff(f,s),F1),(f,F0),(s,sv)])
 P=mean(p); Q=sp.expand(p-P)
 assert sp.simplify(P-(-sp.Rational(F2,2)-sp.Rational(F1,sv)+sp.Rational(3*F0,sv**2)))==0
 assert sp.expand(fast(fast(Q))-6*fast(Q)+8*Q)==0
 assert sp.expand(fast((6*Q-fast(Q))/8)-Q)==0
print('radial jets 4/4, derivative level 2, inverse exact')
# angular first derivative of occupied determinant: source signed-permutation matrices.
J=np.array([[0,1],[-1,0]],dtype=int); X=np.array([[0,1],[1,0]],dtype=int); Z=np.diag([1,-1]); I=np.eye(2,dtype=int)
G=[reduce(np.kron,[dict(J=J,X=X,Z=Z,I=I)[a] for a in w]) for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']]
def toggle(m,k,create):
 if bool(m>>k&1)==create:return None
 return m^(1<<k),(-1)**((m&((1<<k)-1)).bit_count())
def dGamma(m,A):
 o={}
 for i,j in zip(*np.nonzero(A)):
  t=toggle(m,int(j),False)
  if t is None:continue
  k,a=t;t=toggle(k,int(i),True)
  if t is None:continue
  k,b=t;o[k]=o.get(k,0)+int(A[i,j])*a*b
 return {k:v for k,v in o.items() if v}
from collections import defaultdict
As=[G[i]@G[8] for i in range(8)] # twice spin generator
north=255<<8
outs=[dGamma(north,A) for A in As]
for i,j in product(range(8),repeat=2):
 assert sum(v*outs[j].get(k,0) for k,v in outs[i].items())==8*(i==j)
 assert north not in outs[i]
 for k in outs[i]:assert (k&255).bit_count()+8-((k>>8)&255).bit_count()==2
print('angular derivative Gram 64/64; every first derivative in level 2')
# nontrivial mixed angular gradients, rational directions. All 256 spectators
# tensor unchanged because charged generator is even.
for c in [(1,2,3,4,5,6,7,8),(-1,0,2,0,-3,4,0,5),(2,-2,1,-1,3,-3,4,-4),(0,0,0,0,0,0,0,1)]:
 o=defaultdict(int)
 for ci,di in zip(c,outs):
  for k,v in di.items():o[k]+=ci*v
 o={k:v for k,v in o.items() if v}
 assert sum(v*v for v in o.values())==8*sum(ci*ci for ci in c)
 assert all((k&255).bit_count()+8-((k>>8)&255).bit_count()==2 for k in o)
print('mixed angular jets 4/4')
# all 64 ordered second angular derivatives, including diagonal and cross.
for i,j in product(range(8),repeat=2):
 o=defaultdict(int)
 for k,v in outs[j].items():
  for m,w in dGamma(k,As[i]).items():o[m]+=v*w
 o={k:v for k,v in o.items() if v}
 assert o.get(north,0)==-8*(i==j)
 assert all((k&255).bit_count()+8-((k>>8)&255).bit_count() in (0,2,4) for k in o)
print('ordered second angular derivative controls 64/64')
# Weyl orientation using determinant, independently compute antipodal sign.
for i in range(8):assert sp.Matrix(As[i][:8,8:]).det()==1
print('Weyl determinant 8/8')
# quantitative cutoff commutator scaling exponents d=9: ∆ cutoff ∼a^-2
# times volume^(1/2)=a^(9/2), first derivative ∼a^-1.
assert F(9,2)-2==F(5,2)
# exponent for near-origin cutoff a=R^-1/4, upper errors eta*a^-7/2, eta²*a^-5
assert F(3,2)-F(7,8)==F(5,8)
assert 3-F(5,4)==F(7,4)
assert F(5,2)/4==F(5,8)
print('rate exponent balance 5/8; arithmetic only, estimates derived in memo')
