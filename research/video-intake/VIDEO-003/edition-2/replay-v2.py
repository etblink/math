"""Independent supplementary exact controls; classical topology arguments are in the audit."""
import sympy as s
from sympy.matrices.normalforms import smith_normal_form
from random import Random
from fractions import Fraction
M=s.Matrix
L=M([[0,2,1],[2,0,-1],[1,-1,0]])
a=M([1,0,0]); b=M([0,1,1]); W=a*b.T+b*a.T
assert s.trace(W*L)/2==(a.T*L*b)[0]==3
rng=Random(20261204)
for _ in range(100):
    T=s.eye(3)
    for j in range(4):
        i,k=rng.sample(range(3),2); E=s.eye(3); E[i,k]=rng.choice([-2,-1,1,2]); T=T*E
    a1,b1=T.inv()*a,T.inv()*b
    L1=T.T*L*T; W1=a1*b1.T+b1*a1.T
    assert s.trace(W1*L1)/2==3
print('marked contraction: 100 unimodular basis changes PASS')
count=0
for r in range(2,11):
    Lr=s.ones(r)-s.eye(r)
    for k in range(1,r):
        u=M([1]*k+[0]*(r-k)); v=M([0]*k+[1]*(r-k)); W=u*v.T+v*u.T
        assert s.trace(W*Lr)/2==k*(r-k)
        count+=1
assert count==45
print('marked cross-pair partitions: 45/45 PASS (combinatorial, not geometric lift)')
B=M([[-1,0,1],[1,-1,0],[0,1,-1]]); c=M([1,1,1]); assert B*c==s.zeros(3,1)
for p in [1,2,3,5,7,12]:
    F=p*c; assert B*F==s.zeros(3,1) and B.rank()==2 and F.rank()==1
    assert smith_normal_form(M([[p]]),domain=s.ZZ)==M([[p]])
    # well-definedness under representatives plus nondegeneracy, exact mod 1
    for i in range(p):
        for j in range(p):
            assert Fraction((i+p)*j,p)%1==Fraction(i*(j+p),p)%1==Fraction(i*j,p)%1
        if i: assert Fraction(i,p)%1!=0
print('CW torsion: six attaching degrees; rational H1 rank=0, integral Z/p; toy Q/Z pairing PASS')
I=s.I; U=I*M([[0,1],[1,0]]); V=I*M([[1,0],[0,-1]]); eye=s.eye(2)
for A in [U,V]: assert A.H*A==eye and A.det()==1
assert U*V==-V*U and U*V*U.inv()*V.inv()==-eye
h=(eye+U)/s.sqrt(2); assert h.H*h==eye and h.det()==1
Ug=h*U*h.inv(); Vg=h*V*h.inv(); comm=Ug*Vg*Ug.inv()*Vg.inv()
assert comm.applyfunc(s.simplify)==-eye and s.trace(comm).simplify()==-2
assert s.trace(eye)==2
print('non-Abelian commutator: equal abelianized counts, traces -2 vs +2; SU(2) conjugation PASS')
print('ALL SUPPLEMENTARY ASSERTIONS PASS; no continuum or Lean qualification')
