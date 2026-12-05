"""Independent controls, not a simulation of BFSS. Requires sympy and numpy."""
import sympy as s
import numpy as np
from random import Random
from math import erf,sqrt,pi,sinh
rng=Random(20261204)
I=s.I; sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
def mat(v): return sum((v[k]*sig[k] for k in range(3)),s.zeros(2))
def comm(x,y):return x*y-y*x
r,u,N,lam=s.symbols('r u N lambda',real=True,positive=True)
x=r*sig[2];y=u*sig[0]
assert s.simplify(-N/(2*lam)*s.trace(comm(x,y)**2)-4*N/lam*r*r*u*u)==0
print('Literal two-matrix potential: PASS, 4 N r^2 u^2 / lambda (ordered i,j sum)')
# U(1) identity coordinates have no effect on commutator potential.
rot=s.Matrix([[s.Rational(3,5),-s.Rational(4,5),0],[s.Rational(4,5),s.Rational(3,5),0],[0,0,1]])
assert rot.T*rot==s.eye(3) and rot.det()==1
for _ in range(32):
    X=s.Matrix([[rng.randint(-3,3) for j in range(3)] for i in range(9)])
    G=X*X.T; H=X.T*X
    cross=sum(s.Matrix(X.row(i)).cross(s.Matrix(X.row(j))).dot(s.Matrix(X.row(i)).cross(s.Matrix(X.row(j)))) for i in range(9) for j in range(i+1,9))
    gram=(s.trace(H)**2-s.trace(H*H))/2
    assert cross==gram
    mats=[mat(X.row(i)) for i in range(9)]
    potential=-sum(s.trace(comm(mats[i],mats[j])**2) for i in range(9) for j in range(i+1,9))/8
    assert s.simplify(potential-cross)==0
    assert X*rot*(X*rot).T==G
print('9-vector Gram/commutator/rotation comparisons: 32/32 exact')
X=s.zeros(9,3);X[:3,:]=s.eye(3);Y=X*s.diag(-1,1,1)
assert X*X.T==Y*Y.T and X[:3,:].det()==-Y[:3,:].det()
print('Same Gram, opposite signed triple: PASS (not SO(3)-related)')
# same entry support; different commutator norms
A=s.Matrix([[1,1],[1,-1]]); C=s.Matrix([[1,2],[2,-1]])
assert comm(A,A)==s.zeros(2) and s.trace(comm(A,C)**2)==-8
assert all(z!=0 for z in list(A)+list(C))
print('Fixed nonzero support, commuting vs noncommuting: PASS')
# Gauge covariance, time links U_n transport n+1 back to n.
U=s.Matrix([[s.Rational(3,5),s.Rational(4,5)],[-s.Rational(4,5),s.Rational(3,5)]])
g0=I*sig[0];g1=I*sig[2]
for _ in range(24):
    X0=mat([rng.randint(-4,4) for k in range(3)]);X1=mat([rng.randint(-4,4) for k in range(3)])
    D=U*X1*U.H-X0;Up=g0*U*g1.H
    Dp=Up*(g1*X1*g1.H)*Up.H-g0*X0*g0.H
    assert (Dp-g0*D*g0.H).applyfunc(s.simplify)==s.zeros(2)
    assert s.simplify(s.trace(Dp**2)-s.trace(D**2))==0
assert s.trace((g0*U*g1.H)*(g1*U*g0.H))==s.trace(U*U)
print('Discrete derivative covariance: 24/24 exact; two-link holonomy trace: PASS')
t=s.symbols('t',positive=True); a=s.symbols('a',positive=True)
S=a*t**s.Rational(9,5);E=s.integrate(t*s.diff(S,t),t)
assert s.simplify(E-9*a*t**s.Rational(14,5)/14)==0
print('Thermodynamic exponent and coefficient relation: PASS')
K,V,F,M=s.symbols('K V F M'); assert s.expand((K+V+F).subs(F,2*K-4*V)-3*(K-V))==0
assert s.expand((K+V+F+M).subs(F,2*K-4*V-2*M)-(3*K-3*V-M))==0
print('Virial identity (assuming justified scaling): PASS; mass term correction -M')
# Synthetic fit control: omit next power on a noiseless illustrative curve.
tt=np.linspace(.4,.9,16); z=7.41*tt**2.8-5.0*tt**4.6+2.0*tt**5.8
A=np.column_stack([tt**2.8,tt**4.6,tt**5.8]); c=np.linalg.lstsq(A,z,rcond=None)[0]; short=np.linalg.lstsq(A[:,:2],z,rcond=None)[0]
assert np.allclose(c,[7.41,-5,2]) and abs(short[0]-7.41)>.05
print('Synthetic omitted-term control: full',c,'two-term',short,'(not physical data)')
# Harmonic trap ground state delocalizes as mu -> 0; free H has no L2 zero mode.
for mu in [1,.1,.01,.001]:
    print(f'1D oscillator toy mu={mu:g}, E0={mu/2:g}, P(|x|<=1)={erf(sqrt(mu)):.9f}, Z(beta=1)={1/(2*sinh(mu/2)):.6f}')
print('Analytical control: E0 -> 0, local probability -> 0, Z -> infinity; no free L2 ground state')
# gapless approximate modes, norm 1, zero kernel (spectral multiplication operator).
for eps in [1,.1,.01,.001]:
    print(f'Multiplication H=x^2 on L2(R); normalized indicator [-{eps:g},{eps:g}]: energy={eps**2/3:.9g}, kernel overlap=0')
print('All assertions PASS. No BFSS thermal simulation or source-native proof attempted.')
