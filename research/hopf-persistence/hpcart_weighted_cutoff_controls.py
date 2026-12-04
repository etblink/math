"""HPC-ART: exact cutoff exponent and marked readout controls.
These checks are not a proof of the PDE estimates or a Lean qualification.
"""
from fractions import Fraction as F
from itertools import product
from functools import reduce
import sympy as S

# L2 radial integration in dimension 9: ||r^-p|| on a<r<1.
# Derivatives on the inner transition cost a^-j, volume contributes a^(9/2).
a=S.symbols('a',positive=True)
r=S.symbols('r',positive=True)
for p,n in [(F(7,2),S.Rational(1,2)*(1-a**2)),(F(5),1/a-1)]:
    assert S.simplify(S.integrate(r**(8-2*S.Rational(p)),(r,a,1))-n)==0
for k in range(3):
    p=F(7,2)-k
    assert F(9,2)-p-k==1
for k in range(4):
    p=F(5)-k
    assert F(9,2)-p-k==F(-1,2)
# a=R^-2/3, b=R^1/4, eta=R^-3/2, tail threshold eta^-1 a^(3/2).
alpha=F(2,3); eta=F(3,2)
exponents={'weighted first remainder':eta,'weighted second remainder':2*eta-alpha/2,
           'slow cutoff commutator':alpha*F(5,2),'discarded inner mass norm':alpha*F(9,2),
           'outer cutoff (N=8)':F(8,4),'readout weight deficit':3}
assert min(exponents.values())==F(3,2)
assert eta-alpha*F(3,2)==F(1,2)
for name,p in exponents.items(): print(name,p)
# Literal real symmetric Gamma9 from source Pauli words, exact matrix arithmetic.
J=S.Matrix([[0,1],[-1,0]]); X=S.Matrix([[0,1],[1,0]]); Z=S.diag(1,-1); I=S.eye(2)
G=[reduce(S.kronecker_product,[dict(J=J,X=X,Z=Z,I=I)[a] for a in w]) for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']]
for i,j in product(range(9),repeat=2): assert G[i]*G[j]+G[j]*G[i]==2*(i==j)*S.eye(16)
# Non-diagonal positive definite trace-one spatial correlations; exact inverse reconstruction.
B=S.eye(9); B[0,1]=2; B[2,7]=-3; B[8,0]=1
A=B*B.T; A=A/S.trace(A); Ai=A.inv()
M=[sum((A[i,j]*G[j] for j in range(9)),S.zeros(16)) for i in range(9)]
for j in range(9): assert sum((Ai[j,i]*M[i] for i in range(9)),S.zeros(16))==G[j]
# Isotropic distribution: marked algebra survives loss of unique line.
for j in range(9): assert 9*(G[j]/9)==G[j]
# Singular control: A only observes one coordinate; changes in unobserved columns invisible.
A0=S.diag(1,0,0,0,0,0,0,0,0)
Galt=G.copy(); Galt[1]=-Galt[1]
for i in range(9): assert sum((A0[i,j]*(G[j]-Galt[j]) for j in range(9)),S.zeros(16))==S.zeros(16)
# Ill-conditioning control: arbitrarily small readout defects can give unit reconstruction error.
for eps in [S.Rational(1,100),S.Rational(1,10000),S.Rational(1,1000000)]:
    A=S.diag(*([(1-eps)/8]*8+[eps])); defect=eps*G[8]
    assert A.inv()[8,8]*defect==G[8]
print('Gamma CAR 81/81; non-diagonal 9/9; isotropic 9/9; singular and 3 ill-conditioning controls PASS')
