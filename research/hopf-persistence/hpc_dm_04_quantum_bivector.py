import sympy as s
from itertools import product, combinations
from fractions import Fraction
I=s.eye(2); J=s.Matrix([[0,1],[-1,0]]); X=s.Matrix([[0,1],[1,0]]); Z=s.diag(1,-1)
letters=dict(I=I,J=J,X=X,Z=Z)
G=[s.kronecker_product(*(letters[c] for c in w)) for w in 'JIIJ JIJX JXJZ JZJZ JJIZ JJXX JJZX XIII ZIII'.split()]
assert all(g.T==g for g in G)
assert all(G[i]*G[j]+G[j]*G[i]==(2*s.eye(16) if i==j else s.zeros(16)) for i in range(9) for j in range(9))
A=[G[i]*G[i+1] for i in range(0,8,2)]
W=[(1,*t) for t in product((-1,1),repeat=3)]
P=[]
for w in W:
 p=s.eye(16)
 for a,e in zip(A,w): p=p*(s.eye(16)-s.I*e*a)/2
 p=s.simplify(p); assert p.trace()==1 and p*p==p and p.H==p
 assert all(a*p==s.I*e*p for a,e in zip(A,w))
 P.append(p+p.conjugate())
assert sum(P,s.zeros(16))==s.eye(16)
assert all(P[i]*P[j]==(P[i] if i==j else s.zeros(16)) for i in range(8) for j in range(8))
def expect(occupied):
 K=sum(((1-2*(j in occupied))*A[0]*p for j,p in enumerate(P)),s.zeros(16))
 M=s.zeros(9)
 for i,j in combinations(range(9),2):
  M[i,j]=s.Rational(3,4)*s.trace((G[i]*G[j]).T*K); M[j,i]=-M[i,j]
 return M
m=expect({0,1}); n=expect({2,6}); q=m/4+3*n/4
print('cartan1', [m[i,i+1] for i in range(0,8,2)])
print('cartan2', [n[i,i+1] for i in range(0,8,2)])
print('pure-state expectation',q)
assert q==s.diag(*[s.Matrix([[0,w],[-w,0]]) for w in [6,s.Rational(3,2),-3,s.Rational(9,2)]],0)
x=s.Symbol('x'); print('charpoly',s.factor(q.charpoly(x).as_expr()))
assert q.rank()==8
assert 3*len({0,1}^{2,6})==12
# All fixed color-full occupation patterns: exact Cartan values and regularity test.
regular=[]
for bits in product((0,1),repeat=8):
 w=tuple(sum(e[h]*(1-2*b) for e,b in zip(W,bits)) for h in range(4))
 if all(w) and len(set(map(abs,w)))==4: regular.append(bits)
print('regular single full-triplet occupation patterns:',len(regular),'of 256')
assert not regular
print('PASS')
