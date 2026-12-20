import sympy as s
from itertools import combinations, product
from functools import reduce
I=s.eye(2); J=s.Matrix([[0,1],[-1,0]]); X=s.Matrix([[0,1],[1,0]]); Z=s.diag(1,-1)
letters=dict(I=I,J=J,X=X,Z=Z)
G=[s.kronecker_product(*(letters[c] for c in w)) for w in 'JIIJ JIJX JXJZ JZJZ JJIZ JJXX JJZX XIII ZIII'.split()]
assert all(g.T==g for g in G)
assert all(g*h+h*g==(2*s.eye(16) if i==j else s.zeros(16)) for i,g in enumerate(G) for j,h in enumerate(G))
B={(i,j):G[i]*G[j] for i,j in combinations(range(9),2)}
E=[s.eye(16)[:,i] for i in range(16)]
def biv(u,v):
    m=s.zeros(9)
    for (i,j),a in B.items(): m[i,j]=(u.T*a*v)[0];m[j,i]=-m[i,j]
    return m
M=biv(E[0],E[1])+biv(E[2],2*(E[4]+E[8])); x=s.Symbol('x')
print('DM03 charpoly',s.factor(M.charpoly(x).as_expr()),flush=True)
assert s.expand(M.charpoly(x).as_expr()-x*(x*x+1)*(x*x+9)*(x**4+14*x*x+29))==0
A=[G[i]*G[i+1] for i in range(0,8,2)]
W=[(1,*t) for t in product((-1,1),repeat=3)]
P=[]
for w in W:
    p=s.eye(16)
    for a,e in zip(A,w): p=p*(s.eye(16)-s.I*e*a)/2
    p=s.simplify(p); assert p.trace()==1 and p*p==p and p.H==p
    P.append(p+p.conjugate())
assert sum(P,s.zeros(16))==s.eye(16)
def expect(occ):
    K=sum(((1-2*(j in occ))*A[0]*p for j,p in enumerate(P)),s.zeros(16));m=s.zeros(9)
    for (i,j),a in B.items(): m[i,j]=s.Rational(3,4)*s.trace(a.T*K);m[j,i]=-m[i,j]
    return m
M0=expect({0,1})/4+3*expect({2,6})/4
assert M0==s.diag(*[s.Matrix([[0,w],[-w,0]]) for w in [6,s.Rational(3,2),-3,s.Rational(9,2)]],0)
print('DM04 coefficients', [M0[i,i+1] for i in range(0,8,2)],flush=True)
# Orbital D_rs = x_r partial_s - x_s partial_r, L=-i D_rs.
# [L,H] coefficients divided by i equal +Y_r on X_s and -Y_s on X_r.
# [Q,H] coefficients divided by i equal [A_rs,Gamma_i] mapped into the Yukawa coefficient.
# J=L-Q/2; all 36x9 coefficient identities must vanish.
count=0
for (r,t),a in B.items():
    for i,g in enumerate(G):
        orbital=(G[r] if i==t else -G[t] if i==r else s.zeros(16))
        assert orbital-(a*g-g*a)/2==s.zeros(16)
        count+=1
print('Total generator torque cancellation',count,'/',count,flush=True)
# On the product state, orbital expectation = 0, total J = -M0/2.
J0=-M0/2
print('Total moment characteristic polynomial',s.factor(J0.charpoly(x).as_expr()),flush=True)
assert s.expand(J0.charpoly(x).as_expr()-x*reduce(lambda a,b:a*b,[x*x+q*q for q in [s.Rational(3,4),s.Rational(3,2),s.Rational(9,4),3]]))==0
# Negative control: plus sign fails in each of two active directions per plane.
failed=0
for (r,t),a in B.items():
    for i,g in enumerate(G):
        orbital=(G[r] if i==t else -G[t] if i==r else s.zeros(16))
        failed+=orbital+(a*g-g*a)/2!=s.zeros(16)
assert failed==72
print('Wrong sign rejected',failed,'/',count,flush=True)
print('PASS',flush=True)
