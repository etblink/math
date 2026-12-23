"""Ingredients of the sector bound. Floating point except the type enumeration (exact integers)."""
import itertools, numpy as np
from collections import Counter
from fractions import Fraction as F
rng = np.random.default_rng(1)

# ---- gamma matrices 16x16 real symmetric (tensor products)
I=np.eye(2); X=np.array([[0,1],[1,0.]]); Z=np.diag([1.,-1]); E=np.array([[0,1],[-1,0.]])
def k(*a):
    r=np.eye(1)
    for m in a: r=np.kron(r,m)
    return r
g7=[k(E,Z,I),k(E,X,I),k(Z,I,E),k(X,I,E),k(I,E,Z),k(I,E,X),k(E,E,E)]   # antisym 8x8, square -1
for a in range(7):
    for b in range(7):
        assert np.allclose(g7[a]@g7[b]+g7[b]@g7[a],-2*(a==b)*np.eye(8))
gam=[np.kron(E,g) for g in g7]+[np.kron(X,np.eye(8)),np.kron(Z,np.eye(8))]
for a in range(9):
    assert np.allclose(gam[a],gam[a].T)
    for b in range(9): assert np.allclose(gam[a]@gam[b]+gam[b]@gam[a],2*(a==b)*np.eye(16))
eps=np.zeros((3,3,3))
for a,b,c in [(0,1,2),(1,2,0),(2,0,1)]: eps[a,b,c]=1; eps[a,c,b]=-1
def h(x):  # x 9x3: one-body matrix i f_abc x_i^a gamma^i  (48x48 hermitian)
    M=np.zeros((48,48),complex)
    for a in range(3):
        G=sum(x[i,a]*gam[i] for i in range(9))
        M+=1j*np.sqrt(2)*np.kron(eps[a],G)
    return M
def yuk(x): return np.abs(np.linalg.eigvalsh(h(x))).sum()/4       # = -min spec B(x)
# sphere quadrature
t,w=np.polynomial.legendre.leggauss(60); ph=np.arange(120)*2*np.pi/120
N=np.array([[np.sqrt(1-c*c)*np.cos(p),np.sqrt(1-c*c)*np.sin(p),c] for c in t for p in ph]); W=np.repeat(w/2/120,120)
# ---- averaging identity checks
for _ in range(3):
    x=rng.normal(size=(9,3)); G=x.T@x; V=(np.trace(G)**2-np.trace(G@G))/2
    n=N; q=np.einsum('ki,ij,kj->k',n,G,n); q2=np.einsum('ki,ij,kj->k',n,G@G,n)
    Vn=q*np.trace(G)-q2
    print('avg V_n / V =',(W*Vn).sum()/V, ' max V_n<=V:',(Vn<=V+1e-9).all())

from scipy.special import elliprg
# exact mean norm: E sqrt(sum s_i^2 n_i^2) = R_G(s1^2,s2^2,s3^2)
def E(s): return elliprg(s[0]**2,s[1]**2,s[2]**2)
def t(s):
    return max(np.linalg.eigvalsh(np.array([[0,s[2],s[1]],[s[2],0,s[0]],[s[1],s[0],0]])))
bad=0
for _ in range(200):
    s=np.abs(rng.normal(size=3)); Q=np.linalg.qr(rng.normal(size=(9,9)))[0]; O=np.linalg.qr(rng.normal(size=(3,3)))[0]
    x=Q[:,:3]@np.diag(s)@O.T
    bad=max(bad,abs(yuk(x)-8*np.sqrt(2)*t(s))/yuk(x))
print('max rel err of  -min B = 8 sqrt2 t(s):',bad)
g=np.linspace(0,1,401); m=0; elem=0
for s2 in g:
    for s3 in g[g<=s2]:
        s=(1,s2,s3); r=t(s)/(2*E(s)); 
        if r>m: m=r;a=s
        e2=(s2**2+s3**2+(s2*s3)**2)/(1+s2**2+s3**2)**2; n=np.sqrt(1+s2**2+s3**2)
        low=n*max(.5,3**-1.5*np.sqrt(15/(3-4*e2))); assert low<=E(s)+1e-12
        elem=max(elem,t(s)/(2*low))
print('sup t/(2E) on grid',m,a); print('sup with elementary lower bound',elem,' needed < 1.125 for N=8')
# one-variable certificate: t^3=t+2P, P<=e/sqrt3
es=np.linspace(0,1/3,20001); T=np.array([max(np.roots([1,0,-1,-2*e/np.sqrt(3)]).real) for e in es])
low=np.maximum(.5,3**-1.5*np.sqrt(15/(3-4*es))); print('one-variable sup',(T/(2*low)).max(),'at e=',es[(T/(2*low)).argmax()])
# frozen list <=> lambda2+lambda3<=2   (integer/half-integer interlacing, exact)
fib=[(2,0,0,0),(1,1,1,0),(1,1,0,0),(1,0,0,0),(0,0,0,0)]
fibh=[(3,1,1,1),(3,1,1,-1),(1,1,1,1),(1,1,1,-1)]   # doubled
f2=[tuple(2*a for a in f) for f in fib]+fibh
def ok(l): # doubled weights
    return any((v[0]-l[0])%2==0 and l[0]>=v[0]>=l[1]>=v[1]>=l[2]>=v[2]>=l[3]>=abs(v[3]) for v in f2)
cnt=0
for par in (0,1):
    R=range(par,17,2)
    for l in itertools.product(R,repeat=4):
        if l[0]>=l[1]>=l[2]>=l[3]:
            cnt+=1; assert ok(l)==(l[1]+l[2]<=4),l
print('types tested',cnt,': in zero channel  <=>  lambda2+lambda3 <= 2')

# static ledger, coefficient of 1/r^2, p+1 matrices with 2p-component spinors
import sympy as sy
p=sy.symbols('p')
common=p*(p-1)/8-p**2/4+p/2+p**2/8
print('ledger r^2 measure:',sy.factor(common-p+p*(p+3)/8),' flat measure:',sy.simplify(common-p/2+p/8),
      ' measure change a(a+1)/2 at a=(p-2)/2:',sy.factor((p-2)/2*((p-2)/2+1)/2))
