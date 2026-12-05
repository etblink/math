"""Exact Weyl phase, spectral inverse and strong projected radial action controls.
Literal Gamma9 words; finite CAR on repolarized 24-mode basis, no full matrix.
"""
from functools import reduce
from itertools import product
from fractions import Fraction
import numpy as np
import sympy as sp
J=np.array([[0,1],[-1,0]],dtype=int); X=np.array([[0,1],[1,0]],dtype=int)
Z=np.diag([1,-1]); I=np.eye(2,dtype=int)
G=[reduce(np.kron,[dict(J=J,X=X,Z=Z,I=I)[x] for x in w]) for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']]
# At the north pole negative modes 8..15. The south orientation transported
# along each literal half turn agrees with the ordered positive basis.
for i in range(8):
    S=G[i]@G[8]
    assert np.array_equal(S@G[8]@S.T,-G[8])
    assert sp.Matrix(S[:8,8:].tolist()).det()==1
print('pole orientation half-turns: 8/8')
def t(m,a,k):
    j=k if a<2 else 16+k//2
    phase=a if a<2 else k%2
    sg=(-1)**((m&((1<<j)-1)).bit_count())
    return m^(1<<j),sg*(1j*(1-2*((m>>j)&1)) if phase else 1)
def word(m,labels):
    v=1+0j
    for a,k in reversed(labels):
        m,c=t(m,a,k); v*=c
    return m,v
# Original exterior W = product of occupation parities in colors 1,2.
# Each parity = -i t_even t_odd; 16 factors yield (-i)^16=1.
# Original packed order is spin pair first, then color. Reordering even
# pairs gives sign +1, so W is charged t1 volume times spectator t2 volume.
original=[(a,2*j+p) for j in range(8) for a in [1,2] for p in [0,1]]
reordered=[(a,k) for a in [1,2] for k in range(16)]
for m0 in range(256):
    north=(255<<8)|(m0<<16); south=255|(m0<<16)
    phase=(-1)**m0.bit_count()
    assert word(north,original)==(south,phase)
    assert word(south,original)==(north,phase)
    assert word(north,reordered)==(south,phase)
    assert word(south,reordered)==(north,phase)
print('Weyl pole-state comparisons: 1024/1024; even/odd sectors 128/128')
# Verify action on all 48 source labels by word anticommutation (32 factors).
assert len(set(original))==32
for a,k in product(range(3),range(16)):
    conjugation=(-1)**(len(original)-int((a,k) in original))
    assert conjugation==([1,-1,-1][a])
print('Weyl conjugation labels: 48/48')
# D^2 expectation and strong-form radial projection, independent of form integration.
w=sp.sqrt(2); d=16; var=1/(2*w)
m1=d*var; m2=d*(d+2)*var**2
D=-w*m1/2
D2= -w*m1/2+w**2*m2/4 # D acting on -w |z|²/2 gaussian
assert D==-4 and D2==14
s=sp.symbols('s',positive=True); g=sp.Function('g')(s); f=s**3*g
radial= -sp.diff(f,s,2)/2-(2*D+10)*sp.diff(f,s)/(2*s)-(D2+9*D)*f/(2*s**2)
assert sp.simplify(radial-(-sp.diff(f,s,2)/2-sp.diff(f,s)/s+11*f/s**2))==0
assert sp.simplify(radial+(-9-8+4+8)*f/s**2-s**3*(-sp.diff(g,s,2)/2-4*sp.diff(g,s)/s))==0
print('strong radial projection and cancellation: PASS')
# On first two positive neutral levels, polynomial reduced inverse.
for k in (2,4):
    assert sp.simplify((k*w)*(6*w-k*w)/(8*w**2))==1
print('finite reduced inverse: 2/2')

# Independent polynomial-Gaussian fixture: f(s)=1 near s=1, no angular
# spectator variation. w=sqrt(omega) z; K0/omega= -Delta_w/2+w.grad+exc.
# All coefficients below are dyadic Gaussian integers (exact at these sizes).
from collections import defaultdict
zero=(0,)*16
def bilinear(m,terms):
    out=defaultdict(complex)
    for a,k,b,l,c in terms:
        q,x=t(m,b,l); q,y=t(q,a,k); out[q]+=c*x*y
    return {q:v for q,v in out.items() if v}
def clean(d): return {k:v for k,v in d.items() if v}
def put(out,m,p,c): out[m,p]+=c
def powers(*idx): return tuple(idx.count(i) for i in range(16))
Yuk=[]
for a,i in product(range(2),range(8)):
    Yuk.append([( (a+1)%3,int(k),(a+2)%3,int(l),1j*int(G[i][k,l])) for k,l in zip(*np.nonzero(G[i]))])
ang=[[(a,k,2,k,0.5) for k in range(16)] for a in range(2)]
for i in range(8):
    A=G[i]@G[8]
    ang.append([(a,int(k),a,int(l),int(A[k,l])/8) for a in range(2) for k,l in zip(*np.nonzero(A))])
def residual(mask):
    out=defaultdict(complex)
    # radial plus transverse-Jacobian drift
    for j in range(16): put(out,mask,powers(j,j),1.5)
    for j,k in product(range(16),repeat=2): put(out,mask,powers(j,j,k,k),-0.125)
    # quartic V4(z) in w coordinates
    for j in range(8):
        for k in range(j+1,8):
            put(out,mask,powers(j,j,8+k,8+k),0.5)
            put(out,mask,powers(k,k,8+j,8+j),0.5)
            put(out,mask,powers(j,k,8+j,8+k),-1)
    # V1 chi1 = -1/8 sum w_j w_k K_j K_k
    for k,T in enumerate(Yuk):
        for m,c in bilinear(mask,T).items():
            for j,S in enumerate(Yuk):
                for q,v in bilinear(m,S).items(): put(out,q,powers(j,k),-0.125*c*v)
    # angular geodesic second derivatives
    for T in ang:
        for m,c in bilinear(mask,T).items():
            for q,v in bilinear(m,T).items(): put(out,q,zero,-0.5*c*v)
    return clean(out)
def L(p):
    out=defaultdict(complex)
    for (m,a),v in p.items():
        exc=(m&255).bit_count()+8-((m>>8)&255).bit_count()
        put(out,m,a,(sum(a)+exc)*v)
        for i,k in enumerate(a):
            if k>=2:
                b=list(a);b[i]-=2
                put(out,m,tuple(b),-0.5*k*(k-1)*v)
    return clean(out)
def combine(*args):
    out=defaultdict(complex)
    for coeff,p in args:
        for k,v in p.items(): out[k]+=coeff*v
    return clean(out)
def moment(a):
    v=1.
    for k in a:
        if k%2:return 0.
        for j in range(1,k,2):v*=j/2
    return v
def compress(p):
    out=defaultdict(complex)
    for (m,a),v in p.items():
        if (m&65535)==(255<<8):out[m,zero]+=moment(a)*v
    return clean(out)
for spectator in [0,1,85,255]:
    m=(255<<8)|(spectator<<16)
    p=residual(m); P=compress(p)
    assert P=={(m,zero):6}
    Q=combine((1,p),(-1,P))
    LQ=L(Q)
    assert combine((1,L(LQ)),(-6,LQ),(8,Q))=={}
    inv=combine((0.75,Q),(-0.125,LQ)) # inverse of dimensionless K0/omega
    assert L(inv)==Q
    assert compress(inv)=={}
    print('second-order polynomial fixture mask',spectator,'residual terms',len(p),'Q terms',len(Q),'exact inverse PASS')
