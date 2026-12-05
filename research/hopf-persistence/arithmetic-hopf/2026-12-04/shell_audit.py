import numpy as np
from itertools import product, combinations
from collections import defaultdict, Counter
from math import isqrt
import json

# Standard real, complex, quaternion and source BFSS octonionic Clifford systems.
I=np.eye(2,dtype=np.int64); X=np.array([[0,1],[1,0]]); Z=np.diag([1,-1]); J=np.array([[0,1],[-1,0]])
letters=dict(I=I,X=X,Z=Z,J=J)
def word(w):
    a=np.array([[1]],dtype=np.int64)
    for c in w: a=np.kron(a,letters[c])
    return a
# Orthogonal multiplication matrices, off-diagonal blocks. d=8 literal source words.
def gammas(d):
    if d==8: return np.array([word(w) for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']])
    A={1:[np.ones((1,1),dtype=np.int64)],2:[I,J],4:[word(w) for w in ['II','JI','ZJ','XJ']]}[d]
    O=np.zeros((d,d),dtype=np.int64)
    return np.array([np.block([[O,a],[a.T,O]]) for a in A]+[np.diag([1]*d+[-1]*d)])

def shell(m,n):
    # exact generation with no permutations duplicated: choose nonzero supports,
    # positive magnitudes summing to n, then independent signs.
    def magnitudes(k,rem):
        if k==0:
            if rem==0: yield ()
            return
        for a in range(1,isqrt(rem-k+1)+1):
            for t in magnitudes(k-1,rem-a*a): yield (a,)+t
    out=[]
    for k in range(1,min(m,n)+1):
        for a in magnitudes(k,n):
            for supp in combinations(range(m),k):
                for signs in product((-1,1),repeat=k):
                    x=[0]*m
                    for j,v,s in zip(supp,a,signs):x[j]=v*s
                    out.append(x)
    return np.array(out,dtype=np.int64).reshape(-1,m)

def divisors(n): return [k for k in range(1,n+1) if n%k==0]
def r2(n):return 4*sum(0 if k%2==0 else (1 if k%4==1 else -1) for k in divisors(n))
def r4(n):return 8*sum(k for k in divisors(n) if k%4!=0)
def r8(n):return 16*sum((-1)**(n+k)*k**3 for k in divisors(n))

def audit(d,n,G):
    S=shell(2*d,n); m=2*d
    Q=np.einsum('bi,kij,bj->bk',S,G,S,optimize=True)
    assert np.all(np.sum(Q*Q,axis=1)==n*n)
    fibers=defaultdict(list)
    for x,y in zip(S,Q):fibers[tuple(y)].append(x)
    hist=Counter(); bad=0; ranks=Counter(); maxerr=0
    for y,vs in fibers.items():
        v=np.array(vs,dtype=np.int64); N=len(v); hist[N]+=1
        H=np.einsum('k,kij->ij',np.array(y),G); F=n*np.eye(m,dtype=np.int64)+H
        # exact full fiber projector check (no eigensolver): sum xx^T = N*n/d P.
        M=v.T@v
        E=2*d*M-N*F
        maxerr=max(maxerr,int(np.max(np.abs(E))))
        if np.any(E):bad+=1
        # integer gram rank via numerical check for diagnostic only
        ranks[int(np.linalg.matrix_rank(v))]+=1
        assert np.array_equal(v@H,n*v)
    expected={1:r2,2:r4,4:r8}.get(d)
    if expected:assert len(S)==expected(n)
    return dict(d=d,n=n,points=len(S),base_points=len(fibers),fiber_size_hist=dict(sorted(hist.items())),rank_hist=dict(sorted(ranks.items())),non_tight_fibers=bad,max_integer_residual=maxerr)

rows=[]; checks=0; frames=0
for d in [1,2,4,8]:
    G=gammas(d); m=2*d; Id=np.eye(m,dtype=np.int64)
    for i,j in product(range(d+1),repeat=2):
        assert np.array_equal(G[i]@G[j]+G[j]@G[i],2*Id if i==j else np.zeros_like(Id));checks+=1
    for n in range(1,6): rows.append(audit(d,n,G))
    # Rational stereographic directions, integer d-frame via source off-diagonal block.
    for k in range(1,4):
        for p in [np.arange(d,dtype=np.int64),np.ones(d,dtype=np.int64),np.arange(d,dtype=np.int64)-2]:
            N=int(p@p+k*k); a=np.r_[2*k*p,int(p@p-k*k)]
            A=np.einsum('i,ijk->jk',p,G[:d,:d,d:]); B=np.vstack([A,k*np.eye(d,dtype=np.int64)])
            H=np.einsum('k,kij->ij',a,G)
            assert np.array_equal(B.T@B,N*np.eye(d,dtype=np.int64))
            assert np.array_equal(2*B@B.T,N*Id+H)
            assert np.array_equal(np.einsum('ib,kij,jb->bk',B,G,B),np.tile(a,(d,1)))
            frames+=1
print(json.dumps(dict(CAR_checks=checks,integer_frame_checks=frames,shells=rows),indent=2))
