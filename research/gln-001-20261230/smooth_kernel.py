"""Exact rank-jump check and universal polynomial support in the diagonal field."""
from fractions import Fraction as F
from itertools import product
from math import prod, comb
from pathlib import Path
from collections import defaultdict
import hashlib
import json

if not __debug__:
    raise RuntimeError("Assertions required")
data = Path("research/zero-modes-20261223/triangle-moments-20261230/compression.json").read_bytes()
assert hashlib.sha256(data).hexdigest() == "6682191f1a5aeff70b14c2b2acca887cf374b1581722b4cea60202c71a66c71d"
cert = json.loads(data)
N = cert["seed_norm_sq"]
reps = cert["representatives"]
assert N == 8072064 and len(reps) == 18
assert sum(r["weight"]*sum(t*t for i,t in r["nonzero"]) for r in reps) == N


def counts(n):
    return [(a,b,n-a-b) for a in range(n+1) for b in range(n+1-a)]


def support():
    triples = set()
    for p in range(9):
        for m in range(9-p):
            for a,b in product(counts(p),counts(m)):
                i,j,k = (u-v for u,v in zip(a,b))
                triples.add((i-k,j-k))
    hexagon = {(i,j) for i in range(-8,9) for j in range(-8,9)
               if max(i,j,0)-min(i,j,0) <= 8}
    assert triples == hexagon and len(triples) == 217
    assert all((-i,-j) in triples and (j,i) in triples and (-i,j-i) in triples for i,j in triples)
    multiplicities={(0,0):1}
    steps=[(0,0),(0,0),(1,0),(0,1),(-1,-1),(-1,0),(0,-1),(1,1)]
    for _ in range(8):
        nxt=defaultdict(int)
        for (i,j),weight in multiplicities.items():
            for a,b in steps:
                nxt[i+a,j+b]+=weight
        multiplicities=nxt
    assert set(multiplicities)==triples and sum(multiplicities.values())==2**24
    generic=multiplicities[0,0]
    at_rank_two=sum(t for (i,j),t in multiplicities.items() if i==j)
    assert at_rank_two==2**8*comb(16,8)
    assert generic<at_rank_two
    return len(triples)-1,generic,at_rank_two


def action(h, m, p):
    # Signed tensor sum. Integer coefficients, arbitrary precision.
    tables = []
    for i in range(m+p):
        stride = 3**(m+p-1-i)
        sign = -1 if i < m else 1
        tables.append((stride, [[((r-c)*stride, sign*h[r][c]) for r in range(3) if h[r][c]]
                                 for c in range(3)]))
    def apply(v):
        dest = [0]*len(v)
        for stride, table in tables:
            for j,c in enumerate(v):
                if c:
                    for offset, coeff in table[j//stride%3]:
                        dest[j+offset] += coeff*c
        return dest
    return apply


def norm(v):
    return sum(t*t for t in v)


def dot(u,v):
    return sum(a*b for a,b in zip(u,v,strict=True))


def kernel_projection(K, squares, w):
    # Returns D times the projection, without any rational vector arithmetic.
    D = prod(squares)
    u = list(w)
    for s in squares:
        u = [s*a-b for a,b in zip(u,K(K(u)),strict=True)]
    assert not any(K(u))
    assert norm(u) == D*dot(u,w)
    return u,D


def main():
    degree, generic_rank, rank_two = support()
    # Local B0 = B(1,1,0) and twice the diagonal part of B'(0)
    B = ((0,0,2),(0,0,2),(2,2,0))
    C = ((-1,3,0),(3,-1,0),(0,0,2))
    E = ((0,2,0),(2,0,0),(0,0,0))
    # Confirm 2*pinch(B0,B'(0)) = 3 B0^2/4 - 4 I and commutation.
    def mul(a,b):
        return [[sum(a[i][k]*b[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    assert mul(B,C) == mul(C,B)
    assert [[4*C[i][j]+16*int(i==j) for j in range(3)] for i in range(3)] == [[3*t for t in row] for row in mul(B,B)]
    # For B's 0 eigenspace, P0=I-B²/8; P±=(B²/8±B/sqrt(8))/2.
    # 2(P0 E P0 + P+ E P+ + P- E P-) = C.
    b2=mul(B,B)
    R=[[8*int(i==j)-b2[i][j] for j in range(3)] for i in range(3)]
    A=mul(mul(R,E),R)
    D=mul(mul(b2,E),b2)
    F0=mul(mul(B,E),B)
    assert [[2*A[i][j]+D[i][j]+8*F0[i][j] for j in range(3)] for i in range(3)] == [[64*t for t in row] for row in C]
    p0 = F(0)
    pstar = F(0)
    derivative = F(0)
    by_type=defaultdict(lambda:[F(0),F(0)])
    for r in reps:
        m,p = r["type"]
        n=m+p
        w=[0]*3**n
        for idx,val in r["nonzero"]:
            w[idx]=val
        K=action(B,m,p)
        Z=action(C,m,p)
        K1=action(E,m,p)
        squares=[8*j*j for j in range(1,n+1)]
        u,d=kernel_projection(K,squares,w)
        # P0 K1 P0 = Z/2 on the range of P0.
        zu=Z(u)
        vu,d2=kernel_projection(K,squares,K1(u))
        assert d == d2
        assert all(2*a==d*b for a,b in zip(vu,zu,strict=True))
        derivative+=F(r["weight"]*norm(zu),4*d*d*N)
        eig={2*(p-m)-6*k for k in range(-m,p+1)}
        v,e=kernel_projection(Z,sorted({t*t for t in eig if t}),u)
        assert not any(K(v))
        assert norm(v)==d*e*dot(v,w)
        a=F(r["weight"]*norm(u),d*d*N)
        b=F(r["weight"]*norm(v),d*d*e*e*N)
        assert 0<=b<=a
        p0+=a
        pstar+=b
        by_type[str((m,p))][0]+=a
        by_type[str((m,p))][1]+=b
    assert derivative>0 and pstar<p0
    assert F(254,21021)<=pstar
    print(json.dumps(dict(universal_degree=degree,generic_kernel_dimension=generic_rank,rank_two_kernel_dimension=rank_two,at_rank_two=str(p0),approaching_rank_two=str(pstar),
                          jump=str(p0-pstar),compressed_derivative_norm_sq=str(derivative),
                          by_type={k:[str(t) for t in c] for k,c in sorted(by_type.items())}),indent=2))


if __name__=="__main__":
    main()
