"""GLN-001 follow-up. Exact kernel weights in the diagonal fermion field.
Run from repository root with Python 3.10+ and assertions enabled.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import prod
from pathlib import Path
import hashlib
import json

if not __debug__:
    raise RuntimeError("Assertions required")
data = Path("research/zero-modes-20261223/triangle-moments-20261230/compression.json").read_bytes()
assert hashlib.sha256(data).hexdigest() == "6682191f1a5aeff70b14c2b2acca887cf374b1581722b4cea60202c71a66c71d"
reps = json.loads(data)["representatives"]
N = 8072064
assert len(reps) == 18 and sum(r["weight"] * sum(y*y for _,y in r["nonzero"]) for r in reps) == N


def counts(n):
    return [(a,b,n-a-b) for a in range(n+1) for b in range(n+1-a)]


def polynomial(x, m, p):
    # Product of z - (i*r+j*s+k*t) over distinct allowed count vectors.
    # Reduce in the splitting algebra r^3=A*r+D, s^2=A-r^2-r*s, t=-r-s.
    A, D = 4*sum(y*y for y in x), 16*prod(x)
    forms = {tuple(a-b for a,b in zip(u,v)) for u in counts(p) for v in counts(m)}
    terms = {(0,0,0): 1}
    for i,j,k in sorted(forms):
        if i == j == k:
            continue
        nxt = defaultdict(int)
        for (d,r,s), c in terms.items():
            nxt[d+1,r,s] += c
            nxt[d,r+1,s] -= (i-k)*c
            nxt[d,r,s+1] -= (j-k)*c
        out = defaultdict(int)
        while nxt:
            (d,r,s), c = nxt.popitem()
            if s >= 2:
                nxt[d,r,s-2] += A*c
                nxt[d,r+2,s-2] -= c
                nxt[d,r+1,s-1] -= c
            elif r >= 3:
                nxt[d,r-2,s] += A*c
                nxt[d,r-3,s] += D*c
            else:
                out[d,r,s] += c
        terms = {key:c for key,c in out.items() if c}
    assert all(r == s == 0 for d,r,s in terms)
    co = [terms.get((i,0,0),0) for i in range(1+max(d for d,r,s in terms))]
    assert co[-1] == 1 and co[0] != 0
    return co


def action(x, m, p):
    # Precompute the two alternative values of each ternary digit.
    edges = []
    for j in range(m+p):
        step = 3**j
        sign = 2 if j < p else -2
        edges.append((step, [[((b-a)*step,sign*x[3-a-b]) for b in range(3) if b != a]
                             for a in range(3)]))
    def apply(v):
        out = [0]*len(v)
        for step, table in edges:
            for i,t in enumerate(v):
                if t:
                    (d,u),(e,w) = table[i//step%3]
                    out[i+d] += u*t
                    out[i+e] += w*t
        return out
    return apply


def dot(a,b):
    return sum(u*v for u,v in zip(a,b,strict=True))


def project(K, co, w):
    # Horner gives q(K)w where P(z)=P(0)+z*q(z).
    # Certify the exact orthogonal decomposition, independent of how P was found.
    v = [0]*len(w)
    for c in reversed(co[1:]):
        v = [a+c*b for a,b in zip(K(v),w)] if c else K(v)
    u = [co[0]*a+b for a,b in zip(w,K(v))]
    assert not any(K(u))
    assert dot(u,u) == co[0]*dot(w,u)
    z = F(dot(w,u),co[0])
    assert 0 <= z <= dot(w,w)
    return z


def sample(x):
    total = F(0)
    detail = {}
    for m,p in sorted({tuple(r["type"]) for r in reps}):
        co = polynomial(x,m,p)
        K = action(x,m,p)
        subtotal = F(0)
        for r in reps:
            if r["type"] == [m,p]:
                w = [0]*3**(m+p)
                for index,value in r["nonzero"]:
                    w[index] = value
                subtotal += r["weight"]*project(K,co,w)
        if m != p:
            assert subtotal == 0
        total += subtotal
        detail[f"{m},{p}"] = [len(co)-1, str(subtotal/N)]
    return total/N, detail


def pairing_floor(m):
    # W_i = tensor delta contracted according to permutation i.
    # Exact orthogonalization in their Gram matrix, including the m=4 relation.
    digits = list(product(range(3), repeat=m))
    def index(row):
        n = 0
        for a in row:
            n = 3*n+a
        return n
    rows = [set(index(u+tuple(u[j] for j in perm)) for u in digits)
            for perm in permutations(range(m))]
    G = [[len(a & b) for b in rows] for a in rows]
    cols = []
    for r in reps:
        if r["type"] != [m,m]:
            continue
        w = dict(r["nonzero"])
        cols.append((r["weight"],[sum(w.get(j,0) for j in a) for a in rows]))
    z = F(0)
    rank = 0
    for i in range(len(rows)):
        d = G[i][i]
        if not d:
            assert all(c[i] == 0 for weight,c in cols)
            continue
        assert d > 0
        rank += 1
        for weight,c in cols:
            z += weight*F(c[i]**2,d)
        for j in range(i+1,len(rows)):
            q = F(G[j][i],d)
            for k in range(i+1,len(rows)):
                G[j][k] -= q*G[i][k]
            for weight,c in cols:
                c[j] -= q*c[i]
    return rank, z/N


def schur(G):
    # Eliminate all but the last row and column; require all earlier pivots positive.
    H = [[F(t) for t in row] for row in G]
    for i in range(len(H)-1):
        assert H[i][i] > 0
        for j in range(i+1,len(H)):
            c = H[j][i]/H[i][i]
            for k in range(i+1,len(H)):
                H[j][k] -= c*H[i][k]
    return H[-1][-1]


def moment_test(case):
    # Moments of t = Y^2. A rank-one downdate gives the atom bound.
    a = [F(1)] + list(map(F,case["seed_Y_even"]))
    upper = schur([[a[i+j] for j in (1,2,3,0)] for i in (1,2,3,0)])
    assert 0 < upper < 1
    G = [[a[i+j] for j in range(4)] for i in range(4)]
    assert schur(G) > 0
    # Extend by the seventh moment until the shifted Gram matrix is positive.
    a.append(F(0))
    def shifted():
        return [[a[i+j+1] for j in range(4)] for i in range(4)]
    a[-1] = 1-schur(shifted())
    assert schur(shifted()) == 1
    return upper, a[-1]


def verify_pairings():
    # Every permutation contraction is killed for all x by linearity.
    for m in range(5):
        for x in [(1,0,0),(0,1,0),(0,0,1)]:
            K = action(x,m,m)
            for perm in permutations(range(m)):
                vec = [0]*3**(2*m)
                for u in product(range(3),repeat=m):
                    j = 0
                    for t in u+tuple(u[k] for k in perm):
                        j = 3*j+t
                    vec[j] = 1
                assert not any(K(vec))
    # A sign error must be visible on the maximally paired tensor.
    assert any(action((1,0,0),0,2)([1,0,0,0,1,0,0,0,1]))


def main():
    prior = Path(__file__).with_name("receipt.json").read_bytes()
    assert hashlib.sha256(prior).hexdigest() == "41ff076aa9497e4d79023eecc45532e85aa237c023a4c7c9e4c2a296859331df"
    cases = json.loads(prior)["cases"]
    verify_pairings()
    parts = [pairing_floor(m) for m in range(5)]
    assert [rank for rank,z in parts] == [1,1,2,6,23]
    floor = sum(z for rank,z in parts)
    assert floor == F(254,21021)
    out = []
    for case in cases:
        x = case["x"]
        atom,info = sample(x)
        upper,a7 = moment_test(case)
        assert floor < atom < upper
        assert all(F(info[f"{m},{m}"][1]) >= z for m,(_,z) in enumerate(parts))
        out.append(dict(x=x,zero_weight=str(atom),by_type_degree_and_weight=info,
                        moment_upper=str(upper),positive_extension_m7=str(a7)))
    assert F(out[0]["zero_weight"]) < F(out[1]["zero_weight"])
    print(json.dumps(dict(common_weight=str(floor),
                          balanced_rank_and_weight=[[r,str(z)] for r,z in parts],
                          cases=out),indent=2))


if __name__ == "__main__":
    main()
