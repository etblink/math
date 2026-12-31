"""Exact polynomial consistency and dependency counts for the FIXED52 consumer.
Run from repository root: python consumer_dependencies.py --root .
The optional --receipts path is for a local copy of the three pinned output files.
This script checks archived calculations, not native source identities.
"""
import argparse
import json
import hashlib
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path

D = Path("research/zero-modes-20261223")
ap = argparse.ArgumentParser()
ap.add_argument("--root", type=Path, default=Path("."))
ap.add_argument("--receipts", type=Path)
args = ap.parse_args()
paths = [D / "triangle-mixed-20261230/mixed_moments.json",
         D / "triangle-derivatives-20261230/directional.json",
         D / "triangle-derivatives-20261230/angular_full.json"]
digests = (
    "f69333c88da48809b2b36d86f75ae20ec4c2beb625cd9cc75893178a0beeb6a1",
    "f453fa9e5f9b55dd90ae8c1003f5bf1f0a5c94ed9c9bd82c7ca126d8a34cc437",
    "509ed28b0660f3ecaed57699af820e5947f8bd3455721dd8b493f95dae4bd6ff",
)
data = {}
for path, digest in zip(paths, digests):
    source = (args.receipts / path.name if args.receipts else args.root / path)
    raw = source.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == digest, source
    for rec in json.loads(raw)["records"]:
        l, r = rec["pair"]
        key = rec["family"], l, r
        assert key not in data
        data[key] = {tuple(map(int, t.split(","))): F(c)
                     for t, c in rec["coefficients"].items()}
assert len(data) == 1312
labels = sorted({l for _, l, _ in data})
assert labels == [f"{w},{d}" for w in range(2) for d in range(1,9)]

def get(f,l,r):
    if f in ("mass","y","tau","v"):
        l,r=sorted((l,r))
    return data[f,l,r]

def add(*terms):
    out = Counter()
    for scale, p in terms:
        for e,c in p.items():
            out[e] += scale*c
    return {e:c for e,c in out.items() if c}

def dot_mass(p):
    # Covariant matrix derivative X^T grad_X of M(s,u,v).
    # 2 M_s G + 2 M_u(sG-G^2) + 2 v M_v I.
    out = Counter()
    for (i,j,k),c in p.items():
        if i: out[i-1,j,k,1] += 2*i*c
        if j:
            out[i+1,j-1,k,1] += 2*j*c
            out[i,j-1,k,2] -= 2*j*c
        if k: out[i,j,k,0] += 2*k*c
    return {e:c for e,c in out.items() if c}

def trace(p):
    out=Counter()
    for (i,j,k,g),c in p.items():
        if g==0: out[i,j,k] += 3*c
        elif g==1: out[i+1,j,k] += c
        elif g==2:
            out[i+2,j,k] += c
            out[i,j+1,k] -= 2*c
        else: raise AssertionError(g)
    return {e:c for e,c in out.items() if c}

def degree(l): return int(l.split(",")[1])
def width(l): return int(l.split(",")[0])
checks=Counter()
counts=Counter()
for l,r in product(labels,repeat=2):
    m=get("mass",l,r); n=get("nu",l,r); t=get("t",l,r)
    assert add((1,n),(1,get("nu",r,l)))==dot_mass(m), (l,r)
    checks["nu_product_rule"] += 1
    assert trace(n)==add((degree(r),m)), (l,r)
    checks["nu_Euler_polynomial"] += 1
    assert add((1,t),(1,get("t",r,l)))=={}, (l,r)
    checks["t_skew"] += 1
    assert trace(t)=={}, (l,r)
    checks["t_trace_polynomial"] += 1
    if degree(r)==1:
        assert get("beta",l,r)==add((-8,m)), (l,r)
        checks["beta_right_degree_one_Ward"] += 1
    if l>=r or (degree(l)+degree(r))%2: continue
    counts["all_same_parity_offdiag"] += 1
    if width(l)!=width(r):
        counts["cross_width_offdiag"] += 1
    if n or get("nu",r,l): counts["nu_pair_nonzero"] += 1
    if t: counts["t_pair_nonzero"] += 1
    if width(l)!=width(r) and t: counts["t_cross_width_nonzero"] += 1
    if width(l)!=width(r) and add((1,n),(-1,get("nu",r,l))):
        counts["nu_cross_width_difference_nonzero"] += 1

print(json.dumps({"checks":dict(checks), "unordered_same_parity_offdiagonal_counts":dict(counts)},indent=2))
