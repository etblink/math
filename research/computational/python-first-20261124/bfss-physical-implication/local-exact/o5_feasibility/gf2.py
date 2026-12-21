"""GF(2) span of the Fock toggle patterns of K_{a,i}, i<3 (native convention, ops.py), and the
number of seed masks per coset: bounds the Fock support reachable from the seed at diagonal fixtures."""
import sys; sys.path.insert(0, sys.argv[1])
from ops import perm, load_seed
def bitof(a, b): return 1 << (3 * (b // 2) + a)
pats = set()
for i in range(3):
    for a in range(3):
        for b in range(16):
            pats.add(bitof((a + 1) % 3, b) ^ bitof((a + 2) % 3, perm[i][b]))
basis = []
for p in pats:
    for q in basis:
        p = min(p, p ^ q)
    if p: basis.append(p); basis.sort(reverse=True)
r = len(basis); print("toggle patterns", len(pats), "GF2 rank", r, "subgroup size 2^%d" % r)
def red(m):
    for q in basis: m = min(m, m ^ q)
    return m
v = load_seed(sys.argv[2]); cos = {}
for m in v: cos[red(m)] = cos.get(red(m), 0) + 1
print("seed support", len(v), "cosets hit", len(cos), "reachable support bound", len(cos) * 2 ** r)
