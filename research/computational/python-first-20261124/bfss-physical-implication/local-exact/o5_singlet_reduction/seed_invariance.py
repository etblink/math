"""Exact check (evidence C) that the frozen seed is annihilated by all 36 so(9) generators
sum_c sum_b (gamma_i gamma_j)[b, b'] t^c_b t^c_{b'} (i<j) and all 3 color so(3) generators
sum_b t^{a+1}_b t^{a+2}_b, in the native convention of ops.py. Cross-checks the qualified
originalSeed_actualGauge_fixed and original_fixed52_planeUnitary_fixed and our gamma reading."""
import sys, json, time, numpy as np
sys.path.insert(0, sys.argv[1]); from ops import perm, sign, theta, acc, clean, load_seed
seed = load_seed(sys.argv[2])
G = []
for i in range(9):
    g = np.zeros((16, 16), dtype=np.int64)
    for b in range(16): g[b, perm[i][b]] = sign[i][b]
    G.append(g)
def bil(w, pairs):   # sum over (c, b, b', coeff) of coeff * t^c_b t^c'_b' w
    o = {}
    for c1, b, c2, b2, co in pairs: acc(o, theta(theta(w, c2, b2), c1, b), co)
    return clean(o)
res = {"seed_support": len(seed), "norm_sq": sum(r * r + i * i for r, i in seed.values())}
bad = []; t0 = time.time()
for i in range(9):
    for j in range(i + 1, 9):
        g = G[i] @ G[j]; pairs = [(c, b, c, b2, int(g[b, b2])) for c in range(3) for b in range(16) for b2 in range(16) if g[b, b2]]
        if bil(seed, pairs): bad.append(("so9", i, j))
for a in range(3):
    if bil(seed, [((a + 1) % 3, b, (a + 2) % 3, b, 1) for b in range(16)]): bad.append(("color", a))
res["nonannihilating_generators"] = bad; res["seconds"] = round(time.time() - t0)
# fermion-number (native polarization) distribution of the seed
from collections import Counter
res["native_fermion_number_histogram"] = dict(sorted(Counter(bin(m).count("1") for m in seed).items()))
print(json.dumps(res, indent=1)); json.dump(res, open("seed_invariance_result.json", "w"), indent=1)
