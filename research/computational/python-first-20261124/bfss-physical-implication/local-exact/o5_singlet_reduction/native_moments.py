"""Exact native moments for binding the seed to the Howe model (evidence C).
P_k seed = prod_{j!=k} (B - l_j)/(l_k - l_j) seed with B = sum J t t (seed_sectors.py) and l_j = i(16j - 48)
(B = i(4N - 48), N the adapted number operator). For each k: m_k[(a,i),(b,j)] = <K_ai P_k seed, K_bj P_k seed>
for the nine active K (Hermitian), exact Gaussian rationals. Also <P_k seed, P_k seed> (= sector norms)."""
import sys, json, time, numpy as np
from fractions import Fraction as F
sys.path.insert(0, sys.argv[1]); from ops import perm, sign, theta, acc, clean, load_seed, inner, K
seed = load_seed(sys.argv[2]); out = sys.argv[3]
G = []
for i in range(3):
    g = np.zeros((16, 16), dtype=np.int64)
    for b in range(16): g[b, perm[i][b]] = sign[i][b]
    G.append(g)
Jm = G[0] @ G[1] @ G[2]
pairs = [(c, b, int(np.nonzero(Jm[b])[0][0]), int(Jm[b][np.nonzero(Jm[b])[0][0]])) for c in range(3) for b in range(16)]
def B(w):
    o = {}
    for c, b, b2, s in pairs: acc(o, theta(theta(w, c, b2), c, b), s)
    return clean(o)
t0 = time.time(); log = lambda *a: print(round(time.time() - t0), *a, flush=True)
Kry = [seed]
for m in range(6): Kry.append(B(Kry[-1])); log("B^", m + 1, len(Kry[-1]))
def gmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def poly_coeffs(k):
    # numerator polynomial prod_{j!=k}(x - l_j) with l_j = i(16j-48): Gaussian-integer coefficients (low -> high)
    c = [(1, 0)]
    for j in range(7):
        if j == k: continue
        lj = (0, 16 * j - 48); n = [(0, 0)] * (len(c) + 1)
        for d, a in enumerate(c):
            n[d + 1] = (n[d + 1][0] + a[0], n[d + 1][1] + a[1]); t = gmul(a, lj); n[d] = (n[d][0] - t[0], n[d][1] - t[1])
        c = n
    den = (1, 0)
    for j in range(7):
        if j != k: den = gmul(den, (0, 16 * (k - j)))
    return c, den
res = {}
for k in range(7):
    c, den = poly_coeffs(k)
    v = {}
    for d, a in enumerate(c):
        if a == (0, 0): continue
        for m_, (r, i) in Kry[d].items():
            x, y = v.get(m_, (0, 0)); t = gmul(a, (r, i)); v[m_] = (x + t[0], y + t[1])
    v = clean(v)                                   # = den * P_k seed (Gaussian integers)
    dn2 = den[0] ** 2 + den[1] ** 2
    nrm = inner(v, v); assert nrm[1] == 0
    Kv = {(a, i): K(v, a, i) for a in range(3) for i in range(3)}
    mom = {}
    keys = sorted(Kv)
    for p in keys:
        for q in keys:
            re_, im_ = inner(Kv[p], Kv[q]); mom[f"{p[0]}{p[1]}|{q[0]}{q[1]}"] = [str(F(re_, dn2)), str(F(im_, dn2))]
    res[k] = {"support": len(v), "norm": str(F(nrm[0], dn2)), "moments": mom}
    log("sector", k, "support", len(v), "norm", res[k]["norm"])
    json.dump(res, open(out, "w"), indent=1)
log("done")
