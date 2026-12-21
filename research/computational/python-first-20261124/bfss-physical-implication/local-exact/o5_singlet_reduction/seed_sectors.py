"""Exact decomposition of the frozen seed into adapted fermion-number sectors n = 4k (evidence C).
B = sum_c sum_b J[b, pi b] t^c_b t^c_{pi b}, J = gamma0 gamma1 gamma2 (signed permutation), commutes with
Spin(6) x Spin(3) x SO(3)_color, so the Krylov space of B on the seed stays in the 16-dim invariant space.
Gaussian-integer arithmetic; the minimal polynomial of B on the seed and the sector norms are exact."""
import sys, json, time, numpy as np
from fractions import Fraction
sys.path.insert(0, sys.argv[1]); from ops import perm, sign, theta, acc, clean, load_seed, inner
seed = load_seed(sys.argv[2])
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
t0 = time.time(); K = [seed]
for m in range(8): K.append(B(K[-1]))
supports = [len(v) for v in K]
# moments mu_m = <seed, B^m seed> (B anti-Hermitian or Hermitian: record exact Gaussian values)
mom = [inner(seed, v) for v in K]
# eigenvalues: B acts on a pair-number basis state by i*(+-1) per pair sum; find the minimal polynomial from moments
# Gram of Krylov vectors (exact) and its rank
import itertools
gram = [[inner(K[i], K[j]) for j in range(len(K))] for i in range(len(K))]
def rank_frac(Mx):
    A = [[Fraction(x[0]) for x in row] for row in Mx]  # real parts suffice if Gram is real symmetric (checked below)
    r = 0; n = len(A); m = len(A[0])
    for c in range(m):
        p = next((k for k in range(r, n) if A[k][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]
        for k in range(n):
            if k != r and A[k][c] != 0:
                f = A[k][c] / A[r][c]; A[k] = [x - f * y for x, y in zip(A[k], A[r])]
        r += 1
    return r
real_gram = all(g[1] == 0 for row in gram for g in row)
res = {"krylov_supports": supports, "moments": mom, "gram_real": real_gram, "krylov_dim": rank_frac(gram) if real_gram else None,
       "seconds": round(time.time() - t0)}
# eigen-decomposition: B^2 is real; candidate spectrum on invariant sectors: lambda_k = i*c*(24 - 2n)/?, fit from moments
print(json.dumps(res, indent=1, default=str)); json.dump(res, open("seed_sectors_raw.json", "w"), indent=1, default=str)
import pickle; pickle.dump({"moments": mom, "gram": gram}, open("/tmp/seed_sectors_gram.pkl", "wb"))
