"""Exact and floating checks for the angular step.

    python3 pointwise.py REPO_ROOT

1. (exact, integers) L(X) = sum_A C(x_A) C(x_A)^T, C(x) = 112 x the literal four-plane coefficient of tau. With r2 = |X|^2, s = share of axis 8 (unnormalized), T = r2 - s and
   Q = sum_A z_A z_A^* on C^4, z = x_even + i x_odd, for random integer X:  P0 L P0 = 81 T P0,  P2 L P2 = (r2 + 63 s) P2, and
   tr((P1 L P1)^m) = 2 tr((16 r2 + 9 T + 144 Q)^m), m = 1..4: so the block on P1 has each number 16 r2 + 9 T + 144 q_t twice. L has nonzero cross blocks in general (counted).
2. (exact) the signed quadrature on the 9 + 72 + 336 directions e_i, (e_i +- e_j)/sqrt2, (e_i +- e_j +- e_k)/sqrt3 with weights 19/1287, -16/1287, 3/572 has the sphere moments of order 0, 2, 4, 6.
3. (floating) the norm of the operator 2 i sum_a Xi_a tau_a at X is at most r * (sum of the square roots of the 16 eigenvalues of L)/112, the bound from Cauchy-Schwarz after diagonalizing L; largest relative loss seen.
4. (floating quadrature) averages of the profile of the three groups, and of the sharper profile with the rank bound q_4 = 0, q_1 = q_2 = q_3 = T/3; the operator norm of 3 stays below the sharper profile at 3000 random points."""
import itertools, json, random, subprocess, sys
from fractions import Fraction as F
from math import sqrt
from pathlib import Path
import numpy as np
root = Path(sys.argv[1]).resolve(); sys.path.insert(0, str(root / "research/multiplets-20261227/checks"))
from anchor_chiral_basis import matrices
g = [np.array(m, dtype=object) for m in matrices(subprocess.run(["git", "cat-file", "blob", "b9b8192055c70f0d001d7982669b9823c55562ed"], cwd=root, capture_output=True, check=True).stdout)]
I = np.array([[int(i == j) for j in range(16)] for i in range(16)], dtype=object)
pl = [(0, 1), (2, 3), (4, 5), (6, 7)]
D = sum(g[i].dot(g[j]) for i, j in pl); B = -D.dot(D)
P = [3 * (B - 4 * I).dot(B - 16 * I), 4 * B.dot(16 * I - B), B.dot(B - 4 * I)]      # 192 x
C = [sum(7 * g[j] if k == i else -7 * g[i] if k == j else 2 * g[k].dot(g[i]).dot(g[j]) for i, j in pl) for k in range(9)]
rnd = random.Random(1); out = {}
def lin(M, x): return sum(int(x[k]) * M[k] for k in range(9))
n = cross = 0
for case in range(24):
    X = [[rnd.randint(-3, 3) for _ in range(3)] for _ in range(9)]
    if case % 6 == 0: X = [[a, 0, 0] for a, _, _ in X]
    L = sum(lin(C, c).dot(lin(C, c).T) for c in zip(*X))
    r2 = sum(a * a for row in X for a in row); s = sum(a * a for a in X[8]); T = r2 - s
    assert (P[0].dot(L).dot(P[0]) == 192 * 81 * T * P[0]).all() and (P[2].dot(L).dot(P[2]) == 192 * (r2 + 63 * s) * P[2]).all()
    L1 = P[1].dot(L).dot(P[1])                                           # 192^2 x the block; P1 = P[1]/192
    assert (L1 % 192 ** 2 == 0).all(); L1 //= 192 ** 2
    cross += int((P[0].dot(L).dot(P[1]) != 0).any() or (P[1].dot(L).dot(P[2]) != 0).any() or (P[0].dot(L).dot(P[2]) != 0).any())
    # Q as a real 8 x 8 matrix [[Re, -Im], [Im, Re]]: real traces are doubled
    Re = [[sum(X[2*a][A] * X[2*b][A] + X[2*a+1][A] * X[2*b+1][A] for A in range(3)) for b in range(4)] for a in range(4)]
    Im = [[sum(X[2*a+1][A] * X[2*b][A] - X[2*a][A] * X[2*b+1][A] for A in range(3)) for b in range(4)] for a in range(4)]
    R = np.array([[Re[a][b] for b in range(4)] + [-Im[a][b] for b in range(4)] for a in range(4)] + [[Im[a][b] for b in range(4)] + [Re[a][b] for b in range(4)] for a in range(4)], dtype=object)
    W = (16 * r2 + 9 * T) * np.array([[int(i == j) for j in range(8)] for i in range(8)], dtype=object) + 144 * R
    A, V = L1, W
    for m in range(4):
        assert np.trace(P[1].dot(A)) == 192 * np.trace(V); A, V, n = A.dot(L1), V.dot(W), n + 1
out["exact_trace_identities"] = n; out["points_with_cross_blocks"] = cross
dirs = [(F(19, 1287), 1, v) for v in ([int(k == i) for k in range(9)] for i in range(9))]
for m, w in ((2, F(-16, 1287)), (3, F(3, 572))):
    for S in itertools.combinations(range(9), m):
        for e in itertools.product((1, -1), repeat=m - 1): dirs.append((w, m, [dict(zip(S, (1,) + e)).get(k, 0) for k in range(9)]))
assert len(dirs) == 417 and sum(w for w, _, _ in dirs) == 1
dfact = {0: 1, 2: 1, 4: 3, 6: 15}; norm = {2: 9, 4: 99, 6: 1287}
for deg in (2, 4, 6):
    for ex in itertools.combinations_with_replacement(range(9), deg):
        got = F(0)
        for w, m, v in dirs:
            p = 1
            for k in ex: p *= v[k]
            if p: got += w * F(p, m ** (deg // 2))
        c = [ex.count(k) for k in set(ex)]; want = 0
        if all(x % 2 == 0 for x in c):
            want = 1
            for x in c: want *= dfact[x]
        assert got == F(want, norm[deg])
out["directions"] = len(dirs)
gf = np.array([m.astype(float) for m in g]); Cf = np.array([m.astype(float) for m in C]); rng = np.random.default_rng(0); err = 0
for _ in range(60):
    X = rng.normal(size=(9, 3)); X /= np.linalg.norm(X)
    M = np.einsum('aji,bjk->aibk', np.einsum('ka,kij->aij', X, gf), np.einsum('ka,kij->aij', X, Cf) / 112).reshape(48, 48); N = (M - M.T) / 2
    op = np.abs(np.linalg.eigvalsh(1j * N)).sum()
    L = sum(np.einsum('k,kij->ij', X[:, A], Cf) @ np.einsum('k,kij->ij', X[:, A], Cf).T for A in range(3))
    b = np.sqrt(np.abs(np.linalg.eigvalsh(L))).sum() / 112; assert op < b + 1e-9; err = max(err, 1 - op / b)
out["largest_relative_loss_in_60_random_points"] = round(err, 4)
h1 = lambda y: (sqrt(2916 * (1 - y)) + sqrt(3904 - 2880 * y) + sqrt(4 + 252 * y)) / 112
h2 = lambda y: (54 * sqrt(1 - y) + 2 * sqrt(25 - 9 * y) + 6 * sqrt(73 - 57 * y) + 2 * sqrt(1 + 63 * y)) / 112
x, w = np.polynomial.legendre.leggauss(400); t = (x + 1) / 2; S = 5 / 14 + 1 / sqrt(7)
excess = -1.0
for _ in range(3000):
    X = rng.normal(size=(9, 3)); X /= np.linalg.norm(X)
    M = np.einsum('aji,bjk->aibk', np.einsum('ka,kij->aij', X, gf), np.einsum('ka,kij->aij', X, Cf) / 112).reshape(48, 48)
    excess = max(excess, np.abs(np.linalg.eigvalsh(1j * (M - M.T) / 2)).sum() - h2(float((X[8] ** 2).sum())))
assert excess < 1e-9; out["points_with_norm_below_sharper_profile"] = 3000
for name, h in (("three_groups", h1), ("sharper", h2)):
    c = 105 / 16 * sum(wi * ti * ti * (1 - ti * ti) ** 2 * h(ti * ti / 3) for wi, ti in zip(w, t)); K = (2 * S / (2 - c)) ** 2
    out[name] = {"average": round(c, 8), "K": round(K, 6), "1/K": round(1 / K, 6), "floor_at_0.42802990": round(1 - K * 0.42802990081263265, 6)}
print(json.dumps(out, indent=1))
