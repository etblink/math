"""Solve the exact sector norms ||S_k||^2 of the seed from the B-moments (seed_sectors_raw.json).
B has eigenvalue i*(48-16k) on adapted fermion number n = 4k (2i per pair, 24 pairs); odd moments
vanish, so w_k = w_{6-k}. Uses m0..m6 and checks m8."""
import json
from fractions import Fraction as F
d = json.load(open("seed_sectors_raw.json")); m = [F(int(x[0])) for x in d["moments"]]
lam = [48, 32, 16]
# unknowns a=w0(=w6), b=w1(=w5), c=w2(=w4), e=w3
rows = [[2, 2, 2, 1, m[0]]] + [[2 * (-1)**j * F(l)**(2*j) for l in lam] + [0, m[2*j]] for j in (1, 2, 3)]
A = [r[:] for r in rows]
for col in range(4):
    p = next(k for k in range(col, 4) if A[k][col] != 0); A[col], A[p] = A[p], A[col]
    for k in range(4):
        if k != col and A[k][col] != 0:
            f = A[k][col] / A[col][col]; A[k] = [x - f * y for x, y in zip(A[k], A[col])]
w = [A[i][4] / A[i][i] for i in range(4)]
pred8 = 2 * sum(wi * F(l)**8 for wi, l in zip(w[:3], lam))
res = {"w0=w6": str(w[0]), "w1=w5": str(w[1]), "w2=w4": str(w[2]), "w3": str(w[3]),
       "m8_check": pred8 == m[8], "fractions_of_norm": [float(x / m[0]) for x in [w[0], w[1], w[2], w[3], w[2], w[1], w[0]]]}
print(json.dumps(res, indent=1)); json.dump(res, open("seed_sectors_result.json", "w"), indent=1)
