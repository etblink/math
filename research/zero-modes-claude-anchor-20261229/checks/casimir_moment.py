"""Seed-free derivation of the first moment (exact integers; C for the tensor identity, A for the use).

With Majoranas {theta_A, theta_B} = delta_AB, A = (spin, colour) in 16 x 3, let
  K_{a,i} = i sum eps_abc gamma^i_st theta_{s,b} theta_{t,c}       (27 operators),
  C_a     = i sum eps_abc delta_st theta_{s,b} theta_{t,c}         (colour generators, up to scale),
  S_ij    = i sum delta_bc (gamma^i gamma^j)_st theta_{s,b} theta_{t,c}, i<j   (rotation generators, up to scale).
For X = i theta^T M theta with M real antisymmetric, X^2 = (1/2)|M|^2 - (alternating part of M x M) theta^4.
The script checks, on all 194,580 index quadruples, that the alternating parts satisfy
  sum K^2 = c1 sum C^2 + c2 sum S^2,
with rational c1, c2. On a vector killed by all C_a and S_ij the value of sum K^2 is then the scalar
c0 = scalar(K) - c1 scalar(C) - c2 scalar(S). By covariance each of the 27 terms has equal norm.
"""
import json
from fractions import Fraction as F
import numpy as np
from itertools import combinations
s0 = np.eye(2, dtype=int); sx = np.array([[0, 1], [1, 0]]); sz = np.diag([1, -1]); e = np.array([[0, 1], [-1, 0]])
def kr(*m):
    r = np.array([[1]])
    for x in m: r = np.kron(r, x)
    return r
seven = [kr(e, s0, sx), kr(e, s0, sz), kr(sx, e, s0), kr(sz, e, s0), kr(s0, sx, e), kr(s0, sz, e), kr(e, e, e)]
g = [np.kron(e, m) for m in seven] + [np.kron(sx, np.eye(8, dtype=int)), np.kron(sz, np.eye(8, dtype=int))]
for i in range(9):
    assert (g[i] == g[i].T).all()
    for j in range(9): assert (g[i] @ g[j] + g[j] @ g[i] == 2 * (i == j) * np.eye(16, dtype=int)).all()
eps = np.zeros((3, 3, 3), dtype=int)
for p, sg in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)): eps[p] = sg
fam = {'K': [np.kron(g[i], eps[a]) for a in range(3) for i in range(9)],
       'C': [np.kron(np.eye(16, dtype=int), eps[a]) for a in range(3)],
       'S': [np.kron(g[i] @ g[j], np.eye(3, dtype=int)) for i, j in combinations(range(9), 2)]}
Q = np.array(list(combinations(range(48), 4)))
A, B, C, D = Q.T
alt, scal = {}, {}
for n, Ms in fam.items():
    t = np.zeros(len(Q), dtype=np.int64); q = 0
    for M in Ms:
        assert (M == -M.T).all()
        t += M[A, B] * M[C, D] - M[A, C] * M[B, D] + M[A, D] * M[B, C]; q += int((M * M).sum())
    alt[n] = t; scal[n] = F(q, 2)
x, y, z = alt['C'], alt['S'], alt['K']
for k in range(len(Q)):
    for l in np.nonzero(x * y[k] != y * x[k])[0][:1]:
        d = int(x[k] * y[l] - x[l] * y[k]); c1 = F(int(z[k] * y[l] - z[l] * y[k]), d); c2 = F(int(x[k] * z[l] - x[l] * z[k]), d); break
    else: continue
    break
L = c1.denominator * c2.denominator
assert (L * z == int(L * c1) * x + int(L * c2) * y).all()
c0 = scal['K'] - c1 * scal['C'] - c2 * scal['S']
print(json.dumps(dict(quadruples=len(Q), c1=str(c1), c2=str(c2), sum_K_squared_on_invariants=str(c0),
                      K_moment=str(c0 / 27), Y_moment=str(c0 / 54))))
