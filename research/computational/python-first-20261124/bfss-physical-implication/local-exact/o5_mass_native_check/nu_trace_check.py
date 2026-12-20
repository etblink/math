"""Euler (trace) consistency of the frozen nu records against the frozen mass records.

For rows homogeneous of x-degree deg(r) in section r, Euler gives
  tr nu(l,r) = sum_i sum_j x_ij Re<V_l, d_ij V_r> = deg(r) * rowPair(l,r).
So O5 nu (symmetric part = N * nuMat) and O5 mass (rowPair = N * massPoly) together imply the
polynomial identity  sum_rows co s^i u^l v^n tr(G^p) = deg(r) * massPoly(l,r)  in (s,u,v),
with tr G^0 = 3, tr G = s, tr G^2 = s^2 - 2u. This needs no native computation.
The alternative orientation (derivative on the left section) predicts deg(l) instead.
Usage: python3 -I nu_trace_check.py RECONSTRUCTION_JSON OUT_JSON
"""
import sys, json
from fractions import Fraction as F
rec = json.load(open(sys.argv[1]))['records']
def parse(z): return tuple(int(t) for t in z.split(','))
def poly(coeffs, with_g):
    P = {}
    for c in coeffs:
        i, l, n = c['exponents']; co = F(c['coefficient']); p = c['G_power']
        terms = {0: {(0, 0, 0): F(3)}, 1: {(1, 0, 0): F(1)}, 2: {(2, 0, 0): F(1), (0, 1, 0): F(-2)}}[p] if with_g else {(0, 0, 0): F(1)}
        if not with_g: assert p == 0
        for (a, b, e), t in terms.items():
            k = (i + a, l + b, n + e); P[k] = P.get(k, 0) + co * t
    return {k: v for k, v in P.items() if v != 0}
mass = {}
for R in rec['mass']:
    a, b = (parse(z) for z in R['pair']); mass[a, b] = poly(R.get('coefficients', []), False); mass[b, a] = mass[a, b]
nu = {}
for R in rec['nu']:
    a, b = (parse(z) for z in R['pair']); nu[a, b] = poly(R.get('coefficients', []), True)
def scale(P, c): return {k: v * c for k, v in P.items() if v * c != 0}
res = {'right': 0, 'left': 0, 'pairs': len(nu), 'right_fail': [], 'left_fail': []}
for (l, r), P in sorted(nu.items()):
    M = mass.get((l, r), {})
    okR = P == scale(M, r[1]); okL = P == scale(M, l[1])
    res['right'] += okR; res['left'] += okL
    if not okR: res['right_fail'].append([list(l), list(r)])
    if not okL: res['left_fail'].append([list(l), list(r)])
res['distinguishing_pairs'] = sum(1 for (l, r) in nu if l[1] != r[1])
json.dump(res, open(sys.argv[2], 'w'), indent=1)
print({k: (v if not isinstance(v, list) else len(v)) for k, v in res.items()})
