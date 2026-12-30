"""Exact checks (C) of the two facts that are new here, independent of Lean. Usage: python3 fierz_and_quartic.py REPO_ROOT

1. Fierz identity of the literal gamma rows on all 16^4 spin quadruples, and the cyclic identity of
   W = sum K x K + 3 sum C x C + sum S x S on all 48^4 index quadruples (it gives sum K^2 + 3 sum C^2 + sum S^2 = 1440).
2. The second difference of the quartic at the anchor: with q = a s^2 + b u it fixes b from a and the Casimir sums,
   and the resulting numbers reproduce the frozen low-degree mass, tau and y records.
"""
import json, re, sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import numpy as np
root = Path(sys.argv[1]); base = root / 'research/computational/python-first-20261124/bfss-physical-implication'
src = (root / 'lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSMSYPythonGammaRows.lean').read_text()
def table(name):
    rows = re.findall(r'\|\s*(\d+)\s*=>\s*!\[([^\]]+)\]', src.split('private def ' + name, 1)[1])[:9]
    assert [int(i) for i, _ in rows] == list(range(9))
    return [[int(n) for n in re.findall(r'-?\d+', r)] for _, r in rows]
perm, sign = table('sourcePerm'), table('sourceSign')
g = np.zeros((9, 16, 16), dtype=np.int64)
for i in range(9): g[i, np.arange(16), perm[i]] = sign[i]
I16, I3 = np.eye(16, dtype=np.int64), np.eye(3, dtype=np.int64)
P = np.einsum('iab,icd->abcd', g, g) + 3 * np.einsum('ab,cd->abcd', I16, I16)
R = sum(np.einsum('ab,cd->abcd', g[i] @ g[j], g[i] @ g[j]) for i in range(9) for j in range(i + 1, 9))
fierz = np.array_equal(R, np.einsum('acbd->abcd', P) - np.einsum('adbc->abcd', P))
wrong = {c: not np.array_equal(R, np.einsum('acbd->abcd', Q) - np.einsum('adbc->abcd', Q))
         for c in (2, 4) for Q in [P + (c - 3) * np.einsum('ab,cd->abcd', I16, I16)]}
eps = np.zeros((3, 3, 3), dtype=np.int64)
for p, s in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)): eps[p] = s
fam = [(1, np.kron(g[i], eps[a])) for i in range(9) for a in range(3)] + [(3, np.kron(I16, eps[a])) for a in range(3)] \
    + [(1, np.kron(g[i] @ g[j], I3)) for i in range(9) for j in range(i + 1, 9)]
W = np.zeros((48,) * 4, dtype=np.int16)
for c, M in fam: W += (c * np.einsum('ab,cd->abcd', M, M)).astype(np.int16)
cyc = not (W + W.transpose(2, 0, 1, 3) + W.transpose(1, 2, 0, 3)).any()          # W_ijkl + W_jkil + W_kijl
trace = int(np.einsum('abba->', W.astype(np.int64)))
# second difference at e_80: s, u of e_80 +- e_p
def su(x):
    G = x.T @ x; return int(np.trace(G)), int(sum(G[a, a] * G[b, b] - G[a, b] ** 2 for a, b in ((0, 1), (0, 2), (1, 2))))
ss = uu = 0
for i, a, t in product(range(9), range(3), (1, -1)):
    x = np.zeros((9, 3), dtype=np.int64); x[8, 0] = 1; x[i, a] += t; s, u = su(x); ss += s * s; uu += u
m1, a4 = F(80, 3), F(48512, 33)
tau22 = 2 * F(1288 + 1264, 2) * m1                                                # units of Y = K / sqrt 2
b4 = (2 * (tau22 + 2 * 720 * m1) + 108 * a4 - ss * a4) / uu            # sum_e q(o+e)+q(o-e)-2q(o) = 2 (tau + 2<Y^2 s, T s>) + 2 sum_e q(e)
tau13, tau1s = F(1440 + 1264 + 1288, 2) * m1, 29 * m1
rec = json.loads((base / 'local-exact/reconstruction_13fit_2hold.json').read_text())['records']
rows = json.loads((base / 'LITERAL_FIXED52_TRIAL_001.json').read_text())['rows']
def c(sec, power, e):
    return sum(int(r['coefficient']) for r in rows if f"{r['width']},{r['degree']}" == sec and r['seed'] == 'S' and r['power'] == power and r['exponents'] == e)
ok = 0
for f in ('mass', 'tau', 'y'):
    for r in rec[f]:
        l, q = sorted(r['pair'], key=lambda z: int(z.split(',')[1])); d = (int(l[2:]), int(q[2:]))
        if f != 'y' and d == (2, 2): k = c(l, 2, [0, 0, 0]) * c(q, 2, [0, 0, 0]); want = {(2, 0, 0): k * a4, (0, 1, 0): k * b4} if f == 'mass' else {(1, 0, 0): k * tau22}
        elif f != 'y' and d == (1, 3):
            k, c3, cr = c(l, 1, [0, 0, 0]), c(q, 3, [0, 0, 0]), c(q, 1, [1, 0, 0])
            want = {(2, 0, 0): k * (c3 * a4 + cr * m1), (0, 1, 0): k * c3 * b4} if f == 'mass' else {(1, 0, 0): k * (c3 * tau13 + cr * tau1s)}
        elif f == 'y' and d == (1, 2): k = c(l, 1, [0, 0, 0]) * c(q, 2, [0, 0, 0]); want = {(2, 0, 0): k * a4, (0, 1, 0): k * b4}
        else: continue
        assert {tuple(z['exponents']): F(z['coefficient']) for z in r['coefficients']} == want, (f, r['pair']); ok += 1
out = dict(fierz_quadruples=16 ** 4, fierz=fierz, other_weights_fail=wrong, cyclic_quadruples=48 ** 4, cyclic=cyc, trace_W=trace, casimir=str(F(-trace, 2)),
           second_difference={'s^2': ss, 'u': uu}, u_coefficient=str(b4), tau22=str(tau22), tau13=str(tau13), records_reproduced=ok)
assert fierz and cyc and all(wrong.values()) and trace == -2880 and ok == 18 and b4 == F(14568, 11)
print(json.dumps(out, indent=1))
