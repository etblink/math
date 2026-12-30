"""Degree-two mass and tau records predicted from the anchor moment and representation theory (A+C, not Lean).

P(x) = ||K(x)^2 s||^2 = alpha S^2 + beta U with S = |x|^2, U = the second invariant.
 * alpha: value at the anchor ray, 4 x the pilot's normalized fourth moment of Y.
 * Laplacian: with T = sum_p K_p^2 = 1440 - 3 sum C^2 - sum S^2 (casimir_moment.py), T = 1440 on s and
   T = 1440 - 3*8 - 128 = 1288 on K(x)s, which has colour spin 1 and rotation type vector;
   sum_p [K_p,[K_p,K(x)]] = d K(x) (computed below from the 48 x 48 matrices), so
   sum_p K_p K(x) K_p s = g K(x)s, g = (1288 + 1440 - d)/2. Expanding the derivative twice,
   Lap P = n1 S (4*1440 + 2*(1288 + 1288) + 4 g), n1 = ||K(x)s||^2/S = 160/3.
 * On 9 x 3 matrices Lap S^2 = 116 S and Lap U = 32 S.
No frozen coefficient enters the prediction; they are read only for the comparison.
Usage: degree_two_prediction.py PILOT.json LOCAL_EXACT_DIR LITERAL_TRIAL.json"""
import json, sys, contextlib, io, runpy
from fractions import Fraction as F
from pathlib import Path
import numpy as np
with contextlib.redirect_stdout(io.StringIO()): G = runpy.run_path(str(Path(__file__).with_name('casimir_moment.py')))
K = G['fam']['K']; C = G['fam']['C']; S = G['fam']['S']
def double(fam, M):       # X_M = i theta^T M theta: sum [X_N,[X_N,X_M]] = -4 sum [N,[N,M]]
    r = sum(N @ (N @ M - M @ N) - (N @ M - M @ N) @ N for N in fam) * -4
    i = np.nonzero(M); d = F(int(r[i][0]), int(M[i][0])); assert d.denominator == 1 and (r == int(d) * M).all(); return d
assert all((double(C, M), double(S, M)) == (8, 128) for M in K)
ds = {double(K, M) for M in K}; assert len(ds) == 1; d = ds.pop()
n1, t0 = F(160, 3), 1440; t1 = t0 - 3 * 8 - 128; g = (t1 + t0 - d) / 2
lap = n1 * (4 * t0 + 4 * t1 + 4 * g)
pilot = json.load(open(sys.argv[1])); m4 = next(F(r['normalized_Y_even_moment']) for r in pilot['moments'] if r['power'] == 2)
alpha = 4 * m4; beta = (lap - 116 * alpha) / 32
rows = json.load(open(sys.argv[3]))['rows']; rec = json.load(open(Path(sys.argv[2]) / 'reconstruction_13fit_2hold.json'))['records']; tau = rec['tau']; rec = rec['mass']
c = {}
for r in rows:
    if r['degree'] == 2: assert r['seed'] == 'S' and r['power'] == 2; c[f"{r['width']},2"] = int(r['coefficient'])
out = []
for r in rec:
    l, q = r['pair']
    if l in c and q in c:
        fz = {tuple(x['exponents'][:3]): F(x['coefficient']) for x in r['coefficients']}
        pr = {(2, 0, 0): c[l] * c[q] * alpha / 4, (0, 1, 0): c[l] * c[q] * beta / 4}
        out.append(dict(pair=r['pair'], equal=fz == {k: v for k, v in pr.items() if v}))
# tau = sum_p ||{K_p, K(x)} s||^2 / 4 = n1 S (2*1288 + 2 g) / 4: no anchor moment is needed
tq = n1 * (2 * t1 + 2 * g) / 4; tout = []
for r in tau:
    l, q = r['pair']
    if l in c and q in c:
        fz = {tuple(x['exponents'][:3]): F(x['coefficient']) for x in r['coefficients']}
        tout.append(dict(pair=r['pair'], equal=fz == {(1, 0, 0): c[l] * c[q] * tq}))
print(json.dumps(dict(d=str(d), laplacian=str(lap), Y2_norm_S2=str(alpha / 4), Y2_norm_U=str(beta / 4), tau_S=str(tq), mass_records=out, tau_records=tout), indent=1))
