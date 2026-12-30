"""Independent floating-point check of the Lean five-family formula on a frozen trial (N, not a proof).

Evaluates the integrands of `FiveFamily.lean` (`blockD`, `crossD`, `massD`) as written there, on the
frozen Gram records, by quadrature over the three singular values of X in R^{9x3} and over the colour
sphere of the averaged Gaussian profile. It uses no Gaussian moment formula and none of the Project
Lead's matrices. Usage: quadrature_check.py RECONSTRUCTION.json TRIAL.json
"""
import json, sys
from fractions import Fraction as Fr
import numpy as np
rec = json.load(open(sys.argv[1]))['records']; tr = json.load(open(sys.argv[2])); sc = tr['scan'][0]
sig = float(Fr(sc['s'])); b = 29 / 20
w = [float(Fr(x)) for x in tr['widths'][:2]]
terms = [(tuple(map(int, l.split(','))), k, float(Fr(c))) for (l, k), c in zip(tr['basis'], sc['co']) if Fr(c)]
# psi(x) = phi(x / sig): widths scale by sig^-2 and s^k P_l by sig^-(2k+deg)
A = [x / sig**2 for x in w]; B = b / sig**2
terms = [(l, k, c * sig**(14 - 2 * k - l[1])) for l, k, c in terms]
def leg(n, lo, hi):
    x, y = np.polynomial.legendre.leggauss(n); return (hi - lo) / 2 * x + (hi + lo) / 2, (hi - lo) / 2 * y
nR, na = int(sys.argv[3]) if len(sys.argv) > 3 else 60, int(sys.argv[4]) if len(sys.argv) > 4 else 28
R, wR = leg(nR, 0, float(sys.argv[5] if len(sys.argv) > 5 else 14) * sig); a, wa = leg(na, 0, 1); g, wg = leg(na, 0, 1)
RR, aa, gg = np.meshgrid(R, a, g, indexing='ij')
r = np.stack([RR, RR * aa, RR * aa * gg]).reshape(3, -1); W = np.einsum('i,j,k->ijk', wR, wa, wg).ravel()
lam = r**2; jac = (RR**2 * aa).ravel()
W = W * jac * np.prod(r, 0)**6 * abs((lam[0] - lam[1]) * (lam[0] - lam[2]) * (lam[1] - lam[2]))
s = lam.sum(0); u = lam[0] * lam[1] + lam[0] * lam[2] + lam[1] * lam[2]; v = lam.prod(0)
z, wz = leg(40, 0, 1); ph, wp = leg(40, 0, np.pi / 2)
n2 = np.stack([(1 - z[:, None]**2) * np.cos(ph)**2, (1 - z[:, None]**2) * np.sin(ph)**2,
               np.broadcast_to(z[:, None]**2, (40, 40))]).reshape(3, -1); wn = np.outer(wz, wp).ravel() * 2 / np.pi
def profile(a_):
    F = np.empty_like(s); L = np.empty_like(s)
    for c in range(0, len(s), 4000):
        sl = slice(c, c + 4000); ww = lam[:, sl].T @ n2; S = s[sl][:, None]
        q = a_ * S - (a_ - B) * ww; E = np.exp(-q / 2) * wn
        F[sl] = E.sum(1); lap = (E * (a_**2 * S - (a_**2 - B**2) * ww - 9 * (2 * a_ + B))).sum(1)
        L[sl] = s[sl] * F[sl] * lap + 2 * F[sl] * (E * -q).sum(1)
    return F, L
prof = [profile(x) for x in A]
def table(f):
    out = {}
    for x in rec[f]:
        l, q = (tuple(map(int, p.split(','))) for p in x['pair'])
        val = sum(float(Fr(y['coefficient'])) * s**y['exponents'][0] * u**y['exponents'][1] * v**y['exponents'][2]
                  for y in x.get('coefficients', []))
        out[l, q] = val
        if f != 'beta': out[q, l] = val
    return out
T = {f: table(f) for f in ('mass', 'tau', 'beta', 'y', 'v')}
par = lambda t: t[0][1] % 2
sp = {k: s**k for k in range(0, 20)}
mass = energy = 0.0
for p in (0, 1):
    F, L = prof[p]; ts = [t for t in terms if par(t) == p]; M = 0; K = 0
    for l, k, c in ts:
        for q, h, d in ts:
            f = c * d * sp[k + h]; m = T['mass'][l, q]
            M = M + f * m
            K = K + f * (s / 2 * T['tau'][l, q] + (2 * k * h + k * q[1] + h * l[1] + s * u) * m - T['beta'][l, q] / 8)
    mass += W @ (F**2 * M); energy += W @ (F**2 * K - M * L / 2)
X = 0
for l, k, c in (t for t in terms if par(t) == 0):
    for q, h, d in (t for t in terms if par(t) == 1):
        X = X + c * d * sp[k + h] * (s * 2 * T['y'][l, q] - T['v'][l, q] / 4)
energy += W @ (prof[0][0] * prof[1][0] * X)
print(json.dumps(dict(trial=sys.argv[2].split('/')[-1], grid=[nR, na, na], ratio=energy / mass,
                      frozen_ratio=sc['ratio_float'], difference=energy / mass - sc['ratio_float'])))
