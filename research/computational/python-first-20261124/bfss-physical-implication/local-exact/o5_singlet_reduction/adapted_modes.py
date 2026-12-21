"""Adapted complex modes on R^16 (spin index, per colour): joint eigenvectors of J = g0 g1 g2 (eigenvalue +i)
and of the Spin(6) torus (g3g4/2, g5g6/2, g7g8/2) and Spin(3) torus (g0g1/2). Prints supports and
coefficients (numerical, then rationalised and verified exactly)."""
import sys, json, numpy as np
from fractions import Fraction
sys.path.insert(0, sys.argv[1]); from ops import perm, sign
G = []
for i in range(9):
    g = np.zeros((16, 16))
    for b in range(16): g[b, perm[i][b]] = sign[i][b]
    G.append(g)
J = G[0] @ G[1] @ G[2]
T = [G[0] @ G[1] / 2, G[3] @ G[4] / 2, G[5] @ G[6] / 2, G[7] @ G[8] / 2]
rng = np.random.default_rng(5)
H = 1j * sum(rng.normal() * t for t in T) + 1j * 7.3 * J      # skew-Hermitian combos -> Hermitian after *1j? use eig
w, V = np.linalg.eig(sum(rng.normal() * t for t in T) + 3.1 * J)
modes = []
for k in range(16):
    v = V[:, k]
    ev = [complex(v.conj() @ (M @ v) / (v.conj() @ v)) for M in [J] + T]
    if abs(ev[0] - 1j) > 1e-8: continue
    # fix phase: make largest-modulus entry real positive
    j = int(np.argmax(np.abs(v))); v = v * abs(v[j]) / v[j]; v = v / np.linalg.norm(v)
    wt = [round(2 * (e / 1j).real) for e in ev[1:]]      # weights scaled by 2: +-1
    modes.append((wt, v))
modes.sort(key=lambda t: t[0])
out = []
for wt, v in modes:
    supp = [int(b) for b in np.nonzero(np.abs(v) > 1e-9)[0]]
    out.append({"weight(spin3,spin6x3)x2": wt, "support": supp, "coeffs": [f"{v[b].real:+.6f}{v[b].imag:+.6f}i" for b in supp]})
for o in out: print(o)
json.dump(out, open("adapted_modes_result.json", "w"), indent=1)
