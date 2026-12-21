"""Construct the unique Spin(9) x SO(3) singlet inside the Howe model: S = sum_{k,p} c_kp Phi'(e_kp) over the
16-dim Spin(6) x Spin(3) x colour invariant space, with G_03 S = 0 (one Spin(9)-mixing generator suffices by
covariance). Then check all 36 so(9) and 3 colour generators, and compare sector norms with the exact
native ones (7056, 95256, 2005920, 3855600, ...). Saves the model coefficients (float)."""
import os, sys, json, numpy as np; sys.argv = ['x', '../o5_mass_native_check']; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fock_sim import *
sectors = [build_sector(k) for k in range(7)]
cols = [(k, p) for k in range(7) for p in range(sectors[k].I.shape[1])]
phis = {kp: phi(sectors[kp[0]], sectors[kp[0]].I[:, kp[1]]) for kp in cols}
G03 = bilinear_terms(spin_gen(0, 3))
img = [apply_terms(phis[kp], G03) for kp in cols]
Gm = np.array([[inner(a, b) for b in img] for a in img])
ev, vec = np.linalg.eigh(Gm)
c = vec[:, 0]
print("G03 Gram eigenvalues (smallest 4):", ev[:4])
S = lin(*[(c[j], phis[kp]) for j, kp in enumerate(cols)])
nrm = np.real(inner(S, S)); S = (S[0], S[1] * np.sqrt(8072064 / nrm)); c = c * np.sqrt(8072064 / nrm)
sec = {}
for k in range(7):
    v = lin(*[(c[j], phis[kp]) for j, kp in enumerate(cols) if kp[0] == k]); sec[k] = float(np.real(inner(v, v)))
print("sector norms:", {k: round(x, 4) for k, x in sec.items()})
worst = 0.0
for p_ in range(9):
    for q_ in range(p_ + 1, 9):
        r = apply_terms(S, bilinear_terms(spin_gen(p_, q_))); worst = max(worst, float(np.sqrt(np.sum(np.abs(r[1])**2))))
for a in range(3):
    r = apply_terms(S, bilinear_terms(col_gen(a))); worst = max(worst, float(np.sqrt(np.sum(np.abs(r[1])**2))))
print("max ||generator S|| over 36 so(9) + 3 colour:", worst, " (||S|| =", np.sqrt(8072064), ")")
res = {"G03_gram_eigs": [float(x) for x in ev], "sector_norms_model": sec,
       "sector_norms_native": [7056, 95256, 2005920, 3855600, 2005920, 95256, 7056],
       "max_generator_residual": worst, "support_fock": int(len(S[0])),
       "coefficients": {f"{k},{p}": [float(c[j].real), float(c[j].imag)] for j, (k, p) in enumerate(cols)}}
json.dump(res, open("bind_seed_result.json", "w"), indent=1)
np.save("/tmp/S_adapted.npy", np.stack([S[0].astype(complex), S[1]]))
