"""Spectral measure of Z(d) = drho(h(d)) on the seed, by rotation instead of Lanczos (float, exploratory, C).
h = W Lambda W^dagger (6x6); rho(W^dagger) = exp(drho(i A)) with W^dagger = exp(i A); in the rotated basis Z is diagonal
on Sym^4(Lambda^k) monomials with eigenvalue mu . lambda (mu = occupation of the monomial). Masses = squared model
norms grouped by eigenvalue; Krylov dimension = number of atoms with nonzero mass. Check: moments from the atoms
equal <s, Z^n s> computed by direct application (n <= 12)."""
import os, sys, json, numpy as np, scipy.sparse.linalg as sla
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import model_mass_gram as mm
from howe_model import hK, lam_basis
out = {}
for fx in ["001", "011", "123", "135"]:
    d = tuple(int(c) for c in fx)
    h = sum(d[a] * hK[a, a] for a in range(3)); assert np.allclose(h, h.conj().T)
    lam, W = np.linalg.eigh(h)
    Wd = W.conj().T; ph, V = np.linalg.eig(Wd); A = V @ np.diag(np.angle(ph)) @ np.linalg.inv(V)      # Wd = exp(i A)
    assert np.allclose(V @ np.diag(np.exp(1j * np.angle(ph))) @ np.linalg.inv(V), Wd)
    atoms = {}; tot = 0.0
    for k, sec in enumerate(mm.sectors):
        x = mm.Sm[k]
        if np.abs(x).max() == 0: continue
        D = sec.op(1j * A).tocsc(); y = sla.expm_multiply(D, x)
        occ = [np.array([1 if l in S else 0 for l in range(6)]) for S in lam_basis(k)]
        for n_, mono in enumerate(sec.basis):
            if abs(y[n_]) < 1e-13 * np.abs(y).max(): continue
            e = float(sum(occ[c] for c in mono) @ lam); key = round(e, 7)
            m = abs(y[n_])**2 * sec.w[n_] / 24; atoms[key] = atoms.get(key, 0.0) + m; tot += m
    norm = np.real(sum(sec.inner(mm.Sm[k], mm.Sm[k]) for k, sec in enumerate(mm.sectors))) / 24
    E = np.array(sorted(atoms)); w = np.array([atoms[e] for e in E]) / norm
    sig = w > 1e-12
    # moment check against direct application
    Z = lambda v: mm.lin(*[(d[a], mm.K(v, a, a)) for a in range(3) if d[a]])
    v = mm.Sm; dev = 0.0
    for n in range(1, 13):
        v = Z(v)
        if n % 2 == 0:
            half = mm.Sm
            mom_direct = None
    vs = [mm.Sm]
    for n in range(6): vs.append(Z(vs[-1]))
    for n in range(0, 13, 2):
        md = np.real(mm.inner(vs[n // 2], vs[n // 2])[0]) / norm; ma = float(np.sum(w * E**n))
        dev = max(dev, abs(md - ma) / max(abs(md), 1e-300))
    out[fx] = {"h_eigenvalues": [round(float(z), 6) for z in lam], "total_mass_check": float(tot / norm),
               "atoms_with_mass": int(sig.sum()), "distinct_weight_values_present": len(E),
               "moment_rel_dev_n_le_12": dev,
               "atoms": [[float(e), float(m)] for e, m in zip(E[sig], w[sig])]}
    print(fx, "Krylov dim (atoms with mass)", int(sig.sum()), "of", len(E), "mass", round(tot / norm, 12), "moment dev", dev, flush=True)
json.dump(out, open(os.path.join(here, "spectral_masses_result.json"), "w"), indent=1)
