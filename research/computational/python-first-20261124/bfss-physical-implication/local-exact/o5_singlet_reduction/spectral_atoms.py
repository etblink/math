"""Spectral structure of Z(d) = sum_a d_a K_{a,a} on the seed s in the singlet model (float, exploratory, C):
Lanczos with full reorthogonalisation (model metric) gives the Krylov dimension and the spectral atoms E_j with masses
w_j = |<q_j, s>|^2 / |s|^2. Each Krylov atom is compared with the predicted set {mu . lambda(d)}: lambda = eigenvalues of
the 6x6 generator h(d) = sum_a d_a hK[a,a]; mu = weights (occupation 6-tuples) of Sym^4(Lambda^k C^6), k = 0..6."""
import os, sys, json, itertools, numpy as np
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import model_mass_gram as mm
from howe_model import hK, lam_basis
def inner(u, w): return mm.inner(u, w)[0] + 1j * mm.inner(u, w)[1]
def lanczos(d, kmax=400):
    Z = lambda w: mm.lin(*[(d[a], mm.K(w, a, a)) for a in range(3) if d[a]])
    nrm = np.sqrt(inner(mm.Sm, mm.Sm).real); Q = [[x / nrm for x in mm.Sm]]; al, be = [], []
    for k in range(kmax):
        w = Z(Q[-1]); a = inner(Q[-1], w).real; al.append(a)
        w = mm.lin((1, w), (-a, Q[-1]), *([(-be[-1], Q[-2])] if be else []))
        for q in Q: c = inner(q, w); w = mm.lin((1, w), (-c, q))        # full reorthogonalisation
        b = np.sqrt(abs(inner(w, w).real))
        if b < 1e-9 * (abs(a) + 1): break
        be.append(b); Q.append([x / b for x in w])
    T = np.diag(al) + np.diag(be[:len(al)-1], 1) + np.diag(be[:len(al)-1], -1)
    E, V = np.linalg.eigh(T); return len(al), E, np.abs(V[0])**2
out = {}
for fx in ["001", "123"]:
    d = tuple(int(c) for c in fx)
    h = sum(d[a] * hK[a, a] for a in range(3)); lam = np.linalg.eigvalsh((h + h.conj().T) / 2) if np.allclose(h, h.conj().T) else np.linalg.eigvals(h)
    pred = set()
    for k in range(7):
        subs = lam_basis(k)
        occ = [np.array([1 if l in S else 0 for l in range(6)]) for S in subs]
        for combo in itertools.combinations_with_replacement(range(len(subs)), 4):
            mu = sum(occ[c] for c in combo); pred.add(round(float(np.real(mu @ lam)), 6))
    kdim, E, w = lanczos(d)
    dist = [min(abs(e - p) for p in pred) for e in E]
    out[fx] = {"h_eigenvalues": [round(float(np.real(x)), 6) for x in lam], "krylov_dimension": kdim,
               "atoms": [round(float(e), 6) for e in E], "masses": [float(x) for x in w],
               "max_atom_distance_to_weight_set": float(max(dist)), "predicted_set_size": len(pred)}
    print(fx, kdim, "max dist", max(dist), "h eig", out[fx]["h_eigenvalues"], flush=True)
json.dump(out, open(os.path.join(here, "spectral_atoms_result.json"), "w"), indent=1)
