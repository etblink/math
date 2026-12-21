import os, sys, numpy as np; sys.argv = ['x', '../o5_mass_native_check']; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fock_sim import *
rng = np.random.default_rng(1)
for k in (1, 2, 3):
    s = build_sector(k)
    for label, x in [("cartan-invariant", s.I[:, 0]), ("random", rng.normal(size=len(s.basis)) + 0j)]:
        v = phi(s, x); worst = max(np.sqrt(np.sum(np.abs(apply_terms(v, t)[1])**2)) for t in su4_raising_terms()) if len(v[0]) else 0
        print(k, label, "support", len(v[0]), "norm", round(float(np.real(inner(v, v))), 6), "max su4-raising residual", worst)
