"""Recompute the native mass core Gram in the adapted Fock space from the Spin(9)-bound singlet S
(bind_seed.py), using the identical core construction as o5_mass_native_check.py with all nine spatial
K_{a,i} (transverse i >= 3 are pair operators). Compares with out_<fixture>.json (exact). Float, evidence C."""
import os, sys, json, time, numpy as np; native_dir = '../o5_mass_native_check'
fixtures = [tuple(int(t) for t in sys.argv[1 + 3*j: 4 + 3*j]) for j in range((len(sys.argv) - 1) // 3)]
sys.argv = ['x', native_dir]; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from fock_sim import *
sys.path.insert(0, native_dir); from h3tensor import ordered
arr = np.load("/tmp/S_adapted.npy"); S = (arr[0].real.astype(np.int64), arr[1])
KT = {(a, i): bilinear_terms(Kmat(a, i)) for a in range(3) for i in range(9)}
def K(w, a, i): return apply_terms(w, KT[a, i])
t0 = time.time(); log = lambda *a: print(round(time.time() - t0), *a, flush=True)
log("terms per K:", {f"{a}{i}": len(KT[a, i]) for a in range(3) for i in (0, 3)})
def cores_at(d):
    x = [[d[a] if i == a else 0 for a in range(3)] for i in range(9)]; s_ = sum(t*t for t in d)
    def Z(w): return lin(*[(d[a], K(w, a, a)) for a in range(3) if d[a]])
    v = S; cores = {}; w = v
    for p in range(1, 7): w = Z(w); cores['S', p] = w
    zv = cores['S', 1]
    def D(w, dd, c): return lin((d[dd], K(w, c, dd)), (-d[c], K(w, dd, c)))
    Bzv = lin(*[(1, D(D(zv, dd, c), dd, c)) for dd in range(3) for c in range(dd+1, 3)])
    w = lin((160*s_, zv), (-1, Z(Z(zv))), (-1, Bzv))
    for p in range(1, 6): w = Z(w); cores['Phi', p] = w
    log("S, Phi done; max support", max(len(c[0]) for c in cores.values()))
    T = ordered(x); W = {}; groups = {}
    for ((a, b, c), (i, j, k)), t in T.items():
        if (c, k) not in W: W[c, k] = K(v, c, k)
        groups.setdefault((a, i), {}).setdefault((b, j), []).append((int(t), (c, k)))
    outer = []
    for (a, i), g in groups.items():
        inner_v = lin(*[(1, K(lin(*[(t, W[ck]) for t, ck in lst]), b, j)) for (b, j), lst in g.items()])
        outer.append((1, K(inner_v, a, i)))
    w = lin(*outer)
    for p in range(1, 6): w = Z(w); cores['H3', p] = w
    log("H3 done; support", len(w[0]))
    return cores
def esc(f, p): return {'S': p, 'Phi': p+1, 'H3': p+3}[f]
def g(f): return 1/330 if f == 'H3' else 1.0
report = {}
for d in fixtures:
    nat = json.load(open(f"{native_dir}/out_{''.join(map(str, d))}.json"))["core_gram"]
    cores = cores_at(d); worst = 0.0; worst_zero = 0.0; n = 0
    for key, val in nat.items():
        A_, B_ = key.split('|'); fa, pa = A_[:-1], int(A_[-1]); fb, pb = B_[:-1], int(B_[-1])
        z = inner(cores[fa, pa], cores[fb, pb]); e = esc(fa, pa) + esc(fb, pb)
        mv = 0.0 if e % 2 else z.real / 2**(e//2) * g(fa) * g(fb) / 8072064; nv = float(F(val)); n += 1
        if nv: worst = max(worst, abs(mv - nv) / abs(nv))
        else: worst_zero = max(worst_zero, abs(mv))
    report[''.join(map(str, d))] = {"entries": n, "max_rel_err": worst, "max_abs_where_native_zero": worst_zero,
                                   "max_core_support_adapted": max(len(c[0]) for c in cores.values())}
    log(d, report[''.join(map(str, d))])
    json.dump(report, open("gram_fock_result.json", "w"), indent=1)
