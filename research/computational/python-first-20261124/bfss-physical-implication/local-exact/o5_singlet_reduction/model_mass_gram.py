"""Native mass core Gram computed entirely in the Spin(6)-singlet Howe model (Sym^4(Lambda^k C^6), k = 0..6; total
Cartan dimension 7898): su(6) words for the diagonal-block K, the model transverse quartics Q_bc = sum_t K_bt K_ct and
R = sum_t K_at [K_bj, K_ct] (baryon maps + u(6) words, quartic_model.py) for the H3 trace-insertion terms. Compared
with the exact native core Gram (../o5_mass_native_check/out_<fixture>.json). Float (validation stage)."""
import os, sys, json, time, itertools, numpy as np; sys.argv = ['x', '../o5_mass_native_check']; here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
from fractions import Fraction as F
import quartic_model as qm, transverse_quartic as tq
from howe_model import hK
from fock_sim import Kmat
sys.path.insert(0, '../o5_mass_native_check'); from h3tensor import ordered
sectors = qm.sectors
b = json.load(open(os.path.join(here, "bind_seed_result.json")))["coefficients"]
Sm = [sectors[k].I @ np.array([complex(*b[f"{k},{p}"]) for p in range(sectors[k].I.shape[1])]) for k in range(7)]
def norm(x): return sum(np.real(sectors[k].inner(x[k], x[k])) for k in range(7)) / 24
assert abs(norm(Sm) - 8072064) < 1e-3
def K(w, a, i): return [sectors[k].op(hK[a, i], (a, i)) @ w[k] for k in range(7)]
def lin(*parts):
    out = [np.zeros(len(s.basis), complex) for s in sectors]
    for c, w in parts:
        if c:
            for k in range(7): out[k] = out[k] + complex(c) * w[k]
    return out
def inner(u, w): z = sum(sectors[k].inner(u[k], w[k]) for k in range(7)) / 24; return z.real, z.imag
def prune(Q):
    sc = max(abs(v) for v in Q.values()); return {m: v for m, v in Q.items() if abs(v) > 1e-9 * sc}
_Q, _R = {}, {}
def Qop(bb, cc):
    if (bb, cc) not in _Q:
        Q = {}
        for t in range(3, 9):
            for m, v in tq.mul(tq.Kt[bb, t], tq.Kt[cc, t]).items(): Q[m] = Q.get(m, 0) + v
        _Q[bb, cc] = qm.model_Q(prune(Q))[0]
    return _Q[bb, cc]
_Kd = {}
def Kd(bb, j):
    if (bb, j) not in _Kd: _Kd[bb, j] = tq.op_terms(Kmat(bb, j))
    return _Kd[bb, j]
def Rop(a, bb, j, cc):
    key = (a, bb, j, cc)
    if key not in _R:
        R = {}
        for t in range(3, 9):
            comm = tq.mul(Kd(bb, j), tq.Kt[cc, t])
            for m, v in tq.mul(tq.Kt[cc, t], Kd(bb, j)).items(): comm[m] = comm.get(m, 0) - v
            comm = {m: v for m, v in comm.items() if abs(v) > 1e-12}
            for m, v in tq.mul(tq.Kt[a, t], comm).items(): R[m] = R.get(m, 0) + v
        R = prune(R) if R else R
        _R[key] = qm.model_Q(R)[0] if R else (lambda x: [np.zeros_like(y) for y in x])
    return _R[key]
def cores_at(d):
    x = [[d[a] if i == a else 0 for a in range(3)] for i in range(9)]; s_ = sum(t*t for t in d)
    def Z(w): return lin(*[(d[a], K(w, a, a)) for a in range(3) if d[a]])
    v = Sm; cores = {}; w = v
    for p in range(1, 7): w = Z(w); cores['S', p] = w
    zv = cores['S', 1]
    def D(w, dd, c): return lin((d[dd], K(w, c, dd)), (-d[c], K(w, dd, c)))
    Bzv = lin(*[(1, D(D(zv, dd, c), dd, c)) for dd in range(3) for c in range(dd+1, 3)])
    w = lin((160*s_, zv), (-1, Z(Z(zv))), (-1, Bzv))
    for p in range(1, 6): w = Z(w); cores['Phi', p] = w
    T = ordered(x); parts = []; seen = set()
    for ((a, bb, cc), (i, j, k)), t in T.items():
        t = int(t); tr = tuple(p for p, s in zip('ijk', (i, j, k)) if s >= 3)
        if not tr: parts.append((t, K(K(K(v, cc, k), bb, j), a, i))); continue
        tv = (i, j, k)[{'i': 0, 'j': 1, 'k': 2}[tr[0]]]
        key = ((a, bb, cc), tr, tuple(s for s in (i, j, k) if s < 3))
        if key in seen: continue                      # one representative per transverse group (sum over t = 3..8)
        seen.add(key)
        if tr == ('j', 'k'): parts.append((t, K(Qop(bb, cc)(v), a, i)))
        elif tr == ('i', 'j'): parts.append((t, Qop(a, bb)(K(v, cc, k))))
        else: parts.append((t, lin((1, Qop(a, cc)(K(v, bb, j))), (1, Rop(a, bb, j, cc)(v)))))
    w = lin(*parts)
    for p in range(1, 6): w = Z(w); cores['H3', p] = w
    return cores
def esc(f, p): return {'S': p, 'Phi': p+1, 'H3': p+3}[f]
def g(f): return 1/330 if f == 'H3' else 1.0
if __name__ == "__main__":
    report = {}
    for d in [tuple(int(t) for t in fx) for fx in (sys.argv_fix if hasattr(sys, 'argv_fix') else ["001", "135", "234"])]:
        t0 = time.time(); nat = json.load(open(f"../o5_mass_native_check/out_{''.join(map(str, d))}.json"))["core_gram"]
        cores = cores_at(d); worst = 0.0; worst0 = 0.0; worst_odd = 0.0; n_odd = 0
        for key, val in nat.items():
            A_, B_ = key.split('|'); fa, pa = A_[:-1], int(A_[-1]); fb, pb = B_[:-1], int(B_[-1])
            re_, _ = inner(cores[fa, pa], cores[fb, pb]); e = esc(fa, pa) + esc(fb, pb); nv = float(F(val))
            if e % 2:                                   # native asserts Re<core, core'> = 0 exactly here; check it in the model
                assert nv == 0; n_odd += 1
                scale = np.sqrt(inner(cores[fa, pa], cores[fa, pa])[0] * inner(cores[fb, pb], cores[fb, pb])[0])
                worst_odd = max(worst_odd, abs(re_) / scale); continue
            mv = re_ / 2**(e//2) * g(fa) * g(fb) / 8072064
            if nv: worst = max(worst, abs(mv - nv) / abs(nv))
            else: worst0 = max(worst0, abs(mv))
        report[''.join(map(str, d))] = {"entries": len(nat), "max_rel_err": worst, "max_abs_where_native_zero_even_e": worst0,
                                       "odd_e_entries": n_odd, "max_odd_e_Re_over_norms": worst_odd,
                                       "ambient_Sym4_Lambda_k_spanning_dimension": int(sum(s.I.shape[0] for s in sectors)), "seconds": round(time.time() - t0)}
        print(report[''.join(map(str, d))], flush=True)
    json.dump(report, open(os.path.join(here, "model_mass_gram_result.json"), "w"), indent=1)
