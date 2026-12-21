"""O5 tau and beta at a generic diagonal fixture: diagonal-block directions in the Spin(6)-singlet model
(model_tau_nu.py) plus the transverse directions e_(t,a0), t >= 3, through the Spin(6)-vector highest-weight sector.

Transverse directions. Every jet is linear in the direction, and the cores before the insertion are Spin(6) singlets.
By Schur's lemma the native transverse class (weight 6 times direction t = 3) equals 6 times the contribution of the
unit complex direction u = (e_3 + i e_4)/sqrt2:
   tau:  Re<d_3 V, d_3 V'> = Re<d_u V, d_u V'>,       beta:  Re<V, B2_3 d_3 V'> = Re<V, B2_ubar d_u V'>.
K_{a,u} = (K_{a,3} + i K_{a,4})/sqrt2 creates only into flavours (0,1) and annihilates only from (2,3) (asserted), so
every d_u core lies in the single flavour pattern (m+1, m+1, m, m) (asserted), which carries S_(4^m,2)(C^6).
Parts before the insertion are model states (model_mass_gram.py); K_{a,u} is applied in the adapted Fock simulator
(fock_sim.py) to Phi'(model state); operators after it (Z, D, transverse pairs, B2_ubar) are applied in Fock to the
highest-weight states only. The derivative of the ordered H3 tensor along x_(3,a0) is decomposed and asserted to be
  one transverse index 3 (slot i, j or k) with diagonal partners, coefficient carried by K_{.,u}; and
  alpha n_i delta_jk + beta n_j delta_ik + gamma n_k delta_ij over transverse indices (entries (3,t,t), (t,3,t),
  (t,t,3) independent of t = 4..8, and (3,3,3) = alpha + beta + gamma),
with the same coefficients along x_(4,a0) (index 3 -> 4). Float (evidence C). tau is compared with the exact native
values (o5_exact_modular/fit_runs/tau_<fx>.json) and beta with fit_runs/betaF_<fx>.json, both at the fit fixtures.
Negative control: O5_CTRL=drop_triple omits the three-transverse-index part of dT (must be detected).
Usage: python3 -I model_vector_tau_beta.py LEAN_ROWS_FILE ARCHIVE_ROOT FIXTURE"""
import os, sys, json, time, itertools, numpy as np
from fractions import Fraction as F
leanf, root, fx = sys.argv[1], sys.argv[2], sys.argv[3]
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
os.environ["O5_BETA"] = "1"
sys.argv = ['model_tau_nu.py', leanf, root, fx]
import model_tau_nu as tn                      # diagonal-block jets, B2 grams, mdual (no computation on import)
mm = tn.mm
import fock_sim as fs
from howe_model import lam_basis
from h3tensor import ordered
t0 = time.time(); d = tn.d; x = tn.x
def log(*a): print(round(time.time() - t0), *a, flush=True)
assert all(d), "generic fixture expected (all diagonal entries nonzero)"
# ---------------- diagonal-block directions (singlet model) ----------------
diag_dirs = [(i, a) for i in range(3) for a in range(3)]
for (i0, a0) in diag_dirs: tn.grams[i0, a0] = tn.G(i0, a0); log('diag dir', (i0, a0))
# ---------------- Fock pieces ----------------
r2 = np.sqrt(2)
KF = {(a, i): fs.bilinear_terms(fs.Kmat(a, i)) for a in range(3) for i in range(3)}
KT = {(a, t): fs.bilinear_terms(fs.Kmat(a, t)) for a in range(3) for t in range(3, 9)}
KU = {a: fs.bilinear_terms((fs.Kmat(a, 3) + 1j * fs.Kmat(a, 4)) / r2) for a in range(3)}
def B2mat(e):
    A = np.zeros((48, 48), complex)
    for k in range(3):
        if d[k] and (k, k) != e: A[16*k:16*k+16, 16*e[1]:16*e[1]+16] += d[k] * (tn.gam[k].T @ tn.gam[e[0]])
    return A
B2U = {a0: fs.bilinear_terms((B2mat((3, a0)) - 1j * B2mat((4, a0))) / r2) for a0 in range(3)}
# Phi' vectorised: creators already in ascending mode order, so every sign is +1
PHI = []
for s in mm.sectors:
    bits = np.array([sum(1 << l for l in S) for S in lam_basis(s.k)], np.int64); mono = np.array(s.basis, np.int64)
    ms, ns = [], []
    for sig in itertools.permutations(range(4)):
        ms.append(bits[mono[:, sig[0]]] | (bits[mono[:, sig[1]]] << 6) | (bits[mono[:, sig[2]]] << 12) | (bits[mono[:, sig[3]]] << 18))
        ns.append(np.arange(len(mono)))
    PHI.append((np.concatenate(ms), np.concatenate(ns)))
def phi(w):
    return fs.merge([(M, w[k][N] / 24) for k, (M, N) in enumerate(PHI) if np.abs(w[k]).max() > 0])
# self-test of the fast Phi' against fock_sim.phi on the seed's k = 2 sector
_t = [np.zeros(len(s.basis), complex) for s in mm.sectors]; _t[2] = tn.v[2]
_a, _b = phi(_t), fs.phi(mm.sectors[2], tn.v[2])
assert np.array_equal(_a[0], _b[0]) and np.abs(_a[1] - _b[1]).max() < 1e-12 * np.abs(_b[1]).max(), "fast Phi' mismatch"
# K_{a,u} structure (flavour pairs)
for a in range(3):
    for c, ops in KU[a]:
        fl = sorted(P // 6 for dag, P in ops if dag) + [9] + sorted(P // 6 for dag, P in ops if not dag)
        assert fl in ([0, 1, 9], [9, 2, 3], [0, 9, 0], [1, 9, 1], [2, 9, 2], [3, 9, 3]) or abs(c) < 1e-12 or len([1 for dag, _ in ops if dag]) == 1, ("K_u flavour structure", a, ops)
def FA(vec, terms): return fs.apply_terms(vec, terms) if len(vec[0]) else vec
def flin(*parts): return fs.lin(*parts)
EMPTY = (np.zeros(0, np.int64), np.zeros(0, complex))
def pattern_ok(vec):
    if not len(vec[0]): return True
    occ = [np.bitwise_count((vec[0] >> (6 * A)) & 63).astype(np.int64) for A in range(4)]
    return bool(np.all(occ[0] == occ[1]) and np.all(occ[2] == occ[3]) and np.all(occ[0] == occ[2] + 1))
Kd = mm.K
def Zm(w): return mm.lin(*[(d[a], Kd(w, a, a)) for a in range(3)])
def ZF(vec): return flin(*[(d[a], FA(vec, KF[a, a])) for a in range(3)])
def Dm(w, dd, c): return mm.lin((d[dd], Kd(w, c, dd)), (-d[c], Kd(w, dd, c)))
def DF(vec, dd, c): return flin((d[dd], FA(vec, KF[c, dd])), (-d[c], FA(vec, KF[dd, c])))
def KuM(w, a): return FA(phi(w), KU[a])          # K_{a,u} on a model state -> highest-weight Fock state
need = tn.need
# ---------------- H3 tensor derivative along x_(t,a0), t = 3, 4 ----------------
def dT(t, a0):
    Ts = []
    for s_ in range(4):
        xt = [row[:] for row in x]; xt[t][a0] += s_; Ts.append(ordered(xt))
    keys = set().union(*Ts)
    Tp = {k: (F(-11) * Ts[0].get(k, 0) + 18 * Ts[1].get(k, 0) - 9 * Ts[2].get(k, 0) + 2 * Ts[3].get(k, 0)) / 6 for k in keys}
    assert all(q.denominator == 1 for q in Tp.values()); return {k: int(q) for k, q in Tp.items() if q}
def decompose(Tp, n):
    single, triple = {}, {}
    for ((a, b, c), (i, j, k)), t in Tp.items():
        idx = (i, j, k); tr = [p for p in range(3) if idx[p] >= 3]
        if len(tr) == 1:
            assert idx[tr[0]] == n; single[(a, b, c), tr[0], tuple(q for q in idx if q < 3)] = t
        else:
            assert len(tr) == 3, ("unexpected transverse count", idx)
            triple.setdefault((a, b, c), {})[idx] = t
    coef = {}
    for abc, ent in triple.items():
        others = [q for q in range(3, 9) if q != n]
        al = ent.get((n, others[0], others[0]), 0); be = ent.get((others[0], n, others[0]), 0); ga = ent.get((others[0], others[0], n), 0)
        for q in others:
            assert ent.get((n, q, q), 0) == al and ent.get((q, n, q), 0) == be and ent.get((q, q, n), 0) == ga, ("t-dependence", abc)
        assert ent.get((n, n, n), 0) == al + be + ga, ("(n,n,n) != alpha+beta+gamma", abc)
        assert len(ent) == (1 if al + be + ga else 0) + sum(1 for z in (al, be, ga) if z) * len(others), ("extra entries", abc, len(ent))
        coef[abc] = (al, be, ga)
    return single, coef
# ---------------- transverse jets in direction u, colour a0 ----------------
def jets_u(a0):
    v = tn.v; S0 = phi(v)
    def Zd(w): return (Zm(w[0]), flin((1, ZF(w[1])), (1, KuM(w[0], a0))))
    def dE(w0, dd, c): return KuM(w0, c) if dd == a0 else EMPTY
    def dD(w0, dd, c): return flin((1, dE(w0, dd, c)), (-1, dE(w0, c, dd)))
    prs = [(dd, c) for dd in range(3) for c in range(dd + 1, 3)]
    cores = {}; w = (v, EMPTY)
    for p in range(0, max(p for f, p in need if f == 'S') + 1):
        if p: w = Zd(w)
        if ('S', p) in need: cores['S', p] = w
    zv = Zd((v, EMPTY)); zzz = Zd(Zd(zv))
    b1 = flin(*[(1, DF(DF(zv[1], dd, c), dd, c)) for dd, c in prs], *[(1, dD(Dm(zv[0], dd, c), dd, c)) for dd, c in prs],
              *[(1, DF(dD(zv[0], dd, c), dd, c)) for dd, c in prs])
    b0 = mm.lin(*[(1, Dm(Dm(zv[0], dd, c), dd, c)) for dd, c in prs])
    phi0 = (mm.lin((160 * tn.s0, zv[0]), (-1, zzz[0]), (-1, b0)), flin((160 * tn.s0, zv[1]), (-1, zzz[1]), (-1, b1)))   # s1 = 0
    w = phi0
    for p in range(0, max(p for f, p in need if f == 'Phi') + 1):
        if p: w = Zd(w)
        if ('Phi', p) in need: cores['Phi', p] = w
    T3, T4 = dT(3, a0), dT(4, a0)
    s3, c3 = decompose(T3, 3); s4, c4 = decompose(T4, 4)
    assert s3 == s4 and c3 == c4, "directions 3 and 4 differ"
    parts = []; cacheKu = {}
    def Ku_v(c):
        if c not in cacheKu: cacheKu[c] = KuM(v, c)
        return cacheKu[c]
    for ((a, b, c), slot, dg), t in s3.items():
        if slot == 0: parts.append((t, KuM(Kd(Kd(v, c, dg[1]), b, dg[0]), a)))
        elif slot == 1: parts.append((t, FA(KuM(Kd(v, c, dg[1]), b), KF[a, dg[0]])))
        else: parts.append((t, FA(FA(Ku_v(c), KF[b, dg[1]]), KF[a, dg[0]])))
    CTRL = os.environ.get("O5_CTRL", "")           # negative control: drop the three-transverse-index terms of dT
    for (a, b, c), (al, be, ga) in ({} if CTRL == "drop_triple" else c3).items():
        if al: parts.append((al, KuM(mm.Qop(b, c)(v), a)))
        if be: parts.append((be, flin(*[(1, FA(FA(FA(S0, KT[c, q]), KU[b]), KT[a, q])) for q in range(3, 9)])))
        if ga: parts.append((ga, flin(*[(1, FA(FA(Ku_v(c), KT[b, q]), KT[a, q])) for q in range(3, 9)])))
    dH = flin(*parts)
    w = (tn.H0, dH)
    for p in range(0, max(p for f, p in need if f == 'H3') + 1):
        if p: w = Zd(w)
        if ('H3', p) in need: cores['H3', p] = w
    for key, (w0, w1) in cores.items(): assert pattern_ok(w1), ("vector core leaves the highest-weight pattern", key)
    return cores
Rt, Rb = {}, {}; odd = 0.0
for a0 in range(3):
    cores = jets_u(a0); ks = sorted(cores); log('transverse jets', a0, {k: len(cores[k][1][0]) for k in ks})
    nr = {A: np.sqrt(abs(fs.inner(cores[A][1], cores[A][1]))) for A in ks}
    P0 = {A: phi(cores[A][0]) for A in ks}; n0 = {A: np.sqrt(abs(fs.inner(P0[A], P0[A]))) for A in ks}
    BU = {B: FA(cores[B][1], B2U[a0]) for B in ks}; nb = {B: np.sqrt(abs(fs.inner(BU[B], BU[B]))) for B in ks}
    for A in ks:
        for B in ks:
            e = mm.esc(*A) + mm.esc(*B); f = float(mm.g(A[0]) * mm.g(B[0])) / 2**(e // 2) / 8072064
            rt = fs.inner(cores[A][1], cores[B][1]).real; rb = fs.inner(P0[A], BU[B]).real
            if e % 2:
                odd = max(odd, abs(rt) / max(nr[A] * nr[B], 1e-300), abs(rb) / max(n0[A] * nb[B], 1e-300)); Rt[a0, A, B] = Rb[a0, A, B] = (0.0, 0.0)
            else: Rt[a0, A, B] = (rt * f, nr[A] * nr[B] * f); Rb[a0, A, B] = (rb * f, n0[A] * nb[B] * f)
# ---------------- pair assembly ----------------
rows, sec, secs, mdual = tn.rows, tn.sec, tn.secs, tn.mdual
def pairs_diag(l, r_, kind):
    tot = sc = 0.0
    for (i0, a0) in diag_dirs:
        if kind == 'tau': z, s_ = tn.pairval(l, r_, i0, a0, 'tau')
        else:
            Rg = tn.bgrams[i0, a0]; z = s_ = 0.0
            for p in rows:
                if sec(p) != l: continue
                mp, dmp = mdual(p, i0, a0)
                for q in rows:
                    if sec(q) != r_: continue
                    mq, dmq = mdual(q, i0, a0); A = (p['fam'], p['power']); B = (q['fam'], q['power'])
                    for coef, ib in ((mp * dmq, 0), (mp * mq, 1)):
                        z += p['c'] * q['c'] * coef * Rg[A, B, ib][0]; s_ += abs(p['c'] * q['c'] * coef) * Rg[A, B, ib][1]
        tot += z; sc += s_
    return tot, sc
def pairs_trans(l, r_, R):
    tot = sc = 0.0
    for a0 in range(3):
        for p in rows:
            if sec(p) != l: continue
            mp, dmp = mdual(p, 3, a0); assert dmp == 0
            for q in rows:
                if sec(q) != r_: continue
                mq, _ = mdual(q, 3, a0); A = (p['fam'], p['power']); B = (q['fam'], q['power'])
                z, s_ = R[a0, A, B]; m = p['c'] * q['c'] * mp * mq; tot += 6 * m * z; sc += 6 * abs(m) * s_
    return tot, sc
def native(fam, key):
    path = os.path.join(here, '..', 'o5_exact_modular', 'fit_runs', f'{fam}_{fx}.json')
    if not os.path.exists(path): return None
    return {(tuple(P['l']), tuple(P['r'])): float(F(P[key])) for P in json.load(open(path))['pairs']}
res = {"fixture": fx}
for fam, natf, key, R in (('tau', 'tau', 'tau_native', Rt), ('beta', 'betaF', 'beta_native_sum', Rb)):
    nat = native(natf, key)
    if nat is None: res[fam] = "no exact native values at this fixture"; continue
    worst = worst0 = 0.0; nz = 0; trans_share = 0.0
    for l in secs:
        for r_ in secs:
            zd, sd = pairs_diag(l, r_, fam); zt, st = pairs_trans(l, r_, R); m_ = zd + zt; sc = (sd + st) or 1.0; n_ = nat[tuple(l), tuple(r_)]
            if n_: nz += 1; worst = max(worst, abs(m_ - n_) / sc); trans_share = max(trans_share, abs(zt) / abs(n_))
            else: worst0 = max(worst0, abs(m_) / sc)
    res[fam] = {"native_nonzero_pairs": nz, "max_err_over_scale": worst, "max_where_native_zero": worst0,
                "max_transverse_share_of_native": trans_share}
res["odd_parity_max_Re_over_norms"] = odd; res["seconds"] = round(time.time() - t0)
print(res, flush=True)
ctrl = os.environ.get("O5_CTRL", ""); res["control"] = ctrl or None
json.dump(res, open(os.path.join(here, f"model_vector_tau_beta_{fx}{'_control_' + ctrl if ctrl else ''}_result.json"), "w"), indent=1)
