"""O5 tau and nu in the Spin(6)-singlet model, for directions e_(i0,a0) with i0 < 3 (the diagonal block).

The first-order jets of o5_tau_native_check.py are rebuilt from model operators only:
 - jets of Z and E_dc insert one K_{a0,i0} (an su(6) word);
 - the derivative of the ordered H3 tensor along a diagonal-block direction keeps transverse indices in equal
   pairs, so dH0 uses the same model operators Q_bc, R as the mass cores (asserted per group).
The Grams R[A, ia, B, ib] = Re<core_A^(ia), core_B^(ib)> and the pair assembly (mdual, weights, class checks) copy the
native checker. tau is compared with the exact native pair values (o5_exact_modular/fit_runs/tau_<fx>.json); nu with
the frozen reconstruction records, as the native checker does. Float (evidence C). Errors are measured against the
Cauchy-Schwarz scale of each pair: sum |c c' m m'| sqrt(R[A,ia,A,ia] R[B,ib,B,ib]) (entries that vanish exactly carry
float noise, so a scale built from the terms themselves is meaningless there).
Directions with i0 >= 3 need the Spin(6)-vector sector and are not modelled here. At (0,0,1) the native direction
classes avoid them, so tau and nu are both checked; at other fixtures only nu (which needs only directions (k, j) with
x_kk != 0) is checked. At (0,0,1) beta = sum_e wt sum c c' Re<V, B2_e d_e V'> is also checked against the exact native
sums (o5_exact_modular/fit_runs/betaF_001.json); B2_e is a u(6) element plus a constant for diagonal-block e.
Usage: python3 -I model_tau_nu.py LEAN_ROWS_FILE ARCHIVE_ROOT FIXTURE"""
import os, sys, re, json, time, numpy as np
from fractions import Fraction as F
leanf, root, fx = sys.argv[1], sys.argv[2], sys.argv[3]
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import model_mass_gram as mm
from h3tensor import ordered
d = tuple(int(t) for t in fx); t0 = time.time()
src = open(leanf).read(); body = src[src.index('def rows : List Row :='):]; body = body[:body.index(']')]
rows = [dict(label=int(m[0]), fam=m[1], power=int(m[2]), sP=int(m[3]), uP=int(m[4]), width=int(m[6]), degree=int(m[8]), c=int(m[9]))
        for m in re.findall(r"⟨(\d+), \.(\w+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (-?\d+)⟩", body)]
assert len(rows) == 52
x = [[d[a] if i == a else 0 for a in range(3)] for i in range(9)]
s0 = sum(t*t for t in d); u0 = d[0]**2*d[1]**2 + d[0]**2*d[2]**2 + d[1]**2*d[2]**2; v0 = (d[0]*d[1]*d[2])**2
need = sorted({(r['fam'], r['power']) for r in rows})
if d == (0, 0, 1):
    dirs = [(2, 2), (2, 0), (2, 1), (0, 2), (1, 2), (0, 0)]
    weights = {(2, 2): 1, (2, 0): 2, (0, 2): 8, (0, 0): 16}
    checks = [((2, 1), (2, 0)), ((1, 2), (0, 2))]; do_tau = True
else:   # nu needs only directions (k, j) with x_kk != 0 (diagonal block); tau needs (3,a), (4,a): vector sector, not modelled
    dirs = [(k, j) for k in range(3) if x[k][k] for j in range(3)]; weights = {}; checks = []; do_tau = False
K, lin, inner = mm.K, mm.lin, mm.inner
v = mm.Sm
def zero(): return [np.zeros(len(s.basis), complex) for s in mm.sectors]
def Zx(w): return lin(*[(x[i][a], K(w, a, i)) for i in range(3) for a in range(3) if x[i][a]])
def E(w, dd, c): return lin(*[(x[i][dd], K(w, c, i)) for i in range(3) if x[i][dd]])
def Dop(w, dd, c): return lin((1, E(w, dd, c)), (-1, E(w, c, dd)))
def h3_model(T, w0):
    """sum_T t K_ai K_bj K_ck w0 with transverse pairs through the model Q, R (one representative per pair group)."""
    parts = []; seen = {}
    for ((a, b, c), (i, j, k)), t in T.items():
        t = int(t); tr = tuple(p for p, s in zip('ijk', (i, j, k)) if s >= 3)
        if not tr: parts.append((t, K(K(K(w0, c, k), b, j), a, i))); continue
        assert len(tr) == 2 and len({(i, j, k)[{'i': 0, 'j': 1, 'k': 2}[q]] for q in tr}) == 1, "unexpected transverse pattern"
        key = ((a, b, c), tr, tuple(s for s in (i, j, k) if s < 3))
        if key in seen: assert seen[key] == t, "coefficient depends on the transverse value"; continue
        seen[key] = t
        if tr == ('j', 'k'): parts.append((t, K(mm.Qop(b, c)(w0), a, i)))
        elif tr == ('i', 'j'): parts.append((t, mm.Qop(a, b)(K(w0, c, k))))
        else: parts.append((t, lin((1, mm.Qop(a, c)(K(w0, b, j))), (1, mm.Rop(a, b, j, c)(w0)))))
    for key in seen: assert len([1 for ((a, b, c), (i, j, k)) in T if ((a, b, c), tuple(p for p, s in zip('ijk', (i, j, k)) if s >= 3), tuple(s for s in (i, j, k) if s < 3)) == key]) == 6
    return lin(*parts) if parts else zero()
H0 = h3_model(ordered(x), v)
def jets(i0, a0):
    assert i0 < 3
    def Zd(w): return (Zx(w[0]), lin((1, Zx(w[1])), (1, K(w[0], a0, i0))))
    def dE(w, dd, c): return K(w, c, i0) if dd == a0 else zero()
    def dD(w, dd, c): return lin((1, dE(w, dd, c)), (-1, dE(w, c, dd)))
    pairs_ = [(dd, c) for dd in range(3) for c in range(dd + 1, 3)]
    def Bd(w):
        b0 = lin(*[(1, Dop(Dop(w[0], dd, c), dd, c)) for dd, c in pairs_])
        b1 = lin(*[(1, Dop(Dop(w[1], dd, c), dd, c)) for dd, c in pairs_], *[(1, dD(Dop(w[0], dd, c), dd, c)) for dd, c in pairs_],
                 *[(1, Dop(dD(w[0], dd, c), dd, c)) for dd, c in pairs_])
        return (b0, b1)
    s1 = 2 * x[i0][a0]; cores = {}
    w = (v, zero())
    for p in range(0, max(p for f, p in need if f == 'S') + 1):
        if p: w = Zd(w)
        if ('S', p) in need: cores['S', p] = w
    zv = Zd((v, zero())); zzz = Zd(Zd(zv)); bz = Bd(zv)
    phi = (lin((160 * s0, zv[0]), (-1, zzz[0]), (-1, bz[0])), lin((160 * s0, zv[1]), (160 * s1, zv[0]), (-1, zzz[1]), (-1, bz[1])))
    w = phi
    for p in range(0, max(p for f, p in need if f == 'Phi') + 1):
        if p: w = Zd(w)
        if ('Phi', p) in need: cores['Phi', p] = w
    Ts = []
    for t in range(4):
        xt = [row[:] for row in x]; xt[i0][a0] += t; Ts.append(ordered(xt))
    keys = set().union(*Ts)
    Tp = {k: (F(-11) * Ts[0].get(k, 0) + 18 * Ts[1].get(k, 0) - 9 * Ts[2].get(k, 0) + 2 * Ts[3].get(k, 0)) / 6 for k in keys}
    assert all(q.denominator == 1 for q in Tp.values()); Tp = {k: int(q) for k, q in Tp.items() if q}
    w = (H0, h3_model(Tp, v))
    for p in range(0, max(p for f, p in need if f == 'H3') + 1):
        if p: w = Zd(w)
        if ('H3', p) in need: cores['H3', p] = w
    return cores
from howe_model import bilinear_h
from ops import perm, sign
gam = np.zeros((9, 16, 16))
for i_ in range(9):
    for b_ in range(16): gam[i_, b_, perm[i_][b_]] = sign[i_][b_]
def B2op(e):              # B2_e = sum_{k != e} d_k sum_alpha Tn_{alpha,(k,k)} Tn_{alpha,e}; u(6) element + constant (asserted)
    A = np.zeros((48, 48), complex)
    for k in range(3):
        if d[k] and (k, k) != e: A[16*k:16*k+16, 16*e[1]:16*e[1]+16] += d[k] * (gam[k].T @ gam[e[0]])
    h, c = bilinear_h(A, f'B2{e}')
    return lambda w: [mm.sectors[k].op(h, (('B2',) + tuple(e), k)) @ w[k] + complex(c) * w[k] for k in range(7)]
bgrams = {}
odd_worst = [0.0]
def G(i0, a0):
    cores = jets(i0, a0); ks = sorted(cores); R = {}
    if do_tau or os.environ.get("O5_BETA"):
        B2 = B2op((i0, a0)); Rb = {}
        for B in ks:
            for ib in (0, 1):
                bw = B2(cores[B][ib]); nb = np.sqrt(inner(bw, bw)[0])
                for A in ks:
                    e = mm.esc(*A) + mm.esc(*B); re_, _ = inner(cores[A][0], bw); sc = np.sqrt(abs(inner(cores[A][0], cores[A][0])[0])) * nb
                    if e % 2: odd_worst[0] = max(odd_worst[0], abs(re_) / max(sc, 1e-300)); Rb[A, B, ib] = (0.0, 0.0)
                    else:
                        f = float(mm.g(A[0]) * mm.g(B[0])) / 2**(e // 2) / 8072064; Rb[A, B, ib] = (re_ * f, sc * f)
        bgrams[i0, a0] = Rb
    for A in ks:
        for B in ks:
            e = mm.esc(*A) + mm.esc(*B)
            for ia in (0, 1):
                for ib in (0, 1):
                    re_, _ = inner(cores[A][ia], cores[B][ib])
                    if e % 2:
                        sc = np.sqrt(max(inner(cores[A][ia], cores[A][ia])[0] * inner(cores[B][ib], cores[B][ib])[0], 1e-300))
                        odd_worst[0] = max(odd_worst[0], abs(re_) / sc); R[A, ia, B, ib] = 0.0
                    else: R[A, ia, B, ib] = re_ / 2**(e // 2) * float(mm.g(A[0]) * mm.g(B[0])) / 8072064
    return R
grams = {}
if __name__ == "__main__":
    for (i0, a0) in dirs: grams[i0, a0] = G(i0, a0); print(round(time.time() - t0), 'dir', (i0, a0), flush=True)
def mdual(r, i0, a0):                       # m = s^a u^b and its derivative along e_(i0,a0) (exact, as native)
    def su(xx):
        Gm = [[sum(xx[i][a] * xx[i][b] for i in range(9)) for b in range(3)] for a in range(3)]
        s = Gm[0][0] + Gm[1][1] + Gm[2][2]
        u = Gm[0][0]*Gm[1][1] + Gm[0][0]*Gm[2][2] + Gm[1][1]*Gm[2][2] - Gm[0][1]**2 - Gm[0][2]**2 - Gm[1][2]**2
        return s, u
    def m(t):
        xx = [[F(q) for q in row] for row in x]; xx[i0][a0] += t; s, u = su(xx); return s**r['sP'] * u**r['uP']
    deg = 2 * r['sP'] + 4 * r['uP']; ts = list(range(deg + 1)); der = F(0)
    for kk, tk in enumerate(ts):
        others = [tj for j, tj in enumerate(ts) if j != kk]; den = 1
        for tj in others: den *= (tk - tj)
        num = 0
        for j in range(len(others)):
            pr = 1
            for i2, ti in enumerate(others):
                if i2 != j: pr *= (0 - ti)
            num += pr
        der += m(tk) * F(num, den)
    return float(m(0)), float(der)
def sec(r): return (r['width'], r['degree'])
secs = sorted({sec(r) for r in rows})
def pairval(l, r_, i0, a0, kind):
    Rg = grams[i0, a0]; terms = []
    for p in rows:
        if sec(p) != l: continue
        mp, dmp = mdual(p, i0, a0)
        for q in rows:
            if sec(q) != r_: continue
            mq, dmq = mdual(q, i0, a0); A = (p['fam'], p['power']); B = (q['fam'], q['power'])
            def cs(ia, ib): return np.sqrt(abs(Rg[A, ia, A, ia] * Rg[B, ib, B, ib]))     # Cauchy-Schwarz scale of the entry
            if kind == 'tau':
                tt = [dmp*dmq*Rg[A, 0, B, 0], dmp*mq*Rg[A, 0, B, 1], mp*dmq*Rg[A, 1, B, 0], mp*mq*Rg[A, 1, B, 1]]
                ss = [abs(dmp*dmq)*cs(0, 0), abs(dmp*mq)*cs(0, 1), abs(mp*dmq)*cs(1, 0), abs(mp*mq)*cs(1, 1)]
            else:
                tt = [mp*dmq*Rg[A, 0, B, 0], mp*mq*Rg[A, 0, B, 1]]; ss = [abs(mp*dmq)*cs(0, 0), abs(mp*mq)*cs(0, 1)]
            terms += [(p['c'] * q['c'] * z, abs(p['c'] * q['c']) * w_) for z, w_ in zip(tt, ss)]
    return sum(z for z, _ in terms), sum(w_ for _, w_ in terms)
def _main():
    sym_dev = 0.0; offenders = []
    for (A, B) in checks:
        for l in secs:
            for r_ in secs:
                for kind in ('tau', 'nu'):
                    a_, sa = pairval(l, r_, A[0], A[1], kind); b_, sb = pairval(l, r_, B[0], B[1], kind)
                    dv = abs(a_ - b_) / max(sa, sb, 1e-300); sym_dev = max(sym_dev, dv)
                    if dv > 1e-10: offenders.append((A, B, l, r_, kind, a_, sa, b_, sb))
    if os.environ.get("O5_DIAG"):
        print("class offenders", len(offenders), offenders[:4])
        for (A, B) in checks:
            for key in grams[A]:
                ga, gb = grams[A][key], grams[B][key]
                (X, ia, Y, ib) = key; sc = np.sqrt(abs(grams[A][X, ia, X, ia] * grams[A][Y, ib, Y, ib]))
                if abs(ga - gb) > 1e-12 * sc: print("gram differs", A, B, key, ga, gb, sc)
    rec = json.load(open(f'{root}/replay/reconstruction_13fit_2hold.json'))['records']
    def recmap(fam):
        M = {}
        for Rr in rec[fam]:
            a, b = (tuple(int(t) for t in z.split(',')) for z in Rr['pair']); M[a, b] = Rr.get('coefficients', [])
        return M
    nuR = recmap('nu')
    Gd = [[F(d[a] ** 2) if a == b else F(0) for b in range(3)] for a in range(3)]
    def Gp(p, j, k):
        M = [[F(int(a == b)) for b in range(3)] for a in range(3)]
        for _ in range(p): M = [[sum(M[a][c] * Gd[c][b] for c in range(3)) for b in range(3)] for a in range(3)]
        return M[j][k]
    def polyval(cs, j, k):
        tot = F(0)
        for c in cs:
            i, l, n = c['exponents']; tot += F(c['coefficient']) * F(s0)**i * F(u0)**l * F(v0)**n * Gp(c['G_power'], j, k)
        return float(tot)
    nat = {(tuple(P['l']), tuple(P['r'])): float(F(P['tau_native'])) for P in json.load(open(os.path.join(here, '..', 'o5_exact_modular', 'fit_runs', f'tau_{fx}.json')))['pairs']} if do_tau else {}
    tw = tz = nw = nz_w = 0.0; ntau = 0
    for l in secs:
        for r_ in secs:
            if do_tau:
                vals = [(wt, pairval(l, r_, i, a, 'tau')) for (i, a), wt in weights.items()]
                tm = sum(wt * vv[0] for wt, vv in vals); sc = sum(wt * vv[1] for wt, vv in vals) or 1.0; tn = nat[tuple(l), tuple(r_)]
                if tn: ntau += 1; tw = max(tw, abs(tm - tn) / sc)
                else: tz = max(tz, abs(tm) / sc)
            for j in range(3):
                for k in range(3):
                    a1 = pairval(l, r_, k, j, 'nu') if x[k][k] else (0.0, 0.0); a2 = pairval(l, r_, j, k, 'nu') if x[j][j] else (0.0, 0.0)
                    mv = (x[k][k] * a1[0] + x[j][j] * a2[0]) / 2; sc2 = (abs(x[k][k]) * a1[1] + abs(x[j][j]) * a2[1]) / 2 or 1.0
                    fv = polyval(nuR[tuple(l), tuple(r_)], j, k)
                    if fv: nw = max(nw, abs(mv - fv) / sc2)
                    else: nz_w = max(nz_w, abs(mv) / sc2)
    bw_ = bz_ = 0.0; nb_ = 0; bsym = 0.0
    if do_tau:
        def bpair(l, r_, i0, a0):
            Rb = bgrams[i0, a0]; tot = sc = 0.0
            for p in rows:
                if sec(p) != l: continue
                mp, dmp = mdual(p, i0, a0)
                for q in rows:
                    if sec(q) != r_: continue
                    mq, dmq = mdual(q, i0, a0); A = (p['fam'], p['power']); B = (q['fam'], q['power'])
                    for coef, ib in ((mp * dmq, 0), (mp * mq, 1)):
                        tot += p['c'] * q['c'] * coef * Rb[A, B, ib][0]; sc += abs(p['c'] * q['c'] * coef) * Rb[A, B, ib][1]
            return tot, sc
        for (A_, B_) in checks:
            for l in secs:
                for r_ in secs:
                    a_, sa = bpair(l, r_, *A_); b_, sb = bpair(l, r_, *B_); bsym = max(bsym, abs(a_ - b_) / max(sa, sb, 1e-300))
        natb = {(tuple(P['l']), tuple(P['r'])): float(F(P['beta_native_sum'])) for P in json.load(open(os.path.join(here, '..', 'o5_exact_modular', 'fit_runs', f'betaF_{fx}.json')))['pairs']}
        for l in secs:
            for r_ in secs:
                vals = [(wt, bpair(l, r_, i, a)) for (i, a), wt in weights.items()]
                bm = sum(wt * vv[0] for wt, vv in vals); sc = sum(wt * vv[1] for wt, vv in vals) or 1.0; bn = natb[tuple(l), tuple(r_)]
                if bn: nb_ += 1; bw_ = max(bw_, abs(bm - bn) / sc)
                else: bz_ = max(bz_, abs(bm) / sc)
    res = {"fixture": fx, "directions": [list(z) for z in dirs], "tau_checked": do_tau,
           "beta_native_nonzero_pairs": nb_, "beta_max_err_over_scale": bw_, "beta_max_where_native_zero": bz_, "beta_class_symmetry_max_dev": bsym, "tau_native_nonzero_pairs": ntau, "tau_max_err_over_term_scale": tw,
           "tau_max_where_native_zero": tz, "nu_max_err_over_term_scale": nw, "nu_max_where_frozen_zero": nz_w,
           "class_symmetry_max_dev": sym_dev, "odd_e_max_Re_over_norms": odd_worst[0], "seconds": round(time.time() - t0)}
    print(res, flush=True)
    json.dump(res, open(os.path.join(here, f"model_tau_nu_{fx}_result.json"), "w"), indent=1)

if __name__ == "__main__": _main()
