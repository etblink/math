"""FUSED COPY of o5_beta_native_check.py (2026-12-21): identical except B2, which applies the same bilinear sum via
ops.bilin (one exact kernel call). Requires an ops backend providing bilin (o5_exact_modular/ops_c.py). Validated
bit-identical against the original checker's native output.
"""
"""O5 beta native check by exact first-order jets, built on o5_tau_native_check.py (jets copied verbatim).

beta(l,r) native = sum_e sum c c' Re<V_rho, B2_e d_e V_rho'>, B2_e = sum_{d != e} x_d A_de,
A_de = sum_alpha Tn_{alpha d} Tn_{alpha e} (operators as in o5_vt_native_check.py). With
d_e V = (d_e m) core + m d_e core this is compared with 2 * beta_frozen(l,r) (frozen convention
beta = 1/2 sum_e Re<P_l, B2_e d_e P_r>, FINAL_ANALYTICAL_AUDIT section 3); the Lean hypothesis
O5 beta is betaR = 2 N rowsScal(beta rows). Ratios are reported, so a different factor is visible.

TAU SCRIPT DOCSTRING:

For a direction e = e_(i0,a0), every operator is replaced by its first-order jet in x along e:
  Z = sum_{i,a} x_ia K_ai              ->  (Z w0, Z w1 + K_{a0,i0} w0)
  E_dc = sum_i x_id K_ci                ->  (E_dc w0, E_dc w1 + [d = a0] K_{c,i0} w0)
  B = sum_{d<c} (E_dc - E_cd)^2,  Phi0 = (160 s - Z^2 - B) Z v,  H0 = sum T K K K v
with the cubic tensor T = orderedH3Tensor(x) and its exact derivative (cubic interpolation).
Cores and normalization are those of o5_mass_native_check.py (native core = 2^(-e/2) g int/sqrt N).
For each direction this gives d_e V_rho = (d_e m_rho) core + m_rho d_e core, m = s^a u^b.

tau(l,r) = sum_e sum c c' Re<d_e V_rho, d_e V_rho'> is compared with the frozen tau record, and the
symmetric part of nu(l,r)_jk = sum_i x_ik sum c c' Re<V_rho, d_(i,j) V_rho'> with the frozen nu
record (sum co s^i u^l v^n (G^p)_jk). Transverse directions (i >= 3) are computed for i = 3 and
i = 4 (checked equal, SO(6) stabilizer) and weighted by 6.
At the fixture (0,0,1) the stabilizer is SO(8) x SO(2) (spaces != 2; colors 0,1), so the 27 directions
fall into four classes: (2,2) x1, (2,0) x2, (0,2) x8, (0,0) x16; (2,1) and (1,2) are computed as
checks of the class equalities. Directions can be split across processes:
  python3 -I $PWD/o5_tau_native_check.py ARCHIVE_ROOT LEAN_ROWS_FILE d0 d1 d2 OUT dirs i,a i,a ...   (writes OUT.grams)
  python3 -I $PWD/o5_tau_native_check.py ARCHIVE_ROOT LEAN_ROWS_FILE d0 d1 d2 OUT combine G1 G2 ...
Usage (single process): python3 -I $PWD/o5_tau_native_check.py ARCHIVE_ROOT LEAN_ROWS_FILE d0 d1 d2 OUT
"""
import pickle
import sys, json, re, time
from fractions import Fraction as F
sys.path.insert(0, sys.argv[0].rsplit('/', 1)[0])
from ops import load_seed, K, lin, inner
from h3tensor import ordered
from ops import perm, sign, theta, acc, clean
gam = [[[0]*16 for _ in range(16)] for _ in range(9)]
for i in range(9):
    for b in range(16): gam[i][b][perm[i][b]] = sign[i][b]
def Tn(w, al, k, D):
    o = {}
    for b in range(16):
        if gam[k][al][b]: acc(o, theta(w, D, b), gam[k][al][b])
    return clean(o)
root, leanf = sys.argv[1], sys.argv[2]
d = tuple(int(t) for t in sys.argv[3:6]); out = sys.argv[6]
t0 = time.time()
def log(*a): print(round(time.time() - t0), *a, flush=True)
src = open(leanf).read(); body = src[src.index('def rows : List Row :='):]; body = body[:body.index(']')]
rows = [dict(label=int(m[0]), fam=m[1], power=int(m[2]), sP=int(m[3]), uP=int(m[4]), detP=int(m[5]),
             width=int(m[6]), degree=int(m[8]), c=int(m[9]))
        for m in re.findall(r"⟨(\d+), \.(\w+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (-?\d+)⟩", body)]
assert len(rows) == 52
v = load_seed(f'{root}/replay/source_seed_integer.npz'); N = 8072064
x = [[d[a] if i == a else 0 for a in range(3)] for i in range(9)]
s0 = sum(t * t for t in d); u0 = d[0]**2*d[1]**2 + d[0]**2*d[2]**2 + d[1]**2*d[2]**2; v0 = (d[0]*d[1]*d[2])**2
need = sorted({(r['fam'], r['power']) for r in rows})
def B2(w, e):  # B2_e = sum_{d != e} x_d A_de, d = (k,k)  [FUSED: identical bilinear, one exact kernel call]
    # Tn(w, al, k, D) = gam[k][al][perm[k][al]] theta(w, D, perm[k][al]) (gamma rows are signed permutations), so
    # Tn(Tn(w, al, e0, e1), al, k, k) = sign[k][al] sign[e0][al] theta(k, perm[k][al]) theta(e1, perm[e0][al]) w.
    terms = []
    for k in range(3):
        if not d[k] or (k, k) == e: continue
        for al in range(16):
            terms.append((d[k] * gam[k][al][perm[k][al]] * gam[e[0]][al][perm[e[0]][al]], (k, perm[k][al]), (e[1], perm[e[0]][al])))
    import ops as _ops
    return _ops.bilin(w, terms)
def esc(f, p): return {'S': p, 'Phi': p + 1, 'H3': p + 3}[f]
def g(f): return F(1, 330) if f == 'H3' else F(1)
def Zx(w): return lin(*[(x[i][a], K(w, a, i)) for i in range(9) for a in range(3) if x[i][a]])
def E(w, dd, c): return lin(*[(x[i][dd], K(w, c, i)) for i in range(9) if x[i][dd]])
def Dop(w, dd, c): return lin((1, E(w, dd, c)), (-1, E(w, c, dd)))
def h3(T):
    W = {}; groups = {}
    for ((a, b, c), (i, j, k)), t in T.items():
        if (c, k) not in W: W[c, k] = K(v, c, k)
        groups.setdefault((a, i), {}).setdefault((b, j), []).append((t, (c, k)))
    outer = []
    for (a, i), gg in groups.items():
        inner_v = lin(*[(1, K(lin(*[(t, W[ck]) for t, ck in lst]), b, j)) for (b, j), lst in gg.items()])
        outer.append((1, K(inner_v, a, i)))
    return lin(*outer)
_H0 = {}
def jets(i0, a0):
    """Cores and their derivatives along e_(i0,a0), as integer/rational sparse vectors."""
    def Zd(w): return (Zx(w[0]), lin((1, Zx(w[1])), (1, K(w[0], a0, i0))))
    def dE(w, dd, c): return K(w, c, i0) if dd == a0 else {}
    def dD(w, dd, c): return lin((1, dE(w, dd, c)), (-1, dE(w, c, dd)))
    def Bd(w):
        b0 = lin(*[(1, Dop(Dop(w[0], dd, c), dd, c)) for dd in range(3) for c in range(dd + 1, 3)])
        b1 = lin(*[(1, Dop(Dop(w[1], dd, c), dd, c)) for dd in range(3) for c in range(dd + 1, 3)],
                 *[(1, dD(Dop(w[0], dd, c), dd, c)) for dd in range(3) for c in range(dd + 1, 3)],
                 *[(1, Dop(dD(w[0], dd, c), dd, c)) for dd in range(3) for c in range(dd + 1, 3)])
        return (b0, b1)
    s1 = 2 * x[i0][a0]
    cores = {}
    w = (v, {})
    for p in range(0, max(p for f, p in need if f == 'S') + 1):
        if p: w = Zd(w)
        if ('S', p) in need: cores['S', p] = w
        log('  S', p, len(w[0]), len(w[1]))
    zv = Zd((v, {})); zzz = Zd(Zd(zv)); bz = Bd(zv)
    phi = (lin((160 * s0, zv[0]), (-1, zzz[0]), (-1, bz[0])),
           lin((160 * s0, zv[1]), (160 * s1, zv[0]), (-1, zzz[1]), (-1, bz[1])))
    log('  phi0', len(phi[0]), len(phi[1]))
    w = phi
    for p in range(0, max(p for f, p in need if f == 'Phi') + 1):
        if p: w = Zd(w)
        if ('Phi', p) in need: cores['Phi', p] = w
    Ts = []
    for t in range(4):
        xt = [row[:] for row in x]; xt[i0][a0] += t; Ts.append(ordered(xt))
    keys = set().union(*Ts)
    Tp = {k: (F(-11) * Ts[0].get(k, 0) + 18 * Ts[1].get(k, 0) - 9 * Ts[2].get(k, 0) + 2 * Ts[3].get(k, 0)) / 6
          for k in keys}
    assert all(q.denominator == 1 for q in Tp.values())
    Tp = {k: int(q) for k, q in Tp.items() if q}   # the derivative of an integer cubic is integral
    log('  T', len(Ts[0]), len(Tp))
    if 'H0' not in _H0: _H0['H0'] = h3({k: int(q) for k, q in Ts[0].items()})   # x-only, shared by directions
    w = (_H0['H0'], h3(Tp))
    log('  H0', len(w[0]), len(w[1]))
    for p in range(0, max(p for f, p in need if f == 'H3') + 1):
        if p: w = Zd(w)
        if ('H3', p) in need: cores['H3', p] = w
    return cores
def G(i0, a0):
    """<core_A, B2_e core_B> and <core_A, B2_e d core_B> over all keys, native-normalized (exact)."""
    cores = jets(i0, a0); ks = sorted(cores); R = {}; viol = 0
    b2 = {(B, ib): B2(cores[B][ib], (i0, a0)) for B in ks for ib in (0, 1)}
    for A in ks:
        for B in ks:
            e = esc(*A) + esc(*B)
            for ib in (0, 1):
                re_, _ = inner(cores[A][0], b2[B, ib])
                if e % 2:
                    viol += re_ != 0; R[A, B, ib] = F(0)
                else:
                    R[A, B, ib] = F(re_, 2**(e // 2)) * g(A[0]) * g(B[0]) / N
    R['viol'] = viol
    return R
_mcache = {}
def mdual(r, i0, a0):
    key = (r['label'], i0, a0)
    if key not in _mcache: _mcache[key] = _mdual(r, i0, a0)
    return _mcache[key]
def _mdual(r, i0, a0):
    """m = s^a u^b and its derivative along e_(i0,a0), exactly."""
    xs = [[F(xx) for xx in row] for row in x]
    def gram(xx, a, b): return sum(xx[i][a] * xx[i][b] for i in range(9))
    def su(xx):
        Gm = [[gram(xx, a, b) for b in range(3)] for a in range(3)]
        s = Gm[0][0] + Gm[1][1] + Gm[2][2]
        u = Gm[0][0]*Gm[1][1] + Gm[0][0]*Gm[2][2] + Gm[1][1]*Gm[2][2] - Gm[0][1]**2 - Gm[0][2]**2 - Gm[1][2]**2
        return s, u
    def m(t):
        xx = [row[:] for row in xs]; xx[i0][a0] += t; s, u = su(xx); return s**r['sP'] * u**r['uP']
    vals = [m(t) for t in range(5)]
    # degree <= 2 sP + 4 uP <= 8 in t: use exact derivative from a high-order stencil
    deg = 2 * r['sP'] + 4 * r['uP']
    ts = list(range(deg + 1)); fs = [m(t) for t in ts]
    # Lagrange derivative at 0
    der = F(0)
    for k, tk in enumerate(ts):
        others = [tj for j, tj in enumerate(ts) if j != k]
        den = 1
        for tj in others: den *= (tk - tj)
        # d/dt prod (t - tj) at 0 = sum_j prod_{i != j} (0 - ti)
        num = 0
        for j in range(len(others)):
            pr = 1
            for i2, ti in enumerate(others):
                if i2 != j: pr *= (0 - ti)
            num += pr
        der += fs[k] * F(num, den)
    return vals[0], der
if d == (0, 0, 1):
    dirs = [(2, 2), (2, 0), (2, 1), (0, 2), (1, 2), (0, 0)]
    weights = {(2, 2): 1, (2, 0): 2, (0, 2): 8, (0, 0): 16}
    checks = [((2, 1), (2, 0)), ((1, 2), (0, 2))]
else:
    dirs = [(i, a) for i in range(3) for a in range(3)] + [(3, a) for a in range(3)] + [(4, a) for a in range(3)]
    weights = {**{(i, a): 1 for i in range(3) for a in range(3)}, **{(3, a): 6 for a in range(3)}}
    checks = [((4, a), (3, a)) for a in range(3)]
mode = sys.argv[7] if len(sys.argv) > 7 else 'all'
grams = {}
if mode == 'dirs':
    for z in sys.argv[8:]:
        i0, a0 = (int(q) for q in z.split(','))
        grams[i0, a0] = G(i0, a0); log('dir', (i0, a0))
        pickle.dump(grams, open(out + '.grams', 'wb'))
    sys.exit(0)
elif mode == 'combine':
    for f in sys.argv[8:]: grams.update(pickle.load(open(f, 'rb')))
else:
    for (i0, a0) in dirs:
        grams[i0, a0] = G(i0, a0); log('dir', (i0, a0))
def sec(r): return (r['width'], r['degree'])
secs = sorted({sec(r) for r in rows})
def pairval(l, r_, i0, a0, kind='beta'):
    Rg = grams[i0, a0]; tot = F(0)
    for p in rows:
        if sec(p) != l: continue
        mp, dmp = mdual(p, i0, a0)
        for q in rows:
            if sec(q) != r_: continue
            mq, dmq = mdual(q, i0, a0)
            A = (p['fam'], p['power']); B = (q['fam'], q['power'])
            tot += p['c'] * q['c'] * (mp * dmq * Rg[A, B, 0] + mp * mq * Rg[A, B, 1])
    return tot
secs_all = secs
sym_ok = all(pairval(l, r_, A[0], A[1]) == pairval(l, r_, B[0], B[1])
             for (A, B) in checks for l in secs_all for r_ in secs_all)
log('class symmetry checks (all pairs, beta):', sym_ok)
viol = sum(G_['viol'] for G_ in grams.values())
rec = json.load(open(f'{root}/replay/reconstruction_13fit_2hold.json'))['records']
def recmap(fam):
    M = {}
    for Rr in rec[fam]:
        a, b = (tuple(int(t) for t in z.split(',')) for z in Rr['pair']); M[a, b] = Rr.get('coefficients', [])
    return M
betaR = recmap('beta')
def polyval(cs):
    tot = F(0)
    for c in cs:
        i, l, n = c['exponents']; assert c['G_power'] == 0
        tot += F(c['coefficient']) * F(s0)**i * F(u0)**l * F(v0)**n
    return tot
res = {'fixture': d, 's': s0, 'u': u0, 'v': v0, 'beta_equal_2x': 0, 'beta_nonzero': 0, 'pairs': 0,
       'ratios': set(), 'parity_violations': viol, 'class_symmetry_checks': sym_ok}
detail = []
for l in secs:
    for r_ in secs:
        bn = sum(wt * pairval(l, r_, i, a) for (i, a), wt in weights.items())
        bf = polyval(betaR[l, r_])
        res['pairs'] += 1; res['beta_equal_2x'] += bn == 2 * bf; res['beta_nonzero'] += bf != 0
        if bf != 0: res['ratios'].add(str(bn / bf))
        elif bn != 0: res['ratios'].add('frozen zero, native nonzero')
        detail.append({'l': l, 'r': r_, 'beta_native_sum': str(bn), 'beta_frozen': str(bf)})
res['ratios'] = sorted(res['ratios']); res['seconds'] = round(time.time() - t0)
json.dump({'summary': res, 'pairs': detail}, open(out, 'w'), indent=1)
log(json.dumps(res))
