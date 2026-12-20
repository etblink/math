"""O5 tau and nu native check by exact first-order jets (dual vectors) at a diagonal fixture.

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
    """Gram entries of (core, d core) over all keys, native-normalized (exact)."""
    cores = jets(i0, a0); ks = sorted(cores); R = {}
    for A in ks:
        for B in ks:
            e = esc(*A) + esc(*B)
            for ia in (0, 1):
                for ib in (0, 1):
                    re_, _ = inner(cores[A][ia], cores[B][ib])
                    if e % 2: assert re_ == 0
                    R[A, ia, B, ib] = F(0) if e % 2 else F(re_, 2**(e // 2)) * g(A[0]) * g(B[0]) / N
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
def pairval(l, r_, i0, a0, kind):
    Rg = grams[i0, a0]; tot = F(0)
    for p in rows:
        if sec(p) != l: continue
        mp, dmp = mdual(p, i0, a0)
        for q in rows:
            if sec(q) != r_: continue
            mq, dmq = mdual(q, i0, a0)
            A = (p['fam'], p['power']); B = (q['fam'], q['power'])
            if kind == 'tau':
                val = (dmp * dmq * Rg[A, 0, B, 0] + dmp * mq * Rg[A, 0, B, 1] + mp * dmq * Rg[A, 1, B, 0]
                       + mp * mq * Rg[A, 1, B, 1])
            else:  # <V_p, d V_q>
                val = mp * dmq * Rg[A, 0, B, 0] + mp * mq * Rg[A, 0, B, 1]
            tot += p['c'] * q['c'] * val
    return tot
secs_all = secs
sym_ok = all(pairval(l, r_, A[0], A[1], k) == pairval(l, r_, B[0], B[1], k)
             for (A, B) in checks for l in secs_all for r_ in secs_all for k in ('tau', 'nu'))
log('class symmetry checks (all pairs, tau and nu):', sym_ok)
rec = json.load(open(f'{root}/replay/reconstruction_13fit_2hold.json'))['records']
def recmap(fam):
    M = {}
    for Rr in rec[fam]:
        a, b = (tuple(int(t) for t in z.split(',')) for z in Rr['pair']); M[a, b] = Rr.get('coefficients', [])
    return M
tauR, nuR = recmap('tau'), recmap('nu')
Gd = [[F(d[a] ** 2) if a == b else F(0) for b in range(3)] for a in range(3)]
def Gp(p, j, k):
    M = [[F(int(a == b)) for b in range(3)] for a in range(3)]
    for _ in range(p): M = [[sum(M[a][c] * Gd[c][b] for c in range(3)) for b in range(3)] for a in range(3)]
    return M[j][k]
def polyval(cs, j=None, k=None):
    tot = F(0)
    for c in cs:
        i, l, n = c['exponents']; base = F(c['coefficient']) * F(s0)**i * F(u0)**l * F(v0)**n
        tot += base * (Gp(c['G_power'], j, k) if j is not None else 1)
    return tot
res = {'fixture': d, 's': s0, 'u': u0, 'v': v0, 'tau_equal': 0, 'nu_equal': 0, 'pairs': 0, 'ratios_tau': set(),
       'class_symmetry_checks': sym_ok}
detail = []
for l in secs:
    for r_ in secs:
        tn = sum(wt * pairval(l, r_, i, a, 'tau') for (i, a), wt in weights.items())
        key = (l, r_) if (l, r_) in tauR else (r_, l)
        tf = polyval(tauR[key])
        nu_ok = True
        for j in range(3):
            for k in range(3):
                nujk = x[k][k] * pairval(l, r_, k, j, 'nu') if x[k][k] else 0
                nukj = x[j][j] * pairval(l, r_, j, k, 'nu') if x[j][j] else 0
                if (nujk + nukj) / 2 != polyval(nuR[l, r_], j, k): nu_ok = False
        res['pairs'] += 1; res['tau_equal'] += tn == tf; res['nu_equal'] += nu_ok
        if tf != 0: res['ratios_tau'].add(str(tn / tf))
        elif tn != 0: res['ratios_tau'].add('frozen zero, native nonzero')
        detail.append({'l': l, 'r': r_, 'tau_native': str(tn), 'tau_frozen': str(tf), 'nu_ok': nu_ok})
res['ratios_tau'] = sorted(res['ratios_tau']); res['seconds'] = round(time.time() - t0)
json.dump({'summary': res, 'pairs': detail}, open(out, 'w'), indent=1)
log(json.dumps(res))
