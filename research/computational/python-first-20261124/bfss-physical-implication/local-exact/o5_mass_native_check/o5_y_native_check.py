"""O5 y check: native-convention exact core vectors vs the frozen y (Yukawa) records.

Same core construction as o5_mass_native_check.py (copied verbatim up to the core dictionary).
The pair sum is yPair(l,r) = sum c c' s^. u^. Re<core, Y core'>, Y = coreZ(originalTrialK)/sqrt2 (the
native Yukawa term of native_charge_ibp, by Zn_paired). ops.theta toggles a Majorana t = sqrt2 theta
(t^2 = 1), so ops.K is the native originalTrialK and Re<P, Y P'> = 2^(-(e+e'+1)/2) g g' Re<int, Z int'>/N.
Negative controls: flip the sign of row 1; multiply every Yukawa entry by 2 (the engine-side
"extra factor two for the odd insertion" must not appear in the native normalization).

ORIGINAL DOCSTRING:

Independent of the archived engine: native K, seed and family operators are transcribed from
BFSSFixed52PolynomialCores.lean (orderedH3Tensor via h3tensor.py) using the exact Majorana toggles
of fixed52_first_jet_control.py. At a diagonal fixture x_{a,a} = d_a it computes, for all 16 x 16
section pairs, rowPair(l,r) = sum c c' s^. u^. Re<core, core'> exactly (rational after the sqrt2
and seed-norm factors), and compares with massPoly(l,r) = sum co s^i u^l v^n from the frozen
reconstruction. Usage: python3 -I o5_mass_native_check.py ARCHIVE_ROOT LEAN_ROWS_FILE d0 d1 d2 OUT
"""
import sys, json, re, time, itertools
from fractions import Fraction as F
sys.path.insert(0, sys.argv[0].rsplit('/',1)[0])
from ops import load_seed, K, lin, inner
from h3tensor import ordered
root, leanf = sys.argv[1], sys.argv[2]
d = tuple(int(t) for t in sys.argv[3:6]); out = sys.argv[6]
t0 = time.time()
def log(*a): print(round(time.time()-t0), *a, flush=True)
# Native rows, parsed from the Lean source (def rows).
src = open(leanf).read(); body = src[src.index('def rows : List Row :='):]; body = body[:body.index(']')]
rows = [dict(label=int(m[0]), fam=m[1], power=int(m[2]), sP=int(m[3]), uP=int(m[4]), detP=int(m[5]),
             width=int(m[6]), degree=int(m[8]), c=int(m[9]))
        for m in re.findall(r"⟨(\d+), \.(\w+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (-?\d+)⟩", body)]
assert len(rows) == 52 and all(r['detP'] == 0 for r in rows)
v = load_seed(f'{root}/replay/source_seed_integer.npz'); N = 8072064
x = [[d[a] if i == a else 0 for a in range(3)] for i in range(9)]
s = sum(t*t for t in d); u = d[0]**2*d[1]**2 + d[0]**2*d[2]**2 + d[1]**2*d[2]**2; vv = (d[0]*d[1]*d[2])**2
def Z(w): return lin(*[(d[a], K(w, a, a)) for a in range(3) if d[a]])
need = sorted({(r['fam'], r['power']) for r in rows})
log('need', need)
cores = {}
# S family: Z^p v
w = v; zp = {0: v}
for p in range(1, max(p for f, p in need if f == 'S') + 1):
    w = Z(w); zp[p] = w; log('S', p, len(w))
for f, p in need:
    if f == 'S': cores[f, p] = zp[p]
# Phi: (160 s - Z^2 - B) Z v
zv = zp[1]
def D(w, dd, c):  # (E_dc - E_cd) w with E_dc = d_d K_{c,d}
    return lin((d[dd], K(w, c, dd)), (-d[c], K(w, dd, c)))
Bzv = lin(*[(1, D(D(zv, dd, c), dd, c)) for dd in range(3) for c in range(dd+1, 3)])
phi = lin((160*s, zv), (-1, Z(Z(zv))), (-1, Bzv)); log('Phi0', len(phi))
w = phi
for p in range(1, max(p for f, p in need if f == 'Phi') + 1):
    w = Z(w)
    if ('Phi', p) in need: cores['Phi', p] = w
    log('Phi', p, len(w))
# H3: sum T(a,b,c,i,j,k) K_ai K_bj K_ck v
T = ordered(x); log('T entries', len(T))
W = {}
groups = {}
for ((a, b, c), (i, j, k)), t in T.items():
    if (c, k) not in W: W[c, k] = K(v, c, k)
    groups.setdefault((a, i), {}).setdefault((b, j), []).append((int(t), (c, k)))
log('W', len(W), 'outer', len(groups))
H = {}
outer = []
for (a, i), g in groups.items():
    inner_v = lin(*[(1, K(lin(*[(t, W[ck]) for t, ck in lst]), b, j)) for (b, j), lst in g.items()])
    outer.append((1, K(inner_v, a, i)))
H = lin(*outer); log('H0', len(H))
w = H
for p in range(1, max(p for f, p in need if f == 'H3') + 1):
    w = Z(w)
    if ('H3', p) in need: cores['H3', p] = w
    log('H3', p, len(w))
# scale: native core = 2^(-e/2) * g * int / sqrt(N)
def esc(f, p): return {'S': p, 'Phi': p+1, 'H3': p+3}[f]
def g(f): return F(1, 330) if f == 'H3' else F(1)
# scale: native core = 2^(-e/2) * g * int / sqrt(N)
def esc(f, p): return {'S': p, 'Phi': p+1, 'H3': p+3}[f]
def g(f): return F(1, 330) if f == 'H3' else F(1)
keys = sorted(cores)
ZB = {}
for B in keys:
    ZB[B] = Z(cores[B]); log('Z', B, len(ZB[B]))
gram = {}
for A in keys:
    for B in keys:
        re_, im_ = inner(cores[A], ZB[B]); e = esc(*A) + esc(*B) + 1
        if e % 2: assert re_ == 0, (A, B)
        gram[A, B] = F(0) if e % 2 else F(re_, 2**(e//2)) * g(A[0]) * g(B[0]) / N
herm = all(gram[A, B] == gram[B, A] for A in keys for B in keys)
log('gram done, symmetric', herm)
def sec(r): return (r['width'], r['degree'])
secs = sorted({sec(r) for r in rows})
def rowPair(l, r_):
    tot = F(0)
    for p in rows:
        if sec(p) != l: continue
        for q in rows:
            if sec(q) != r_: continue
            tot += p['c']*q['c'] * F(s)**(p['sP']+q['sP']) * F(u)**(p['uP']+q['uP']) * gram[(p['fam'], p['power']), (q['fam'], q['power'])]
    return tot
rec = json.load(open(f'{root}/replay/reconstruction_13fit_2hold.json'))['records']['y']
recmap = {}
for R in rec:
    a, b = (tuple(int(t) for t in z.split(',')) for z in R['pair'])
    recmap[a, b] = R.get('coefficients', [])
def yPoly(l, r_):
    key = (l, r_) if (l, r_) in recmap else (r_, l)
    tot = F(0)
    for c in recmap[key]:
        assert c['G_power'] == 0
        i, ll, n = c['exponents']; tot += F(c['coefficient']) * F(s)**i * F(u)**ll * F(vv)**n
    return tot
def count_equal(rp):
    return sum(rp(l, r_) == yPoly(l, r_) for l in secs for r_ in secs)
res = []; ok = 0; ratios = set(); nonzero = 0
for l in secs:
    for r_ in secs:
        a, b = rowPair(l, r_), yPoly(l, r_)
        res.append({'l': l, 'r': r_, 'native': str(a), 'frozen': str(b), 'equal': a == b})
        ok += a == b; nonzero += b != 0
        if b != 0: ratios.add(str(a/b))
        elif a != 0: ratios.add('frozen zero, native nonzero')
ctrl = {}
saved = rows[0]['c']
rows[0]['c'] = -saved; ctrl['flip_row1_sign_equal'] = count_equal(rowPair); rows[0]['c'] = saved
gram_true = dict(gram)
for k_ in gram: gram[k_] = gram_true[k_] * 2
ctrl['with_factor_two_equal'] = count_equal(rowPair)
gram = gram_true
summary = {'family': 'y', 'controls': ctrl, 'fixture': d, 's': s, 'u': u, 'v': vv, 'pairs': len(res), 'equal': ok,
           'frozen_nonzero': nonzero, 'ratios': sorted(ratios), 'gram_symmetric': herm, 'seconds': round(time.time()-t0)}
json.dump({'summary': summary, 'pairs': res}, open(out, 'w'), indent=1)
log(json.dumps(summary))
