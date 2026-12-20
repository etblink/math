"""O5 v and t check: native-convention exact core vectors vs the frozen v and t records.

(Streaming version: per-B CV and B2 vectors are not retained; optional split over processes.)

Core construction copied verbatim from o5_mass_native_check.py. Native operators in t = sqrt2 theta
Majoranas (ops.theta): Tn_{alpha,(k,D)} = sum_b gamma^k_{alpha b} t^D_b (gamma^k from ops.perm/sign),
B_alpha = sum (1/2) f_ABC gammaTwo^{ij}_{alpha b} x_iB x_jC theta^A_b = (1/2) sum eps_ABC gammaTwo x x t^A_b,
A_de = sum_alpha Tn_{alpha d} Tn_{alpha e}, B2_e = sum_{d != e} x_d A_de, CV = i sum_d x_d sum_alpha Tn_{alpha d} B_alpha
(the weighted charge identity with W = s, FINAL_ANALYTICAL_AUDIT section 3). Frozen conventions:
v = Re<P, CV P'>/sqrt2 (scalar), t_ab = 1/2 sum_i x_ia Re<P, B2_(i,b) P'> (matrix, G powers 0..2).
At a diagonal fixture x_ia = d_a delta_ia.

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
import pickle, os, hashlib
_cache = out.rsplit('/', 1)[0] + f'/cores_{d[0]}{d[1]}{d[2]}.pkl'
if os.path.exists(_cache):
    cores = pickle.load(open(_cache, 'rb')); log('cores loaded from cache', _cache)
else:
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
    pickle.dump(cores, open(_cache, 'wb')); log('cores cached', _cache)
# scale: native core = 2^(-e/2) * g * int / sqrt(N)
def esc(f, p): return {'S': p, 'Phi': p+1, 'H3': p+3}[f]
def g(f): return F(1, 330) if f == 'H3' else F(1)

def esc(f, p): return {'S': p, 'Phi': p+1, 'H3': p+3}[f]
def g(f): return F(1, 330) if f == 'H3' else F(1)
gam = [[[0]*16 for _ in range(16)] for _ in range(9)]
from ops import perm, sign, theta, acc, clean
for i in range(9):
    for b in range(16): gam[i][b][perm[i][b]] = sign[i][b]
def mm(A, B): return [[sum(A[r][k]*B[k][c] for k in range(16)) for c in range(16)] for r in range(16)]
g4 = {(i, j): [[mm(gam[i], gam[j])[r][c] - mm(gam[j], gam[i])[r][c] for c in range(16)] for r in range(16)]
      for i in range(3) for j in range(3)}   # 2 * gammaTwo
def eps(a, b, c): return {(0,1,2):1,(1,2,0):1,(2,0,1):1,(0,2,1):-1,(2,1,0):-1,(1,0,2):-1}.get((a,b,c),0)
def Tn(w, al, k, D):
    o = {}
    for b in range(16):
        if gam[k][al][b]: acc(o, theta(w, D, b), gam[k][al][b])
    return clean(o)
def B4(w, al):   # 4 * B_alpha at the diagonal fixture: sum eps_ABC (2 gammaTwo^{BC})_{alpha b} d_B d_C t^A_b
    o = {}
    for B_ in range(3):
        for C_ in range(3):
            if B_ == C_ or not (d[B_] and d[C_]): continue
            A_ = 3 - B_ - C_
            for b in range(16):
                c = eps(A_, B_, C_) * g4[B_, C_][al][b] * d[B_] * d[C_]
                if c: acc(o, theta(w, A_, b), c)
    return clean(o)
def CV4(w):   # 4 * CV
    o = {}
    for al in range(16):
        bw = B4(w, al)
        if not bw: continue
        for k in range(3):
            if d[k]: acc(o, Tn(bw, al, k, k), d[k], 1)
    return clean(o)
def B2(w, e):  # B2_e = sum_{d != e} x_d A_de, d = (k,k)
    o = {}
    for k in range(3):
        if not d[k] or (k, k) == e: continue
        for al in range(16):
            acc(o, Tn(Tn(w, al, e[0], e[1]), al, k, k), d[k])
    return clean(o)
keys = sorted(cores)
# Streaming over B (no per-B vectors are kept), optionally split across processes:
#   ... OUT part I M   -> handles keys[I::M], writes OUT.part_I (pickle of vg, tg)
#   ... OUT combine P1 P2 ...  -> merges parts and evaluates
import pickle
mode = sys.argv[7] if len(sys.argv) > 7 else 'all'
vg = {}; tg = {}
def do_B(B):
    cvB = CV4(cores[B]); log('CV', B, len(cvB))
    b2 = {(a, b): B2(cores[B], (a, b)) for a in range(3) if d[a] for b in range(3)}
    log('B2', B)
    for A in keys:
        e = esc(*A) + esc(*B)
        re_, _ = inner(cores[A], cvB)
        if (e + 1) % 2: vg[A, B] = ('nonzero' if re_ else 0)
        else: vg[A, B] = F(re_, 4 * 2**((e + 1)//2)) * g(A[0]) * g(B[0]) / N
        for a in range(3):
            for b in range(3):
                if d[a]:
                    re2, _ = inner(cores[A], b2[a, b])
                    if e % 2: tg[A, B, a, b] = ('nonzero' if re2 else 0)
                    else: tg[A, B, a, b] = F(1, 2) * d[a] * F(re2, 2**(e//2)) * g(A[0]) * g(B[0]) / N
                else: tg[A, B, a, b] = 0
if mode == 'part':
    I, M = int(sys.argv[8]), int(sys.argv[9])
    mine = keys[I::M]
    for B in mine:
        do_B(B); pickle.dump((vg, tg), open(f'{out}.part_{I}', 'wb'))
    rec = {'fixture': d, 'shard': I, 'shards': M, 'B_keys': [list(B) for B in mine],
           'n_entries_v': len(vg), 'n_entries_t': len(tg),
           'pickle_sha256': hashlib.sha256(open(f'{out}.part_{I}', 'rb').read()).hexdigest(),
           'seconds': round(time.time() - t0)}
    json.dump(rec, open(f'{out}.part_{I}.receipt.json', 'w'), indent=1)
    log('part done', I, M, json.dumps(rec)); sys.exit(0)
elif mode == 'combine':
    seen = []
    for f in sys.argv[8:]:
        v_, t_ = pickle.load(open(f, 'rb'))
        Bs = sorted({k[1] for k in v_})
        assert all(len([k for k in v_ if k[1] == B]) == len(keys) for B in Bs), 'incomplete B column'
        assert not (set(Bs) & set(seen)), ('duplicated B across shards', set(Bs) & set(seen))
        seen += Bs; vg.update(v_); tg.update(t_)
    assert sorted(seen) == keys, ('coverage', sorted(set(keys) - set(seen)))
    assert len(vg) == len(keys)**2 and len(tg) == 9 * len(keys)**2, (len(vg), len(tg))
    log('combine: complete, nonduplicated coverage of', len(keys), 'B keys')
else:
    for B in keys: do_B(B)
bad = [k for k, x in list(vg.items()) + list(tg.items()) if x == 'nonzero']
log('parity violations', len(bad))
vg = {k: (x if x != 'nonzero' else F(0)) for k, x in vg.items()}
tg = {k: (x if x != 'nonzero' else F(0)) for k, x in tg.items()}
def sec(r): return (r['width'], r['degree'])
secs = sorted({sec(r) for r in rows})
def pairsum(l, r_, val):
    tot = F(0)
    for p in rows:
        if sec(p) != l: continue
        for q in rows:
            if sec(q) != r_: continue
            tot += p['c']*q['c'] * F(s)**(p['sP']+q['sP']) * F(u)**(p['uP']+q['uP']) * val((p['fam'], p['power']), (q['fam'], q['power']))
    return tot
recs = json.load(open(f'{root}/replay/reconstruction_13fit_2hold.json'))['records']
def recmap(fam):
    M = {}
    for R in recs[fam]:
        a, b = (tuple(int(t) for t in z.split(',')) for z in R['pair']); M[a, b] = R.get('coefficients', [])
    return M
vR, tR = recmap('v'), recmap('t')
Gd = [[F(d[a]**2) if a == b else F(0) for b in range(3)] for a in range(3)]
def Gp(p, j, k):
    M = [[F(int(a == b)) for b in range(3)] for a in range(3)]
    for _ in range(p): M = [[sum(M[a][c]*Gd[c][b] for c in range(3)) for b in range(3)] for a in range(3)]
    return M[j][k]
def polyval(cs, j=None, k=None):
    tot = F(0)
    for c in cs:
        i, l, n = c['exponents']; base = F(c['coefficient']) * F(s)**i * F(u)**l * F(vv)**n
        tot += base * (Gp(c['G_power'], j, k) if j is not None else 1)
    return tot
res = {'fixture': d, 's': s, 'u': u, 'v': vv, 'parity_violations': len(bad), 'v_equal': 0, 'v_nonzero': 0,
       'v_ratios': set(), 't_sym_equal': 0, 't_full_equal': 0, 'pairs': 0}
detail = []
for l in secs:
    for r_ in secs:
        res['pairs'] += 1
        vn = pairsum(l, r_, lambda A, B: vg[A, B])
        key = (l, r_) if (l, r_) in vR else (r_, l)
        vf = polyval(vR[key])
        res['v_equal'] += vn == vf; res['v_nonzero'] += vf != 0
        if vf: res['v_ratios'].add(str(vn / vf))
        elif vn: res['v_ratios'].add('frozen zero, native nonzero')
        tn = [[pairsum(l, r_, lambda A, B, a=a, b=b: tg[A, B, a, b]) for b in range(3)] for a in range(3)]
        tf = [[polyval(tR[l, r_], a, b) for b in range(3)] for a in range(3)]
        sym = all((tn[a][b] + tn[b][a]) / 2 == (tf[a][b] + tf[b][a]) / 2 for a in range(3) for b in range(3))
        full = all(tn[a][b] == tf[a][b] for a in range(3) for b in range(3))
        res['t_sym_equal'] += sym; res['t_full_equal'] += full
        detail.append({'l': l, 'r': r_, 'v_native': str(vn), 'v_frozen': str(vf), 't_sym_ok': sym, 't_full_ok': full,
                       't_native_diag': [str(tn[a][a]) for a in range(3)], 't_frozen_diag': [str(tf[a][a]) for a in range(3)]})
res['v_ratios'] = sorted(res['v_ratios']); res['seconds'] = round(time.time() - t0)
json.dump({'summary': res, 'pairs': detail}, open(out, 'w'), indent=1)
log(json.dumps(res))
