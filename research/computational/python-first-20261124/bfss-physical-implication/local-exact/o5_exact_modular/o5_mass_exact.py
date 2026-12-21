"""O5 mass: exact native evaluation at diagonal fixtures by multi-prime modular arithmetic (evidence C).
Same core construction and comparison as ../o5_mass_native_check/o5_mass_native_check.py (rows from the
Lean source, frozen reconstruction, native seed/K/h3tensor), but vectors are held as residues modulo primes
< 2^31 and the integer Gram entries are reconstructed by CRT. Reconstruction certificate: an integer upper
bound beta(v) >= ||v||_2 is propagated through the identical construction (||theta|| = 1 since theta is a
signed permutation of basis states times 1 or i; ||K_ai|| <= 16 by the triangle inequality; ||sum c_j v_j||
<= sum ceil|c_j| beta(v_j); ||seed|| <= 2842 since 2842^2 >= 8072064). Then |Re<A,B>|, |Im<A,B>| <=
beta(A) beta(B) by Cauchy-Schwarz, and the primes are chosen with prod(p) > 2 * max beta(A) beta(B), so the
symmetric CRT representative is the exact integer. No floating point is used anywhere.
Usage: python3 -I o5_mass_exact.py ARCHIVE_ROOT LEAN_ROWS OUT_DIR d0 d1 d2 [d0 d1 d2 ...] [--perturb-seed]"""
import sys, os, json, re, time, itertools, hashlib, math
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
sys.path.insert(0, os.path.join(here, '..', 'o5_mass_native_check'))
from modular import Ctx, primes_below
from ops import load_seed
from h3tensor import ordered
args = [a for a in sys.argv[1:] if not a.startswith('--')]; perturb = '--perturb-seed' in sys.argv
root, leanf, outdir = args[0], args[1], args[2]
fixtures = [tuple(int(t) for t in args[3 + 3*j: 6 + 3*j]) for j in range((len(args) - 3) // 3)]
def blob(path):
    raw = open(path, 'rb').read(); return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
SRC = {'rows_lean': (leanf, '1fb46099600dae2423c837e13acb8faed322f947'),
       'reconstruction': (f'{root}/replay/reconstruction_13fit_2hold.json', 'aef623abeed41d60c3c5ce1462c26a4582364964'),
       'seed': (f'{root}/replay/source_seed_integer.npz', '91c57e1f3f1e856a51bbc11dbb5a01ee9099ecc0'),
       'h3tensor': (os.path.join(here, '..', 'o5_mass_native_check', 'h3tensor.py'), '6f025a08732310e7289b0b27f3060fb20940d882'),
       'ops': (os.path.join(here, '..', 'o5_mass_native_check', 'ops.py'), '4eb2715d6f38e5d2f3f15fc516826202fd09ad36')}
for k, (pth, want) in SRC.items(): assert blob(pth) == want, (k, blob(pth))
SCRIPT_BLOBS = {'o5_mass_exact.py': blob(os.path.abspath(__file__)), 'modular.py': blob(os.path.join(here, 'modular.py'))}
src = open(leanf).read(); body = src[src.index('def rows : List Row :='):]; body = body[:body.index(']')]
rows = [dict(label=int(m[0]), fam=m[1], power=int(m[2]), sP=int(m[3]), uP=int(m[4]), detP=int(m[5]), width=int(m[6]), degree=int(m[8]), c=int(m[9]))
        for m in re.findall(r"⟨(\d+), \.(\w+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (-?\d+)⟩", body)]
assert len(rows) == 52 and all(r['detP'] == 0 for r in rows)
need = sorted({(r['fam'], r['power']) for r in rows})
N = 8072064
seed_dict = load_seed(SRC['seed'][0])
if perturb:
    m0 = min(seed_dict); seed_dict[m0] = (seed_dict[m0][0] + 1, seed_dict[m0][1])   # negative control
assert 2842**2 >= sum(r*r + i*i for r, i in seed_dict.values())
rec = json.load(open(SRC['reconstruction'][0]))['records']['mass']; recmap = {}
for R in rec:
    a, b = (tuple(int(t) for t in z.split(',')) for z in R['pair']); recmap[a, b] = R.get('coefficients', [])
# ---- algebras: bounds (integers) and modular residues ----
def isqrt_ceil(n): r = math.isqrt(n); return r if r * r == n else r + 1
def cabs(c): return abs(c) if not isinstance(c, tuple) else isqrt_ceil(c[0]**2 + c[1]**2)
class BoundAlg:
    def K(s, w, a, i): return 16 * w
    def lin(s, *parts): return sum(cabs(c) * w for c, w in parts if c != 0)
def construct(alg, v, d):
    x = [[d[a] if i == a else 0 for a in range(3)] for i in range(9)]; s_ = sum(t*t for t in d)
    def Z(w): return alg.lin(*[(d[a], alg.K(w, a, a)) for a in range(3) if d[a]])
    cores = {}; w = v; zp = {0: v}
    for p in range(1, max(p for f, p in need if f == 'S') + 1): w = Z(w); zp[p] = w
    for f, p in need:
        if f == 'S': cores[f, p] = zp[p]
    zv = zp[1]
    def D(w, dd, c): return alg.lin((d[dd], alg.K(w, c, dd)), (-d[c], alg.K(w, dd, c)))
    Bzv = alg.lin(*[(1, D(D(zv, dd, c), dd, c)) for dd in range(3) for c in range(dd+1, 3)])
    w = alg.lin((160*s_, zv), (-1, Z(Z(zv))), (-1, Bzv))
    for p in range(1, max(p for f, p in need if f == 'Phi') + 1):
        w = Z(w)
        if ('Phi', p) in need: cores['Phi', p] = w
    T = ordered(x); W = {}; groups = {}
    for ((a, b, c), (i, j, k)), t in T.items():
        assert F(t).denominator == 1
        if (c, k) not in W: W[c, k] = alg.K(v, c, k)
        groups.setdefault((a, i), {}).setdefault((b, j), []).append((int(t), (c, k)))
    outer = []
    for (a, i), g in groups.items():
        inner_v = alg.lin(*[(1, alg.K(alg.lin(*[(t, W[ck]) for t, ck in lst]), b, j)) for (b, j), lst in g.items()])
        outer.append((1, alg.K(inner_v, a, i)))
    w = alg.lin(*outer)
    for p in range(1, max(p for f, p in need if f == 'H3') + 1):
        w = Z(w)
        if ('H3', p) in need: cores['H3', p] = w
    return cores, len(T)
def esc(f, p): return {'S': p, 'Phi': p+1, 'H3': p+3}[f]
def g(f): return F(1, 330) if f == 'H3' else F(1)
def sec(r): return (r['width'], r['degree'])
secs = sorted({sec(r) for r in rows})
os.makedirs(outdir, exist_ok=True)
for d in fixtures:
    t0 = time.time()
    bcores, nT = construct(BoundAlg(), 2842, d)
    keys = sorted(bcores); gram_bound = max(bcores[A] * bcores[B] for A in keys for B in keys)
    nprimes = 1
    while True:
        pr = primes_below(2**31, nprimes); M = math.prod(pr)
        if M > 2 * gram_bound + 2: break
        nprimes += 1
    ctx = Ctx(pr); v = ctx.from_dict(seed_dict)
    cores, _ = construct(ctx, v, d)
    gram, raw = {}, {}
    for A, B in itertools.combinations_with_replacement(keys, 2):
        rr, ii = ctx.inner(cores[A], cores[B]); re_, im_ = ctx.crt(rr), ctx.crt(ii)
        assert abs(re_) <= bcores[A] * bcores[B] and abs(im_) <= bcores[A] * bcores[B]
        e = esc(*A) + esc(*B)
        if e % 2: assert re_ == 0, (A, B)
        val = F(0) if e % 2 else F(re_, 2**(e//2)) * g(A[0]) * g(B[0]) / N
        gram[A, B] = gram[B, A] = val; raw[f'{A[0]}{A[1]}|{B[0]}{B[1]}'] = [str(re_), str(im_)]
    s = sum(t*t for t in d); u = d[0]**2*d[1]**2 + d[0]**2*d[2]**2 + d[1]**2*d[2]**2; vv = (d[0]*d[1]*d[2])**2
    def rowPair(l, r_, gm=gram, rw=rows):
        tot = F(0)
        for p in rw:
            if sec(p) != l: continue
            for q in rw:
                if sec(q) != r_: continue
                tot += p['c']*q['c'] * F(s)**(p['sP']+q['sP']) * F(u)**(p['uP']+q['uP']) * gm[(p['fam'], p['power']), (q['fam'], q['power'])]
        return tot
    def massPoly(l, r_):
        key = (l, r_) if (l, r_) in recmap else (r_, l); tot = F(0)
        for c in recmap[key]:
            assert c['G_power'] == 0
            i, ll, n = c['exponents']; tot += F(c['coefficient']) * F(s)**i * F(u)**ll * F(vv)**n
        return tot
    pairs = []; ok = 0; ratios = set()
    for l in secs:
        for r_ in secs:
            a, b = rowPair(l, r_), massPoly(l, r_); pairs.append({'l': l, 'r': r_, 'native': str(a), 'frozen': str(b), 'equal': a == b}); ok += a == b
            if b != 0: ratios.add(str(a / b))
            elif a != 0: ratios.add('frozen zero, native nonzero')
    ctrl = {}
    rows_flip = [dict(r) for r in rows]; rows_flip[0]['c'] = -rows_flip[0]['c']
    ctrl['flip_row1_sign_equal'] = sum(rowPair(l, r_, rw=rows_flip) == massPoly(l, r_) for l in secs for r_ in secs)
    g330 = {k_: val * 330 ** ((k_[0][0] == 'H3') + (k_[1][0] == 'H3')) for k_, val in gram.items()}
    ctrl['h3_without_1_over_330_equal'] = sum(rowPair(l, r_, gm=g330) == massPoly(l, r_) for l in secs for r_ in secs)
    # insufficient-modulus control: CRT with only the first prime (modulus far below the bound) must change entries
    one = Ctx(pr[:1]); changed = 0
    for A, B in itertools.combinations_with_replacement(keys, 2):
        rr, ii = ctx.inner(cores[A], cores[B])
        if one.crt(rr[:1]) != ctx.crt(rr) or one.crt(ii[:1]) != ctx.crt(ii): changed += 1
    ctrl['crt_single_prime_changed_entries'] = changed
    ctrl['crt_single_prime_entries_total'] = len(list(itertools.combinations_with_replacement(keys, 2)))
    tag = ''.join(map(str, d)) + ('_perturbed' if perturb else '')
    cert = {'fixture': d, 's': s, 'u': u, 'v': vv, 'pairs': len(pairs), 'equal': ok, 'ratios': sorted(ratios), 'controls': ctrl,
            'primes': pr, 'gram_bound_bits': gram_bound.bit_length(), 'modulus_bits': M.bit_length(),
            'core_norm_bounds_bits': {f'{A[0]}{A[1]}': bcores[A].bit_length() for A in keys}, 'h3_tensor_entries': nT,
            'core_supports': {f'{A[0]}{A[1]}': int(len(cores[A][0])) for A in keys}, 'seed_perturbed': perturb,
            'sources': {k_: v_[1] for k_, v_ in SRC.items()}, 'scripts': SCRIPT_BLOBS, 'seconds': round(time.time() - t0)}
    json.dump({'certificate': cert, 'raw_gram_integers': raw, 'core_gram': {f'{A[0]}{A[1]}|{B[0]}{B[1]}': str(val) for (A, B), val in gram.items()}, 'pairs': pairs},
              open(os.path.join(outdir, f'mass_exact_{tag}.json'), 'w'), indent=1)
    print(json.dumps({k_: cert[k_] for k_ in ('fixture', 'equal', 'pairs', 'ratios', 'controls', 'modulus_bits', 'gram_bound_bits', 'seconds')}), flush=True)
