"""Emit Lean data modules for the exact native certificate: term lists, record tree, completeness hints."""
import json, sys, hashlib, os
C = json.load(open('/tmp/lm/exact_cert.json'))
OUTD = sys.argv[1]
n, R, T = C['n'], C['root'], C['T']; states = C['states']; recs = C['records']; TN = C['terms']
# Recompute flip in Lean's group order: groups appear in derived-row (generator term) order, not sorted order.
from fractions import Fraction as Fr
sys.path.insert(0, '/tmp/lm')
from gen_exact_cert import gen_row, pat
import numpy as np
Bm = np.load('/tmp/lm/Bmap.npy')
def gmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def find_at(t, j):
    rho = (Fr(1), Fr(0))
    while True:
        r = recs[j]
        if r is None or r[0] == 0 or t <= r[0]: return j, rho, False
        if r[1]: return j, rho, True
        rho = gmul(rho, (Fr(r[3][0], r[3][2]), Fr(r[3][1], r[3][2]))); j = r[2]
nflip = 0
for j, r in enumerate(recs):
    if r is None or r[1]: continue
    kept = [(s_, a, b) for s_, a, b in gen_row(r[4], r[5]) if (a or b) and Bm[pat(s_)]]
    assert len(kept) == len(r[6])
    order = []; A = {}
    for (s_, a, b), c in zip(kept, r[6]):
        assert states[c] == s_
        g, rho, d = find_at(r[0], c)
        if d: continue
        if g not in A: A[g] = (Fr(0), Fr(0)); order.append(g)
        z = gmul((Fr(a), Fr(b)), rho); A[g] = (A[g][0] + z[0], A[g][1] + z[1])
    live = [g for g in order if A[g] != (0, 0)]
    assert len(live) == 2 and j in live and r[2] in live, (j, live)
    newflip = 1 if live[0] == j else 0
    nflip += newflip != r[8]; r[8] = newflip
print('flips recomputed:', nflip)
def enc_s(z, w):
    v = (abs(z) << 1) | (1 if z < 0 else 0); assert v < (1 << w), (z, w); return v
def enc_rec(j):
    r = recs[j]
    if r is None:
        fields = [(0, 17), (0, 1), (0, 17), (0, 24), (0, 24), (0, 8), (0, 6), (0, 24), (0, 6), (0, 24), (0, 24), (0, 8), (0, 1), (states[j], 24)]
        cols = []
    else:
        time, dead, parent, ra, g, m, cols, iv, flip = r
        assert ra[2] >= 1 and iv[2] >= 1
        fields = [(time, 17), (dead, 1), (parent, 17), (enc_s(ra[0], 24), 24), (enc_s(ra[1], 24), 24), (ra[2] - 1, 8),
                  (g, 6), (m, 24), (len(cols), 6), (enc_s(iv[0], 24), 24), (enc_s(iv[1], 24), 24), (iv[2] - 1, 8),
                  (flip, 1), (states[j], 24)]
    x = 0; off = 0
    for v, w in fields:
        assert 0 <= v < (1 << w), (v, w); x |= v << off; off += w
    assert off == 208
    for c in cols:
        assert c < (1 << 17); x |= c << off; off += 17
    return x, off
leaves = []
for L in range(0, n, 16):
    rs = [enc_rec(j) for j in range(L, min(n, L + 16))]
    sl = max(b for _, b in rs); assert sl < 1024
    x = sl
    for k, (v, _) in enumerate(rs): x |= v << (10 + sl * k)
    leaves.append(x)
def tree(lo, hi, chunk):
    if hi - lo == 1: return f'.leaf 0x{leaves[lo]:x}'
    mid = (lo + hi) // 2
    return f'.node {mid - lo} ({tree(lo, mid, chunk)}) ({tree(mid, hi, chunk)})'
# split the tree into subtree defs of 128 leaves for the elaborator
SUB = 128; subs = []
for k in range(0, len(leaves), SUB):
    subs.append((k, min(len(leaves), k + SUB)))
lines = ['import NativeExactChecker', '', '/-! GENERATED DATA (not staged, not qualified). Exact native certificate records, 16 per leaf,',
         'per-leaf slot width in the low 10 bits. Generator: `emit_lean.py` from `exact_cert.json`. -/',
         'set_option autoImplicit false', 'set_option maxRecDepth 100000', '', 'namespace FCP.NativeCertData', 'open FCP.NativeExact', '']
for idx, (a, b) in enumerate(subs):
    lines.append(f'def sub{idx} : ST := {tree(a, b, None)}')
def top(lo, hi):
    if hi - lo == 1: return f'sub{lo}'
    mid = (lo + hi) // 2; nl = sum(subs[k][1] - subs[k][0] for k in range(lo, mid))
    return f'.node {nl} ({top(lo, mid)}) ({top(mid, hi)})'
lines += ['', f'def cert : ST := {top(0, len(subs))}', f'def n : ℕ := {n}', f'def T : ℕ := {T + 1}', f'def r0 : ℕ := {R}', '', 'end FCP.NativeCertData', '']
src = '\n'.join(lines); open(os.path.join(OUTD, 'NativeCertData.lean'), 'w').write(src)
# term lists
tl = ['import NativeCompute', '', '/-! GENERATED DATA. Generator term lists in Lean\'s packed convention (`gen_exact_cert.py`):',
      '0..7 star planes P_i8, 8..35 commutators P_ij (i<j<8, lexicographic), 36 colour (0,2), 37 colour (0,1). -/',
      'set_option autoImplicit false', '', 'namespace FCP.NativeTermData', 'open FCP.NativeCompute', '']
def fast(u):
    ip, sp, iq, sq, c = u
    return ((1 << ip) ^ (1 << iq), ip + sp, ip < ip + sp, iq + sq, (ip < iq + sq) != (iq < iq + sq), sq + sp, c < 0)
B = lambda b: 'true' if b else 'false'
for g, ts in enumerate(TN):
    ts = [u for u in ts if u[4] != 0]; assert all(u[4] in (1, -1) for u in ts)
    body = ', '.join(f'({a}, {b}, {c}, {d}, {e})' for a, b, c, d, e in ts)
    tl.append(f'def tn{g} : List Term := [{body}]')
    fb = ', '.join(f'({f[0]}, {f[1]}, {B(f[2])}, {f[3]}, {B(f[4])}, {f[5]}, {B(f[6])})' for f in map(fast, ts))
    tl.append(f'def fn{g} : List FTerm := [{fb}]')
tl.append('')
tl.append('/-- Reference term lists (unit coefficients). -/')
tl.append('def tn : ℕ → List Term')
for g in range(len(TN)): tl.append(f'  | {g} => tn{g}')
tl.append('  | _ => []')
tl.append('')
tl.append('/-- Fast term lists for the kernel. -/')
tl.append('def fn : ℕ → List FTerm')
for g in range(len(TN)): tl.append(f'  | {g} => fn{g}')
tl.append('  | _ => []')
tl.append('')
tl.append('/-- Generator rows, empty outside the valid generator and state range. -/')
tl.append('def genRow (g m : ℕ) : List (ℕ × FCP.NativeExact.GQ) := if g < 38 ∧ m < 2 ^ 24 then fastRow (fn g) m else []')
tl += ['', 'end FCP.NativeTermData', '']
open(os.path.join(OUTD, 'NativeTermData.lean'), 'w').write('\n'.join(tl))
print('leaves', len(leaves), 'subtrees', len(subs), 'cert data bytes', len(src), 'sha256', hashlib.sha256(src.encode()).hexdigest()[:16],
      'max slot', max(l % 1024 for l in leaves), 'mean slot', sum(l % 1024 for l in leaves) / len(leaves))
