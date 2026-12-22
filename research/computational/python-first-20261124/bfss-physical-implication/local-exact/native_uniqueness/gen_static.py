"""Build the static time-stamped certificate (NativeStaticChecker.lean) from the sequential union-find certificate,
check its semantics independently in Python, and write Lean modules.
Usage: gen_static.py UF_CERT_JSON OUT_DIR SEGMENT_SIZE
Writes OUT_DIR/SeedStaticData.lean (the tree `cert`), OUT_DIR/SeedStaticSeg{k}.lean (one checkRange theorem each),
OUT_DIR/SeedStaticLine.lean (gluing), and OUT_DIR/static_manifest.json."""
import json, sys, os, hashlib
C = json.load(open(sys.argv[1])); OUT = sys.argv[2]; SEG = int(sys.argv[3]); os.makedirs(OUT, exist_ok=True)
P, n, R0, rows, steps = C['P'], C['n'], C['root'], C['rows'], C['steps']
# replay to obtain the static records
par, rat, dead = {}, {}, set(); rec = {}
def fd(j):
    r = 1
    while j in par: r = r * rat[j] % P; j = par[j]
    return j, r
for t, (row, (inv, flip)) in enumerate(zip(rows, steps), start=1):
    order, A = [], {}
    for j, a in row:
        g, r = fd(j)
        if g in dead: continue
        if g not in A: A[g] = 0; order.append(g)
        A[g] = (A[g] + a * r) % P
    live = [g for g in order if A[g]]
    if len(live) == 1:
        g = live[0]; assert A[g] * inv % P == 1; dead.add(g); rec[g] = (t, 1, 0, 0, row, inv, flip)
    else:
        g1, g2 = live
        if flip: tgt, pa, ra, ok = g1, g2, (P - 1) * A[g2] % P * inv % P, A[g1] * inv % P == 1
        else: tgt, pa, ra, ok = g2, g1, (P - 1) * A[g1] % P * inv % P, A[g2] * inv % P == 1
        assert ok and tgt not in rec; par[tgt] = pa; rat[tgt] = ra; rec[tgt] = (t, 0, pa, ra, row, inv, flip)
T = len(steps) + 1
# independent check of the static semantics (mirrors checkEntry / finalEntry)
def recAt(j): return rec.get(j, (0, 0, 0, 0, [], 0, 0)) if j < n else (0, 0, 0, 0, [], 0, 0)
def find_at(t, j, fuel=40):
    if fuel == 0: return j, 1, False
    tau, dd, p, r = recAt(j)[:4]
    if tau == 0 or t <= tau: return j, 1, False
    if dd: return j, 1, True
    g, rho, d = find_at(t, p, fuel - 1); return g, r * rho % P, d
def checkEntry(j):
    tau, dd, p, r, row, inv, fl = recAt(j)
    if tau == 0: return True
    acc = []
    for k, a in row:
        g, rho, d = find_at(tau, k)
        if d: continue
        for i, (h, b) in enumerate(acc):
            if h == g: acc[i] = (h, (a * rho + b) % P); break
        else: acc.append((g, a * rho % P))
    live = [x for x in acc if x[1] != 0]
    if len(live) == 1: g, a = live[0]; return g == j and dd == 1 and a * inv % P == 1
    if len(live) == 2:
        (g1, a1), (g2, a2) = live
        if fl: return g1 == j and dd == 0 and p == g2 and r == (P - 1) * a2 % P * inv % P and a1 * inv % P == 1
        return g2 == j and dd == 0 and p == g1 and r == (P - 1) * a1 % P * inv % P and a2 * inv % P == 1
    return False
def finalEntry(j): g, _, d = find_at(T, j); return d or g == R0
bad = [j for j in range(n) if not (checkEntry(j) and finalEntry(j))]
assert not bad, bad[:5]
# encode
def enc(j):
    tau, dd, p, r, row, inv, fl = recAt(j); assert len(row) < 16
    v = tau | (dd << 17) | (p << 18) | (r << 35) | (inv << 66) | (fl << 97) | (len(row) << 98); off = 102
    for k, a in row: v |= (k | (a << 17)) << off; off += 48
    return v, off
leaves = []; W = 486
for L0 in range(0, n, 16):
    x = 0
    for j in range(L0, min(L0 + 16, n)):
        v, w = enc(j); assert w <= W; x |= v << (W * (j - L0))
    leaves.append(x)
def tree(lo, hi):
    if hi - lo == 1: return f'(.leaf 0x{leaves[lo]:x})'
    mid = (lo + hi) // 2; return f'(.node {mid - lo} {tree(lo, mid)} {tree(mid, hi)})'
# subtrees of 128 leaves as separate definitions, assembled into a balanced top tree
SUB = 128; subs = []
D = ['import NativeStaticChecker', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '', 'namespace FCP.SeedStaticData', 'open FCP.SeedStatic', '']
for s0 in range(0, len(leaves), SUB):
    nm = f's{s0 // SUB}'; subs.append((nm, min(SUB, len(leaves) - s0)))
    D += [f'def {nm} : ST := {tree(s0, min(s0 + SUB, len(leaves)))}', '']
def top(lo, hi):
    if hi - lo == 1: return subs[lo][0]
    mid = (lo + hi) // 2; k = sum(c for _, c in subs[lo:mid]); return f'(.node {k} {top(lo, mid)} {top(mid, hi)})'
D += [f'def cert : ST := {top(0, len(subs))}', '', f'abbrev n : ℕ := {n}', f'abbrev T : ℕ := {T}', f'abbrev r0 : ℕ := {R0}', '', 'end FCP.SeedStaticData', '']
open(os.path.join(OUT, 'SeedStaticData.lean'), 'w').write('\n'.join(D))
segs = []
for k, a in enumerate(range(0, n, SEG)):
    ln = min(SEG, n - a); segs.append((a, ln))
    S = ['import SeedStaticData', '', 'set_option autoImplicit false', '', f'namespace FCP.SeedStaticSeg{k}', 'open FCP.SeedStatic FCP.SeedStaticData', '',
         f'theorem seg : checkRange cert n T r0 {a} {ln} = true := by decide +kernel', '', '#print axioms seg', '', f'end FCP.SeedStaticSeg{k}', '']
    open(os.path.join(OUT, f'SeedStaticSeg{k}.lean'), 'w').write('\n'.join(S))
G = [f'import SeedStaticSeg{k}' for k in range(len(segs))] + ['', 'set_option autoImplicit false', '', 'namespace FCP.SeedStaticLine',
     'open FCP.SeedStatic FCP.SeedStaticData', '',
     'theorem all_checks : ∀ j < n, checkEntry cert n j = true ∧ finalEntry cert n T r0 j = true := by',
     '  intro j hj']
for k, (a, ln) in enumerate(segs):
    kw = 'if' if k == 0 else 'else if'
    G += [f'  by_cases h{k} : j < {a + ln}', f'  · exact checkRange_spec cert n T r0 {a} {ln} FCP.SeedStaticSeg{k}.seg j (by omega) (by omega)'] if k < len(segs) - 1 else \
         [f'  exact checkRange_spec cert n T r0 {a} {ln} FCP.SeedStaticSeg{k}.seg j (by omega) (by omega)']
G += ['', '/-- Every `ZMod P` solution of the certified rows lies on the line through unknown `r0`. -/',
      'theorem native_line (c : ℕ → R)',
      '    (hrows : ∀ j < n, (recAt cert n j).time ≠ 0 → dotN c (recAt cert n j).row = 0) :',
      '    ∀ j < n, c j = 0 ∨ c j = ((find_at 40 cert n T j).2.1 : R) * c r0 :=',
      '  line_of_checks c cert n T r0 all_checks hrows', '', '#print axioms all_checks', '#print axioms native_line', '', 'end FCP.SeedStaticLine', '']
open(os.path.join(OUT, 'SeedStaticLine.lean'), 'w').write('\n'.join(G))
man = {'n': n, 'T': T, 'root': R0, 'records': len(rec), 'leaves': len(leaves), 'segments': segs, 'python_static_check': 'all checkEntry and finalEntry true',
       'sha256': {f: hashlib.sha256(open(os.path.join(OUT, f), 'rb').read()).hexdigest() for f in sorted(os.listdir(OUT)) if f.startswith('SeedStatic') and f.endswith('.lean')}}
json.dump(man, open(os.path.join(OUT, 'static_manifest.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in man.items() if k != 'sha256'}))
