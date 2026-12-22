"""Exact Gaussian-rational union-by-size certificate for native seed uniqueness, in Lean's packed conventions.
Rows come from Lean's own generator term lists (termsNat), restricted to zero-weight states; colour 0 unused."""
import sys, json, pickle, time, collections, hashlib
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, '/tmp/lm')
from lean_model import LABELS, M, mat_mul, mat_sub, lab
OUT = sys.argv[1]
# ---- generator term lists in Lean order (all 48 labels, or 16 spins for colour) ----
GNAMES = [f'P{i}8' for i in range(8)] + [f'P{i}{j}' for i in range(8) for j in range(i + 1, 8)] + ['C1', 'C2']
def terms_biv(A):
    out = []
    for p in LABELS:
        (q, a), = A[p]  # single partner per row
        c = a * 8 / 4; assert c.denominator == 1
        out.append((p[0], p[1], q[0], q[1], int(c)))
    return out
TN = []
for nm in GNAMES:
    if nm.endswith('8') and len(nm) == 3 and nm[1] != '8':
        TN.append(terms_biv(M(int(nm[1]))))
    elif nm[0] == 'P':
        i, j = int(nm[1]), int(nm[2]); A = mat_sub(mat_mul(M(i), M(j)), mat_mul(M(j), M(i)))
        # single partner (xor permutations commute), possibly zero coefficient
        A1 = {}
        for p in LABELS:
            qs = A[p]
            if not qs:  # zero row: partner = pi_j pi_i p with coefficient 0
                from lean_model import starPartner
                qs = [(starPartner(j, starPartner(i, p)), F(0))]
            assert len(qs) == 1; A1[p] = qs
        TN.append(terms_biv(A1))
    else:
        a, b = (0, 2) if nm == 'C1' else (0, 1)
        TN.append([(lab(al, a)[0], lab(al, a)[1], lab(al, b)[0], lab(al, b)[1], 1) for al in range(16)])
GID = {nm: k for k, nm in enumerate(GNAMES)}
I4 = [(1, 0), (0, 1), (-1, 0), (0, -1)]
def prefmask(m):
    pm = 0; acc = 0
    for j in range(25):
        if acc: pm |= 1 << j
        if j < 24: acc ^= (m >> j) & 1
    return pm
def phase_exp(pm, ip, sp, iq, sq):
    jp, jq = ip + sp, iq + sq
    Pq = ((pm >> jq) & 1) ^ int(ip < jq) ^ int(iq < jq)
    Pp = ((pm >> jp) & 1) ^ int(ip < jp)
    return (sq + sp + 2 * Pq + 2 * Pp) % 4
def gen_row(g, m):
    pm = prefmask(m); out = []
    for ip, sp, iq, sq, c in TN[g]:
        e = phase_exp(pm, ip, sp, iq, sq); out.append((m ^ (1 << ip) ^ (1 << iq), c * I4[e][0], c * I4[e][1]))
    return out
PC = [0, 1, 1, 2, 1, 2, 2, 3]
def pat(s): return sum((4 ** a) * PC[(s >> (3 * a)) & 7] for a in range(8))
if __name__ == '__main__':
    B = np.load('/tmp/lm/Bmap.npy')
    S = pickle.load(open('/tmp/natall/native_system.pkl', 'rb'))
    Z = [int(z) for z in S['Z']]; n = len(Z); idx = {s: k for k, s in enumerate(Z)}
    keys = S['keys']; rows_zi = S['rows_zi']; del S
    eps = {nm: (1 if nm.endswith('8') else -1) for nm in GNAMES if nm[0] == 'P'}; eps['C1'] = -1; eps['C2'] = 1
    sel = [r for r, k in enumerate(keys) if k[0] != 'C0']
    t0 = time.time()
    # exact elimination over Q(i), same order as before
    ONE = (F(1), F(0))
    def gm(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    def gi(a): d = a[0] * a[0] + a[1] * a[1]; return (a[0] / d, -a[1] / d)
    parent = list(range(n)); ratio = [ONE] * n; dead = [False] * n; size = [1] * n
    time_ = [0] * n; rec_row = [None] * n; rec_inv = [None] * n; rec_flip = [0] * n
    def find(j):
        r = ONE
        while parent[j] != j: r = gm(r, ratio[j]); j = parent[j]
        return j, r
    used = set(); changed = True; step = 0
    while changed:
        changed = False
        for ri in sel:
            if ri in used: continue
            e = eps[keys[ri][0]]
            order = []; A = {}
            for j, (a, b) in rows_zi[ri]:
                g, r = find(j)
                if dead[g]: continue
                if g not in A: A[g] = (F(0), F(0)); order.append(g)
                z = gm((F(e * a), F(e * b)), r); A[g] = (A[g][0] + z[0], A[g][1] + z[1])
            live = [g for g in order if A[g] != (0, 0)]
            if len(live) == 1:
                g = live[0]; step += 1; dead[g] = True; time_[g] = step; rec_row[g] = ri; rec_inv[g] = gi(A[g]); used.add(ri); changed = True
            elif len(live) == 2:
                g1, g2 = live; step += 1
                if size[g1] >= size[g2]:
                    iv = gi(A[g2]); parent[g2] = g1; ratio[g2] = gm((-A[g1][0], -A[g1][1]), iv); size[g1] += size[g2]
                    time_[g2] = step; rec_row[g2] = ri; rec_inv[g2] = iv; rec_flip[g2] = 0
                else:
                    iv = gi(A[g1]); parent[g1] = g2; ratio[g1] = gm((-A[g2][0], -A[g2][1]), iv); size[g2] += size[g1]
                    time_[g1] = step; rec_row[g1] = ri; rec_inv[g1] = iv; rec_flip[g1] = 1
                used.add(ri); changed = True
    roots = [j for j in range(n) if parent[j] == j and not dead[j]]
    assert len(roots) == 1; R = roots[0]
    print('exact elimination', step, 'steps, root', R, round(time.time() - t0), 's', flush=True)
    # records with Lean-derived rows
    recs = []; maxcols = 0; badrow = 0
    for j in range(n):
        if time_[j] == 0:
            recs.append(None); continue
        gname, mo = keys[rec_row[j]][0], int(keys[rec_row[j]][1]); g = GID[gname]
        cols = []; lean_merged = collections.OrderedDict()
        for s, re, im in gen_row(g, mo):
            if (re or im) and B[pat(s)]:
                assert s in idx; cols.append(idx[s]); x = lean_merged.get(idx[s], (0, 0)); lean_merged[idx[s]] = (x[0] + re, x[1] + im)
        ref = {k: (eps[gname] * a, eps[gname] * b) for k, (a, b) in rows_zi[rec_row[j]]}
        if {k: v for k, v in lean_merged.items() if v != (0, 0)} != ref: badrow += 1
        maxcols = max(maxcols, len(cols))
        recs.append(dict(time=time_[j], dead=dead[j] and parent[j] == j, parent=parent[j], ratio=ratio[j], g=g, m=mo,
                         cols=cols, inv=rec_inv[j], flip=rec_flip[j]))
    print('records', sum(r is not None for r in recs), 'Lean-row mismatches', badrow, 'max kept terms', maxcols, flush=True)
    def qnorm(z):
        d = 1
        for v in z: d = d * v.denominator // np.gcd(d, v.denominator)
        return (int(z[0] * d), int(z[1] * d), int(d))
    out = {'n': n, 'root': R, 'T': step, 'states': Z, 'gnames': GNAMES, 'terms': TN, 'records': []}
    hmax = 0
    for j, r in enumerate(recs):
        if r is None: out['records'].append(None); continue
        ra = qnorm(r['ratio']) if not r['dead'] else (0, 0, 1); iv = qnorm(r['inv'])
        hmax = max(hmax, *map(abs, ra), *map(abs, iv))
        out['records'].append([r['time'], int(r['dead']), r['parent'], list(ra), r['g'], r['m'], r['cols'], list(iv), r['flip']])
    out['height_max'] = hmax
    raw = json.dumps(out).encode(); open(OUT, 'wb').write(raw)
    print('height max', hmax, 'bytes', len(raw), 'sha256', hashlib.sha256(raw).hexdigest(), round(time.time() - t0), 's')
