"""Exact Python model of Lean's packed-coordinate generator actions, compared with the certificate rows."""
import json, pickle, sys, collections
from fractions import Fraction as F
sys.path.insert(0, '/home/claude/repos/math/research/computational/python-first-20261124/bfss-physical-implication/local-exact/o5_mass_native_check')
from ops import perm, sign
# labels p = (mode i, parity s); spin alpha = 2*(i//3)+s, colour A = i%3
def spin(p): return 2 * (p[0] // 3) + p[1]
def col(p): return p[0] % 3
def lab(alpha, A): return (3 * (alpha // 2) + A, alpha % 2)
LABELS = [(i, s) for i in range(24) for s in range(2)]
def w(p, u):   # Gaussian integer i^s (-1)^popcount(u & (2^(i+s)-1))
    i, s = p; sg = -1 if bin(u & ((1 << (i + s)) - 1)).count('1') & 1 else 1
    return (sg, 0) if s == 0 else (0, sg)
def gmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def pair(p, q, m):  # (theta_p theta_q x)(m) = x(s) * coef
    s = m ^ (1 << p[0]) ^ (1 << q[0])
    return s, gmul(w(q, s), w(p, m ^ (1 << p[0])))
def starSign(i, a): return sign[i][a] * sign[8][perm[i][a]]
def starPartner(i, p): return lab(perm[i][spin(p)], col(p))
# Lean matrices as dict (p) -> list of (q, Fraction)
def M(i): return {p: [(starPartner(i, p), F(starSign(i, spin(p)), 2))] for p in LABELS}
def mat_mul(A, B):
    out = {}
    for p in LABELS:
        acc = collections.defaultdict(F)
        for r, a in A[p]:
            for q, b in B[r]: acc[q] += a * b
        out[p] = [(q, v) for q, v in acc.items() if v]
    return out
def mat_sub(A, B):
    out = {}
    for p in LABELS:
        acc = collections.defaultdict(F)
        for q, a in A[p]: acc[q] += a
        for q, b in B[p]: acc[q] -= b
        out[p] = [(q, v) for q, v in acc.items() if v]
    return out
def bivector_row(A, m):   # packedBivectorAction A x at m: sum_p sum_q A pq/4 theta_p theta_q
    acc = collections.defaultdict(lambda: [F(0), F(0)])
    for p in LABELS:
        for q, a in A[p]:
            s, z = pair(p, q, m); acc[s][0] += a / 4 * z[0]; acc[s][1] += a / 4 * z[1]
    return acc
def colour_row(a, b, m):  # packedColorPlane a b: sum_s theta_(s,a) theta_(s,b)
    acc = collections.defaultdict(lambda: [F(0), F(0)])
    for al in range(16):
        s, z = pair(lab(al, a), lab(al, b), m); acc[s][0] += z[0]; acc[s][1] += z[1]
    return acc
GEN = {}
for i in range(8):
    GEN[f'P{i}8'] = ('biv', M(i))
for i in range(8):
    for j in range(i + 1, 8):
        GEN[f'P{i}{j}'] = ('biv', mat_sub(mat_mul(M(i), M(j)), mat_mul(M(j), M(i))))
GEN['C1'] = ('col', (0, 2)); GEN['C2'] = ('col', (0, 1))
def lean_row(g, m):
    kind, d = GEN[g]
    acc = bivector_row(d, m) if kind == 'biv' else colour_row(d[0], d[1], m)
    return {s: (v[0], v[1]) for s, v in acc.items() if v[0] or v[1]}
if __name__ == '__main__':
    S = pickle.load(open('/tmp/natall/native_system.pkl', 'rb'))
    Z = [int(z) for z in S['Z']]; keys = S['keys']; rows_zi = S['rows_zi']
    kidx = {k: i for i, k in enumerate(keys)}
    cert = json.load(open('/tmp/natall/native_uf_certificate.json'))
    Zset = {m: k for k, m in enumerate(Z)}
    lam = collections.defaultdict(set); bad = 0; dropped_nonzero = 0; N = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 9
    for t, key in enumerate(cert['row_keys'][:N]):
        g, mo = key[0], int(key[1])
        if g == 'C0': continue
        pr = dict(rows_zi[kidx[(g, mo)]])
        lr = lean_row(g, mo)
        inz = {Zset[s]: z for s, z in lr.items() if s in Zset}
        if set(inz) != set(pr): bad += 1; continue
        for k, z in inz.items():
            a, b = pr[k]; zc = complex(float(z[0]), float(z[1])); pc = complex(a, b)
            lam[g].add(complex(round((zc / pc).real, 9), round((zc / pc).imag, 9)))
    print('rows', min(N, len(cert['row_keys'])), 'support mismatches', bad)
    for g in sorted(lam): print(g, sorted(lam[g], key=lambda c: (c.real, c.imag)))
