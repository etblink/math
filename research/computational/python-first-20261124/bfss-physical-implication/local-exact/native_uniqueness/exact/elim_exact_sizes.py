"""Union-by-size elimination over Q(i) exactly (no C0), measuring ratio sizes."""
import pickle, time, collections
from fractions import Fraction as F
S = pickle.load(open('/tmp/natall/native_system.pkl', 'rb'))
n = len(S['Z']); keys = S['keys']; rows = S['rows_zi']
sel = [i for i, k in enumerate(keys) if k[0] != 'C0']
class G:
    __slots__ = ('re', 'im')
    def __init__(s, re, im): s.re = re; s.im = im
    def __add__(s, o): return G(s.re + o.re, s.im + o.im)
    def __mul__(s, o): return G(s.re * o.re - s.im * o.im, s.re * o.im + s.im * o.re)
    def inv(s):
        d = s.re * s.re + s.im * s.im; return G(s.re / d, -s.im / d)
    def __neg__(s): return G(-s.re, -s.im)
    def nz(s): return s.re != 0 or s.im != 0
ONE = G(F(1), F(0))
parent = list(range(n)); ratio = [ONE] * n; dead = [False] * n; size = [1] * n
def find(j):
    r = ONE
    while parent[j] != j: r = r * ratio[j]; j = parent[j]
    return j, r
used = set(); changed = True; t0 = time.time(); steps = 0
while changed:
    changed = False
    for ri in sel:
        if ri in used: continue
        order = []; A = {}
        for j, (a, b) in rows[ri]:
            g, r = find(j)
            if dead[g]: continue
            if g not in A: A[g] = G(F(0), F(0)); order.append(g)
            A[g] = A[g] + G(F(a), F(b)) * r
        live = [g for g in order if A[g].nz()]
        if len(live) == 1: dead[live[0]] = True; used.add(ri); changed = True; steps += 1
        elif len(live) == 2:
            g1, g2 = live
            if size[g1] >= size[g2]: parent[g2] = g1; ratio[g2] = -(A[g1] * A[g2].inv()); size[g1] += size[g2]
            else: parent[g1] = g2; ratio[g1] = -(A[g2] * A[g1].inv()); size[g2] += size[g1]
            used.add(ri); changed = True; steps += 1
live = [g for g in {find(j)[0] for j in range(n)} if not dead[g]]
def ht(x): return max(abs(x.re.numerator), x.re.denominator, abs(x.im.numerator), x.im.denominator)
hs = [ht(ratio[j]) for j in range(n) if parent[j] != j]
fr = [find(j)[1] for j in range(n)]
hf = [ht(r) for r in fr]
dens = collections.Counter(max(r.re.denominator, r.im.denominator) for r in fr)
print('steps', steps, 'live', len(live), 'secs', round(time.time() - t0))
print('link ratio height max', max(hs), 'final ratio height max', max(hf), 'denominators', sorted(dens.items())[:20])
