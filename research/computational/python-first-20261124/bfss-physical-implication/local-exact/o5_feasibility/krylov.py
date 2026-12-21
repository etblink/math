"""Float estimate (evidence C, not a certificate) of the dimension of the smallest subspace
containing the seed and invariant under K_{a,i}, a,i < 3 (all operators the diagonal-fixture cores
use), and of the Krylov span of Z = sum_a d_a K_aa at one generic fixture. Sparse vectors over
an explicit mask index; aborts if the support or dimension exceeds the caps."""
import sys, numpy as np, resource
sys.path.insert(0, sys.argv[1])
from ops import perm, sign, load_seed
CAPDIM, CAPSUP = int(sys.argv[3]), 3_000_000
seed = load_seed(sys.argv[2])
idx = {}; masks = []
def ix(ms):
    out = np.empty(len(ms), dtype=np.int64)
    for j, m in enumerate(ms.tolist()):
        if m not in idx: idx[m] = len(masks); masks.append(m)
        out[j] = idx[m]
    return out
def theta(m, c, a, b):
    k = 3 * (b // 2) + a; odd = b % 2; mask = (1 << (k + odd)) - 1
    par = np.zeros(len(m), dtype=np.int64); t = m & mask
    while t.any(): par ^= t & 1; t >>= 1
    s = 1 - 2 * par
    return m ^ (1 << k), (1j * s * c) if odd else (s * c)
def K(vec, a, i):   # vec: (masks array, coeffs array)
    m0, c0 = vec; Ms, Cs = [], []
    for b in range(16):
        m1, c1 = theta(m0, c0, (a + 2) % 3, perm[i][b])
        m2, c2 = theta(m1, c1, (a + 1) % 3, b)
        Ms.append(m2); Cs.append(1j * sign[i][b] * c2)
    M = np.concatenate(Ms); C = np.concatenate(Cs)
    u, inv = np.unique(M, return_inverse=True); acc = np.zeros(len(u), complex); np.add.at(acc, inv, C)
    keep = np.abs(acc) > 1e-9 * max(1, np.abs(acc).max())
    return u[keep], acc[keep]
def dense(vec, n): x = np.zeros(n, complex); x[ix(vec[0])] = vec[1]; return x
mode = sys.argv[4]
s0 = (np.array(sorted(seed), dtype=np.int64), np.array([complex(*seed[m]) for m in sorted(seed)]))
ops = [(a, i) for a in range(3) for i in range(3)] if mode == 'alg' else 'Z'
basis = []; frontier = [s0]; Q = []   # Q: orthonormal dense columns over a growing index
def add(vec):
    if len(idx) + len(vec[0]) > CAPSUP: raise SystemExit(f"support cap; dim so far {len(Q)}")
    ix(vec[0]); n = len(masks); x = dense(vec, n)
    for q in Q:
        q2 = np.zeros(n, complex); q2[:len(q)] = q; x -= np.vdot(q2, x) * q2
    for q in Q:
        q2 = np.zeros(n, complex); q2[:len(q)] = q; x -= np.vdot(q2, x) * q2
    nr = np.linalg.norm(x)
    if nr > 1e-7 * np.linalg.norm(dense(vec, n)): Q.append(x / nr); return True
    return False
d = (1.0, 2.0, 3.0)
add(s0)
while frontier:
    new = []
    for vec in frontier:
        outs = [K(vec, a, i) for a, i in ops] if mode == 'alg' else \
            [(lambda ps: (np.unique(np.concatenate([p[0] for p in ps]), return_inverse=True), ps))(
                [K(vec, a, a) for a in range(3)])]
        if mode != 'alg':
            (u, inv), ps = outs[0]; C = np.concatenate([d[a] * ps[a][1] for a in range(3)])
            acc = np.zeros(len(u), complex); np.add.at(acc, inv, C); outs = [(u, acc)]
        for o in outs:
            if add(o): new.append(o)
            if len(Q) >= CAPDIM: raise SystemExit(f"dim cap {CAPDIM} reached; support {len(masks)}")
    frontier = new
    print("dim", len(Q), "support", len(masks), "rssMB", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024, flush=True)
print("FINAL dim", len(Q), "support", len(masks))
