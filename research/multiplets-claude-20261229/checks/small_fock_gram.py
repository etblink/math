"""Exact test of the transverse Gram identity in a 256-dimensional Fock space.

Usage: python3 small_fock_gram.py PATH_TO_SU2RealGammaProbe.lean

Sixteen Majoranas (one colour) act on 2^8 dimensions. The bivectors gamma^i gamma^j, i<j<8, act there through
C(A) = sum A_st theta_s theta_t, theta = Gamma/sqrt2. Their common kernel is computed: it has dimension one. On the vector Z
that spans it the hypotheses of `GramHilbert.gram` hold, so <v_ij,v_kl> = 16 |Z|^2 delta can be tested by direct evaluation.

The vector Z is NOT the original Zp(anchorRay), which lives in 2^24 dimensions with three colours. This is a test of the generic
theorem and of its constant, status C. All arithmetic is over the Gaussian integers; the rank bound is taken modulo a prime.
"""
import hashlib, itertools, json, random, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "multiplets-20261227" / "checks"))
from anchor_chiral_basis import matrices, require
import numpy as np

raw = Path(sys.argv[1]).read_bytes()
g = matrices(raw)                       # pinned source matrices, digest checked by the donor
N = 256
# A vector is an integer array (N,2): real and imaginary part.
def times_i(v): return np.stack([-v[:, 1], v[:, 0]], 1)
idx = np.arange(N)
def Gam(s, v):
    """Jordan-Wigner: Gamma_{2k} = c+c*, Gamma_{2k+1} = i(c-c*)."""
    k, odd = divmod(s, 2)
    par = np.zeros(N, dtype=np.int64)
    for j in range(k): par ^= (idx >> j) & 1
    sg = 1 - 2 * par
    out = np.zeros_like(v)
    if not odd:
        out[idx ^ (1 << k)] = sg[:, None] * v
    else:
        occ = (idx >> k) & 1            # c lowers (occ=1), c* raises (occ=0)
        out[idx ^ (1 << k)] = (sg * np.where(occ == 1, 1, -1))[:, None] * times_i(v)
    return out
def C2(A, v):
    """2 C(A) v = sum A_st Gamma_s Gamma_t v."""
    out = np.zeros_like(v)
    for s, t in zip(*np.nonzero(A)): out += int(A[s, t]) * Gam(s, Gam(t, v))
    return out
def ip(u, v): return (int(np.sum(u[:, 0]*v[:, 0] + u[:, 1]*v[:, 1])), int(np.sum(u[:, 0]*v[:, 1] - u[:, 1]*v[:, 0])))

rng = random.Random(20261229)
u = np.array([[rng.randint(-9, 9), rng.randint(-9, 9)] for _ in range(N)], dtype=np.int64)
for s, t in itertools.product(range(16), repeat=2):
    require(np.array_equal(Gam(s, Gam(t, u)) + Gam(t, Gam(s, u)), (2 if s == t else 0) * u), "CAR")

pairs = list(itertools.combinations(range(8), 2))
A = {(i, j): g[i] @ g[j] for i, j in itertools.permutations(range(8), 2)}

# ---- common kernel, modulo a prime with a square root of -1; rank mod p <= true rank
p = 1000033
while not (p % 4 == 1 and all(p % d for d in range(2, 1001))): p += 1
r = next(x for x in (pow(a, (p - 1)//4, p) for a in range(2, 50)) if x*x % p == p - 1)
piv = {}
basis = np.zeros((N, N, 2), dtype=np.int64)
for k in range(N): basis[k, k, 0] = 1
for ij in pairs:
    M = np.stack([C2(A[ij], basis[k]) for k in range(N)], 1)      # rows x columns x 2
    M = (M[:, :, 0] + r * M[:, :, 1]) % p
    for row in M:
        row = row.copy()
        for c in sorted(piv):
            if row[c]: row = (row - row[c] * piv[c]) % p
        nz = np.nonzero(row)[0]
        if len(nz):
            c = int(nz[0]); row = row * pow(int(row[c]), p - 2, p) % p
            for d in piv:
                if piv[d][c]: piv[d] = (piv[d] - piv[d][c] * row) % p
            piv[c] = row
free = [c for c in range(N) if c not in piv]
require(len(free) == 1, "kernel dimension %d" % len(free))
f = free[0]
sol = {0: (0, 0), 1: (1, 0), p - 1: (-1, 0), r: (0, 1), p - r: (0, -1)}
Z = np.zeros((N, 2), dtype=np.int64); Z[f, 0] = 1
for c, row in piv.items(): Z[c] = sol[int(-row[f]) % p]
for ij in pairs: require(not C2(A[ij], Z).any(), "annihilation")    # exact
nZ = ip(Z, Z)[0]

# ---- Gram matrix; 2 v_ij = C2(Alt(g8,gi,gj)) Z and Alt = g8 gi gj
def alt6(a, b, c): return a@b@c + b@c@a + c@a@b - b@a@c - a@c@b - c@b@a
v2 = {}
for i, j in A:
    T6 = alt6(g[8], g[i], g[j]); require(not (T6 % 6).any(), "Alt integral")
    v2[i, j] = C2(T6 // 6, Z)
count = 0
for i, j in A:
    for k, l in A:
        e = 16 * nZ * ((i == k)*(j == l) - (i == l)*(j == k))
        require(ip(v2[i, j], v2[k, l]) == (4 * e, 0), "Gram"); count += 1

# ---- arbitrary polarizations with Gaussian integer entries
def G(): return [(rng.randint(-3, 3), rng.randint(-3, 3)) for _ in range(8)]
cm = lambda a, b: (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
trials = 0
for _ in range(20):
    z, w = G(), G()
    V = np.zeros((N, 2), dtype=np.int64)
    for i, j in A:
        c = cm(z[i], w[j]); V += c[0]*v2[i, j] + c[1]*times_i(v2[i, j])
    nz, nw = (sum(a*a + b*b for a, b in q) for q in (z, w))
    h = [sum(cm((a[0], -a[1]), b)[k] for a, b in zip(z, w)) for k in (0, 1)]
    require(ip(V, V)[0] == 4 * 16 * nZ * (nz*nw - h[0]**2 - h[1]**2), "contraction"); trials += 1

# ---- controls: each must fail
ctrl = {}
q = ip(v2[0, 1], v2[0, 1])[0]
ctrl["constant 8 rejected"] = q != 4 * 8 * nZ
ctrl["Alt without 1/6 gives a factor 36"] = ip(*(2*[C2(alt6(g[8], g[0], g[1]), Z)]))[0] == 36 * q
W = np.zeros((N, 2), dtype=np.int64); W[0, 0] = 1                  # the Fock vacuum is not killed by the bivectors
ctrl["vacuum not annihilated"] = any(C2(A[ij], W).any() for ij in pairs)
nw = {ij: ip(*(2*[C2(g[8] @ A[ij], W)]))[0] for ij in pairs}
ctrl["identity fails on the vacuum"] = any(x != 4 * 16 for x in nw.values())
require(all(ctrl.values()), "controls")
print(json.dumps({"source sha1 blob": hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest(), "kernel dimension": 1, "norm squared of Z": nZ,
                  "Gram entries checked": count, "constant": q // (4 * nZ), "contractions checked": trials, "controls": ctrl,
                  "norms on the vacuum (sorted, distinct)": sorted({x // 4 for x in nw.values()})}, indent=1))
