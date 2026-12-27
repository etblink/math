"""D4 and D2 of PROOF_OBLIGATION_ODD: the sign of the combined half-turn on the lowest frozen level. Exact: all numbers are Gaussian integers.

Fermions theta^A_alpha, alpha = 1..16, A in {a, b, c}, stored as m = sqrt2 theta, so m_i m_j + m_j m_i = 2 delta_ij. Colour c is frozen along the axis o.
tau = (rotation by pi in the plane (o,i)) followed by (colour half-turn a -> a, b -> -b, c -> -c), on fermions
    = prod_A prod_pairs (1 + K)/sqrt2  followed by  prod_alpha m^b_alpha m^c_alpha.
"""
import itertools, numpy as np

def octonion_L():
    """left multiplications by e_1..e_7 on the octonions, and 1"""
    T = [(1,2,3),(1,4,5),(1,7,6),(2,4,6),(2,5,7),(3,4,7),(3,6,5)]
    mul = {}
    for i, j, k in T:
        for a, b, c in ((i,j,k),(j,k,i),(k,i,j)): mul[a,b] = (1,c); mul[b,a] = (-1,c)
    L = []
    for i in range(1, 8):
        M = np.zeros((8,8), int)
        for j in range(8):
            s, k = (1,i) if j == 0 else (-1,0) if i == j else mul[i,j]
            M[k,j] = s
        L.append(M)
    return L + [np.eye(8, dtype=int)]

L = octonion_L(); Z = np.zeros((8,8), int); I8 = np.eye(8, dtype=int)
gam = [np.block([[Z, M], [M.T, Z]]) for M in L] + [np.block([[I8, Z], [Z, -I8]])]   # nine real symmetric 16x16
for i, j in itertools.product(range(9), repeat=2):
    assert (gam[i]@gam[j] + gam[j]@gam[i] == 2*(i==j)*np.eye(16, dtype=int)).all()
o, i = 8, 0                                    # frozen axis (gamma_o diagonal) and the second axis of the rotation

class Fock:
    """2n Majoranas on 2^n components, Jordan-Wigner, acting on vectors (last axis)"""
    def __init__(s, n2): s.n = n2//2; s.idx = np.arange(2**s.n)
    def m(s, k, v):
        q, odd = divmod(k, 2); bit = (s.idx >> q) & 1
        par = np.zeros_like(s.idx)
        for r in range(q): par ^= (s.idx >> r) & 1
        sg = 1 - 2*par
        w = np.empty_like(v)
        # X (even k) or Y (odd k) on site q, Z on the sites below
        f = sg*(1 if not odd else 1j*(1 - 2*bit))
        w[..., s.idx ^ (1 << q)] = f*v
        return w

def bilinear(F, G, off, v):
    """(1/4) sum G_{ab} m_a m_b v  for antisymmetric integer G; returned times 4"""
    w = np.zeros_like(v)
    for x, y in zip(*np.nonzero(G)):
        w = w + G[x, y]*F.m(off + x, F.m(off + y, v))
    return w

def rot_pi(F, off, v):
    """prod over the 8 pairs (1 + K), K = +-m_x m_y, for the spinor rotation theta -> gamma_oi theta (or its inverse); unnormalised, factor 2^4"""
    G = gam[o]@gam[i]
    done = set()
    for x in range(16):
        if x in done: continue
        y = int(np.nonzero(G[:, x])[0][0]); done |= {x, y}
        v = v + G[y, x]*F.m(off + y, F.m(off + x, v))   # conjugation sends m_x to +-m_y as gamma_oi does
    return v

# ---- light fermions: 256 states
F = Fock(16); E = np.eye(256, dtype=complex)          # rows are states
rest = [k for k in range(9) if k not in (o, i)]
C = np.zeros((256, 256), complex)
for a, b in itertools.combinations(rest, 2):
    X = bilinear(F, gam[a]@gam[b], 0, E); C += X.conj()@X.T   # sum of squares of 21 generators
ev, U = np.linalg.eigh(C); null = U[:, np.abs(ev) < 1e-6].T
# exact confirmation: rank over a prime field with sqrt(-1)
p = 1000033 if 1000033 % 4 == 1 else 1000037
while not (p % 4 == 1 and all(p % d for d in range(2, int(p**.5) + 1))): p += 1
im = next(pow(g, (p-1)//4, p) for g in range(2, 50) if pow(g, (p-1)//2, p) == p-1)
def rank_mod(M):
    A = (np.rint(M.real).astype(np.int64) + im*np.rint(M.imag).astype(np.int64)) % p; r = 0
    for c in range(A.shape[1]):
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0: continue
        A[[r, r+nz[0]]] = A[[r+nz[0], r]]; A[r] = A[r]*pow(int(A[r, c]), p-2, p) % p
        for t in range(A.shape[0]):
            if t != r and A[t, c]: A[t] = (A[t] - A[t, c]*A[r]) % p
        r += 1
        if r == A.shape[0]: break
    return r
print("light: number of SO(7)-invariant states", len(null), " exact upper bound 256 - rank mod p =", 256 - rank_mod(C))
def half_c(v):
    for al in reversed(range(16)): v = F.m(al, v)
    return v
t = half_c(rot_pi(F, 0, null.astype(complex)))/16
print("light: tau on them (matrix)\n", np.round((null.conj()@t.T).real, 9) + 0.0)
J = bilinear(F, gam[o]@gam[i], 0, null.astype(complex))/8   # J = (1/4) sum theta gamma_oi theta, theta = m/sqrt2
print("light: weights in the plane (o,i)", sorted(float(z) + 0.0 for z in np.round(np.linalg.eigvals(null.conj()@J.T).imag, 6)))
# control: an SO(7)-invariant condition is needed; on the whole of S both signs occur
tS = half_c(rot_pi(F, 0, E))/16
print("light, control: eigenvalues of tau on all 256 states", {complex(np.round(z, 6)): int(n) for z, n in zip(*np.unique(np.round(np.linalg.eigvals(tS), 5) + 0, return_counts=True))})

# ---- heavy fermions: colours a (0..15) and b (16..31), 65536 components
H = Fock(32); rng = np.random.default_rng(1)
for kappa in (1, -1):                                  # both signs of the coupling i theta^a gamma_o theta^b
    v = rng.integers(-1, 2, 65536).astype(complex)
    for al in range(16):                               # project on i m^a m^b = -kappa * (gamma_o)_{alpha alpha}
        s = -kappa*int(gam[o][al, al]); v = v + s*1j*H.m(al, H.m(16 + al, v))
    assert np.abs(v).max() > 0
    w = rot_pi(H, 16, rot_pi(H, 0, v))
    for al in reversed(range(16)): w = H.m(16 + al, w)
    assert (w == np.rint(w)).all() and (v == np.rint(v)).all()   # Gaussian integers
    k = int(np.argmax(np.abs(v))); c = complex(np.rint(w[k]/v[k]/256))
    print("heavy: kappa", kappa, " tau on the lowest state =", c, " exact eigenvector:", bool((w == 256*c*v).all()))
# order of the product: prod m^b m^c = sign * prod m^b * prod m^c
print("sign of reordering", (-1)**(16*15//2))
