"""Independent finite controls for the D3/D5 handoff. Run with Python 3.10+.
No Lean, dependencies, network access or full Fock matrices. Use python without -O.
Gamma rows extracted from etblink/math 97225e9ad705289b23abcb7dd5c25dcdeaf83309
SU2RealGammaProbe.lean, Git blob b9b8192055c70f0d001d7982669b9823c55562ed.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

PERM = [
    [9,8,11,10,13,12,15,14,1,0,3,2,5,4,7,6],
    [11,10,9,8,15,14,13,12,3,2,1,0,7,6,5,4],
    [14,15,12,13,10,11,8,9,6,7,4,5,2,3,0,1],
    [10,11,8,9,14,15,12,13,2,3,0,1,6,7,4,5],
    [12,13,14,15,8,9,10,11,4,5,6,7,0,1,2,3],
    [15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0],
    [13,12,15,14,9,8,11,10,5,4,7,6,1,0,3,2],
    [8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
]
SIGN = [
    [1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,1],
    [1,1,-1,-1,1,1,-1,-1,-1,-1,1,1,-1,-1,1,1],
    [1,-1,-1,1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1],
    [1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1],
    [1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1],
    [1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1,1,1,1,1],
    [1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1,1,-1,-1],
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    [1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1],
]


def entry(i, j, r, c):
    k = PERM[i][r]
    return SIGN[i][r] * SIGN[j][k] * (PERM[j][k] == c)


def gamma_checks():
    for i, j, r, c in product(range(9), range(9), range(16), range(16)):
        assert entry(i, j, r, c) + entry(j, i, r, c) == 2 * (i == j and r == c)
    for r, c in product(range(16), repeat=2):
        expected = (1 if r < 8 else -1) * (c == (r ^ 8))
        assert entry(8, 7, r, c) == expected
        assert entry(7, 8, r, c) == -expected
    assert 2**(24//2) == 4096
    print("Gamma CAR: 20,736 entries. Ordered planes (8,7) and (7,8): 512 entries.")


def majorana(mode, parity, mask):
    # even = C + A; odd = i(C - A), with i factored out until composition.
    lower = (mask & ((1 << mode) - 1)).bit_count()
    occupied = (mask >> mode) & 1
    return mask ^ (1 << mode), (-1)**(lower + parity * occupied)


def pair_action(mask, bvec, c, p):
    # (b'_p c_p), using integer numerators of b' and factoring out i^2 for p=1.
    k, sc = majorana(c, p, mask)
    for j, v in enumerate(bvec):
        if v:
            l, sj = majorana(j, p, k)
            yield l, sc * sj * v * (-1)**p


def det_minor(R, rows, cols):
    if len(rows) != len(cols):
        return 0
    return sum((-1)**sum(x > y for i, x in enumerate(q) for y in q[i+1:])
               * prod(R[r][s] for r, s in zip(rows, q)) for q in permutations(cols))


def bits(x):
    return [k for k in range(3) if x >> k & 1]


def colour_checks():
    count = 0
    for c, (u, v, d) in product(range(3), [(1,0,1), (0,1,1), (3,4,5),
                                           (-4,3,5), (5,-12,13), (-8,-15,17)]):
        a, b = [k for k in range(3) if k != c]
        assert u*u + v*v == d*d
        n, w = [0]*3, [0]*3
        n[a], n[b] = u, v
        w[a], w[b] = -v, u
        R = [[2*n[i]*n[j] - d*d*(i == j) for j in range(3)] for i in range(3)]
        assert all(sum(R[i][j]*w[j] for j in range(3)) == -d*d*w[i] for i in range(3))
        for x in range(8):
            out = [0]*8
            for k, t in pair_action(x, w, c, 1):
                for y, s in pair_action(k, w, c, 0):
                    out[y] += t*s
            for y in range(8):
                expected = Q(det_minor(R, bits(y), bits(x)), d**(2*x.bit_count()))
                assert Q(out[y], d*d) == expected
                count += 1
            if x == 0:
                assert out[0] == d*d and -out[0] != d*d
    print(f"One spin-pair Fock action vs exterior lift: {count} entries over 18 choices.")
    print("Vacuum sign reversal rejected for all 18 choices.")
    # Spatial half-turn negates longitudinal coordinates. Fixed colour axis a fails.
    def combined(x, y, u, v):
        # (I - 2 n n^T) s, with n = (u,v) / sqrt(u^2+v^2)
        k = Q(2*(u*x + v*y), u*u + v*v)
        return x - k*u, y - k*v

    for x, y in product(range(-4, 5), repeat=2):
        n = (-y, x) if (x, y) != (0, 0) else (1, 0)
        assert combined(x, y, *n) == (x, y)
    assert combined(3, 4, 1, 0) == (-3, 4)
    print("Longitudinal action: 81 adapted axes passed. Fixed axis moves (3,4).")


def cover_checks():
    count = 0
    for m in range(1, 6):
        for vals in product([Q(j, 4) for j in range(5)], repeat=m):
            raw = vals + (prod(1-x for x in vals),)
            sq = sum(x*x for x in raw) / (m+2)
            assert sum(raw) >= 1
            assert Q(1,(m+1)*(m+2)) <= sq <= Q(m+1,m+2)
            assert 1-sq >= Q(1,m+2)
            count += 1
    print(f"Finite cover bounds: {count} rational profiles, 1 to 5 cone cells.")


if __name__ == "__main__":
    gamma_checks()
    colour_checks()
    cover_checks()

