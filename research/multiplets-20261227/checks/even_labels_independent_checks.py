"""Independent finite checks for the even-label proof in etblink/math.
Reviewed commit ff7a209324ee12a160a5f40f060e2020e478db21.
Run with Python 3, NumPy and SymPy. No network, seed data or checkout needed.

Scope: coefficient identities on the lowest fermion level at coordinate
rank-one points, a reversed-sign control, and harmonic moment algebra.
The passage to general points uses covariance in the analytical argument.
No simulation of the full fermion space or check of operator domains here.
"""
from functools import reduce
import numpy as np
import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# These real Pauli words reproduce the signed permutation rows of
# SU2RealGammaProbe.lean, lines 30-123. Spin and color indices start at zero.
blocks = dict(I=[[1, 0], [0, 1]], J=[[0, 1], [-1, 0]],
              X=[[0, 1], [1, 0]], Z=[[1, 0], [0, -1]])
words = "JIIJ JIJX JXJZ JZJZ JJIZ JJXX JJZX XIII ZIII".split()
g = np.array([reduce(np.kron, [blocks[c] for c in w]) for w in words],
             dtype=np.int64)
assert np.array_equal(g, g.transpose(0, 2, 1))
prod = g[:, None] @ g[None, :]
sym = prod + prod.swapaxes(0, 1)
assert np.array_equal(sym, 2 * np.eye(9, dtype=int)[:, :, None, None]
                      * np.eye(16, dtype=int))
anti = prod - prod.swapaxes(0, 1)
assert (anti % 2 == 0).all()
gamma_two = anti // 2
# Contraction in the derivative-of-potential term of sum Q_beta^2 / 16.
for j in range(9):
    assert np.array_equal(sum(g[i].T @ gamma_two[i, j] for i in range(9)),
                          8 * g[j])
eps = np.zeros((3, 3, 3), dtype=np.int64)
for a in range(3):
    eps[a, (a+1) % 3, (a+2) % 3] = 1
    eps[a, (a+2) % 3, (a+1) % 3] = -1


def differential(p):
    """Compute sqrt(2) dB = i K + P, retaining coefficients of all theta."""
    directions = np.eye(27, dtype=np.int64).reshape(27, 9, 3)
    # At rank one all minors vanish. Hess V is twice the Gram matrix
    # of their first derivatives. At unit radius sqrt(2) Hess G = Hess V.
    minors = [np.cross(directions[:, i], p[j]) + np.cross(p[i], directions[:, j])
              for i in range(9) for j in range(i)]
    jac = np.array(minors).transpose(1, 0, 2).reshape(27, -1)
    hess = 2 * jac @ jac.T
    kin = np.einsum('kiA,iuv->kAuv', hess.reshape(27, 9, 3), g)
    # Differentiate both positions in the original ordered double sum.
    pot = np.einsum('ABC,kiB,jC,ijuv->kAuv', eps, directions, p, gamma_two,
                    optimize=True)
    pot += np.einsum('ABC,iB,kjC,ijuv->kAuv', eps, p, directions, gamma_two,
                     optimize=True)
    return hess, kin, pot


total = normal = flipped = 0
for n in range(9):
    for q in range(3):
        p = np.zeros((9, 3), dtype=np.int64)
        p[n, q] = 1
        hess, K, P = differential(p)
        expected = [2 * int(i != n and a != q) for i in range(9) for a in range(3)]
        assert np.array_equal(hess, np.diag(expected))
        b, c = (q+1) % 3, (q+2) % 3
        assert not K[:, q].any() and not P[:, q].any()
        # The lowest level implies theta_c v = i gamma_n theta_b v.
        for sign in (1, -1):
            real = sign * P[:, b] - K[:, c] @ g[n]
            imag = K[:, b] + sign * P[:, c] @ g[n]
            residual = (real**2 + imag**2).sum(axis=-1)
            if sign == 1:
                assert not residual.any()
            else:
                assert np.array_equal(residual > 0,
                                      np.repeat(np.array(expected)[:, None] > 0, 16, axis=1))
                flipped += np.count_nonzero(residual)
        total += 27 * 16
        normal += 16 * 16
print(f"Zero residual in {total} charge-direction cases, including {normal} normal.")
print(f"Reversed potential: {flipped} nonzero, exactly the normal cases.")

# t = nn^T - I/9, |t|^2 = 8/9, |dt(X)|^2 = 2|X|^2, t:dt(X) = 0.
# For Y=h_l t, D=-Delta-l(l+7), DY=18 Y-2 dt(grad h_l).
# The normalized first and second moments are 18 and 324+9l(l+7).
ell = sp.symbols('ell', integer=True, positive=True)
weights = sp.symbols('lower middle upper')
shifts = [-4*ell-10, 0, 4*ell+18]
moments = [1, 18, 324+9*ell*(ell+7)]
equations = [sum(w*d**r for w, d in zip(weights, shifts))-m
             for r, m in enumerate(moments)]
solution = sp.solve(equations, weights, dict=True)
assert len(solution) == 1
shares = [sp.factor(solution[0][w]) for w in weights]
assert sp.simplify(shares[1]-7*ell*(ell+7)/(4*(2*ell+5)*(2*ell+9))) == 0
assert shares[0].subs(ell, 2) == sp.Rational(1, 44)
print("Shares by increasing degree:", shares)
print("At ell=2:", [w.subs(ell, 2) for w in shares])

