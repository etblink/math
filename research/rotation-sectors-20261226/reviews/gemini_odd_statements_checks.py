# The reader's script (section "Computation Run ..." of the report), line breaks and indentation of the PDF restored, comments shortened. No assertion changed.
import numpy as np
def J_mat(a, b):
    M = np.zeros((9, 9), dtype=complex)
    M[b, a] += 1j
    M[a, b] -= 1j
    return M
for a in range(9):
    for b in range(9):
        M = J_mat(a, b)
        assert np.allclose(M, M.conj().T), f"Not Hermitian for ({a},{b})"
e = np.eye(9, dtype=complex)
assert np.allclose(J_mat(8, 7) @ e[8], 1j * e[7])
assert np.allclose(J_mat(8, 7) @ e[7], -1j * e[8])
for k in range(7):
    assert np.allclose(J_mat(8, k) @ e[8], 1j * e[k])
    assert np.allclose(J_mat(8, k) @ e[7], 0)
    assert np.allclose(J_mat(7, k) @ e[8], 0)
    assert np.allclose(J_mat(7, k) @ e[7], 1j * e[k])
for k in range(7):
    Ep = J_mat(8, k) + 1j * J_mat(7, k)
    Em = J_mat(8, k) - 1j * J_mat(7, k)
    H = J_mat(8, 7)
    assert np.allclose(Em, Ep.conj().T)
    assert np.allclose(H @ Ep - Ep @ H, Ep)
    assert np.allclose(H @ Em - Em @ H, -Em)
    assert np.allclose(Ep @ Em - Em @ Ep, 2 * H)
v1 = e[8] + 1j * e[7]
assert np.allclose(J_mat(8, 7) @ v1, 1 * v1)
for k in range(7):
    assert np.allclose(J_mat(8, k) @ v1, (-1j) * (J_mat(7, k) @ v1))
for i in range(7):
    for j in range(7):
        assert np.allclose(J_mat(i, j) @ v1, 0)
def mathlib_inner(x, y):
    return np.vdot(x, y)  # conj(x) . y
rng = np.random.default_rng(42)
phi = rng.normal(size=9) + 1j * rng.normal(size=9)
assert np.allclose(mathlib_inner(J_mat(8, 7) @ phi, v1), 1 * mathlib_inner(phi, v1))
for k in range(7):
    assert np.allclose(mathlib_inner(J_mat(8, k) @ phi, v1), (-1j) * mathlib_inner(J_mat(7, k) @ phi, v1))
    assert np.allclose(mathlib_inner((J_mat(8, k) - 1j * J_mat(7, k)) @ phi, v1), 0)
for i in range(7):
    for j in range(7):
        assert np.allclose(mathlib_inner(J_mat(i, j) @ phi, v1), 0)
Hs = [J_mat(8, 7), J_mat(6, 5), J_mat(4, 3), J_mat(2, 1)]
for a in range(4):
    for b in range(4):
        assert np.allclose(Hs[a] @ Hs[b] - Hs[b] @ Hs[a], 0)
ann_ops = [J_mat(8, k) + 1j * J_mat(7, k) for k in range(7)] + [J_mat(i, j) for i in range(7) for j in range(i+1, 7)]
so9_basis = [J_mat(i, j) for i in range(9) for j in range(i+1, 9)]
rank_ann = np.linalg.matrix_rank(np.array([op.flatten() for op in ann_ops]))
print(f"Dimension of so(9)_C = {len(so9_basis)}, dimension of HW annihilator algebra = {rank_ann} (expected 7 + 21 = 28).")
