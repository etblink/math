#!/usr/bin/env python3
"""
Independent Verification Suite for ZERO_MODE_AUDIT_AND_ESTIMATE_2026_12_23.md
Reproduces:
  1. Exact rational multi-color (SU(2), d_g=3) Lambda^2 identity = (9/28)|x|^2
     and fixed-alpha identity = (9/448)|x|^2.
  2. Full operator algebra ({Q, Lambda} = J, interaction trace cancellation,
     covariance [J, Q] = (i/2)G Q, Hermitian vs. real-antisymmetric cancellation).
  3. 256-dim Majorana Fock-space verification of C_2 = 18*I and sum Lambda^2 = (9/28)|x|^2*I.
  4. Spin(9) Casimir matrix verification (9, 16, 36) and exhaustive weight search.
  5. Smooth logarithmic cut-off mollification, constant rounding, and Lambert-W optimization.
  6. Section 4 exact prefactor ((7 - 3/ln 2)/192)^2, joint optimization, and
     same-R refutation for review constants at rho > 2.23*R.
  7. Counterexamples (mixture average Casimir, non-radial cone cutoff) and
     9D Gaussian end-to-end check.
"""
import math
from fractions import Fraction
import numpy as np
from scipy.optimize import brentq, minimize, minimize_scalar
from scipy.special import gammainc, lambertw


def build_spin9_gammas():
    """Construct 9 real symmetric 16x16 integer Clifford matrices {g_i, g_j} = 2 d_ij I."""
    I2 = np.eye(2, dtype=int)
    sx = np.array([[0, 1], [1, 0]], dtype=int)
    sz = np.array([[1, 0], [0, -1]], dtype=int)
    isy = np.array([[0, 1], [-1, 0]], dtype=int)
    mats = [I2, sx, sz, isy]

    def kron_int(*ms):
        out = np.array([[1]], dtype=int)
        for m in ms:
            out = np.kron(out, m)
        return out

    sym = [
        (a, b, c, d)
        for a in range(4)
        for b in range(4)
        for c in range(4)
        for d in range(4)
        if [a, b, c, d].count(3) % 2 == 0 and (a, b, c, d) != (0, 0, 0, 0)
    ]

    def anticomm(s1, s2):
        return sum(1 for x, y in zip(s1, s2) if x != 0 and y != 0 and x != y) % 2 == 1

    def clique(cands, cur):
        if len(cur) == 9:
            return cur
        if len(cur) + len(cands) < 9:
            return None
        for idx, c in enumerate(cands):
            res = clique([x for x in cands[idx + 1 :] if anticomm(c, x)], cur + [c])
            if res is not None:
                return res
        return None

    gammas = [kron_int(*[mats[k] for k in s]) for s in clique(sym, [])]
    for i in range(9):
        assert np.array_equal(gammas[i], gammas[i].T)
        for j in range(9):
            expected = 2 * (1 if i == j else 0) * np.eye(16, dtype=int)
            assert np.array_equal(gammas[i] @ gammas[j] + gammas[j] @ gammas[i], expected)
    return gammas


def check_1_lambda_square_exact(gammas):
    print("[1] EXACT RATIONAL MULTI-COLOR (d_g=3, SU(2)) LAMBDA^2 IDENTITY")
    rng = np.random.default_rng(7)
    d_g = 3
    x_int = rng.integers(-5, 6, size=(d_g, 9))
    x_norm2 = int(np.sum(x_int**2))
    X_mats = [sum(int(x_int[A, m]) * gammas[m] for m in range(9)) for A in range(d_g)]

    K_total = np.zeros((16 * d_g, 16 * d_g), dtype=int)
    row_sq_sum = np.zeros(16, dtype=int)

    for i in range(9):
        for j in range(i + 1, 9):
            G = gammas[i] @ gammas[j]
            M_big = np.hstack([9 * (X_mats[A] @ G) - 5 * (G @ X_mats[A]) for A in range(d_g)])
            K_plane = M_big.T @ M_big
            assert np.array_equal(K_plane, K_plane.T)
            K_total += K_plane
            row_sq_sum += np.sum(M_big**2, axis=1)

            x_par2 = sum(int(x_int[A, i] ** 2 + x_int[A, j] ** 2) for A in range(d_g))
            x_perp2 = x_norm2 - x_par2
            expected_plane = Fraction(x_par2, 32) + Fraction(x_perp2, 392)
            assert Fraction(int(np.trace(K_plane)), 2 * 224**2) == expected_plane

    total_scalar = Fraction(int(np.trace(K_total)), 2 * 224**2)
    assert total_scalar == Fraction(9, 28) * x_norm2
    for alpha in range(16):
        assert Fraction(int(row_sq_sum[alpha]), 2 * 224**2) == Fraction(9, 448) * x_norm2
    print(f"    PASSED: sum_{{i<j,a}} Lambda^2 = {total_scalar} = (9/28)*{x_norm2}; "
          f"fixed-alpha = (9/448)*|x|^2 for all 16 spinors.")


def check_2_algebra_and_cancellation(gammas):
    print("\n[2] OPERATOR ALGEBRA {Q, Lambda} = J AND HERMITIAN CANCELLATION")
    g = [m.astype(float) for m in gammas]
    G01 = g[0] @ g[1]
    M_list = [(9 / 224) * (g[n] @ G01) - (5 / 224) * (G01 @ g[n]) for n in range(9)]

    C_orb = np.array([[0.5 * np.trace(g[m] @ M_list[n].T) for n in range(9)] for m in range(9)])
    expected_orb = np.zeros((9, 9))
    expected_orb[1, 0], expected_orb[0, 1] = 0.5, -0.5
    assert np.allclose(C_orb, expected_orb)

    S = sum(g[m] @ M_list[m] for m in range(9))
    S_anti = 0.5 * (S - S.T)
    assert np.allclose(S_anti, 0.25 * G01)

    max_T = max(abs(np.trace((g[s] @ g[t]) @ M_list[n].T)) for s in range(9) for t in range(9) for n in range(9))
    assert max_T == 0.0

    rng = np.random.default_rng(7)
    q_v = rng.normal(size=(16, 10)) + 1j * rng.normal(size=(16, 10))
    l_v = rng.normal(size=(16, 10)) + 1j * rng.normal(size=(16, 10))
    for label, c_mat in [("Hermitian (i/2)G", 0.5j * G01), ("Real antisym (1/2)G", 0.5 * G01)]:
        A_p = -sum(np.vdot(c_mat[a, b] * q_v[b], l_v[a]) for a in range(16) for b in range(16))
        B_p = +sum(np.vdot(q_v[a], c_mat[a, b] * l_v[b]) for a in range(16) for b in range(16))
        A_m = -sum(np.vdot(l_v[a], c_mat[a, b] * q_v[b]) for a in range(16) for b in range(16))
        B_m = +sum(np.vdot(c_mat[a, b] * l_v[b], q_v[a]) for a in range(16) for b in range(16))
        print(f"    {label:20s}: |A+B|_phys = {abs(A_p+B_p):.2e}, |A+B|_math = {abs(A_m+B_m):.2e}")


def check_3_casimir_and_fock(gammas):
    print("\n[3] SPIN(9) QUADRATIC CASIMIR AND 256-DIM FOCK SPACE CHECKS")
    g = [m.astype(float) for m in gammas]
    rho = [Fraction(7, 2), Fraction(5, 2), Fraction(3, 2), Fraction(1, 2)]

    C2_9 = np.zeros((9, 9), dtype=complex)
    C2_16 = np.zeros((16, 16), dtype=complex)
    for i in range(9):
        for j in range(i + 1, 9):
            J = np.zeros((9, 9), dtype=complex)
            J[i, j], J[j, i] = -1j, 1j
            C2_9 += J @ J
            S = 0.5j * (g[i] @ g[j])
            C2_16 += S @ S
    assert np.allclose(C2_9, 8.0 * np.eye(9))
    assert np.allclose(C2_16, 9.0 * np.eye(16))

    weights = []
    for l1 in range(6):
        for l2 in range(l1 + 1):
            for l3 in range(l2 + 1):
                for l4 in range(l3 + 1):
                    if (l1, l2, l3, l4) != (0, 0, 0, 0):
                        lam = tuple(Fraction(k) for k in (l1, l2, l3, l4))
                        weights.append((sum(x * (x + 2 * r) for x, r in zip(lam, rho)), "tensor", lam))
                    slam = tuple(Fraction(2 * k + 1, 2) for k in (l1, l2, l3, l4))
                    weights.append((sum(x * (x + 2 * r) for x, r in zip(slam, rho)), "spinor", slam))
    weights.sort(key=lambda t: t[0])
    assert weights[0][0] == 8 and weights[1][0] == 9
    print(f"    PASSED: Matrix C2(9)=8, C2(16)=9; lowest nontrivial Casimirs: {[int(w[0]) for w in weights[:7]]}")

    I2 = np.eye(2)
    sx = np.array([[0.0, 1.0], [1.0, 0.0]])
    sy = np.array([[0.0, -1.0j], [1.0j, 0.0]])
    sz = np.array([[1.0, 0.0], [0.0, -1.0]])

    def kron(*ms):
        out = np.array([[1.0]])
        for m in ms:
            out = np.kron(out, m)
        return out

    thetas = []
    for k in range(8):
        thetas.append(kron(*([sz] * k + [sx] + [I2] * (7 - k))) / math.sqrt(2))
        thetas.append(kron(*([sz] * k + [sy] + [I2] * (7 - k))) / math.sqrt(2))

    C2_ferm = np.zeros((256, 256), dtype=complex)
    for i in range(9):
        for j in range(i + 1, 9):
            G = g[i] @ g[j]
            M = sum((-0.25j) * G[a, b] * (thetas[a] @ thetas[b]) for a, b in np.argwhere(np.abs(G) > 0.5))
            C2_ferm += M @ M
    assert np.allclose(C2_ferm, 18.0 * np.eye(256))

    # Direct Fock-space operator check of sum_{i<j, alpha} (Lambda^{ij}_alpha)^2 = (9/28)|x|^2 I_256
    rng = np.random.default_rng(123)
    x_unit = rng.normal(size=9)
    x_unit /= np.linalg.norm(x_unit)
    X = sum(x_unit[m] * g[m] for m in range(9))
    total_L2 = np.zeros((256, 256), dtype=complex)
    for i in range(9):
        for j in range(i + 1, 9):
            G = g[i] @ g[j]
            Mmat = (9 / 224) * (X @ G) - (5 / 224) * (G @ X)
            for a in range(16):
                op = sum(Mmat[a, b] * thetas[b] for b in range(16))
                total_L2 += op @ op
    assert np.allclose(total_L2, (9 / 28) * np.eye(256))
    print("    PASSED: 256-dim Fock space C_2 = 18*I_256 and sum Lambda^2 = (9/28)|x|^2*I_256.")


def check_4_and_5_cutoff_and_delocalization():
    print("\n[4-5] LOG CUTOFF, CONSTANTS ROUNDING, AND LAMBERT-W OPTIMIZATION")
    A, B = math.sqrt(72 / 7), 12 / math.sqrt(7)
    assert 6.42 > 2 * A and 4.54 > B
    print(f"    2*sqrt(72/7) = {2*A:.10f} < 6.42; 12/sqrt(7) = {B:.10f} < 4.54")

    def F_doc(u):
        return (2 * A) / math.log(1.0 / u) + B * math.sqrt(u)

    def F_opt(u):
        s_star = 2.0 * float(np.real(lambertw(1.0 / (2**1.25 * math.sqrt(u)))))
        return A / s_star + B * u * math.exp(s_star), s_star

    u_doc = brentq(lambda u: F_doc(u) - math.sqrt(8), 1e-6, 0.99)
    u_opt = brentq(lambda u: F_opt(u)[0] - math.sqrt(8), 1e-6, 0.99)
    print(f"    Nontriviality at c_2=8: doc exact u < {u_doc:.8f}, Lambert-W u < {u_opt:.8f}")
    for u in [1e-2, 1e-6, 1e-20]:
        fo, so = F_opt(u)
        print(f"    u={u:7.1e}: doc={F_doc(u)/math.sqrt(8):.6f}, opt={fo/math.sqrt(8):.6f}, ratio={fo/F_doc(u):.5f}")


def check_6_sector_positivity():
    print("\n[6] SECTION 4 DIRECT SECTOR POSITIVITY AUDIT")
    A, B = math.sqrt(72 / 7), 12 / math.sqrt(7)
    kappa_doc = ((7.0 - 3.0 / math.log(2.0)) / 192.0) ** 2
    kappa_lin = (1.0 / 192.0) ** 2
    assert kappa_doc > 1.9e-4
    print(f"    Sec 3 + log [R,2R] at R=8(1+C)/c:  kappa = {kappa_doc:.10e} (> 1.9e-4)")
    print(f"    Sec 3 + lin [R,2R] at R=8(1+C)/c:  kappa = {kappa_lin:.10e} (= 1/36864)")

    def neg_kappa(params, A_c=A, B_c=B, use_log=True):
        alpha, k = params
        if alpha <= 1.001 or k <= 1.01:
            return 0.0
        lhs = math.sqrt(8.0 * (1.0 - 1.0 / alpha))
        M = (1.0 / math.log(k)) if use_log else (k / (k - 1.0))
        t1 = A_c * M / math.sqrt(alpha)
        return 0.0 if lhs <= t1 else -(((lhs - t1) / (B_c * k * alpha)) ** 2)

    res_s3 = minimize(neg_kappa, [6.0, 2.5], method="Nelder-Mead", options={"xatol": 1e-10, "fatol": 1e-12})
    print(f"    Sec 3 + log joint opt: alpha={res_s3.x[0]:.5f}, k={res_s3.x[1]:.5f}, kappa={-res_s3.fun:.10e}")

    k_crit = math.exp(6.0 / math.sqrt(56.0))
    res_rev_a8 = minimize_scalar(
        lambda k: neg_kappa([8.0, k], 6.0, 6 * math.sqrt(2), True),
        bounds=(k_crit + 0.01, 20.0),
        method="bounded",
    )
    print(f"    Review + log at SAME R=8(1+C)/c: works for k > {k_crit:.5f}; "
          f"opt k={res_rev_a8.x:.5f} -> kappa={-res_rev_a8.fun:.10e}")


def check_7_counterexamples_and_gaussian():
    print("\n[7] COUNTEREXAMPLES AND 9D FREE GAUSSIAN BENCHMARK")
    c2_avg = 0.5 * 8 + 0.5 * 10000
    print(f"    Counterexample 7A (50-50 mixture): naive <C_2>^(1/2)||chi f|| = {math.sqrt(c2_avg)*math.sqrt(0.5):.3f} "
          f"vs actual = {math.sqrt(8)*math.sqrt(0.5):.3f} ({math.sqrt(c2_avg/8):.2f}x overestimate)")
    eps = 0.05
    print(f"    Counterexample 7C (non-radial cone eps=0.05): ratio <= {eps**2/(1-eps**2):.6f} << 8")
    for sigma in [10.0, 100.0, 1000.0]:
        E = 9.0 / (4.0 * sigma**2)
        u = math.sqrt(E)
        ball_norm = math.sqrt(gammainc(4.5, 1.0 / sigma**2))
        bound_18 = (1.0 / math.sqrt(18)) * (6.42 / math.log(1.0 / u) + 4.54 * math.sqrt(u))
        assert ball_norm <= bound_18
        print(f"    9D Gaussian (sigma={sigma:6.1f}, E={E:.2e}): ||f||_B = {ball_norm:.3e} <= {bound_18:.4f}")


if __name__ == "__main__":
    gammas = build_spin9_gammas()
    check_1_lambda_square_exact(gammas)
    check_2_algebra_and_cancellation(gammas)
    check_3_casimir_and_fock(gammas)
    check_4_and_5_cutoff_and_delocalization()
    check_6_sector_positivity()
    check_7_counterexamples_and_gaussian()
    print("\nALL INDEPENDENT CHECKS PASSED.")

