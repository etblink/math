# FIXED52 polynomial Gaussian integration

[Lean proof](local-exact/BFSSFixed52WeightedMoments.lean) · [Independent column check](local-exact/fixed52_column_moments.py) · [Receipt](fixed52_weighted_moments_receipt_2026_12_19.json) · [Gaussian volume donor](FIXED52_GAUSSIAN_VOLUME_2026_12_19.md)

## Local Lean result

For any polynomial in the 27 real bosonic coordinates with continuous real coefficients on the pair of unit spheres, weighted_integrable proves absolute integrability against the paired Gaussian and normalized angular measures when 0 < b ≤ a,c. The degree is unrestricted. The proof uses the exact shift

$$
K_{a-b/2,b/2,c-b/2}(z,x)=e^{b\|x\|^2/2}K_{a,b,c}(z,x).
$$

The directional coefficients a−b and c−b stay fixed. The exponential factor times 1+2/b bounds any single coordinate in absolute value. Induction by multiplying by one variable therefore reduces to the unweighted integrability theorem. Constant coefficients are bounded by compactness. This justifies weighted_swap for signed weights.

Integration by parts on the real line gives the rational normalized moments for density proportional to exp(−x²),

$$
m_0=1,\qquad m_1=0,\qquad m_{k+2}=\frac{k+1}{2}m_k.
$$

For each pair z let A be the color precision and choose B with BᵀB = I₉ ⊗ A. Write Q for the polynomial P(z,B⁻¹y) with coefficients q. The theorem weighted_reduction equates the original coordinate integral of the angular average to the angular integral of

$$
\frac{(\sqrt{π})^{27}}{(\sqrt{\det A})^9}
\sum_{d\in\operatorname{supp} Q} q_d\prod_{i=1}^{27}m_{d_i}.
$$

The choice of B is existential and uniform over P. The scalar expression agrees pointwise with the integrated kernel, so the exchange does not require a separate measurable choice of matrix factors. This argument gives an exact finite sum for the coordinate integral. It leaves an angular integral.

## Comparison with the determinant computation

The separate Python calculation first builds moments of the six Gram entries (00,11,22,01,02,12) from independent columns. For one column, each diagonal power contributes two coordinate factors and each off-diagonal power contributes one to each endpoint. Odd coordinate degrees vanish. Scaling by 2 to the Gram degree makes the other moments products of odd double factorials. Repeated binomial expansion of the sum of independent columns gives the nine-column table using integers. This method uses neither a determinant series nor its off-diagonal factor convention.

Only after building that table does the checker open the pinned source and compare both the exact returned moment and the three scaling exponents, including the zero sentinel. All 12,376 indices of total degree 0 through 11 matched, with 3,430 nonzero and 8,946 zero. This covers the archived gram_moment function on its full degree domain. It is an independent computational comparison. The Python recurrence and its agreement with the determinant routine have not been certified in Lean.

## Reproduction and next dependency

Build the Gaussian volume donor first. With the same Lean path run `lean -j2 -o BFSSFixed52WeightedMoments.olean BFSSFixed52WeightedMoments.lean` then `leanchecker BFSSFixed52WeightedMoments`. Run `python fixed52_column_moments.py BFSS_fixed52_final_analytical_audit_2026-11-28.zip`. The script checks the Git blob before executing the comparison prefix.

Next specialize the coordinate sum to invariant and matrix Gram contractions. A useful first identity is the normalized first Gram moment (9/2) A⁻¹. The proof still needs to identify the actual source weights, reduce their angular numerators and assemble the native mass and energy. No combined native build, workflow dispatch or existence qualification is claimed.
