# FIXED52 W2: Wishart compression of the moment computation (exact exploration)

December 19, 2026 Pacific. Project Lead record, answering refinement 3 of the owner's review instructions. Evidence type: **bounded exact computation** (Python `Fraction`), exploratory, not a proof. [Script](local-exact/explore_wishart_compression.py) (blob `91b2b109d637dc32467e9886309eabbeba8f75ec`) · [receipt](fixed52_wishart_compression_receipt_2026_12_19.json).

**Question.** Before writing thousands of certificates: can the Gaussian moments the margin needs be computed in the 6 entries of the Gram matrix G = Σᵣ xᵣxᵣᵀ (9 rows in ℝ³), instead of the 27 boson coordinates? And can it be done with no diagonalization and no square roots?

## Findings at degree 11, the degree the [scope](FIXED52_NATIVE_MARGIN_SCOPE_2026_12_19.md) requires

1. **The Gram-level recursion is right.** It was derived by hand from the Lean-proved coordinate identity (`stein`, `covariance_recursion`):

   `E[G_ac f] = (n/2) δ_ac E f + ½ Σ_{p≤q} E[∂f/∂G_pq (δ_pa G_cq + δ_qa G_cp)]`, with n = 9.

   It agrees exactly with an independent determinant-MGF extraction, `E exp(tr TG) = det(I−T)^(−9/2)`, on all 12,376 monomials of degree ≤ 11. Two deliberately wrong recursions are caught: n = 8 gives 290 mismatches by degree 6, and Stein factor 1 gives 283.
2. **The universal table has 3,430 nonzero entries.** That matches the [final audit's](local-exact/FINAL_ANALYTICAL_AUDIT.md) "3,430 MGF terms", reproduced by an independent implementation. Computing it takes under a second.
3. **No eigenvalue square roots.** Under diagonal scaling G = Λ^{1/2}G₀Λ^{1/2}, every nonzero moment carries only integer powers of the eigenvalues; there were 0 exceptions.
4. **A general-covariance recursion avoids diagonalization altogether.** For rows with covariance S:

   `E_S[G_ac f] = 9 S_ac E f + Σ_b S_ab Σ_{p≤q} E[∂f/∂G_pq (δ_pb G_cq + δ_qb G_cp)]`

   The output is a polynomial in the 6 entries of S. Checked: with S = I/2 it reproduces the universal table; with diagonal S it obeys the scaling law (0 mismatches to degree 6); with a rotated S built from an exact rational orthogonal R, it matches the Wishart–Isserlis second moments, `81 S_ac S_bd + 9(S_ab S_cd + S_ad S_cb)`. That last check also confirms the regression controls proposed in the [trace derivation](FIXED52_TRACE_ASSEMBLY_DERIVATION_2026_12_19.md).

## What this changes in the plan (Project Lead decision)

- **W2 should work at the Gram level with general S = K⁻¹/2, not by diagonalizing.** The orientation enters only through S = adj K / (2 det K), whose entries are polynomials in γ, h, k and the axis components. This sidesteps the audit's eigenvalue route, including its parity argument for √λ.
- **The certificate burden collapses.** One verified evaluator on polynomials in 6 variables, with coefficients in ℚ[S], replaces thousands of coordinate-level certificates. Its correctness follows from `IsMomentFunctional.unique` once the Gram-level recursion is proved in Lean.
- **Next Lean step (W2 step 5).** Derive the general-S Gram recursion from `covariance_recursion` by a chain rule through `Gᵢⱼ = Σᵣ X(r,i) X(r,j)`, in the same way `pderiv_pull` was proved.

**What remains open.** O9, the orientation integration of the resulting rational functions over the sphere pair, and O1, the native coordinate bridge, are unchanged; see the [obligation ledger](FIXED52_SOURCE_TO_INTEGRAL_OBLIGATION_LEDGER_2026_12_19.md). This exploration says nothing about O5.

**Execution record.** The environment restarted during this work. Degrees 4 and 8 had already finished with an earlier script revision that had no controls; their outputs are kept as observed. Degrees 6 and 11 were rerun after the restart with the committed script.
