# FIXED52 W2 step 3 — moments in the precision matrix alone (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**, not CI-qualified. This builds on [step 2](FIXED52_W2_CORRELATED_STEIN_LOCAL_REPLAY_2026_12_19.md).

[`BFSSFixed52CovarianceMoments`](local-exact/BFSSFixed52CovarianceMoments.lean) (blob `6d8c251fc8f681d35236468d5f7855a8b65b4068`) proves four facts.

- `block_inv`: `(block K)⁻¹ = block K⁻¹`.
- `block_apply`: `block K (r,a) (s,b) = if r = s then K a b else 0`.
- `inv_mul_inv_transpose`: if `Bᵀ B = block K`, then `B⁻¹ B⁻¹ᵀ = block K⁻¹`.
- `covariance_moment_one` and `covariance_recursion`:

  `normalMoment (pull B⁻¹ (X (r,a) · P)) = ½ Σ_b (K⁻¹)ₐᵦ · normalMoment (pull B⁻¹ (pderiv (r,b) P))`

  together with the normalization `normalMoment (pull B⁻¹ 1) = 1`.

Five roots, all on `propext`, `Classical.choice` and `Quot.sound`. Strict elaboration and `leanchecker` replay passed in 27 s. [Receipt](fixed52_covariance_moments_receipt_2026_12_19.json) · [logs](fixed52_covariance_moments_logs_2026_12_19/).

**Consequence.** The moment functional in `matrix_moment` and `weighted_reduction` is now pinned down by a recursion that never mentions the existential square root `B`. The nine rows are independent, and each colour 3-vector has covariance `K⁻¹/2`. Any polynomial moment, including the degree-11 Gram moments the margin needs, can now be computed natively from `K⁻¹`.

W2 steps 1–3 together supply the general moment law the [scope](FIXED52_NATIVE_MARGIN_SCOPE_2026_12_19.md) required. The remaining W2 work is evaluation: applying the recursion to the 2,254 required Gram-moment coefficients, and integrating the resulting functions of the orientation parameter.
