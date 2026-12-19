# FIXED52 W2 step 4 — existence, uniqueness and square-root elimination (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**, not CI-qualified. This answers refinement 1 of the owner's review instructions, which asked for existence, uniqueness and an explicit, reusable square-root elimination before the moment computation is scaled up.

[`BFSSFixed52MomentUniqueness`](local-exact/BFSSFixed52MomentUniqueness.lean) (blob `44bac92481d8d028120b81508a4c741aa5ebfcf4`) introduces `IsMomentFunctional S F`. Such an `F : Poly → ℝ` is additive, scales constants, has `F 1 = 1`, and satisfies

`F (X k · P) = ½ Σₗ S k l · F (∂ₗ P)`.

The module proves the following.

- **Uniqueness.** `IsMomentFunctional.unique`: two such functionals with the same `S` agree on every polynomial. The proof is strong induction on monomial degree (`eq_on_monomial`), then additivity.
- **Existence.** `exists_moment`: for positive definite `K`, one exists with `S = block K⁻¹`. The witness is `transported_isMoment`, the standard Gaussian moment transported by any square root.
- **Square-root elimination.** `sqrt_elimination`: if `Bᵀ B = block K`, then `normalMoment (pull B⁻¹ P)` equals the unique functional.
- **Square-root-free integrals.**
  - `gaussian_polynomial_integral`: `∫ P(x) e^{−quad K x} = F P · π^{27/2} / (det K)^{9/2}` for **any** moment functional `F` for `K⁻¹`.
  - `weighted_moment_reduction`: the orientation-averaged form of the same statement. It replaces the existential `B` in `weighted_reduction` with an arbitrary family of moment functionals.

Seven roots, all on `propext`, `Classical.choice` and `Quot.sound`. Strict elaboration and `leanchecker` replay passed. [Receipt](fixed52_moment_uniqueness_receipt_2026_12_19.json) · [logs](fixed52_moment_uniqueness_logs_2026_12_19/).

**How the evaluation step uses this.** The plan is to build a computable evaluator, prove that it satisfies `IsMomentFunctional (block K⁻¹)`, and get its correctness from uniqueness. Nothing about the Gaussian integral needs to be re-proved, and no certificate refers to a square root.
