# FIXED52 W2 step 2 — correlated Gaussian integration by parts (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**, not CI-qualified. This builds on [W2 step 1](FIXED52_W2_STEIN_LOCAL_REPLAY_2026_12_19.md).

[`BFSSFixed52CorrelatedStein`](local-exact/BFSSFixed52CorrelatedStein.lean) (blob `1d932b436ee2b53ad4c45c0f1c751e102becfd46`) proves two results.

- `pderiv_pull`, a chain rule: `pderiv j (pull T P) = Σₗ C(T l j) · pull T (pderiv l P)`.
- `correlated_stein`: `normalMoment (pull T (X k · P)) = ½ Σₗ (T Tᵀ)ₖₗ · normalMoment (pull T (pderiv l P))`.

It also proves linearity of `normalMoment` over constants and finite sums. Four roots, all on `propext`, `Classical.choice` and `Quot.sound`. Strict elaboration and `leanchecker` replay passed in 24 s. [Receipt](fixed52_correlated_stein_receipt_2026_12_19.json) · [logs](fixed52_correlated_stein_logs_2026_12_19/).

**Why it matters.** Together with `normalMoment (pull T 1) = 1`, this recursion determines every correlated polynomial moment, and it depends on the change of variables `T` only through `T Tᵀ`. In `matrix_moment` and `weighted_reduction`, `T = B⁻¹` with `BᵀB = block K`, so `T Tᵀ = (block K)⁻¹`. The existential square root `B` therefore drops out, and the remaining moments become explicit in `K⁻¹`. That is what degree-11 Gram moments need.

**Next W2 step.** Prove `B⁻¹ (B⁻¹)ᵀ = (block K)⁻¹ = block (K⁻¹)`. Then prove uniqueness: two linear functionals that satisfy the same recursion and agree on `1` agree on every polynomial. Together these give a `B`-free statement of `weighted_reduction`.
