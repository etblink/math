# FIXED52 W2 step 1 — Gaussian integration by parts (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**, not CI-qualified. This is the first step of [option B](FIXED52_NATIVE_MARGIN_SCOPE_2026_12_19.md).

[`BFSSFixed52Stein`](local-exact/BFSSFixed52Stein.lean) (blob `a28ca718bcc4ba7377db6b6af2321eb060fa6517`) proves `stein`:

`normalMoment (X i * P) = 1/2 * normalMoment (pderiv i P)`

for every polynomial `P` in the 27 boson coordinates. Here `normalMoment` is the exact moment functional of the weight `exp(−y·y)` from `BFSSFixed52WeightedMoments`. It also proves the supporting facts: additivity, the value on monomials, `normalMoment 1 = 1`, and the one-variable step `moment (m+1) = m/2 · moment (m−1)`.

Together with `normalMoment 1 = 1`, this recursion determines every polynomial moment exactly, at any degree, with no reference to the existential square root `B` in `matrix_moment`. That matters because degree-11 Gram moments are needed and the local chain previously reached only degree 1.

Six roots, all on `propext`, `Classical.choice` and `Quot.sound`. Strict elaboration and stock `leanchecker` replay passed in 25 s. [Receipt](fixed52_stein_receipt_2026_12_19.json) · [logs](fixed52_stein_logs_2026_12_19/).

**Next W2 step.** Transport `stein` through `pull`. The goal is that the correlated functional `P ↦ normalMoment (pull T P)` satisfies `Φ(X k · P) = ½ Σₗ (T Tᵀ)ₖₗ Φ(∂ₗ P)`. With `T = B⁻¹` and `BᵀB = block K`, this gives `T Tᵀ = (block K)⁻¹`. Moments then depend only on `K⁻¹`.
