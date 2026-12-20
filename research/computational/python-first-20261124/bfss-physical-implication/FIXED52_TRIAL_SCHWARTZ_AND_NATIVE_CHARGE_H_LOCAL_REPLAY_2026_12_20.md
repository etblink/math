# FIXED52: the native trial is a Schwartz function, and the native charge H identity — local Lean replay

Date: 2026-12-20 (Pacific). Evidence label: **L** (local strict elaboration and `leanchecker` replay). Not CI-qualified.

## Result

**`native_charge_H`** (in [`BFSSFixed52NativeTrialSchwartz`](local-exact/BFSSFixed52NativeTrialSchwartz.lean)) concerns `pairedAlgebraData` and any seed `v`. Let `ψ = trialSchwartz pairedAlgebraData v`; as a function this is `originalGaussianTrial pairedAlgebraData v`. Let `Q_α` be the literal native charge of `native_charge_ibp`:

`Q_α ψ = Σ_{i,A,b} (−i γ^i_{αb}) θ_b^A ∂_{(i,A)} ψ + potentialOperator_α ψ`.

Then, under the four O5 identities (mass, y, τ, ν) with one common `N`,

`(1/16) Σ_α ∫ ‖Q_α ψ‖² = N · HLoc`.

This closes the Schwartz gap noted in the [native H bridge memo](FIXED52_NATIVE_H_BRIDGE_LOCAL_REPLAY_2026_12_20.md). The H side of the option-B target therefore depends only on the O5 hypotheses. It also needs the identification `literalH = Σ_α ∫ ‖Q_α ψ‖²` in the BT closure, which is a CI check.

## Modules

* [`BFSSFixed52GaussDecay`](local-exact/BFSSFixed52GaussDecay.lean) (blob `50942b9f…`). This module is generic and uses Mathlib only.
  * `gauss_deriv_bound`: if `∂g = g · ℓ(x)` with `‖ℓ‖ ≤ Λ`, then `‖Dⁿ g x‖ ≤ (2(Λ+1))^(n²) (1+‖x‖)ⁿ |g x|`.
  * `iteratedFDeriv_average`, `average_contDiff`: averages of a smooth family over a compact parameter space are smooth. Their iterated derivatives are the averages of the slices' iterated derivatives.
  * `poly_gauss_bound`: `(1+t)^m e^{−βt²}` is bounded.
  * `average_decay` and `averageSchwartz`: such an average is a Schwartz function. This needs uniformly bounded slopes and a Gaussian bound on the slices.
* [`BFSSFixed52ProfileSchwartz`](local-exact/BFSSFixed52ProfileSchwartz.lean) (blob `1e894f17…`). `profileSchwartz` shows that the averaged profile, for `0 < b ≤ a`, is a Schwartz function. The proof uses a smooth family on `Boson × Space`, slope norm `≤ |a| + 81|a−b|`, and the slice bound `≤ e^{−(b/2)‖x‖²}`, which comes from `profile ≥ b‖x‖²` by Cauchy–Schwarz. `gaussianProfile_schwartz` identifies it with the native `gaussianProfile`.
* [`BFSSFixed52NativeTrialSchwartz`](local-exact/BFSSFixed52NativeTrialSchwartz.lean) (blob `3d91f5e7…`).
  * `core_tg` and `row_tg`: the native cores and rows have temperate growth, for any `AlgebraData 2` and seed. The proofs use `fun_prop`, after unfolding the private tensor definitions and beta-reducing them.
  * `trialSchwartz`: the sum over rows of `bilinLeftCLM (lsmul)` applied to (profile Schwartz, temperate row).
  * `trialSchwartz_apply` and **`native_charge_H`**.

Root axioms are only `propext`, `Classical.choice` and `Quot.sound` throughout. No `sorry` and no `native_decide`. Strict replays took 42 s, 38 s and 37 s, with Lean exit 0 and `leanchecker` exit 0 for each. Receipts: `fixed52_schwartz_<module>_receipt_2026_12_20.json`. Logs: [fixed52_trial_schwartz_logs_2026_12_20](fixed52_trial_schwartz_logs_2026_12_20/).

Lean lessons:
* `ContDiff ℝ ∞` needs `open scoped ContDiff`.
* Norms of operator-valued sums hit instance diamonds (`hasOpNorm` versus `SeminormedAddCommGroup.toNorm`). Bound operator norms with `opNorm_le_bound` and pointwise estimates instead.
* `ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)` avoids the seminormed/normed instance mismatch that `LinearIsometry.integral_comp_comm` hits on multilinear-map spaces.

## Status of the option-B target `66(literalA + literalH/16) < 25·literalMass`

| Part | Status |
|---|---|
| `literalMass = N · massLoc` | mass bridge, **L**. The `∫‖ψ‖²` form is literal; identification with BT's `literalMass` is still needed (CI). |
| `literalH/16 = N · HLoc` | **L** under O5 mass, y, τ, ν (`native_charge_H`). Identification with BT's `literalH` is still needed (CI). |
| `literalA` (‖x‖²-weighted) | open: the aux list (t, β, v, B2, CV) via `native_charge_ibp_weighted` with W = s |
| margin arithmetic | **Q** (BV) |
| O5 evidence | mass and y: native **C** at three fixtures. ν: Euler-trace **C** at 256/256 and native **C** at (0,0,1). τ: native **C** at (0,0,1), u⁰v⁰ part only. |

This is a statement about integrals of the trial. It does not imply physical validity.
