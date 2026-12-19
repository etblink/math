# FIXED52 O9 step 2 — integration of finite orientation sums (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**. It is not CI-qualified.

[`BFSSFixed52OrientationSum`](local-exact/BFSSFixed52OrientationSum.lean) works with orientation terms T = (c, r, L, q). Each stands for c·t^{2r}/(Δ^L γ^q), multiplied by the Gaussian factor π^{27/2}/(γΔ)^{9/2}; as a function of t this is `termFun`. Throughout, the widths are rational with 0 < b ≤ a, c. The module proves the following.

- **`delta_pos`.** On the whole sphere pair, Δ(n·m) ≥ γb > 0. This uses |n·m| ≤ 1.
- **`rf_integrable`.** Every finite sum of terms is continuous on the compact pair space, hence integrable for `law.prod law`.
- **`term_integral` and `rf_integral`.** For every list R whose terms satisfy r ≤ 3 + L,

  ∫ Σ_T termFun T (n·m) d(law×law) = `gaussianCommonScale b` · Σ_T c_T · `rationalOrientation a b c r L q`.

  The proof builds on the existing `sphere_rational_replay` (sphere law plus interval formula) together with linearity.

There are four roots, all on `propext`, `Classical.choice` and `Quot.sound`. Strict elaboration and `leanchecker` replay passed. [Receipt](fixed52_orientation_sum_receipt_2026_12_19.json) · [logs](fixed52_orientation_sum_logs_2026_12_19/).

**Next (O9 step 3).** A computable map from a table triple and a contraction kind to a term list. It needs a pointwise theorem: for z on the sphere pair, the contracted α + βK(z)⁻¹ + γK(z)⁻², times π^{27/2}/det K(z)^{9/2}, equals Σ termFun. The proof will use the [inverse formulas](FIXED52_O9_PAIR_INVERSE_LOCAL_REPLAY_2026_12_19.md). The resulting values can be decided by the kernel, and the [chain check](FIXED52_O9_ORIENTATION_CHAIN_CHECK_2026_12_19.md) already shows they match all 1,220 audit requests.
