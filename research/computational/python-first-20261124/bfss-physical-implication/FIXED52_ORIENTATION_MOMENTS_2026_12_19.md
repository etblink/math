# FIXED52 exact orientation moments

December 19, 2026 Pacific. Continues the [scalar margin and endpoint handoff](FIXED52_SCALAR_MARGIN_AND_ENDPOINT_HANDOFF_2026_12_19.md) and the [literal source replay](FIXED52_LITERAL_SOURCE_REPLAY_2026_12_18.md).

## Lean results

The [orientation proof](local-exact/BFSSFixed52OrientationMoment.lean) reuses the previously kernel-checked substitution derivative and common Gaussian scale. It uses Mathlib's interval change of variables and integral of a monomial to prove a finite polynomial sum. For nonnegative p and d − p > 0, put Δ(t) = d − p t². With n = 3 + L − r and r ≤ 3 + L, the integrand in the [determinant-MGF replay](local-exact/audit_mgf_integral.py) is

```text
t^(2r) / (Δ(t)^(4+L) √Δ(t)).
```

On [0,1], its integral is the following exact finite sum.

```text
(1 / (d^(n+1) √(d−p)))
  * Σ[j=0..n] choose(n,j) p^j / ((2(r+j)+1) (d−p)^(r+j)).
```

The five reported roots cover the interval formula, the normalized even integral on [−1,1], its specialization to the paired widths, the exact coercion from the rational replay coefficient, and the squared-radius pushforward in the perpendicular plane. All five passed strict elaboration and the stock kernel checker on Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, with only `propext`, `Classical.choice` and `Quot.sound`. [Replay receipt](fixed52_orientation_moment_receipt_2026_12_19.json)

For the paired Gaussian theorem, γ = (a+c)/2, h = (a−b)/2, k = (c−b)/2, d = (γ−h)(γ−k), and p = hk. The common transverse width gives d − p = γb. The theorem includes the volume prefactor and the extra inverse-invariant factor γ^(-q) from the archived code. Its result is the Lean rational coefficient times the already checked common scale π^13√π/√b.

## Coverage of the archived replay

The [term checker](local-exact/fixed52_orientation_replay_check.py) reads the pinned analytical archive, verifies the Git blobs of the source and its four inputs, and instruments the term loop in a temporary copy. For all 2,320 cached orientation coefficients it evaluates the rational formula in the Lean theorem and compares the exact sum against the frozen computation. The 9,423 numerator terms span all four ordered width pairs. The observed ranges are r = 0–10, L = 0–10, n = 3–13 and q = 0–10. Every term satisfies the theorem's positivity and index conditions. The instrumented replay reproduces all 256 ordered section pairs, 12 width-block values and three totals, with the original result receipt reproduced byte for byte. The frozen polynomial contractions are shared inputs.

## Remaining source transport

The formal uniform-interval identity supplies the result once the actual profile sphere dot product is transported to that measure. The new planar theorem is the first measure step in a cylindrical proof. Pushing planar Lebesgue measure forward by squared radius s gives π times Lebesgue measure on [0,∞). For a fixed axis, split the unit ball into its planar component and axis coordinate z. Changing from s to w = s+z² gives 0 < w < 1 and |z| < √w. Substituting t = z/√w in the inner integral gives

```text
π ∫[0,1] √w dw ∫[-1,1] f(t) dt = (2π/3) ∫[-1,1] f(t) dt.
```

Dividing by the three-dimensional unit ball volume gives the density 1/2. To bind this argument to the literal profile, use rotation invariance and Mathlib's cone formula `Measure.toSphere_apply'` for the native `profileSphereMeasure`. The remaining Lean work includes formalizing that ball-to-sphere argument, the multivariate Gaussian moment calculation, and the source-to-weighted-form identity tying the finite polynomial input to BT's literal integral. The endpoint composition still requires its expanded donor closure. [Native Gaussian profile](../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52GaussianProfile.lean) · [BT handoff](FIXED52_BT_R2_GREEN_QUANTITATIVE_MARGIN_HANDOFF_2026_12_18.md)

## Reproduction

In the pinned Mathlib environment, add the output directory to `LEAN_PATH` and replay both modules.

```sh
lean -o BFSSFixed52ScalarMargin.olean BFSSFixed52ScalarMargin.lean
lean -o BFSSFixed52OrientationMoment.olean BFSSFixed52OrientationMoment.lean
leanchecker BFSSFixed52OrientationMoment
python3 fixed52_orientation_replay_check.py BFSS_fixed52_final_analytical_audit_2026-11-28.zip
```
