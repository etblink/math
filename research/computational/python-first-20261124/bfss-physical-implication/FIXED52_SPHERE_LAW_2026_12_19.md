# FIXED52 normalized sphere law

[Lean proof](local-exact/BFSSFixed52SphereLaw.lean) · [Local replay receipt](fixed52_sphere_law_receipt_2026_12_19.json) · [Orientation moments](FIXED52_ORIENTATION_MOMENTS_2026_12_19.md)

For the probability measure $μ$ obtained by dividing Euclidean volume's sphere measure by its total mass in dimension three, Lean proves

$$
(a,b) ↦ ⟨a,b⟩ \quad\text{pushes } μ ⊗ μ \text{ to } \tfrac12\,dt|_{[-1,1]}.
$$

The result holds on every measurable set, including at the endpoints. The proof first fixes an arbitrary unit axis. It identifies the area of a set of directions with three times its open radial cone volume using Mathlib's definition of toSphere. A linear isometry and a reflection split space into the perpendicular plane and the axial coordinate z. The previous planar_squared_radius_map gives density π for planar squared radius s. Translation to w = s + z² leaves 0 < w < 1 and z² ≤ w. At each w, the axial slice over a measurable set B has length √w times the length of B ∩ [−1,1]. Evaluating at the whole line fixes the normalized constant at 1/2. Tonelli then gives the pair law.

- `axis_map` and `pair_map` give the two pushforwards.
- `pair_integral` transports measurable real integrands with Mathlib's total integral convention.
- `sphere_rational_replay` composes this with the previous even moment evaluation. For 0 < b ≤ a,c and r ≤ 3 + L the scaled pair integral exactly equals gaussianCommonScale b times rationalOrientation a b c r L q. This removes the angular-law assumption from each such term.

## Scope and reproduction

With the receipt's toolchain and Mathlib on LEAN_PATH, include the current directory and build BFSSFixed52ScalarMargin, BFSSFixed52OrientationMoment, BFSSFixed52SphereLaw in order using `lean -j2 -o NAME.olean NAME.lean` and `leanchecker NAME` for each. The receipt includes a separate Extract.lean probe using TrialColor from BFSSFixed52PolynomialCores and the ProfileAxis through probability instance block from BFSSFixed52GaussianProfile. Definitional equality with the standalone law holds by reflexivity. The probe duplicates declarations for testing only and must remain isolated from native imports.

This is local kernel evidence. The full native module graph was not imported. The next task is to derive the nine-column Gaussian integral with the actual coordinate volume and polynomial insertions, including the justification for interchanging integrations. The angular theorem alone does not produce the determinant-MGF numerators, the native quotient bound or the existence theorem. No workflow was dispatched.
