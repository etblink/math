# FIXED52 O1, first part — native coordinates, sphere measure and profile bound to the local chain (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**. It is not CI-qualified.

[`BFSSFixed52NativeProfileBinding`](local-exact/BFSSFixed52NativeProfileBinding.lean) imports the native `BFSSFixed52GaussianProfile` and the local `BFSSFixed52GaussianVolume`. It proves five theorems:

| Root | Content |
|---|---|
| `boson_eq`, `integral_transport` | The native `Boson 2 = EuclideanSpace ℝ (SpaceIndex × ColorIndex 2)` *is* the local `Boson`, because `colorDim 2 = 2² − 1 = 3`. Native integrals over the bosons are therefore local integrals (`rfl`) |
| `law_eq` | The native `profileSphereMeasure`, normalized surface measure on the unit sphere of `EuclideanSpace ℝ TrialColor`, *is* the local `law` (`rfl`) |
| `gaussianProfile_eq` | The native `gaussianProfile (a, b) X = ∫ exp(−profileQuadratic/2) dμ` equals the local `averaged a b X`. The native ½ is exactly the local one |
| `profile_product` | For widths (a, b) and (c, b), the product of the two native profiles is the local pair kernel ∫ exp(−xᵀK(z)x) d(law×law), with K = `pairMatrix a b c` |

All five roots depend only on `propext`, `Classical.choice` and `Quot.sound`. Strict elaboration and `leanchecker` replay passed. [Receipt](fixed52_native_profile_binding_receipt_2026_12_19.json) · [logs](fixed52_native_profile_binding_logs_2026_12_19/).

This was **reused, not redesigned.** The local `profile`, `averaged`, `kernel` and `profile_pair` already existed in `GaussianVolume`; O1 needed only the binding. The existing `BFSSFixed52ProfileBinding` (gate BJ) is a different result, about gauge invariance of the profile.

## O1 status

The coordinates, measure and profile part of O1 is **L**.

What remains is to express the native trial's ‖ψ‖² and ‖Qₐψ‖² over these local objects. That means the products of the frozen polynomial cores and the profiles, which falls under O2 (trial expansion) and O3 (charge action). Combined with `profile_product`, each section-pair term of ‖ψ‖² then becomes a polynomial times the pair kernel. That is the form the local assembly integrates.
