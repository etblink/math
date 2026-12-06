# FIXED52-F qualification and FIXED52-G contract

## FIXED52-F R1 is GREEN_QUALIFIED

[Run #47694205380](https://github.com/etblink/math/actions/runs/47694205380), attempt 1, passed on `main` at `c0909db60cec29da0652d1a98e935a7f35433d41`. [Job #146223349510](https://github.com/etblink/math/actions/runs/47694205380/job/146223349510) built 9,104 dependency jobs. The three native roots, three independent roots, and six rebuilt donor reports listed only `propext`, `Classical.choice`, and `Quot.sound`. Native compilation exited with code zero and qualification emitted `BFSS_FIXED52_F_HILBERT_MASS_SOURCE_INDEPENDENT_STRICT_GREEN`.

| Root | Checked result |
| --- | --- |
| `gaussianProfile_continuous` | Each averaged Gaussian profile is continuous on the original bosonic space. |
| `originalGaussianTrial_continuous` | The assembled pointwise trial is continuous. |
| `originalGaussianTrial_memLp` | The assembled trial is square integrable with respect to original bosonic volume. |
| `original_fixed52_hilbert_representative` | The original Hilbert vector agrees almost everywhere with the exact paired, frozen-seed trial. |
| `original_fixed52_hilbert_mass_pos` | Its squared Hilbert norm is strictly positive. |
| `normalized_fixed52_hilbert_trial_norm` | The normalized original trial has unit Hilbert norm. |

The two original ZIPs matched the GitHub SHA-256 digests and passed CRC verification. Every dependency archive member matched the corresponding qualification archive member byte for byte.

| Original artifact ID | Archive | SHA-256 |
| --- | --- | --- |
| 16006643087 | [Qualification](../../../maintenance/artifact-audit/originals/run_47694205380_artifact_16006643087.zip) | `4d4683c7db2d335cf050693d34bd9c5ce188f4ca8aa722be6412aa5c977bdcef` |
| 16006673115 | [Dependencies](../../../maintenance/artifact-audit/originals/run_47694205380_artifact_16006673115.zip) | `e489b42b92799dc7e56b062a46dda6fb223ae126e613d1391117a5fe14801ca3` |

## FIXED52-G R1 is pending strict CI

Spatial right multiplication preserves the Gram entries of the color columns. It therefore preserves the two invariant polynomial factors. Each directional Gaussian quadratic is fixed before the sphere average, so the averaged profile is fixed at every width. The candidate checks this for the literal orbital block matrix of the original paired Hilbert action.

The finite row sum transports whenever each frozen core transforms on the original generating star planes. The set of ambient rotations fixing the resulting Hilbert vector is a closed subgroup, so it then contains the original compact rotation group. The qualified Haar projection consequently fixes the normalized trial. The outstanding premise is pointwise covariance of the frozen-seed family cores under those generators, recorded as `OriginalFixed52CoreRotationCovariant`.

| Source | Lean roots |
| --- | --- |
| Native | `spatial_invariants`, `spatial_profileQuadratic`, `spatial_gaussianProfile`, `originalGaussianTrial_spatial_transport` |
| Independent original-source consumer | `original_fixed52_spatial_scalars`, `original_fixed52_hilbert_rotation_of_core_covariance`, `normalized_fixed52_haar_of_core_covariance` |

The workflow rebuilds the five earlier independent consumers in dependency order. The local Lean check uses source definitions and donor interfaces. [Manual qualification workflow](../../../../.github/workflows/bfss-fixed52-g-spatial-scalars-strict.yml)

The remaining original-domain obligations include gauge equivariance and weighted graph membership, followed by the weighted energy and charge comparison.
