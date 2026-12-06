# FIXED52-E qualification and FIXED52-F contract

## FIXED52-E R1 is GREEN_QUALIFIED

[Run #47691947434](https://github.com/etblink/math/actions/runs/47691947434), attempt 1, passed on `main` at `2c75b4a7eb9b63273b006088fef0403cefb8c20f`. [Job #146216215762](https://github.com/etblink/math/actions/runs/47691947434/job/146216215762) built 9,103 dependency jobs. Native compilation exited with code zero. The three native reports, three independent reports, and three rebuilt donor reports listed only `propext`, `Classical.choice`, and `Quot.sound`. The qualification log emitted `BFSS_FIXED52_E_YUKAWA_ANCHOR_SOURCE_INDEPENDENT_STRICT_GREEN`.

| Root | Checked result |
| --- | --- |
| `fixedSeed_packedAxisEight_readback` | The packed diagonal kernel at occupation mask 41728 has coefficient −84 on the exact seed. |
| `packedAxisEight_original` | The packed contraction transports to the original axis-eight, color-zero Yukawa coefficient. |
| `coreY_anchorRay` | The unit ray isolates that coefficient with the literal factor (1/\sqrt 2). |
| `original_fixed52_yukawa_anchor_ne_zero` | The original Yukawa coefficient acts nontrivially on the normalized seed. |
| `original_fixed52_gaussian_first_jet_ne_zero` | The radial first derivative of the assembled Gaussian trial is nonzero on that ray. |
| `original_fixed52_gaussian_trial_ne_zero` | The assembled pointwise trial is a nonzero function. |

The original ZIPs matched the GitHub SHA-256 digests and passed CRC verification. Each dependency archive member matched the corresponding qualification archive member byte for byte.

| Original artifact ID | Archive | SHA-256 |
| --- | --- | --- |
| 16005927731 | [Qualification](../../../maintenance/artifact-audit/originals/run_47691947434_artifact_16005927731.zip) | `b142178bf973d50945f027ed5772479b50c48a182d85b78dcf5d18144ffc743c` |
| 16006170598 | [Dependencies](../../../maintenance/artifact-audit/originals/run_47691947434_artifact_16006170598.zip) | `c31b470ac572dd955f41806dd13808df91c7b5fae94dcbaa740988daf8b0b842` |

## FIXED52-F R1 is pending strict CI

The candidate establishes continuity and square integrability for the frozen Gaussian trial with an explicit Fock seed. Joint continuity on the compact profile sphere gives continuity of the averaged Gaussian. The row polynomials are continuous and homogeneous, so their norms are bounded on the unit bosonic sphere. For a row of degree (d), this yields a square bound by a constant times
[
|X|^{2d} \,e^{-29|X|^2/20}.
]
Polar integration reduces integrability of that bound to the one-dimensional polynomial Gaussian. The finite literal row sum therefore defines an element of the original `FullL2 2`.

The independent consumer uses the exact paired algebra, frozen seed, and qualified nonvanishing theorem. Bosonic volume is positive on nonempty open sets, so continuous representatives that agree almost everywhere agree everywhere. This yields strictly positive squared Hilbert norm and permits normalization to norm one.

| Source | Lean roots |
| --- | --- |
| Native | `gaussianProfile_continuous`, `originalGaussianTrial_continuous`, `originalGaussianTrial_memLp` |
| Independent original-source consumer | `original_fixed52_hilbert_representative`, `original_fixed52_hilbert_mass_pos`, `normalized_fixed52_hilbert_trial_norm` |

Strict CI rebuilds the four earlier independent consumers in dependency order. The local Lean check uses source definitions and donor interfaces. [Manual qualification workflow](../../../../.github/workflows/bfss-fixed52-f-hilbert-mass-strict.yml)

Weighted graph membership, the Haar-fixed identity, and the weighted energy comparison remain open for the normalized trial.
