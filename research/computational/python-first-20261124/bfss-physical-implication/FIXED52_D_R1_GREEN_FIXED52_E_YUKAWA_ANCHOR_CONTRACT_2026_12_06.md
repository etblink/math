# FIXED52-D qualification and FIXED52-E contract

## FIXED52-D R1 is GREEN_QUALIFIED

[Run #47690016213](https://github.com/etblink/math/actions/runs/47690016213), attempt 1, passed on `main` at `708ff112da76c5cbf87089f1278c716c98768151`. [Job #146210099926](https://github.com/etblink/math/actions/runs/47690016213/job/146210099926) built 8,979 dependency jobs and reported both native roots and the independent original-source root. The only reported axioms were `propext`, `Classical.choice`, and `Quot.sound`. The native compilation exited with code zero and the qualification log emitted `BFSS_FIXED52_D_PACKED_SEED_SOURCE_INDEPENDENT_STRICT_GREEN`.

| Checked root | Result |
| --- | --- |
| `FCP.BFSSFixed52.fixedSeed_occupationAnchor` | The integer seed coefficient at mask 41600 is 21. |
| `FCP.BFSSFixed52.fixedSeed_diagonalAnchor` | The sixteen diagonal integer terms at output mask 41728 sum to −84. |
| `FCP.BFSSFixed52Independent.original_fixed52_seed_ne_zero` | The normalized frozen seed is nonzero in the original Fock carrier. |

Preflight matched the Lean table to all 19,136 occupations in the frozen integer archive with raw norm squared 8,072,064. The original ZIPs passed CRC verification, and every dependency archive member matched its copy in the qualification archive byte for byte.

| Original artifact ID | Archive | SHA-256 |
| --- | --- | --- |
| 16005330538 | [Qualification](../../../maintenance/artifact-audit/originals/run_47690016213_artifact_16005330538.zip) | `878ebe679a87e7c12b7b85127d20d66d15e6613101c463283dcd833b9d88ef49` |
| 16004632614 | [Dependencies](../../../maintenance/artifact-audit/originals/run_47690016213_artifact_16004632614.zip) | `3fab6e6dee3d615583c3541e607d6910076e873a223c4586b292bacb3ba5fb2b` |

## FIXED52-E R1 is pending strict CI

The candidate reads mask 41728 from the qualified packed Majorana actions. The XOR predecessors, parity signs, and two odd-action phases recover the checked integer sum. The original axis-eight gamma matrix is diagonal with those signs, and the original color-zero coefficient uses the cyclic slots 1 and 2. Transport gives the action of the literal Yukawa coefficient on the normalized frozen seed. The first derivative of the full Gaussian trial on the corresponding unit bosonic ray is then nonzero, which certifies that the assembled pointwise trial is a nonzero function.

| Source | Lean roots |
| --- | --- |
| Native | `fixedSeed_packedAxisEight_readback`, `packedAxisEight_original`, `coreY_anchorRay` |
| Independent original-source consumer | `original_fixed52_yukawa_anchor_ne_zero`, `original_fixed52_gaussian_first_jet_ne_zero`, `original_fixed52_gaussian_trial_ne_zero` |

The independent consumer reuses the frozen seed and the qualified derivative of the assembled Gaussian trial. The workflow pins the exact sources and rebuilds the polynomial, Gaussian, and packed-seed consumers before checking the six candidate roots. The local Lean check elaborated the candidate against qualified donor interfaces. The full source and axiom check is assigned to the [manual qualification workflow](../../../../.github/workflows/bfss-fixed52-e-yukawa-anchor-strict.yml).

The remaining fixed-trial obligations include global weighted graph membership, the Haar-fixed identity, positive Hilbert mass and normalization, and the weighted energy and charge comparison.
