# G18HBD68A R1 — GREEN_QUALIFIED

December 6, 2026 Pacific. [Run 47636106897](https://github.com/etblink/math/actions/runs/47636106897), [job 146039554261](https://github.com/etblink/math/actions/runs/47636106897/job/146039554261), attempt 1. Tested [exact candidate `f5b1d033e0364a28227e6a387d7b05b1d594aa7c`](https://github.com/etblink/math/commit/f5b1d033e0364a28227e6a387d7b05b1d594aa7c) on `main`.

Frozen preflight and 9,382 dependency jobs passed. Both native roots and the independent invariant-core consumer report only `propext`, `Classical.choice` and `Quot.sound`. The final sentinel is `BFSS_G18HBD68A_HIGHEST_SPINOR_HARDY_SOURCE_INDEPENDENT_STRICT_GREEN`.

| Tested source | Git blob |
|---|---|
| `P3AuxHardyG18HBD68AHighestSpinorHardy.lean` | `3ad0e54d7293065975900b114e232aabdf1caa6b` |
| `P3AuxHardyG18HBD68AHighestSpinorHardyAudit.lean` | `0ec3ba448991654384a44f2fc1571356d5271cb9` |
| `bfss-g18hbd68a-highest-spinor-hardy-strict.yml` | `d2fd4ec23728c583646a6fc799985d8de8b796a2` |

For every positive regulator and every original smooth intertwining column, the literal highest-spinor combination has reciprocal squared norm bounded by the regulated Hardy constant times the original `coreForm`. The independent consumer specializes this estimate to the original invariant core. [R1 contract](G18HBD67B_R2_GREEN_G18HBD68A_HIGHEST_SPINOR_HARDY_CONTRACT_2026_12_06.md)

## Original evidence

Both provider ZIPs passed SHA-256, ZIP CRC and tested-commit verification. Their ten shared members match byte-for-byte.

| Original ZIP | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [Qualification artifact 15983742735](../../../maintenance/artifact-audit/originals/run_47636106897_artifact_15983742735.zip) | 53,060 | `3c956f8e10540da375e741fa328329fe2f6093fc22c7df61c538217f4644b7b6` | `448d78b9684a2121489631a11c0711553846083c` |
| [Dependency artifact 15983514214](../../../maintenance/artifact-audit/originals/run_47636106897_artifact_15983514214.zip) | 51,469 | `debb3b132e7d017db66b811f831167a74e1138626db8f2878b8537b5965921aa` | `13d069a42859c733439d1bd1f615b3bd60645b1f` |

## G18HBD68B R1 — original reciprocal mass compression

Status **CANDIDATE_PENDING_CI**. For an intertwining smooth column `η`, any coefficient vector `w` and any spin index `a`, the candidate equates the reciprocal squared norm of `∑ b, w b • η b` with `∑ b, ‖w b‖²` times the reciprocal squared norm of `η a`.

The first native root starts with a linear observation that preserves norms under the original half-turns. Polarization gives invariance of its column Gram matrix. The qualified spin-conjugation identity converts invariance to commutation, and the G18B complex star commutant makes that matrix scalar. The second native root binds this argument to the original reciprocal action. Its norm invariance follows from the G18HBD36 integral formula, the radial weight, the original pointwise plane action and volume preservation of the orbital isometry. The independent consumer specializes the equality to the exact G18HBD67A highest spinor.

The [strict workflow](../../../../.github/workflows/bfss-g18hbd68b-reciprocal-mass-compression-strict.yml) uses the exact approved `main` SHA, source and donor pins, two native roots and one independent permitted-only axiom report. Separate-module checks on the pinned Lean and Mathlib used the qualified donor interfaces. Strict repository qualification is pending CI.

The next obligation is to apply the same scalar compression to the charge-column energy and identify the resulting individual core energy before taking graph limits.
