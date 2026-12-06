# G18HBD67B R2 — GREEN_QUALIFIED

December 6, 2026 Pacific. [Run 47627261399](https://github.com/etblink/math/actions/runs/47627261399), [job 146011455083](https://github.com/etblink/math/actions/runs/47627261399/job/146011455083), attempt 1. Tested [exact candidate `95f2e8f1eed07180227a52bdfc425550d4c30c75`](https://github.com/etblink/math/commit/95f2e8f1eed07180227a52bdfc425550d4c30c75) on `main`.

Frozen preflight and all 9,372 dependency jobs passed. Both native roots and the independent same-vector premise theorem report only `propext`, `Classical.choice` and `Quot.sound`. The final sentinel is `BFSS_G18HBD67B_HIGHEST_SPINOR_CORE_GENERATOR_SOURCE_INDEPENDENT_STRICT_GREEN`. [R1 RED receipt](G18HBD67B_R1_RED_R2_EVALUATION_REPAIR_2026_12_05.md)

| Tested source | Git blob |
|---|---|
| `P3AuxHardyG18HBD67BHighestSpinorCoreGenerator.lean` | `3f2a121742ceef1c8d95caef74b50995868996e7` |
| `P3AuxHardyG18HBD67BHighestSpinorCoreGeneratorAudit.lean` | `8129a00f4c533a4949f7d298c7e4af2e06529bd9` |
| `bfss-g18hbd67b-highest-spinor-core-generator-strict.yml` | `992af0a84c6544ec699d6f34f6d142a1b06d86b3` |

The qualified eigenvalue is two for the original four-plane generator on the literal highest-spinor smooth-core combination. The independent consumer binds the eigenvalue and the regulated ninth-axis moment to that same vector, supplying both hypotheses of the named mixed estimate.

## Original evidence

Both provider ZIPs passed SHA-256, ZIP CRC and tested-commit verification. Their ten shared members match byte-for-byte.

| Original ZIP | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [Qualification artifact 15979840765](../../../maintenance/artifact-audit/originals/run_47627261399_artifact_15979840765.zip) | 51,870 | `fd1902864d174ff4ce503a26212e0b09642c36953b7b49c139f1978e3af85ad8` | `b66d7f424c0a68577127d97129e97021941b9731` |
| [Dependency artifact 15979491732](../../../maintenance/artifact-audit/originals/run_47627261399_artifact_15979491732.zip) | 50,248 | `ee543da5c5ba7933c690faa4d9d1019db12afac22053cff4ef5e11847606733f` | `2a832144c2f2fb632d6431f2d3580180e7f89179` |

## G18HBD68A R1 — highest-spinor regulated Hardy estimate

Status **CANDIDATE_PENDING_CI**. On `f = ∑ a, fourPlaneHighestSpinor a • η a` for an intertwining original smooth column, use G18HBD59 for the regulated moment and G18HBD67B for the literal generator equation. For every `ε > 0`, write `A` for the squared norm of the original reciprocal operator applied to `coreToL2 f` and `E` for `pairedAlgebraData.coreForm f`. The [qualified G18HBD60 named diagonal and cutoff bounds](G18HBD60_NAMED_MIXED_R1_GREEN_G18HBD61_ALL_ANGLES_R1_CONTRACT_2026_12_05.md) give

\[
2A \le 8\sqrt{EA/28} + 2\sqrt{8/28}\,A.
\]

The second native root applies G18HBD35 to give `A ≤ regulatedHardyConstant * E`. The independent consumer reads this inequality on the original invariant-core combination and writes the reciprocal norm explicitly. This combination has the form used by the G18HBD58 approximants. Scalar compression to individual columns, the individual core-energy identity and graph-limit closure are the next obligations.

The [strict workflow](../../../../.github/workflows/bfss-g18hbd68a-highest-spinor-hardy-strict.yml) uses the exact approved `main` SHA, source and donor pins, the pinned toolchain, two native roots and one independent permitted-only axiom report. Local separate-module checks use the pinned Lean and Mathlib with qualified donor interfaces. The exact repository dependency build and strict qualification remain pending CI.
