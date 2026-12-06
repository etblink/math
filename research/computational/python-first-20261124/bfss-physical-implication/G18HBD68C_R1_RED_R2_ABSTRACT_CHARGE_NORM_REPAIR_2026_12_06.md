# G18HBD68C R1 — RED

December 6, 2026 Pacific. [Run 47658873624](https://github.com/etblink/math/actions/runs/47658873624), [job 146111568926](https://github.com/etblink/math/actions/runs/47658873624/job/146111568926), attempt 1. Tested [exact candidate `dcad2c11fd8969bb7ff3a0fd18d44c969db34b18`](https://github.com/etblink/math/commit/dcad2c11fd8969bb7ff3a0fd18d44c969db34b18) on `main`.

Frozen preflight and all 9,384 dependency jobs passed. Native source checking failed with a deterministic kernel timeout at `pairedPlaneCoreAction_coreForm` on line 59. The kernel then reported the missing theorem at `pairedCoreForm_column` on line 91. Native compilation exited 1 and the independent consumer was skipped. The diagnostic axiom reports from this failed compilation confer no qualification.

| Tested source | Git blob |
|---|---|
| `P3AuxHardyG18HBD68CCoreEnergyCompression.lean` | `aef0e155a35f4c9803142fa7285dec3e654358f2` |
| `P3AuxHardyG18HBD68CCoreEnergyCompressionAudit.lean` | `3fe404ff45977804883f6a561056052785566078` |
| `bfss-g18hbd68c-core-energy-compression-strict.yml` | `40b4d2a5e08c70d95eef7b2af4e410abf4c2b2ce` |

## Original evidence

Both provider ZIPs passed SHA-256, ZIP CRC and tested-commit verification. Their ten shared members match byte-for-byte.

| Original ZIP | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [RED artifact 15993244989](../../../maintenance/artifact-audit/originals/run_47658873624_artifact_15993244989.zip) | 52,049 | `f4cb540e365c25d8acddd673ffaef563d0fe32e36d056869e8de141b5362024a` | `d5c32220428bf37ce11021840ea7a7da6411b88d` |
| [Dependency artifact 15993795887](../../../maintenance/artifact-audit/originals/run_47658873624_artifact_15993795887.zip) | 51,257 | `b3843d88f42b9076fa0c4a4e96329f0465ff30e8e885480c6addd3bfb0593153` | `81e873843dfad54ffcb0d73992064a3a5becc253` |

## G18HBD68C R2 — abstract charge norm and source binding

Status **CANDIDATE_PENDING_CI**. The repair proves the charge-list squared-norm identity over an arbitrary complex module and inner-product space. Lemmas at arbitrary color rank handle the original `1 / 16` normalization, the identification with the Hilbert charge-column norm, and the scalar compression of that norm. The paired theorem then supplies the original charge maps, core embedding, orthogonal spin matrix, and paired plane action through the qualified covariance and pairing theorems. The independent consumer also unfolds the normalized charge sum at arbitrary color rank before specializing to the invariant-core column. The theorem statements remain the qualification targets. [R1 contract](G18HBD68B_R1_GREEN_G18HBD68C_CORE_ENERGY_COMPRESSION_CONTRACT_2026_12_06.md)

The [strict workflow](../../../../.github/workflows/bfss-g18hbd68c-core-energy-compression-strict.yml) pins both R2 sources, checks the same theorem roots under the existing limits, and dispatches manually on the approved exact SHA. Local checks used the pinned Lean and Mathlib and compiled the original `Core.lean` module and the candidate against qualified donor interfaces. Full repository qualification is pending CI.
