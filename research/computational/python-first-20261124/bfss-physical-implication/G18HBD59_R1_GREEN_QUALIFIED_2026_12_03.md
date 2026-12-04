# G18HBD59 R1 green qualification

G18HBD59 R1 is **GREEN_QUALIFIED** on December 3, 2026 Pacific. [Run #47264629590](https://github.com/etblink/math/actions/runs/47264629590), attempt 1, tested `203f2e3138b1245e8a0baa98422a92e227ee68be` on `etblink/math:main`. The [job](https://github.com/etblink/math/actions/runs/47264629590/job/144812141417) passed frozen preflight, built 9,372 dependency jobs, and passed native compilation and the independent consumer.

| Check | Verified evidence |
| --- | --- |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Native module | Exit 0. Compiled module SHA-256 `811ddca85f5da24772e1774f40c1e08315910cdb31350a2cb592f6285a0e7224` |
| Axiom reports | The two native roots, five audit donor roots, and the new independent root report exactly `propext`, `Classical.choice`, and `Quot.sound`. |
| Qualification marker | `BFSS_G18HBD59_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original green archive](run-evidence/G18HBD59_R1_GREEN_47264629590.zip) | Artifact 15810811520, 54,240 bytes, 19 entries. SHA-256 `ac56525a9eb436032d71b2b11b8810ae9fc38a1759f03232baa71855562c0678` |
| [Original dependency checkpoint](run-evidence/G18HBD59_R1_DEPENDENCIES_47264629590.zip) | Artifact 15809649073, 52,666 bytes, 14 entries. SHA-256 `9581863f175c8749fd0d6f7245f3c6e7a936c26e72ab875883e8956f887164c0` |

Both archives passed ZIP integrity checks and matched the provider digests, tested commit, and Git blob manifest.

| Tested file | Git blob |
| --- | --- |
| `.github/workflows/bfss-g18hbd59-fixed-second-charge-moments-strict.yml` | `85c205d1bcac7310afea510ab9e2524d69b04d05` |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD59SmoothColumnRegulatedMoments.lean` | `d24164c2076ca4a17a3b25a762057264cc898b40` |
| `lean/diagnostics/P3AuxHardyG18HBD51OriginalSmoothHaarCoreAudit.lean` | `1928045a2a2339d6e6435042de5054ebca91e0ae` |
| `lean/diagnostics/P3AuxHardyG18HBD52OriginalInvariantHaarCoreAudit.lean` | `bd7ad4e6f52fd84fff909c2f3974ed8b59fe0e06` |
| `lean/diagnostics/P3AuxHardyG18HBD53OriginalSecondChargeJointApproximationAudit.lean` | `14829fa1eb5cde5d20a7b6dc96219bc8df2c198f` |
| `lean/diagnostics/P3AuxHardyG18HBD57OriginalJointGraphHaarRepresentativesAudit.lean` | `4688c038805db63a3ca81401bd86653ac3aa1910` |
| `lean/diagnostics/P3AuxHardyG18HBD58OriginalFixedSecondChargeSmoothColumnsAudit.lean` | `55ae3dafac66cdaaf63451af02d05b54633139f7` |
| `lean/diagnostics/P3AuxHardyG18HBD59OriginalFixedSecondChargeMomentAudit.lean` | `286ce85ff0031c0c5b088ad4c89ecb54ca58410f` |

The native roots prove the literal regulated ninth-axis moment used by the Hardy estimates for each covariant smooth column and every complex linear combination. The independent consumer applies the result to the qualified actual second-charge approximants, including combinations in the original invariant core and the approximation of the Hamiltonian diagonal. The generator eigenvalue and mixed inequality are the remaining Hardy obligations.
