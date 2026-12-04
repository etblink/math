# G18HBD58 R1 green qualification

G18HBD58 R1 is **GREEN_QUALIFIED** on December 3, 2026 Pacific. [Run #47259029118](https://github.com/etblink/math/actions/runs/47259029118), attempt 1, tested `14fd620be945843eb54d30002886e0b7f00876eb` on `etblink/math:main`. The [job](https://github.com/etblink/math/actions/runs/47259029118/job/144793599441) passed frozen preflight, built 9,365 dependency jobs, and passed native compilation and the independent consumer.

| Check | Verified evidence |
| --- | --- |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Native module | Exit 0. Compiled module SHA-256 `e5d7f1eeeaa982443157358c491e9618e4460d232927ca0330c5a378a44e8187` |
| Axiom reports | The two native roots, four audit donor roots, and independent root report exactly `propext`, `Classical.choice`, and `Quot.sound`. |
| Qualification marker | `BFSS_G18HBD58_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original green archive](run-evidence/G18HBD58_R1_GREEN_47259029118.zip) | Artifact 15806688251, 52,679 bytes, 18 entries. SHA-256 `6e52f2c47ebab65bb5a1c11ca46bf8ecd533f72c4fdaf8ee649a27dbbf0382c8` |
| [Original dependency checkpoint](run-evidence/G18HBD58_R1_DEPENDENCIES_47259029118.zip) | Artifact 15807591658, 51,111 bytes, 13 entries. SHA-256 `ecbdd1fbd2e2d2a43f1545eb0b659bd7d99d808585a2291662d0570f4429bf0f` |

Both archives passed ZIP integrity checks and matched the provider digests, tested commit, and Git blob manifest.

| Tested file | Git blob |
| --- | --- |
| `.github/workflows/bfss-g18hbd58-fixed-second-charge-smooth-columns-strict.yml` | `4c0d70b37278547d1d493c99cd0f4726612dce09` |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD58FixedSecondChargeGraphColumns.lean` | `889e3d5f2f8dfaa6771a6600f45f40e1e40b26c8` |
| `lean/diagnostics/P3AuxHardyG18HBD51OriginalSmoothHaarCoreAudit.lean` | `1928045a2a2339d6e6435042de5054ebca91e0ae` |
| `lean/diagnostics/P3AuxHardyG18HBD52OriginalInvariantHaarCoreAudit.lean` | `bd7ad4e6f52fd84fff909c2f3974ed8b59fe0e06` |
| `lean/diagnostics/P3AuxHardyG18HBD53OriginalSecondChargeJointApproximationAudit.lean` | `14829fa1eb5cde5d20a7b6dc96219bc8df2c198f` |
| `lean/diagnostics/P3AuxHardyG18HBD57OriginalJointGraphHaarRepresentativesAudit.lean` | `4688c038805db63a3ca81401bd86653ac3aa1910` |
| `lean/diagnostics/P3AuxHardyG18HBD58OriginalFixedSecondChargeSmoothColumnsAudit.lean` | `55ae3dafac66cdaaf63451af02d05b54633139f7` |

For each Haar-fixed original Hamiltonian-domain state and positive tolerance, the independent proof supplies an invariant smooth-core column with a common support ball and compact rotation covariance. The literal inputs and every charge output approximate the actual second-charge graph columns, and the diagonals approximate the original Hamiltonian output. This closes the smooth graph approximation obligation used by the regulated Hardy argument.
