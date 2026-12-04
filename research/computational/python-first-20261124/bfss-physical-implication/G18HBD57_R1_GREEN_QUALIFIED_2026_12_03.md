# G18HBD57 R1 green qualification

G18HBD57 R1 is **GREEN_QUALIFIED** on December 3, 2026 Pacific. [Run #47254245235](https://github.com/etblink/math/actions/runs/47254245235), attempt 1, tested `4898b6ac3d00b4cd02b0cab4f4d6b57798576605` on `etblink/math:main`. The [job](https://github.com/etblink/math/actions/runs/47254245235/job/144777407025) passed frozen preflight, built 9,360 dependency jobs, and passed native compilation and the independent consumer.

| Check | Verified evidence |
| --- | --- |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Native module | Exit 0. Compiled module SHA-256 `f0ebd4c25dbd415d36167097a47ec92d9aa86dfeb93690cd5bd4097ef78e5363` |
| Axiom reports | Two native roots, two retained audit donor roots, and the new independent root report exactly `propext`, `Classical.choice`, and `Quot.sound`. |
| Qualification marker | `BFSS_G18HBD57_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original green archive](run-evidence/G18HBD57_R1_GREEN_47254245235.zip) | Artifact 15805752617, 50,733 bytes, 16 entries. SHA-256 `d51b2aec7c9de1a377a86d314c3005c40450f75932f23200575ede447e019350` |
| [Original dependency checkpoint](run-evidence/G18HBD57_R1_DEPENDENCIES_47254245235.zip) | Artifact 15805852320, 49,156 bytes, 11 entries. SHA-256 `57efe89f4b69c0fc4f299d58427e6d37450796ae1a65f52494d314f0d46c1aed` |

Both archives passed ZIP integrity checks and matched the provider digests, tested commit, and Git blob manifest.

| Tested file | Git blob |
| --- | --- |
| `.github/workflows/bfss-g18hbd57-joint-graph-haar-representatives-strict.yml` | `1290d4d30d3c1728c73d16dcb39faee9cd1c4794` |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD57JointGraphHaarRepresentatives.lean` | `817a00044dd07a041b9260bb88de7f8001879000` |
| `lean/diagnostics/P3AuxHardyG18HBD51OriginalSmoothHaarCoreAudit.lean` | `1928045a2a2339d6e6435042de5054ebca91e0ae` |
| `lean/diagnostics/P3AuxHardyG18HBD52OriginalInvariantHaarCoreAudit.lean` | `bd7ad4e6f52fd84fff909c2f3974ed8b59fe0e06` |
| `lean/diagnostics/P3AuxHardyG18HBD57OriginalJointGraphHaarRepresentativesAudit.lean` | `4688c038805db63a3ca81401bd86653ac3aa1910` |

The native roots identify the literal original charges of the invariant smooth representatives with the corresponding averaged graph outputs. They also fix a whole target graph pair from covariance of its input. The independent consumer transfers the seed tolerance to literal smooth graph pairs, preserving compact covariance and the shared support ball. Applying this result to the actual second-charge graph columns is the next obligation.
