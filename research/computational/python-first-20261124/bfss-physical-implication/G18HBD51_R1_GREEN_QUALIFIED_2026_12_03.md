# G18HBD51 R1 green qualification

G18HBD51 R1 is **GREEN_QUALIFIED** as of December 3, 2026 Pacific. [Run #47173804613](https://github.com/etblink/math/actions/runs/47173804613), attempt 1, tested `b9e7d7c4a97951966f29478650deb35f299bcd00` on `etblink/math:main`. The [job](https://github.com/etblink/math/actions/runs/47173804613/job/144494069002) passed the exact-SHA preflight, checked the frozen Lean dependency tree, built 9,355 dependency jobs, compiled the native module, and checked the independent consumer against that module.

| Check | Verified evidence |
| --- | --- |
| Toolchain | Lean 4.34.1 with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Native module | Exit code 0. Compiled module SHA-256 `82f68d6369ad47f65c27a3329b02eb0bcc5115e2104e0c76c740f29ecd96455f` |
| Axiom reports | `pairedPointwiseColumnAverage_contDiff` and `original_pointwise_column_average_smoothCore` each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD51_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original GREEN archive](run-evidence/G18HBD51_R1_GREEN_47173804613.zip) | Artifact 15764985175, 49,426 bytes, 14 entries. SHA-256 `31376f090f65f854d6665f07a9f4906526f3b83a8beb5c043a274b72e90a0e46` |
| [Original dependency checkpoint](run-evidence/G18HBD51_R1_DEPENDENCIES_47173804613.zip) | Artifact 15764245177, 47,886 bytes, 9 entries. SHA-256 `b15b397e24c501141051ec01ba22320f9d6bcdd0487afc22f29f905da8ffffe1` |
| [Decoded original job log](G18HBD51_R1_original_job_144494069002.log) | Git blob `9fccedbdb252236699222fad09be907359230b5b` |

Both archived ZIPs match the provider's sizes and SHA-256 digests, pass ZIP integrity checks, and contain the same tested SHA and Git blob manifest.

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD51SmoothHaarAverage.lean` | `48734ea9539cd63f8d15b48572715a07788a1c6e` |
| `lean/diagnostics/P3AuxHardyG18HBD51OriginalSmoothHaarCoreAudit.lean` | `1928045a2a2339d6e6435042de5054ebca91e0ae` |
| `.github/workflows/bfss-g18hbd51-smooth-haar-core-strict.yml` | `5ec66ead9a90f4831b24697a43cb52620bc416ea` |
| [R1 contract](G18HBD51_SMOOTH_HAAR_CORE_CONTRACT_2026_12_03.md) | `10da12bb549bce73b8ab076fef7be87aa05ac804` |

The pointwise Haar average is smooth to every order in the bosonic coordinate. For smooth seed columns with a common support ball, the independent consumer constructs an element of the original `SmoothCore 2`, proves agreement at every bosonic coordinate and support in the same closed ball, and proves its `coreToL2` image equals the original full-L² spin-column average. The next obligations are physical gauge equivariance of these representatives and simultaneous convergence of the columns and charge outputs to the actual second-charge graph inputs.

Lake reported local-change warnings for some ancillary package checkouts. The original logs preserve those warnings and the workflow's independent Lean checks and exact Mathlib pin.
