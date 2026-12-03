# G18HBD52 R2 green qualification

G18HBD52 R2 is **GREEN_QUALIFIED** as of December 3, 2026 Pacific. [Run #47193860181](https://github.com/etblink/math/actions/runs/47193860181), attempt 1, tested `c104c42e97dfbb6a9fa16add9c3d12b1f8cd47d9` on `etblink/math:main`. The [job](https://github.com/etblink/math/actions/runs/47193860181/job/144566429847) passed frozen preflight, completed 9,356 dependency jobs, compiled the previously qualified G18HBD51 audit as an import, and passed the native and independent G18HBD52 checks.

| Check | Verified evidence |
| --- | --- |
| Toolchain | Lean 4.34.1 with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Native module | Exit code 0. Compiled module SHA-256 `fec9c733c054bab0e077a42808f0f46c9f62ec6ade45b5e396dd338a0fb3907c` |
| Axiom reports | Both named roots report exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD52_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original GREEN archive](run-evidence/G18HBD52_R2_GREEN_47193860181.zip) | Artifact 15772466961, 50,068 bytes, 15 entries. SHA-256 `d6d531beec3ac7103f11fa6157be1cb5707b5eedacb9265f99924a816a86d2e7` |
| [Original dependency checkpoint](run-evidence/G18HBD52_R2_DEPENDENCIES_47193860181.zip) | Artifact 15772226862, 48,529 bytes, 10 entries. SHA-256 `db100cff956b42e322053975f316fb0302fb8e107a9deaa2872a7405925052ea` |
| [Decoded original job log](G18HBD52_R2_original_job_144566429847.log) | Git blob `4a4408f22fe329f395fdc3d1b42aa63284b98548` |

Both archives match the provider digests and sizes, pass ZIP integrity checks, and contain the same exact tested SHA and blob manifest.

| Tested file | Git blob |
| --- | --- |
| `.github/workflows/bfss-g18hbd52-invariant-haar-core-strict.yml` | `715c28d64eaea0799bb5041adf7d1d7d0d758bd5` |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD52PhysicalHaarAverage.lean` | `9ceaf7656c18b007c8390e4fd2166b16cca03a96` |
| `lean/diagnostics/P3AuxHardyG18HBD51OriginalSmoothHaarCoreAudit.lean` | `1928045a2a2339d6e6435042de5054ebca91e0ae` |
| `lean/diagnostics/P3AuxHardyG18HBD52OriginalInvariantHaarCoreAudit.lean` | `bd7ad4e6f52fd84fff909c2f3974ed8b59fe0e06` |
| [R2 contract](G18HBD52_R2_INVARIANT_HAAR_CORE_CONTRACT_2026_12_03.md) | `62601d9a638501d367dcf7495acd2ca9c3c1420c` |

For original gauge-invariant smooth seed columns, `pairedSpinColumnAverage_mem_physical` puts the original full-L² Haar average in the physical subspace. Under the common support bound, `original_pointwise_column_average_invariantCore` recovers a representative in the original invariant core. It agrees pointwise with the Haar average, retains support in the same closed ball, and satisfies the original SU(2) gauge equation at every bosonic coordinate. Its `coreToL2` image equals the original full-L² average.

The next obligation is simultaneous convergence of the approximating columns and charge outputs to the actual second-charge graph inputs. The [R1 diagnosis](G18HBD52_R1_RED_DIAGNOSIS_2026_12_03.md) preserves the preceding rewrite failure and its original evidence.
