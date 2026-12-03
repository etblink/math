# G18HBD49 R3 green qualification

G18HBD49 R3 is **GREEN_QUALIFIED** as of December 3, 2026 Pacific. Strict attempt 1 tested `b2acf17c38701ffdeb7996b5450d5a936397befa` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run #47140800299](https://github.com/etblink/math/actions/runs/47140800299) and [job 144375440439](https://github.com/etblink/math/actions/runs/47140800299/job/144375440439) passed |
| Frozen preflight | All 565 Git blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Dependency and native compilation | Lake completed 9,353 dependency jobs. The exact native compile exited 0 |
| Compiled module | SHA-256 `67b2f744336712d06410dd1b369351198de9fd8156a0053ca9ed67655a46f97b`. The workflow checked the module before compiling the independent audit |
| Axiom reports | Both native roots and the independent root reported exactly `propext`, `Classical.choice` and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD49_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original GREEN archive](run-evidence/G18HBD49_R3_GREEN_47140800299.zip) | GitHub artifact 15748582373, 49,488 bytes, 14 entries. SHA-256 `1de29a8e69b4de7186f17e356caf0447587b8de4b3c2553d24cce2e1373ccdb0` |
| [Original dependency checkpoint](run-evidence/G18HBD49_R3_DEPENDENCIES_47140800299.zip) | GitHub artifact 15746717713, 47,923 bytes, 9 entries. SHA-256 `0950fa5613852da0fd7b4b693cd3ad89bed55572cc2e7f9a990b363ac9f9b6a1` |
| [Decoded original Actions log](G18HBD49_R3_original_job_144375440439.log) | Git blob `e4028ca0f02153b0afcd7f391d348a5abca55978` |

Both ZIPs match the recorded sizes and SHA-256 digests, pass ZIP integrity checks, and contain the exact tested-blob manifest.

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD49PointwiseHaarAverage.lean` | `7827bb040c23b9ef905cc5f720087db4d8e83a67` |
| `lean/diagnostics/P3AuxHardyG18HBD49OriginalPointwiseAverageMemLpAudit.lean` | `c84be788f92d8eff44ac4745df1a849cafe480fa` |
| `.github/workflows/bfss-g18hbd49-pointwise-haar-average-strict.yml` | `00c0a3c7e3bb0264ba80182be9fe20fbddb5c6c9` |
| [R3 contract](G18HBD49_R3_POINTWISE_HAAR_AVERAGE_CONTRACT_2026_12_03.md) | `8e4c9dbb1c0e4151ad128d5f4b184f0491cc5718` |

The original smooth orbit depends jointly and continuously on the rotation and bosonic coordinate. Mathlib's compact-domain parametric integration theorem gives continuity of its pointwise normalized Haar average. The independent consumer uses the common support ball from [G18HBD48 R1](G18HBD48_R1_GREEN_QUALIFIED_2026_12_03.md) to show that the average lies in L².

The next obligations are to identify that L² class with the G18HBD47 Hilbert-space average and to prove smoothness. Gauge equivariance and simultaneous graph-norm convergence remain open. The [R1](G18HBD49_R1_RED_DIAGNOSIS_2026_12_03.md) and [R2](G18HBD49_R2_RED_DIAGNOSIS_2026_12_03.md) records preserve the earlier elaboration failures.
