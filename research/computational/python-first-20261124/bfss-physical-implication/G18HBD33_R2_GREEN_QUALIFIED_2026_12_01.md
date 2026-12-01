# G18HBD33 R2 green qualification

G18HBD33 R2 is **GREEN_QUALIFIED** as of December 1, 2026. The strict workflow tested commit `7afaa179a6ae8e8e673bbef71cd03214107ea667` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 46738603756](https://github.com/etblink/math/actions/runs/46738603756) and [job 142969219993](https://github.com/etblink/math/actions/runs/46738603756/job/142969219993) succeeded |
| Frozen preflight | All 362 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Strict native build | 9,211 jobs completed |
| Axiom reports | Seven native roots and two independent consumer roots each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD33_SOURCE_INDEPENDENT_STRICT_GREEN` |
| Original artifact | [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_ae0fb0e8c5d48191a17462f1a3a06da9&account_id=personal), GitHub artifact 15539500032, 30,355 bytes, all ten ZIP entries passed CRC verification |
| Artifact SHA-256 | `279eb5261f6f63ed546678818e4933af577228edd1da33d40a88a412fb78067e` |
| Original job log | [Decoded GitHub Actions log](G18HBD33_R2_original_job_142969219993.log) with Git blob `d6107b65c8be36c78a3b760f90c480e9b976c0c8` |

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD33PairedRotationHaarProjection.lean` | `b0038aaaebd99a6217b90d665b4d605fcde74bea` |
| `lean/diagnostics/P3AuxHardyG18HBD33OriginalPairedRotationHaarProjectionAudit.lean` | `14cce2fa683af7e4a2e61ad589e428b8f0f61e98` |
| `.github/workflows/bfss-g18hbd33-paired-rotation-haar-projection-strict.yml` | `6362015198212ed27ca004159a0bfd42cb6403a5` |
| [R2 contract](G18HBD33_R2_PAIRED_ROTATION_HAAR_PROJECTION_CONTRACT_2026_12_01.md) | `73b8d615f95497831c54f4da218065c931c06062` |

Normalized left Haar integration of the original paired rotation action defines a bounded complex-linear operator on `FullL2 2` of norm at most one. Its range is exactly the vectors fixed by the paired rotations, it is idempotent, and the residual is orthogonal to every fixed vector.

The projection preserves the original physical Hilbert space. It preserves the original physical Hamiltonian domain and commutes with the Hamiltonian on that domain. The independent consumer verifies the decomposition using the original rotation action and the Hamiltonian identity on both graph coordinates. The second-charge Hardy estimates remain open.

The [R1 RED diagnosis](G18HBD33_R1_RED_DIAGNOSIS_2026_12_01.md) preserves the earlier norm-bound errors and the original evidence.
