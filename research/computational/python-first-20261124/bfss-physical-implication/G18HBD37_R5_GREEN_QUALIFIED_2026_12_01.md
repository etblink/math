# G18HBD37 R5 green qualification

G18HBD37 R5 is **GREEN_QUALIFIED** as of December 1, 2026 Pacific. The strict workflow tested commit `1d891e99c7c394a320d57d896c77d472c202c4b3` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 46829873791](https://github.com/etblink/math/actions/runs/46829873791) and [job 143284003037](https://github.com/etblink/math/actions/runs/46829873791/job/143284003037) succeeded |
| Frozen preflight | All 434 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Strict native build | 9,280 jobs completed, including the source module and the native charge-form import |
| Axiom reports | Six native roots and one independent consumer root each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD37_SOURCE_INDEPENDENT_STRICT_GREEN` |
| Original artifact | [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_2e4b4e1818f48191a0e21976473e0aef&account_id=personal), GitHub artifact 15580638628, 36,099 bytes, all ten ZIP entries passed CRC verification |
| Artifact SHA-256 | `8e37f78450c7cf56bbfb7c9ee5495633f6366137c8ecc00f70842a12cc71b209` |
| [Decoded original GitHub Actions log](G18HBD37_R5_original_job_143284003037.log) | Git blob `dbf884e5a75de6418089e0d7f78a9ecc6aa23b37` |

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD37RegulatedAnticommutator.lean` | `65d5330af8afb30781c4e4aa01bee541e69431d7` |
| `lean/diagnostics/P3AuxHardyG18HBD37OriginalRegulatedAnticommutatorAudit.lean` | `9b722bc6d3de5fb7ab8dcb578a4a271dadbdfa57` |
| `.github/workflows/bfss-g18hbd37-regulated-anticommutator-strict.yml` | `4fe360447edb7fe8bfb00580238061aa55ecb25b` |
| [R5 contract](G18HBD37_R5_REGULATED_ANTICOMMUTATOR_CONTRACT_2026_12_01.md) | `dcb03615a8d153e6c7f3851cf9ade5250d27e38c` |

For \(\varepsilon>0\), the original reciprocal-square regulator \(w_\varepsilon(x)=(\|x\|^2+\varepsilon^2)^{-1}\) is smooth and has gradient \(-2w_\varepsilon(x)^2x\). The original charge product rule has the correction \(+2i w_\varepsilon(x)^2\Xi_\alpha\). Summing the four original tau maps gives the pointwise regulated anticommutator with the orbital and Fock generator. The independent consumer verifies the identity using the literal paired SU(2) tau and Xi coefficients.

The integrated weighted pairing, one-ninth moment on the required spinor columns, generator eigenvalue on the chosen spinor line, and graph approximants remain open. The earlier RED diagnoses preserve the [R1 attempts](G18HBD37_R1_RED_DIAGNOSIS_2026_12_01.md), [R2 scalar rewrite and timeout](G18HBD37_R2_RED_DIAGNOSIS_2026_12_01.md), [R3 specialization timeout](G18HBD37_R3_RED_DIAGNOSIS_2026_12_01.md), and [R4 final conversion timeout](G18HBD37_R4_RED_DIAGNOSIS_2026_12_01.md).
