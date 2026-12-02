# G18HBD38 R8 green qualification

G18HBD38 R8 is **GREEN_QUALIFIED** as of December 2, 2026 Pacific. The strict run tested `213a7c82a823927d6ea521038594a2468c60293e` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 46936851393](https://github.com/etblink/math/actions/runs/46936851393) and [job 143660679413](https://github.com/etblink/math/actions/runs/46936851393/job/143660679413) succeeded |
| Frozen preflight | All 456 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Dependencies and native source | Lake completed all 9,107 dependency jobs. The direct native compile exited 0 |
| Native module SHA-256 | `a4106d72a97c00a3a2e9800775ba268f809486be02d5cda8914297e5603e2629`. The job checked the compiled module before the independent audit |
| Axiom reports | Three native roots and one independent consumer each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD38_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_a2db08f6c3fc8191877c45213da5b578&account_id=personal) | GitHub artifact 15639272391, 17,648 bytes, 14 entries verified. SHA-256 `91df31f3b2c4d92781bf520920c02862025659d31b8c12dd641ff8c089f03816` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_a057d2be89e881918d060d3b32eeb663&account_id=personal) | GitHub artifact 15639881932, 15,669 bytes, 9 entries verified. SHA-256 `9ed28e520f029549a78f3687df84afcedfa13f90816b68d752656cdb723aa714` |
| [Decoded original Actions log](G18HBD38_R8_original_job_143660679413.log) | Git blob `e11469f2e2624d81edae3d5abe8e65db63c13f74` |

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD38RegulatedWeightedPairing.lean` | `720546bea0b284322916ae61933ef63a60a9dd80` |
| `lean/diagnostics/P3AuxHardyG18HBD38OriginalRegulatedWeightedPairingAudit.lean` | `21b0fa25fced8c5f230620a5751bbb9ca2fc418f` |
| `.github/workflows/bfss-g18hbd38-regulated-weighted-pairing-strict.yml` | `dd2c7f14319b2d17bf42a7400ede0ec2cd65389d` |
| [R8 contract](G18HBD38_R8_REGULATED_WEIGHTED_PAIRING_CONTRACT_2026_12_02.md) | `930668cb1f53597db9f0ffb80276b476bd2b8e24` |

Lean checks symmetry of the positive-regulator weighted tau on the original full smooth core and the integrated weighted anticommutator pairing. On the diagonal, the two mixed charge and tau terms give twice the real part of the Hilbert pairing. The independent consumer checks the diagonal identity with the literal paired SU(2) tau and Xi coefficients. The [R7 diagnosis](G18HBD38_R7_RED_DIAGNOSIS_2026_12_02.md) records the conversion timeout resolved by using congruence after establishing the smooth-core multiplier equality.

Separate generator and correction integral estimates, the one-ninth moment on the required spinor columns, the generator eigenvalue on the chosen spinor line, and graph approximation remain open.
