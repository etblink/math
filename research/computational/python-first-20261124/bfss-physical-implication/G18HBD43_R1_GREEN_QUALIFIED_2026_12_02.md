# G18HBD43 R1 green qualification

G18HBD43 R1 is **GREEN_QUALIFIED** as of December 2, 2026 Pacific. Strict attempt 1 tested `b35591ebf0b62d43281e9fb4625f5b362eab3442` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 47010227555](https://github.com/etblink/math/actions/runs/47010227555) and [job 143925887506](https://github.com/etblink/math/actions/runs/47010227555/job/143925887506) passed |
| Frozen preflight | All 490 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Dependencies and native compilation | Lake completed 9,129 dependency jobs. The direct native compile exited 0 |
| Native compiled module | SHA-256 `d233e04db557bf656bb2e61eb7b7b22ec16319ed11faa14001f0ee7703ab595c`. The workflow verified the module before the independent audit |
| Axiom reports | One native and one independent root each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD43_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_93b6e88f165481919da83aed29888d3f&account_id=personal) | GitHub artifact 15673853952, 18,825 bytes, 14 ZIP entries. SHA-256 `b61cb6a83dd0bfe1e58cd90f0b880d9e86d808c18430fb5d7c1f8504035e68f4` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_b43c41e99f408191a33e829f1bb7f515&account_id=personal) | GitHub artifact 15675137355, 17,051 bytes, 9 ZIP entries. SHA-256 `7e8c25b9b3a7687d7da9c09ec3a4bb16e15901643628d57967f0368e4f5056ba` |
| [Decoded original Actions log](G18HBD43_R1_original_job_143925887506.log) | Git blob `e86b6f5e18d8e190564ad7fc4907e23601a2c0ec` |

| Tested file | Git blob |
| --- | --- |
| `.github/workflows/bfss-g18hbd43-regulated-ninth-axis-moment-strict.yml` | `58f20bbe9c0325c53d90f0cdadd404cf241c7ab4` |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD43RegulatedMomentFromTurns.lean` | `c5d8c7b404d6216b5c05fdad2001a7b6461b7630` |
| `lean/diagnostics/P3AuxHardyG18HBD43OriginalRegulatedMomentFromTurnsAudit.lean` | `95daa37c24381203e4cc3795b8f11fa566c64b9b` |
| [R1 contract](G18HBD43_REGULATED_NINTH_AXIS_MOMENT_CONTRACT_2026_12_02.md) | `15c8668076408bcbc34a3f098c5a2ae91a83a16c` |

For a positive regulator, Lean proves that the ninth-axis integral is exactly one ninth of the radial integral for every complex linear combination of smooth spinor columns satisfying the stated pointwise half- and quarter-turn intertwining equations. The proof supplies the regulated integrability from compact support and applies the qualified signed-turn moment compression. The independent consumer checks the literal coordinate sum against the original paired SU(2) data.

The source obligations are to identify the signed spatial and spin actions with the corresponding finite flows and to construct the required smooth graph approximants satisfying the intertwining equations. The regulated generator estimate remains open. [G18HBD42 strategy decision](G18HBD42_R6_RED_DIAGNOSIS_2026_12_02.md)
