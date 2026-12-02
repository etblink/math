# G18HBD39 R1 green qualification

G18HBD39 R1 is **GREEN_QUALIFIED** as of December 2, 2026 Pacific. The strict run tested `901da845860cd2710fd2263b6b5a9878510102b8` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 46943479162](https://github.com/etblink/math/actions/runs/46943479162) and [job 143684663287](https://github.com/etblink/math/actions/runs/46943479162/job/143684663287) succeeded |
| Frozen preflight | All 461 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Dependencies and native source | Lake completed all 9,108 dependency jobs. The direct native compile exited 0 |
| Native module SHA-256 | `9bc25c56a52aad88ea87c95f7c08b89e43fabf1a7d2a176b6cf020c0dfefc18f`. The job checked the compiled module before the independent audit |
| Axiom reports | Two native roots and one independent consumer each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD39_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_752e7f94fb688191a417a1b47a77e4d4&account_id=personal) | GitHub artifact 15642715639, 16,957 bytes, 14 entries verified. SHA-256 `480030d2ce4ccc674c87b6dd7db5badb6eb005518e8a45b6e77f8544c6f3c5bb` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_306d6dbd576c819187b5e35da3247b9b&account_id=personal) | GitHub artifact 15641446992, 15,395 bytes, 9 entries verified. SHA-256 `568ba9af516465958a1df361e921357f02b93e63edf0510be8464148f7aba0fb` |
| [Decoded original Actions log](G18HBD39_R1_original_job_143684663287.log) | Git blob `db37f04b19e3f9a8a35d77ea0dc8324930c418f8` |

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD39RegulatedChargeTauBound.lean` | `4113cc8501c152f802d743052b23d5501ad64802` |
| `lean/diagnostics/P3AuxHardyG18HBD39OriginalRegulatedChargeTauBoundAudit.lean` | `d3de0c6610d1a9ea46fd20d586f50a50c2d4da53` |
| `.github/workflows/bfss-g18hbd39-regulated-charge-tau-bound-strict.yml` | `e0b6b84a335ff2460c917b4c0cebd7ead2d13860` |
| [R1 contract](G18HBD39_REGULATED_CHARGE_TAU_BOUND_CONTRACT_2026_12_02.md) | `b9b07785b9de02bab806e344326d677ae47bb258` |

For a positive regulator and a smooth-core vector satisfying the ninth-axis moment identity, Lean bounds the sum of the squared Hilbert norms of the weighted tau vectors by \(A/28\). Here \(A\) is the squared norm of the original bounded reciprocal action. Finite Cauchy–Schwarz and the original charge normalization give the bound \(8\sqrt{EA/28}\) for the mixed charge–tau term, with \(E\) the original core form. The paired SU(2) audit states the exact moment premise and checks the same bound.

The generator and cutoff-correction estimates, proof of the moment on the required spinor columns, generator eigenvalue, and graph approximation remain open.
