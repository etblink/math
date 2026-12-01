# G18HBD32 R3 green qualification

G18HBD32 R3 is **GREEN_QUALIFIED** as of December 1, 2026. The strict workflow tested commit `244b855a7689619f5dc9f628cfa15180b20238f3` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 46725550333](https://github.com/etblink/math/actions/runs/46725550333) and [job 142922402326](https://github.com/etblink/math/actions/runs/46725550333/job/142922402326) succeeded |
| Frozen preflight | All 355 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Strict native build | 9,210 jobs completed |
| Axiom reports | Seven native roots and two independent consumer roots each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD32_SOURCE_INDEPENDENT_STRICT_GREEN` |
| Original artifact | [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_aefb3c4037a881919983cdb1ba808e03&account_id=personal), GitHub artifact 15533526121, 30,801 bytes, ten ZIP entries passed CRC verification |
| Artifact SHA-256 | `6cc7359b737784046ddfc6472943e077fb6de6dbbc9aa4c6c17c7d917091c152` |
| Original job log | [Decoded GitHub Actions log](G18HBD32_R3_original_job_142922402326.log) with Git blob `871e8201c2425cec5754c17026ca287d1593216a` |

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD32PairedRotationL2Action.lean` | `b356bea7e41771f7747971516d0002fe0f4478f8` |
| `lean/diagnostics/P3AuxHardyG18HBD32OriginalPairedRotationL2ActionAudit.lean` | `6d89f7d120ce984c33f48d7913e3f93a811b3ae2` |
| `.github/workflows/bfss-g18hbd32-paired-rotation-l2-action-strict.yml` | `44c6048bd243a8d89ad52347e1f82b111b578369` |
| [R3 contract](G18HBD32_R3_PAIRED_ROTATION_L2_ACTION_CONTRACT_2026_12_01.md) | `8de8f8c7e4d9b796d383271faec1420a54bdb2a1` |

The native results establish the group law, norm preservation, and strong continuity of the concrete paired rotation action on the original `FullL2 2`. The original orbital pullback and Fock factor give the qualified plane actions and their inverses on all signed words. Each pair of orbit evaluations is in the closure of evaluations along shared words.

The independent consumer checks the word correspondence on the compact group and applies the concrete action to the original physical Hamiltonian graph. For a probability measure on the compact group with measurable open sets, the averaged state belongs to the original Hamiltonian domain and its output is the average of the rotated Hamiltonian output. The Haar projection identities and second-charge Hardy estimates remain open.

The failed attempts are preserved in the [R1 diagnosis](G18HBD32_R1_RED_DIAGNOSIS_2026_12_01.md) and [R2 diagnosis](G18HBD32_R2_RED_DIAGNOSIS_2026_12_01.md).
