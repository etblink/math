# G18HBD34 R2 green qualification

G18HBD34 R2 is **GREEN_QUALIFIED** as of December 1, 2026. The strict workflow tested commit `e313e69086e4bebf74c7b82684cb6c7965195995` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 46751596834](https://github.com/etblink/math/actions/runs/46751596834) and [job 143015927360](https://github.com/etblink/math/actions/runs/46751596834/job/143015927360) succeeded |
| Frozen preflight | All 387 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Strict native build | 9,351 jobs completed |
| Axiom reports | Two native roots and one independent consumer root each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD34_SOURCE_INDEPENDENT_STRICT_GREEN` |
| Original artifact | [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_dd6639c1e09c819192033c1613b75cdd&account_id=personal), GitHub artifact 15546601026, 48,209 bytes, all ten ZIP entries passed CRC verification |
| Artifact SHA-256 | `b7888913cdc794ac6246683cae239fc7d9b6ef6a23a41677650fc14ea8248d58` |
| Original job log | [Decoded GitHub Actions log](G18HBD34_R2_original_job_143015927360.log) with Git blob `4e3b72351e6f732ff3813f55daa3302eec1af2e5` |

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD34FixedSecondChargeSpinColumn.lean` | `3e9254b91e9ac80c37e454b619bc0507e84eb94b` |
| `lean/diagnostics/P3AuxHardyG18HBD34OriginalFixedSecondChargeSpinColumnAudit.lean` | `99d0dbf314dbba6382e7eeb47c801fdb1db644e3` |
| `.github/workflows/bfss-g18hbd34-fixed-second-charge-spin-column-strict.yml` | `48ea33d066c3682c193c0afbc4bc68501a5155b9` |
| [R2 contract](G18HBD34_R2_FIXED_SECOND_CHARGE_SPIN_COLUMN_CONTRACT_2026_12_01.md) | `0d930fe310ed51b2484d9d33e44d82e8e32c7929` |

For a Haar-fixed state in the native charge domain, the original joint charge column intertwines the compact rotation action and the complexification of its real spinor factor. The proof extends the native forward and inverse plane identities to signed words and then to their compact closure.

For a Haar-fixed state \(u\) in the original Hamiltonian domain, the native result identifies the transforming columns with the actual closed outputs \(Q_a u\). The independent consumer verifies that each such output belongs to \(D(Q_a)\), that \(Q_a(Q_a u)=Hu\), and that the same vector satisfies the compact spinor covariance identity. The regulated Hardy estimate and its transfer through core approximation remain open.

The [R1 RED diagnosis](G18HBD34_R1_RED_DIAGNOSIS_2026_12_01.md) preserves the earlier strict lint failures and the original evidence.
