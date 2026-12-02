# G18HBD41 R2 green qualification

G18HBD41 R2 is **GREEN_QUALIFIED** as of December 2, 2026 Pacific. Strict attempt 1 tested `f418f267304d1adb10a8c30a9e5354382d1d089b` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 46979039121](https://github.com/etblink/math/actions/runs/46979039121) and [job 143814592995](https://github.com/etblink/math/actions/runs/46979039121/job/143814592995) succeeded |
| Frozen preflight | All 475 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Dependencies and native compilation | Lake completed all 9,110 dependency jobs. The direct native compile exited 0 |
| Native compiled module | SHA-256 `b05782e9725a1306f741c562f2a0dd713fb5b8753f1fe9d1266a28fce36826b6`. The workflow verified this module before running the independent consumer |
| Axiom reports | Two native and two independent roots each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD41_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_4b9756a665ac8191a1086b193457be7a&account_id=personal) | GitHub artifact 15660506790, 17,096 bytes, 14 entries. SHA-256 `7dbcc0189049a8a0b9c37accc81f7665cf5291ebca5236cc08cf17caa4408f20` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_63798b7b028c81918a8be9d1bbb516b1&account_id=personal) | GitHub artifact 15658974507, 15,518 bytes, 9 entries. SHA-256 `e4feee3afeddd9b3f82905c35f5557a8dc0378a0504589d143b87b685be8ec85` |
| [Decoded original Actions log](G18HBD41_R2_original_job_143814592995.log) | Git blob `697c5dcbdf1695cb5b2a3fae3c9a82031b508dab` |

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD41RegulatedCutoffCorrection.lean` | `a464f1cd56e6445db636ec0cc471881c8143603f` |
| `lean/diagnostics/P3AuxHardyG18HBD41OriginalRegulatedCutoffCorrectionAudit.lean` | `d275bba9794e910faa1fe7da7b656355ca69aed4` |
| `.github/workflows/bfss-g18hbd41-regulated-cutoff-correction-strict.yml` | `e648ff40bbb19b67defb0e5bea2d95cec89ad43f` |
| [R2 contract](G18HBD41_R2_REGULATED_CUTOFF_CORRECTION_CONTRACT_2026_12_02.md) | `2d8c0299230f4ddc883cb62f896b03bf6ff52bf9` |

Lean identifies the literal G18HBD38 cutoff correction integral with \(2i\) times the sum of the weighted Xi–tau Hilbert inner products on the original smooth core for a positive regulator. The transferred bound on its absolute real part is \(2\sqrt{8/28}\) times the squared norm of the original bounded reciprocal action, under the exact ninth-axis moment premise. The independent consumer checks the literal paired SU(2) correction, including the sign and factor, and states the moment in the original coordinates.

The [R1 diagnosis](G18HBD41_R1_RED_DIAGNOSIS_2026_12_02.md) preserves the independent conversion timeouts and original evidence. R2 uses an explicit pointwise equality for the correction and folds the moment premise before applying the native bound. The generator estimate, the ninth-axis moment and generator eigenvalue on the required spinor columns, and the convergent graph approximants remain open.
