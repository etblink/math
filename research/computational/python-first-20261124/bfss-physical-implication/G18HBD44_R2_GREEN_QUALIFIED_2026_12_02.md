# G18HBD44 R2 green qualification

G18HBD44 R2 is **GREEN_QUALIFIED** as of December 2, 2026 Pacific. Strict attempt 1 tested `12a5e993b0b1ca5e962cbde13224dd9e79857776` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 47019653556](https://github.com/etblink/math/actions/runs/47019653556) and [job 143957865785](https://github.com/etblink/math/actions/runs/47019653556/job/143957865785) passed |
| Frozen preflight | All 500 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Dependencies and native compilation | Lake completed 9,039 dependency jobs. The direct native compile exited 0 |
| Native compiled module | SHA-256 `cf6440d98c6360ad8931b99123a9bff402387f2bbbcadd0a2a590b80937df97f`. The workflow verified the module before the independent audit |
| Axiom reports | Two native and two independent roots each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD44_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_11690c8cadc88191b1fb0666660ca307&account_id=personal) | GitHub artifact 15680105189, 17,390 bytes, 14 ZIP entries. SHA-256 `46a493aa98183a77c79e47a9d54b85e86c3adf468ac595032cfda3cb9aba9f76` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_e76cc4e3c9588191af34359575f0dcf8&account_id=personal) | GitHub artifact 15678639664, 15,623 bytes, 9 ZIP entries. SHA-256 `88f78b10f8243dd1983732b7e5d780808aa37aa49fef1003e20f9231280c4585` |
| [Decoded original Actions log](G18HBD44_R2_original_job_143957865785.log) | Git blob `77622696e7a3f202674c7d01addcb2f25e9d62dc` |

Both archives match the original SHA-256 digests and sizes. All ZIP entries passed integrity checks, and both tested-blob manifests agree with the exact candidate.

| Tested file | Git blob |
| --- | --- |
| `.github/workflows/bfss-g18hbd44-spin-finite-turns-strict.yml` | `6a202cf4020f4ff3bcfac6bb5d98b93afa4716ae` |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD44SpinFiniteTurns.lean` | `1a8bc186f269ca52b7f7f8e6b8ea815b580e9ef1` |
| `lean/diagnostics/P3AuxHardyG18HBD44OriginalSpinFiniteTurnsAudit.lean` | `a00e00ded283c442fd017f0f53591658ced097b2` |
| [R2 contract](G18HBD44_R2_SPIN_FINITE_TURNS_CONTRACT_2026_12_02.md) | `ab7ac8f06ec4e87bc9938a152eb98cb3c35ef085` |

For every nondegenerate plane \((i,8)\), let \(J=\gamma_i\gamma_8\). Lean identifies the complexified original real spin exponential with \(J\) at the spatial angle \(\pi\) and with \((I+J)/\sqrt{2}\) at \(\pi/2\). The independent audit checks both formulas for the literal paired SU(2) gamma data. These are the spin matrices in the [G18HBD43](G18HBD43_R1_GREEN_QUALIFIED_2026_12_02.md) intertwining hypotheses.

The next orbital check is the corresponding finite-flow identification at the two angles. The existing row convention in G18HBD8 gives the positive quarter-turn coordinate map \((X_i,X_8)\mapsto(-X_8,X_i)\). Formal identification of that orbital factor, construction of the intertwining smooth graph approximants, and the regulated generator estimate remain open. The [R1 diagnosis](G18HBD44_R1_RED_DIAGNOSIS_2026_12_02.md) preserves the original strict failure.
