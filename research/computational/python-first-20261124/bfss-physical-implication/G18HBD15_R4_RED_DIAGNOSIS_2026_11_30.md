# G18HBD15 R4 independent kinetic covariance audit failure

November 30, 2026 Pacific. **RED.** [Run #46465334305](https://github.com/etblink/math/actions/runs/46465334305), job `142012372730`, tested main commit `a7d7fe6f6fff14d60308457df00e1d38dd0912d2`. The native source blob was `07fb035bf0e2b60b3f3b80ba791e3d32d06318aa` and the independent consumer blob was `10f075e50d1a4832be1049ac98cb5f117af88d84`.

Exact preflight and pinned Lean and Mathlib restoration passed. The native build succeeded across all 9,050 jobs. Both `paired_charge_eq_kinetic_add` and `pairedKinetic_covariance` reported exactly `propext`, `Classical.choice` and `Quot.sound`. This establishes that the rank-parametric proof repaired the native decomposition.

The independent consumer timed out at `whnf` with the default 200,000 heartbeats at line 19, the declaration of `original_paired_kinetic_covariance`. It attempted to transfer the native covariance theorem by implicit definitional equality with the separately written concrete SU(2) kinetic sum. The axiom report appeared after the error. The consumer exited nonzero and strict qualification did not run.

The original Actions ZIP is [G18HBD15_R4_RED_46465334305.zip](https://chatgpt.com/library?file_id=libfile_9a6cf41078748191bd34325b3d424dba&account_id=personal). Its SHA-256 is `15d05f58b6ea68b740190c062938aeb098b13775d66eb29079b9a366dfad5fc8` and matches the Actions artifact digest. Its tested SHA and blob manifest match the run. The [decoded original job log](G18HBD15_R4_original_job_142012372730.log) is preserved as Git blob `0e98c8ad60cb65c3b748de78dafa5efe1b3bfe93`.

The next audit can compare the two literal formulas for variable rank and algebra data and transport covariance with an explicit equality after specialization.
