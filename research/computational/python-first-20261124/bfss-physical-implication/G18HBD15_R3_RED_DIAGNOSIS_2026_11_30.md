# G18HBD15 R3 original charge decomposition failure

November 30, 2026 Pacific. **RED.** [Run #46461557414](https://github.com/etblink/math/actions/runs/46461557414), job `141998889224`, tested main commit `a9fb45a8d919f06bd5f9e959f982066e47239774`. The source blob was `54441dbe125c7ad0901da0c09496156b270a6ddd` and the independent consumer blob was `10f075e50d1a4832be1049ac98cb5f117af88d84`.

Exact preflight and the pinned Lean and Mathlib restoration passed. The native build reached its final target (9050/9050). At line 36, `rfl` in `paired_charge_eq_kinetic_add` exhausted 600,000 heartbeats in `isDefEq` after the source charge and both typed summands had been unfolded. Lean reported `sorryAx` for that failed declaration. The separate `pairedKinetic_covariance` report listed `propext`, `Classical.choice` and `Quot.sound`. The failed native build stopped the job before the independent consumer.

The original Actions ZIP is [G18HBD15_R3_RED_46461557414.zip](https://chatgpt.com/library?file_id=libfile_2dfe6385ddc08191b84b86c98527af0d&account_id=personal). Its SHA-256 is `a6beea417dceeb51e924085010ced05a272f8574619c445ccb533cc52db9d228` and matches the Actions artifact digest. Its tested commit and blob manifest match the run. The [decoded original job log](G18HBD15_R3_original_job_141998889224.log) is preserved as Git blob `3dc787d3f4c91c9594558cea37ca160a37fa205e`.

R2 and R3 place the failure in the same source identity. The next candidate should prove the equality with the rank and algebra data as variables, then specialize it to the original paired data.
