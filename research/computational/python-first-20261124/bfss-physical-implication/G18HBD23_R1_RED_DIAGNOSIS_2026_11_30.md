# G18HBD23 R1 strict RED diagnosis

November 30, 2026 Pacific. [Run 46551230906](https://github.com/etblink/math/actions/runs/46551230906), [job 142314851351](https://github.com/etblink/math/actions/runs/46551230906/job/142314851351), tested `main` commit `a21e2b595b93040fce4b79413ce33fe743f79813`. **RED_NATIVE.**

The exact-checkout preflight accepted all 179 frozen pins and dependency restoration passed. The native build stopped at the G18HBD23 module, target 9,129 of 9,129. At line 21, Lean could not resolve the unqualified `ColorVector` in the coordinate evaluation of `pairedGaugeData.spatialColor_boson`. The type is declared as `OAI.BFSSQuantum.AlgebraData.ColorVector` in [ColorLie.lean](../../../../lean/OAI/MathematicalPhysics/BFSS/ColorLie.lean).

Both exported commutation roots recorded `sorryAx` downstream of that failed proof. The independent consumer was skipped after the native failure.

| Tested object | Git blob |
| --- | --- |
| Workflow | `02580ed97d79f47eba5b324e4d1cfdfd52faa2cb` |
| Native source | `a804be290053fc25d395aae4816bb0859dcc2a25` |
| Independent consumer | `ebf0b4d00d6b6b113f919a21a9a92ce52356f6f0` |

[Original job log](G18HBD23_R1_original_job_142314851351.log) · [Original artifact ZIP](https://chatgpt.com/library?file_id=libfile_ba4a7efd73e0819198f2b983a562fcf5&account_id=personal). Artifact `15441648574`, 19,554 bytes, SHA-256 `79a43eb469098424609a2b1a62960f00e2bba00d694cc55841f40aaaef0264b6`.
