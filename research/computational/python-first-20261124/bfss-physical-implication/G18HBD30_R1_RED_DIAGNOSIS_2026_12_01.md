# G18HBD30 R1 strict RED diagnosis

December 1, 2026 Pacific. [Run 46667594394](https://github.com/etblink/math/actions/runs/46667594394), [job 142713716803](https://github.com/etblink/math/actions/runs/46667594394/job/142713716803), tested `main` commit `af7115799205466a977aaf6606fb699c03f8e9fe`. **RED_NATIVE.**

Exact checkout, all 335 frozen pins, and pinned Lean and Mathlib restoration passed. The sole native source diagnostic was the unused-section-variable linter at line 51 of `fold_word_pair`. The generic word helper inherited `[NormedAddCommGroup E]` and `[NormedSpace ℂ E]`, which its proof does not use. Warnings-as-errors stopped the native build before the independent consumer and qualification checker. Both native axiom reports listed exactly `propext`, `Classical.choice`, and `Quot.sound`.

R2 binds the helper’s carrier independently of the normed-space section variable. The proof still uses the same induction and pair equality, and the strict linter stays enabled.

| Tested object | Git blob |
| --- | --- |
| Workflow | `15c9bec9f129c8cdd3fd90adc1e85d19a778f6bf` |
| Native source | `ee5f1f1b4da51af283f7948969c8296f87180baa` |
| Independent consumer | `034e468e3e4e785d378864fecb9bc43b62b045e1` |

[Original job log](G18HBD30_R1_original_job_142713716803.log) · [Original artifact ZIP](https://chatgpt.com/library?file_id=libfile_288f6aa5cce481918b852d10e36776ff&account_id=personal). Artifact `15500652281`, 30,782 bytes, SHA-256 `cacd335d4e913aca74b854d2501576ab0e7349520e3cc0b11fbb560df70e3525`.
