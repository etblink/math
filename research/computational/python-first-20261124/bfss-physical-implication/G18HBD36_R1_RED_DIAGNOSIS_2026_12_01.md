# G18HBD36 R1 RED diagnosis

G18HBD36 R1 is **RED**. The strict workflow tested `64613f13ff755f1edfdb30c11a09812be8bb81f0` on `etblink/math:main`. All 418 frozen blob pins and the pinned Lean and Mathlib checks passed. The native build completed all 9,106 jobs. Each of its four axiom reports listed only `propext`, `Classical.choice`, and `Quot.sound`.

The independent audit stopped at its import header because `BFSSCSQF1OriginalNativeChargeForm.olean` was missing. The source blob for that module was already pinned. The Lake build had only requested the coefficient module, while the audit directly imports the original native charge-form module as well. The paired consumer theorem did not run, and the strict qualification marker was absent.

R2 adds the already-pinned native charge-form module to the Lake build targets before invoking the independent audit. The native and independent Lean sources, expected axiom roots, and allowlist carry forward.

| Evidence | Verified value |
| --- | --- |
| [Run 46796698372](https://github.com/etblink/math/actions/runs/46796698372) and [job 143172480466](https://github.com/etblink/math/actions/runs/46796698372/job/143172480466) | Native build succeeded, audit import failed, and original evidence uploaded |
| Original source blob | `ef66256593f41969676735053a81de0b1a607283` |
| Original independent consumer blob | `48f9291cb85d3a669a884400d5f57ae12e4d8c8d` |
| Original workflow blob | `f6f4854fcfd5738a06b11a40551cc272b6920fd8` |
| Original artifact | [RED archive](https://chatgpt.com/library?file_id=libfile_d0d694f05cec8191b51871c66f854334&account_id=personal), GitHub artifact 15565332077, 15,542 bytes, all nine ZIP entries passed CRC verification |
| Artifact SHA-256 | `0f5386b800f2821b3490680c3e5ee6b535db1713ef542be77b439bfd3e0a557f` |
| [Decoded original job log](G18HBD36_R1_original_job_143172480466.log) | Git blob `4cd7c2ae0f41feefa2ca61e67d86aadd7d09f572` |
