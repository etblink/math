# G18HBD34 R1 RED diagnosis

G18HBD34 R1 is **RED**. The strict workflow tested `805539c68660237b1ee3c716c26d7f3ce1c74232` on `etblink/math:main`. All 385 frozen blob pins and the pinned Lean and Mathlib checks passed.

The identity proof passed simplification at both branches. Strict lint rejected the unused explicit `Matrix.one_apply` argument on lines 60 and 62. Both native axiom reports listed exactly `propext`, `Classical.choice`, and `Quot.sound`. The native build returned failure, and the independent consumer was skipped.

R2 removes the two redundant arguments. The original theorem statements and the independent audit carry forward to strict requalification.

| Evidence | Verified value |
| --- | --- |
| [Run 46745503513](https://github.com/etblink/math/actions/runs/46745503513) and [job 142993991908](https://github.com/etblink/math/actions/runs/46745503513/job/142993991908) | Native lint failed and the original evidence upload succeeded |
| Original source blob | `35c507274b78ce8d1b1cddb08391ded35f128c01` |
| Original independent consumer blob | `99d0dbf314dbba6382e7eeb47c801fdb1db644e3` |
| Original workflow blob | `162951a8b5234fa552ff639febf147f0d5afa6ed` |
| Original artifact | [RED archive](https://chatgpt.com/library?file_id=libfile_2cdd1c4de60c8191acbad68b982d3daf&account_id=personal), GitHub artifact 15542338195, 48,082 bytes, eight entries passed CRC verification |
| Artifact SHA-256 | `effea880c7b9f0cd49048c4d362048bd678e65e836d2e51f2af0c366d767050f` |
| [Decoded original job log](G18HBD34_R1_original_job_142993991908.log) | Git blob `aa45a24e2c61967c795786df5f00eb075f7cfd25` |
