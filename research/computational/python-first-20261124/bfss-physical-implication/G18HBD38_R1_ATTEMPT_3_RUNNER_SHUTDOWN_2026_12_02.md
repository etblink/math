# G18HBD38 R1 attempt 3 runner shutdown

[Run 46835695659, attempt 3](https://github.com/etblink/math/actions/runs/46835695659/attempts/3) concluded **RED** on the original candidate `eccfbeaf1dc8b3d45cacdc88acf41568ba8ed7bd` on `etblink/math:main`. Exact preflight passed all 439 blob pins and the pinned Lean and Mathlib setup succeeded.

GitHub recorded a runner shutdown at 01:50:16 Pacific on December 2, 2026, with exit code 143. The original native build log confirmed that G18HBD37 compiled and showed further output from the native charge-form dependency build. It contains no completed G18HBD38 build, candidate proof diagnostic, independent audit report, or strict qualification marker. The runner skipped the archive upload.

R2 changes the audit import and corresponding Lake target to the pinned module that defines `pairedAlgebraData` directly. The native Lean file, literal paired audit statement and proof, theorem roots, and strict axiom checks carry forward. The runner shutdown's underlying cause remains unknown.

| Evidence | Verified value |
| --- | --- |
| [Original job 143355731810](https://github.com/etblink/math/actions/runs/46835695659/job/143355731810) | Runner shutdown and exit 143 |
| R1 native source blob | `9e12d1d9b14fc4c17b727b6e89afa9c3ae4bc34d` |
| R1 independent consumer blob | `265a8cd964a3d8261c8855970b3334e385134eca` |
| R1 workflow blob | `7ce2cf7b351f496456f2ae916760a6f5ec45e46c` |
| [Decoded original job log](G18HBD38_R1_A3_original_job_143355731810.log) | Git blob `bd8d3c9c952d6861274a31d3b63ff1336dd247f1` |
