# G18HBD38 R2 runner shutdown

[Run 46858491019](https://github.com/etblink/math/actions/runs/46858491019) concluded **RED** on `48fe8e6bbabefa5705fc8831d2cecefea52a92fa`. Exact preflight passed all 443 frozen blob pins, and the pinned Lean and Mathlib setup succeeded.

The shorter R2 build reported 9,107 of 9,108 jobs completed. Its last completed module was G18HBD37. Roughly three minutes later, GitHub recorded a runner shutdown at 02:30:43 Pacific on December 2, 2026, and the process exited with code 143. No G18HBD38 proof diagnostic, independent audit result, or strict qualification marker appeared. GitHub skipped the artifact upload. The underlying cause of the shutdown remains unknown.

R3 builds the pinned imports first and compiles the exact candidate directly with Lean in Lake's environment. It captures candidate diagnostics separately and checks the resulting native module before compiling the same independent audit. Both Lean files carry forward byte-for-byte.

| Evidence | Verified value |
| --- | --- |
| [Original job 143381198496](https://github.com/etblink/math/actions/runs/46858491019/job/143381198496) | Runner shutdown and exit 143 |
| R2 native source blob | `9e12d1d9b14fc4c17b727b6e89afa9c3ae4bc34d` |
| R2 independent consumer blob | `21b0fa25fced8c5f230620a5751bbb9ca2fc418f` |
| R2 workflow blob | `c3811a7edf90cb722a800b92b0e35ef887cdb520` |
| [Decoded original job log](G18HBD38_R2_original_job_143381198496.log) | Git blob `15fdb2cf61cb0c30cfbd9fea10758203ffea18bf` |
