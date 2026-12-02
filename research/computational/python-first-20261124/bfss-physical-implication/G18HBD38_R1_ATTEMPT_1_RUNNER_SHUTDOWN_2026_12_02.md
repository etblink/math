# G18HBD38 R1 attempt 1 runner shutdown

The first attempt of [run 46835695659](https://github.com/etblink/math/actions/runs/46835695659/attempts/1) concluded **RED** during dependency compilation. It tested commit `eccfbeaf1dc8b3d45cacdc88acf41568ba8ed7bd` on `etblink/math:main`. The exact preflight passed all 439 frozen blob pins and the pinned Lean and Mathlib setup succeeded.

GitHub reported that the runner received a shutdown signal. The build exited with code 143 before reporting a native G18HBD38 build or any of its axiom checks. The independent audit and strict qualification marker were absent. GitHub skipped the artifact-upload step and published no archive for this attempt. The candidate remains **STAGED_UNTESTED**. A retry of the original job was accepted on the same run and commit.

| Evidence | Verified value |
| --- | --- |
| [Original job 143303466421](https://github.com/etblink/math/actions/runs/46835695659/job/143303466421) | Runner shutdown at 2026-12-02 00:16:46 Pacific, exit 143 |
| Native source blob | `9e12d1d9b14fc4c17b727b6e89afa9c3ae4bc34d` |
| Independent consumer blob | `265a8cd964a3d8261c8855970b3334e385134eca` |
| Workflow blob | `7ce2cf7b351f496456f2ae916760a6f5ec45e46c` |
| [Decoded original GitHub Actions log](G18HBD38_R1_A1_original_job_143303466421.log) | Git blob `e1b769813477823547a848636eb6331cc8c04b8b` |
