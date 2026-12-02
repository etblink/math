# G18HBD38 R1 attempt 2 runner communication loss

[Run 46835695659, attempt 2](https://github.com/etblink/math/actions/runs/46835695659/attempts/2) concluded **RED** after 1 hour, 1 minute, and 9 seconds. The rerun tested the original candidate `eccfbeaf1dc8b3d45cacdc88acf41568ba8ed7bd` on `etblink/math:main`.

The checkout, frozen preflight, and pinned Lean and Mathlib setup succeeded. GitHub's run annotation reported that the hosted runner lost communication with the server. The job ended in failure with the native build and independent consumer step still listed as in progress. The annotation does not identify the cause of the communication loss.

The artifact list was empty and GitHub returned `BlobNotFound` for the [original job 143318322057](https://github.com/etblink/math/actions/runs/46835695659/job/143318322057) log when checked after the failure. This attempt provides no proof diagnostic or qualification evidence. The candidate remains **STAGED_UNTESTED**. GitHub accepted a third attempt on the original commit.

| Tested file | Git blob |
| --- | --- |
| Native source | `9e12d1d9b14fc4c17b727b6e89afa9c3ae4bc34d` |
| Independent consumer | `265a8cd964a3d8261c8855970b3334e385134eca` |
| Strict workflow | `7ce2cf7b351f496456f2ae916760a6f5ec45e46c` |

The [attempt 1 receipt](G18HBD38_R1_ATTEMPT_1_RUNNER_SHUTDOWN_2026_12_02.md) preserves the preceding shutdown and its available log.
