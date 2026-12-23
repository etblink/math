# FIXED52-BY R1 RED: runner shutdown during the OAI build; all 309 segments passed (2026-12-22)

**Run [51170827078](https://github.com/etblink/math/actions/runs/51170827078), attempt 1, RED** on candidate
`7fdca37ec2d60e1771576c9c6f7cffc1918bdf7d`. Contract:
[FIXED52_BY_NATIVE_SEED_CHARACTERIZATION_CONTRACT_2026_12_22.md](FIXED52_BY_NATIVE_SEED_CHARACTERIZATION_CONTRACT_2026_12_22.md).
Job logs stored in [fixed52_by_run_51170827078/](fixed52_by_run_51170827078/).

## What happened

- **Segment shards: all 8 GREEN** (21:11–21:44 UTC, 25–33 min each). Each printed `BFSS_FIXED52_BY_SEGMENTS_k_PASS`;
  39 + 39 + 39 + 39 + 39 + 38 + 38 + 38 = 309 `MODULE ExactSeg… PASS` lines, so every certificate segment was compiled
  strictly and replayed by stock `leanchecker` in CI.
- **Final job: RED, not a mathematical failure.** Preflight passed (`BFSS_FIXED52_BY_PREFLIGHT_PASS`), Lean and Mathlib
  were restored, and the OAI build (BW's `oai` mode, unchanged) started at 21:48:49. At 22:25:25, after 36.6 minutes and
  with no error output from `lake`, the log shows "The runner has received a shutdown signal" and exit code 143 (SIGTERM).
  The evidence-upload step did not run, so no final receipt exists.
- The identical step passed in BW run 50716249847 in 32 minutes. The qualifier did not fail an assertion; the step was
  terminated from outside.

## Diagnosis

Cause: the hosted runner was shut down while the OAI build ran. A GitHub-side runner shutdown (preemption or service
restart) is the most likely reading; memory exhaustion of the VM cannot be excluded from the log, but the same 57-target
build passed in BW on the same runner type. **No change to the candidate is warranted by this evidence.**

## Next step

Dispatch the same workflow again, freshly, on the current main head (a dispatch always runs the head of `main`, and the
workflow requires `candidate_sha` to equal it). The workflow, qualifiers, modules, data and BW files are byte-identical to
`7fdca37`; only records changed. Use a fresh dispatch, not "re-run failed jobs": the
final job downloads shard artifacts named with the run attempt, so a re-run of the final job alone would find no shard
artifacts and fail by design). If the final job is terminated again in the OAI step, the next candidate will lower
the OAI build's parallelism; that would be a recorded change.

## Status

FIXED52-BY is **not qualified**. The 309 segment kernel checks passing in CI is recorded as CI evidence for those
modules within a RED run; it does not qualify the theorem.
