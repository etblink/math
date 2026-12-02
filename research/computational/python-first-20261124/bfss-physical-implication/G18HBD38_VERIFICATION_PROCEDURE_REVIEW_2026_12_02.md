# G18HBD38 verification procedure review and plan

December 2, 2026 Pacific. This review compares the original run evidence through G18HBD38 R2 and sets the procedure for the next weighted-pairing check.

## What the evidence supports

I inspected 29 archived strict runs across G18HBD27 through G18HBD37. All 11 green archives contain the completed native build, the independent audit and the qualification marker. The 18 red archives expose distinct failure mechanisms. The four G18HBD38 attempts reviewed below ended at the runner level and produced no native G18HBD38 proof result.

| Procedure or technique | Evidence | Implication for G18HBD38 |
| --- | --- | --- |
| Exact dependency and source pins, warnings as errors, separate native and paired audit roots | [G18HBD34 R2](G18HBD34_R2_GREEN_QUALIFIED_2026_12_01.md), [G18HBD36 R2](G18HBD36_R2_GREEN_QUALIFIED_2026_12_01.md), [G18HBD37 R5](G18HBD37_R5_GREEN_QUALIFIED_2026_12_01.md) | Keep the strict gate and require the independent consumer to import the compiled native result. |
| Build the audit's actual imports | [G18HBD36 R1](G18HBD36_R1_RED_DIAGNOSIS_2026_12_01.md) completed its native build but could not load an omitted audit import. G18HBD38 R2 reduced the scheduled build from 9,281 to 9,108 tasks by using the direct paired-data provider. | Build G18HBD37 and the direct paired-data provider explicitly. |
| Match large native expressions through typed arguments and small equalities | [G18HBD29 R3](G18HBD29_R3_RED_DIAGNOSIS_2026_12_01.md) timed out on the concrete existential witnesses. R4's abstract witness construction passed. [G18HBD35 R1](G18HBD35_R1_RED_DIAGNOSIS_2026_12_01.md) timed out in concrete specialization. R2 passed an explicitly typed graph pair and a local allowance. | If Lean reports a conversion timeout, use its declaration and goal to isolate the smallest concrete boundary. |
| Separate finite-sum algebra from native operator conversions | [G18HBD37 R3](G18HBD37_R3_RED_DIAGNOSIS_2026_12_01.md) and [R4](G18HBD37_R4_RED_DIAGNOSIS_2026_12_01.md) exhausted the same 800,000-heartbeat allowance. R5 passed by exposing the two unfolding equalities separately and matching the public terms directly. | Keep the weighted-pairing statements fixed and apply this technique only where a diagnostic identifies an expensive conversion. |
| Prefer the pinned API and narrow rewrites | [G18HBD32 R2](G18HBD32_R2_RED_DIAGNOSIS_2026_12_01.md), [G18HBD34 R1](G18HBD34_R1_RED_DIAGNOSIS_2026_12_01.md), and [G18HBD37 R2](G18HBD37_R2_RED_DIAGNOSIS_2026_12_01.md) expose deprecated or unused simp arguments and concrete rewrites that did not match. G18HBD37's scalar congruence passed in R3. | For a specific Lean error, confirm the lemma at the pinned revision and use explicit congruence or the smallest applicable rule. |

The same G18HBD38 R1 commit was run three times. Attempts [1](G18HBD38_R1_ATTEMPT_1_RUNNER_SHUTDOWN_2026_12_02.md) and [3](G18HBD38_R1_ATTEMPT_3_RUNNER_SHUTDOWN_2026_12_02.md) ended with recorded shutdown signals. [Attempt 2](G18HBD38_R1_ATTEMPT_2_RUNNER_COMMUNICATION_LOSS_2026_12_02.md) ended with lost runner communication. [R2](G18HBD38_R2_RUNNER_SHUTDOWN_2026_12_02.md) finished every dependency, then went quiet during the remaining candidate build and ended with another runner shutdown. Large builds had previously qualified, so total scheduled tasks alone cannot explain the interruption. The timing identifies the candidate as the next operation to observe. It does not establish why the runner stopped or which declaration was executing.

## Implemented plan for R3

1. Preserve the R2 original job log and all four attempt records. Keep the native source and independent consumer byte-for-byte fixed so the next run tests the verification procedure.
2. Build only the two exact direct dependencies. Upload a dependency checkpoint as soon as they finish so another runner loss can leave evidence before the candidate starts. The checkpoint is distinct from the final qualification archive.
3. Compile G18HBD38 directly with pinned Lean in Lake's environment. Name the module by its file path and package root, disable asynchronous elaboration for this invocation, and cap it at 150 seconds with a ten-second kill grace. Capture output and exit status without waiting for Lake to report the entire target. The cap is a diagnostic choice based on R2's roughly 198-second gap after its last completed dependency.
4. Require a newly written nonempty native module, record its checksum, and run the same independent consumer against it. Retain exact pins, the existing Lean heartbeat settings, strict lint and the four required axiom reports. Emit strict green only after every phase and the allowlist pass.
5. Use a reported Lean error to choose the next proof edit. A controlled command timeout calls for a narrower declaration-level diagnostic, and a runner loss leaves the theorem pending. The next mathematical gate depends on strict qualification of this pairing.

The new direct-compile procedure is staged for its first pinned Lean run. Local checks exercise the workflow and its failure handling.
