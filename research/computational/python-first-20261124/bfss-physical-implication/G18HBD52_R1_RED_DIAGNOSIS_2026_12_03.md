# G18HBD52 R1 red diagnosis

December 3, 2026 Pacific. [Run #47185641480](https://github.com/etblink/math/actions/runs/47185641480), attempt 1, tested `30fd450d20b73e1250789c39a7e3ed927aed24fb` on `etblink/math:main`. [Job 144536736752](https://github.com/etblink/math/actions/runs/47185641480/job/144536736752) passed frozen preflight and completed 9,356 dependency jobs. The previously qualified G18HBD51 audit compiled as an import. The G18HBD52 native check exited 1 before the independent G18HBD52 consumer ran.

The first causal error is at native line 56. Inside the range-subset proof, the goal contains the applied lambda `(fun w => pairedPlaneWordAction w (coreToL2 f)) w`. Lean's `rw [← heq]` does not find its displayed right-hand side `pairedPlaneWordAction w (coreToL2 f)` in that target. The reported `sorryAx` follows from the failed proof. R2 explicitly changes the goal to the beta-reduced membership statement before the same rewrite.

| Evidence | Verified provider receipt |
| --- | --- |
| [Original red archive](run-evidence/G18HBD52_R1_RED_47185641480.zip) | Artifact 15768278490, 49,343 bytes, 12 entries. SHA-256 `6f23db5c7370bd9844428b8c0bd43c2b91f42a23cd66dd7e0f9088c47098c997` |
| [Original dependency checkpoint](run-evidence/G18HBD52_R1_DEPENDENCIES_47185641480.zip) | Artifact 15768403244, 48,412 bytes, 10 entries. SHA-256 `20deeec49c8ab51deee51237816d40ae73c9f85ad96a987d0e7010911912df88` |
| [Decoded original job log](G18HBD52_R1_original_job_144536736752.log) | Git blob `75e9215862627fd1641beea19d13719a4628ddab` |

Both archives match the provider digests, pass ZIP integrity checks, and preserve the exact tested SHA and source manifest.
