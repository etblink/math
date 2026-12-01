# G18HBD33 R1 RED diagnosis

G18HBD33 R1 is **RED**. The strict workflow tested `594ac0302781a06e9df2a9f13ff37ac399845187` on `etblink/math:main`. All 360 frozen blob pins and the pinned toolchain checks passed. The native build stopped on two type mismatches in the norm bounds. All seven native reports included `sorryAx`, and the independent consumer was skipped.

| Location in the tested source | Diagnostic |
| --- | --- |
| 75 | The bound for the raw Haar average did not match the goal stated using the underlying linear map in `mkContinuous`. |
| 83 | The same bound did not match the goal stated using the packaged continuous-linear projection in `opNorm_le_bound`. |

R2 identifies the raw average in both goals before simplifying the factor of one. This follows the existing full-\(L^2\) gauge average proof. The action, theorem statements, consumer and axiom allowlist carry forward to R2.

| Evidence | Verified value |
| --- | --- |
| [Run 46733603538](https://github.com/etblink/math/actions/runs/46733603538) and [job 142951367379](https://github.com/etblink/math/actions/runs/46733603538/job/142951367379) | Native target failed and the original evidence upload succeeded |
| Original source blob | `9020ea6f03128afafc5ff288e2d98157a74c2a3f` |
| Original independent consumer blob | `14cce2fa683af7e4a2e61ad589e428b8f0f61e98` |
| Original workflow blob | `7efc72d416a0605d4a4bfd12bd13723b9e905085` |
| Original artifact | [RED archive](https://chatgpt.com/library?file_id=libfile_b05bcac4309c8191a5d958768059a50f&account_id=personal), GitHub artifact 15535573629, 30,695 bytes, eight entries passed CRC verification |
| Artifact SHA-256 | `4f9cb9a480ab3f0ce46a6a2d6e7a98756786506a6b4f6ddb4bd1c6f982c71aec` |
| [Decoded original job log](G18HBD33_R1_original_job_142951367379.log) | Git blob `770af6709b6bbbbd0ef42528a94f58a12becb5c7` |
