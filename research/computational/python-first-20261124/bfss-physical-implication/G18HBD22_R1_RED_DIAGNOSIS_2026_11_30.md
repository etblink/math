# G18HBD22 R1 strict RED diagnosis

November 30, 2026 Pacific. [Run 46536762997](https://github.com/etblink/math/actions/runs/46536762997), [job 142264640534](https://github.com/etblink/math/actions/runs/46536762997/job/142264640534), tested commit `e22af0ab68a8fc7f13c3a926af5d2d401254ffb4`. **RED_NATIVE.**

Exact-checkout preflight verified 170 frozen pins, and dependency restoration passed. The native Lean build stopped on three unsolved goals in the staged source.

| Line | Proof step | Remaining goal |
| --- | --- | --- |
| 52 | Move real row coefficients into the complex finite sum | Generic `map_sum` and `map_mul` simplification left pointwise real-to-complex casts unmatched with `Complex.ofRealHom` on the local matrix entries. |
| 54 | Apply real row orthogonality | In the equal-index branch, simplification exposed the complex sum of coefficient squares before the real orthogonality equality could rewrite it. |
| 82 | Evaluate the finite sum of charge coordinates | The sum reduced to `y β`, leaving its equality with the local definition of the rotated charge coordinate. |

The continuity root reported `propext`, `Classical.choice`, and `Quot.sound`. The failed core and closed graph roots reported `sorryAx`. The independent consumer was skipped after the native failure.

| Candidate object | Git blob |
| --- | --- |
| Workflow | `40bdf887fdfa03ee631c0f5f737fc161765fe880` |
| Native source | `46685088f3924707b01d710f6b509b1e24055e68` |
| Independent consumer | `689aa14da03e68e979dd0cd0288386508fb3f0af` |

The original [job log](G18HBD22_R1_original_job_142264640534.log) and [artifact ZIP](https://chatgpt.com/library?file_id=libfile_20730d326ed08191a5abb3e1d10611ab&account_id=personal) are preserved. Artifact ID `15434902771`, 21,782 bytes, SHA-256 `1889197eced592d945e99fc8084c2e5855e780470366f3efefa84122f12e263f`.
