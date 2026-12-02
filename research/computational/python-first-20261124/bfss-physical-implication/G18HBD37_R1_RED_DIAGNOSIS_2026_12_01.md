# G18HBD37 R1 RED diagnosis

G18HBD37 R1 is **RED** for the exact candidate `f6efc5131715af24bebbe7ce577952cdee07fbd1` on `etblink/math:main`. Both attempts used the same Lean source and workflow.

Attempt 1 stopped during the native build with exit 143 in the captured job view. The last two visible Lean records were `#check` output from the unchanged L6G6L dependency, and both previously appeared verbatim in the G18HBD36 qualified build. A timeout or other interruption was suspected. GitHub did not make a downloadable log or evidence archive for this attempt available when checked, so the underlying termination cause is unresolved.

Attempt 2 passed the exact preflight with 426 frozen blob pins, Lean 4.34.1, and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. It compiled L6G6L and reached the candidate. The native build failed and the independent consumer did not run.

| Diagnostic | R2 repair |
| --- | --- |
| The squared-norm smoothness lemma could not be resolved through dot notation | Supply Mathlib's explicit real scalar parameter |
| Cutoff correction reported the deprecated application lemma, an unused simp argument, and a remaining scalar equality | Use the current application lemma and rewrite the complex scalar equality explicitly |
| The four-plane sum theorem hit Lean's deterministic kernel timeout | Prove the distribution over four planes once for abstract linear maps, then instantiate it with the original operators and reuse the qualified single-plane identity |
| The final sum proof left the cutoff product rule unreduced | Rewrite the product rule explicitly for each spinor summand and use additive commutativity to place the correction last |

| Evidence | Verified value |
| --- | --- |
| GitHub | [Run 46804456255](https://github.com/etblink/math/actions/runs/46804456255), [attempt 1 job](https://github.com/etblink/math/actions/runs/46804456255/job/143198846891), [attempt 2 job](https://github.com/etblink/math/actions/runs/46804456255/job/143220921834) |
| R1 native source blob | `61400ebcf87ffebd98679f3118b4922e13a08762` |
| R1 independent consumer blob | `9b722bc6d3de5fb7ab8dcb578a4a271dadbdfa57` |
| R1 workflow blob | `c08be2c8e99029bbb470277fbdae4626c0f12fbe` |
| Attempt 2 archive | [Original RED evidence](https://chatgpt.com/library?file_id=libfile_a73f853a3c588191a0881d1c1aa58a6c&account_id=personal), GitHub artifact 15572356752, 37,011 bytes, all eight ZIP entries passed CRC verification |
| Archive SHA-256 | `6ed4018e87c487b1c720ed583c1db6c47d465a9d47a2edd897ece43e74b1c994` |
| [Decoded attempt 2 job log](G18HBD37_R1_A2_original_job_143220921834.log) | Git blob `55d1fa859006c4ece552e4de3a8deb35f22eefca` |
