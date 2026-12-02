# G18HBD37 R2 RED diagnosis

G18HBD37 R2 is **RED** on the exact candidate `074f2daace04d7d7d2414acb6f36846fea5f85ca`. All 428 frozen blob pins and the pinned Lean 4.34.1 and Mathlib checks passed. The native Lean module failed, so the independent audit did not run.

The positive-regulator smoothness and gradient declarations reported only the permitted axioms. The cutoff product rule failed because `rw [hc]` did not match the displayed scalar subterm after simplification. The four-plane proof exceeded Lean's default 200,000-heartbeat budget at weak-head normalization while elaborating the first sum with the concrete source charge and tau terms.

R3 transports the scalar equality through the fermion-valued expression by congruence. It moves both finite-sum distribution and the exchange of the two sums into a proof over abstract linear maps, then specializes to the original charge and the existing single-plane identity. The four-plane specialization has a local limit of 800,000 heartbeats. The same public statements, independent consumer, strict axiom allowlist, and CI command time limits are used.

| Evidence | Verified value |
| --- | --- |
| GitHub | [Run 46815805486](https://github.com/etblink/math/actions/runs/46815805486) and [job 143236995703](https://github.com/etblink/math/actions/runs/46815805486/job/143236995703) |
| R2 native source blob | `55c492af03d6be88c0e878b7406b1ebefa88d851` |
| R2 consumer blob | `9b722bc6d3de5fb7ab8dcb578a4a271dadbdfa57` |
| R2 workflow blob | `41f18f39c687296aff50fa246960e62812bc1343` |
| Original archive | [R2 RED evidence](https://chatgpt.com/library?file_id=libfile_679353ea63648191ad4a7ab78b83e791&account_id=personal), GitHub artifact 15574496863, 36,656 bytes, all eight ZIP entries passed CRC verification |
| Archive SHA-256 | `b8c2e490b2c66ba8af157c19a70b528254db4cdc6231a557db402f9acc096d3e` |
| [Decoded original job log](G18HBD37_R2_original_job_143236995703.log) | Git blob `3025e80f11cf9ca474714d35ad9cd39b0a5bd621` |
