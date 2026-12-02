# G18HBD37 R4 RED diagnosis

G18HBD37 R4 is **RED** on `db30d60282781a58c662b37a87b05e73c5af9a4c`. The exact preflight passed all 432 frozen blob pins with the pinned Lean and Mathlib. The native source failed, so the independent audit did not run.

The smoothness, gradient, cutoff product rule, and pointwise tau application each reported only `propext`, `Classical.choice`, and `Quot.sound`. Lean accepted the explicit single-plane proof and the specialization of the finite-sum lemma. The sole native error was a deterministic timeout at `whnf` on line 160 while `exact h` matched that proof against the unfolded four-plane goal. Both anticommutator axiom reports inherited `sorryAx` from the failed proof.

R5 passes the public tau family and total generator to the abstract finite-sum lemma. The lemma handles the two relations to the single-plane sums as separate equalities, so its specialized statement has the public native expressions on both sides. The existing local 800,000-heartbeat budget still applies.

| Evidence | Verified value |
| --- | --- |
| GitHub | [Run 46826103311](https://github.com/etblink/math/actions/runs/46826103311) and [job 143271448113](https://github.com/etblink/math/actions/runs/46826103311/job/143271448113) |
| R4 native source blob | `f8fd45521974b492c976b1ac94991dc3c5c5a4e3` |
| R4 independent consumer blob | `9b722bc6d3de5fb7ab8dcb578a4a271dadbdfa57` |
| R4 workflow blob | `7c9a2296b5aa5bbc1cc9b309d1c353e58b2abec4` |
| Original archive | [R4 RED evidence](https://chatgpt.com/library?file_id=libfile_2bf13f0acbc88191b728e350705764b3&account_id=personal), GitHub artifact 15578916989, 36,470 bytes, all eight ZIP entries passed CRC verification |
| Archive SHA-256 | `472c8d7d39abff53e245cfa5e4757d2401b3a824f58926a00f31dda782f419d5` |
| [Decoded original job log](G18HBD37_R4_original_job_143271448113.log) | Git blob `dc0c94f80e2a86197c7084b17dab64b65d1e52fa` |
