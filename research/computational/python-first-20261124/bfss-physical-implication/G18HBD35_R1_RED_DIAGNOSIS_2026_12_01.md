# G18HBD35 R1 RED diagnosis

G18HBD35 R1 is **RED**. The strict workflow tested `d230fa8d9501153e2449f24ed4effa1cc1edeeb4` on `etblink/math:main`. All 392 frozen blob pins and the pinned Lean and Mathlib checks passed.

Native Lean reached the default 200,000-heartbeat limit at `whnf` while applying the graph-limit theorem to the original second-charge pair on line 146. The exact rational cap, scalar mixed estimate, and graph-limit theorem each reported only `propext`, `Classical.choice`, and `Quot.sound`. The second-charge specialization reported `sorryAx` after timing out, and the independent consumer was skipped.

R2 gives the original ambient graph pair an explicit type, supplies it directly to the graph-limit theorem, and scopes an 800,000-heartbeat allowance to the second-charge specialization. The original theorem statements, graph-approximation premise, independent consumer, and strict axiom allowlist carry forward.

| Evidence | Verified value |
| --- | --- |
| [Run 46769297854](https://github.com/etblink/math/actions/runs/46769297854) and [job 143078288760](https://github.com/etblink/math/actions/runs/46769297854/job/143078288760) | Native specialization timed out and original evidence upload succeeded |
| Original source blob | `bec63b6231587d944e0b415066a513e5b106ccbe` |
| Original independent consumer blob | `c1de5fae6c4e6f27932931338860a6d6fa51c016` |
| Original workflow blob | `7047ff1ef1699d235a6e03c875e156848735fee7` |
| Original artifact | [RED archive](https://chatgpt.com/library?file_id=libfile_5ffaf8f2a1188191aed08a650f50b6f7&account_id=personal), GitHub artifact 15553784113, 47,900 bytes, all eight ZIP entries passed CRC verification |
| Artifact SHA-256 | `1e71d87d8eba3622b7e14a53951dbb1a33c3a23fb0796c1bf1b5df0478f7ec25` |
| [Decoded original job log](G18HBD35_R1_original_job_143078288760.log) | Git blob `e3726b8f0373daa672f627def083df573bd13529` |
