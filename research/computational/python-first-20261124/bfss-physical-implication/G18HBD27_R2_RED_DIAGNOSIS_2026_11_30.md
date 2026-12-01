# G18HBD27 R2 strict RED diagnosis

November 30, 2026 Pacific. [Run 46576321366](https://github.com/etblink/math/actions/runs/46576321366), [job 142399587237](https://github.com/etblink/math/actions/runs/46576321366/job/142399587237), tested `main` commit `1f37005343b310f09d1b457c0a30140c46d1b086`. **RED_NATIVE.**

Exact checkout accepted 215 frozen pins and dependency restoration passed. R2 passed the earlier concrete graph-pair stage. Its only native source error was a deterministic `whnf` timeout at line 59 while applying that equality to the dependent invariant-core witness in `Function.Semiconj`. Lean reached the 200,000-heartbeat limit. Both public axiom reports contained `sorryAx` downstream of this failure. The independent consumer was skipped.

R3 proves preservation of the range of a restricted map at abstract types and instantiates it with the existing BFSS graph-pair equality. The AU/AP closure description and `Set.MapsTo.closure` still supply the extension to the physical closed graph.

| Tested object | Git blob |
| --- | --- |
| Workflow | `a8a96be85699331c5aa100020ff4dc5ccb68cf61` |
| Native source | `268421ab3379d66b5d4ecced927b9ee112f05b40` |
| Independent consumer | `a8c6c51da920901bd785d8d37539be5abb3b8b27` |

[Original job log](G18HBD27_R2_original_job_142399587237.log) · [Original artifact ZIP](https://chatgpt.com/library?file_id=libfile_8628bbb42c6081918239f3daa19a26b0&account_id=personal). Artifact `15453134751`, 26,473 bytes, SHA-256 `8ce74406f2b6d0a58074267e0bd82ae52295642b989d1606780d1f49e5fada5b`.
