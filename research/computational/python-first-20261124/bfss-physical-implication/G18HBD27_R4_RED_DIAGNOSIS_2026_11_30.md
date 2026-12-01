# G18HBD27 R4 strict RED diagnosis

November 30, 2026 Pacific. [Run 46582932427](https://github.com/etblink/math/actions/runs/46582932427), [job 142421727744](https://github.com/etblink/math/actions/runs/46582932427/job/142421727744), tested `main` commit `eac4da5f7f7db20cdaa5e990b9e307ad0f69037c`. **RED_NATIVE.**

Exact checkout, all 219 frozen pins, and pinned Lean and Mathlib restoration passed. The first native error was a deterministic `whnf` timeout at the declaration of `transport_physicalClosedGraph` on line 52. R4 reached 2,000,000 heartbeats after R3 reached 200,000 in the same declaration. Both public roots then reported an unknown private theorem during kernel checking. The native build exited before the independent consumer or the strict axiom checker ran.

R5 proves the range and closure step with the algebra and gauge data as parameters. The two public roots specialize that proof to the original paired data using the existing smooth-core pair equality.

| Tested object | Git blob |
| --- | --- |
| Workflow | `04d01b2e4439002e40079cf7f60066a9f1a87035` |
| Native source | `91a886cb5436dfadb4a4dc634a0b0ca74431b14d` |
| Independent consumer | `a8c6c51da920901bd785d8d37539be5abb3b8b27` |

[Original job log](G18HBD27_R4_original_job_142421727744.log) · [Original artifact ZIP](https://chatgpt.com/library?file_id=libfile_386bd1e274008191a1cd203c4312f9d4&account_id=personal). Artifact `15456343532`, 27,046 bytes, SHA-256 `d554b4ea5581b56d101f4a0693bf86829328e29e0259c34afd0e76d2e5f77032`.
