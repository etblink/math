# G18HBD27 R1 strict RED diagnosis

November 30, 2026 Pacific. [Run 46572851644](https://github.com/etblink/math/actions/runs/46572851644), [job 142387961943](https://github.com/etblink/math/actions/runs/46572851644/job/142387961943), tested `main` commit `cd72442056fdd6fb08ed019611f396d981585ae1`. **RED_NATIVE.**

Exact checkout accepted 212 frozen pins and dependency restoration passed. The native proof reached the conversion from an invariant-core range witness to the concrete pair `F q ∈ C` at line 39. Lean exhausted 200,000 heartbeats in `isDefEq` and then reported a `whnf` timeout for the enclosing private theorem. Both public declarations failed downstream because the private theorem was unavailable to the kernel. The independent consumer was skipped.

The repair isolates transport of one explicit graph pair, then rewrites to the established range description of the original physical graph and applies the generic range and closure steps.

| Tested object | Git blob |
| --- | --- |
| Workflow | `c9d7efa96d3a0e76175ecb7c52cc30521d1f66b9` |
| Native source | `086f27e3991722606bc02b6d81fb9bd8a51b841d` |
| Independent consumer | `a8c6c51da920901bd785d8d37539be5abb3b8b27` |

[Original job log](G18HBD27_R1_original_job_142387961943.log) · [Original artifact ZIP](https://chatgpt.com/library?file_id=libfile_de04d6fc67cc8191b92c9dc85f421763&account_id=personal). Artifact `15451864275`, 26,754 bytes, SHA-256 `b76e2ffd6ced89cc7fba58745eec33f4362d5895e364d55e3bde9ada67cb040b`.
