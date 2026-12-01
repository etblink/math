# G18HBD24 R2 strict RED diagnosis

November 30, 2026 Pacific. [Run 46560431334](https://github.com/etblink/math/actions/runs/46560431334), [job 142346202754](https://github.com/etblink/math/actions/runs/46560431334/job/142346202754), tested `main` commit `e09a7e93ba721ebabbe37cc5a1a7458741c82607`. **RED_NATIVE.**

The exact-checkout preflight accepted 193 frozen pins, and dependency restoration passed. The native module reported one source error. In the off-diagonal proof at line 88, the real-to-complex scalar rewrite completed. Lean delayed synthesis of `SMulWithZero ℂ ?m` at `zero_smul ℂ _` because the operator argument was unspecified. R2 cleared the R1 deprecated simp argument and scalar rewrite errors.

Both native roots reported `sorryAx` downstream of the failed proof. The independent consumer was skipped.

| Tested object | Git blob |
| --- | --- |
| Workflow | `0afd21c4cadb5503ba5936e30401d8f987978c2a` |
| Native source | `39785fbaf9c1d5ef0b5a603377024693a7628850` |
| Independent consumer | `6b05f5829f117648e0970764c708f0b42da36219` |

[Original job log](G18HBD24_R2_original_job_142346202754.log) · [Original artifact ZIP](https://chatgpt.com/library?file_id=libfile_6200c2a25df4819197f9ffa82375a44d&account_id=personal). Artifact `15446128654`, 23,631 bytes, SHA-256 `e5c8deb7df4d3cf27096c65ce34a6d14ea517bd56e51f8f79d73fb19443cea4a`.
