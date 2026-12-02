# G18HBD42 R2 RED diagnosis

[Run #46990543423, attempt 1](https://github.com/etblink/math/actions/runs/46990543423) tested `3469cbcc839d1612b4c977b1cca2dc3a768091d4` on `main`. The 482-pin preflight passed and all 9,111 dependency jobs completed.

The native compiler printed all six checkpoints. The last was `correction_inner_integrable` at 23:13:28 UTC, after `generator_inner_integrable` and both typed sum lemmas. The direct native command timed out with exit 124 at 23:15:43 UTC before the axiom report for `originalRegulatedAnticommutator_integral_split`. Lean emitted no declaration error. The independent consumer was skipped.

The observed stall lies between the correction integrability checkpoint and the first public axiom report. The exact elaborator operation was unobserved. [R3](G18HBD42_R3_REGULATED_GENERATOR_ESTIMATE_CONTRACT_2026_12_02.md) isolates the pointwise split and the typed addition of the two integrals.

| Evidence | Exact locator |
| --- | --- |
| Native source, consumer, workflow | `2bec4fc1c199bd76893f88f3cda11308841efcd8`, `5f424e20838ea386357c5f2604178556cd5a6b5f`, `8936af280c38d5657b8823ec569ce42e4d3ed307` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_b2b66a5923ac819197923a71a198db0b&account_id=personal) | GitHub artifact 15666255847, 15,871 bytes, 9 entries. SHA-256 `45b1b022313c9f02b72d001e14f78ffcabfa97dbbc505438c538ab5937588e29` |
| [Original RED archive](https://chatgpt.com/library?file_id=libfile_98fdae0700a88191945dee791ed93669&account_id=personal) | GitHub artifact 15666415656, 16,818 bytes, 11 entries. SHA-256 `b0a30ee21be01a9e989581f4a3c8060471d69109857e6c1e66857da07c734d3e` |
| [Decoded job log](G18HBD42_R2_original_job_143856045855.log) | Git blob `994d1d66d4311e53a61e1416c435486f99d3bd6b` |

Both archive sizes, digests, and ZIP integrity checks passed.
