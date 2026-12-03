# G18HBD42 R4 RED diagnosis

[Run #46999059567, attempt 1](https://github.com/etblink/math/actions/runs/46999059567) tested `75bdbff39271e10ecbc4b52e8cf7fb255f01b2e1` on `main`. The 486-pin preflight passed and all 9,111 dependency jobs completed.

The native compiler printed all nine checkpoints, ending with `integral_scalar_split` at 00:12:16 UTC on December 3. It emitted no Lean error. The native command exited 124 at its 150-second wall-clock limit before the public integral-split axiom report. The independent consumer was skipped.

The last checkpoint confirms the scalar integration helper. The available log does not distinguish elaboration of the public declaration from processing its first axiom report. The [R5 contract](G18HBD42_R5_REGULATED_GENERATOR_ESTIMATE_CONTRACT_2026_12_02.md) records explicitly typed integrands and a checkpoint between those two stages.

| Evidence | Exact locator |
| --- | --- |
| Native source, consumer, workflow | `edbd0fbea53543b2e2602f63824c33feef86327f`, `5f424e20838ea386357c5f2604178556cd5a6b5f`, `822386f4c91b74e200cdd1ef719d43c19f420428` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_58b524960a9481918f828ef55b1dafd7&account_id=personal) | GitHub artifact 15670665178, 15,715 bytes, 9 entries. SHA-256 `b6084e1237f6b40513938a0d23036d5788b9e198bfbc8e72764a8f0997539d86` |
| [Original RED archive](https://chatgpt.com/library?file_id=libfile_843efb4c6e188191a45174c314663e88&account_id=personal) | GitHub artifact 15669853766, 16,808 bytes, 11 entries. SHA-256 `908fea3e083bf940623eea032702bad5e3aa25844e389962b322170182627782` |
| [Decoded job log](G18HBD42_R4_original_job_143886348906.log) | Git blob `517831147f16a5f84ad6ec83801df08eeea99b27` |

Both ZIPs match GitHub's recorded byte sizes and SHA-256 digests and passed ZIP integrity checks.
