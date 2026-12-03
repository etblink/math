# G18HBD42 R5 RED diagnosis

[Run #47002216408, attempt 1](https://github.com/etblink/math/actions/runs/47002216408) tested `0f515b00dc41cb4e0df6120df21a1325c4906b63` on `main`. The 488-pin preflight passed and all 9,111 dependency jobs completed.

The native compiler printed the nine earlier checkpoints, ending at `integral_scalar_split` at 00:34:53 UTC on December 3. It timed out with exit 124 before the newly added `originalRegulatedAnticommutator_integral_split` checkpoint or either axiom report. The 50,000-heartbeat setting produced no diagnostic. The independent consumer was skipped.

The evidence places the stall before the public split checkpoint. The exact elaborator or kernel operation is unobserved. The [R6 contract](G18HBD42_R6_REGULATED_GENERATOR_ESTIMATE_CONTRACT_2026_12_02.md) defines the pair integral once and uses it in a generic split theorem and its original-source specialization.

| Evidence | Exact locator |
| --- | --- |
| Native source, consumer, workflow | `f7e4e188e9c7503b7ccf69a40cec72049977e110`, `5f424e20838ea386357c5f2604178556cd5a6b5f`, `19a12dc0d245c473fe9b3686d32742f30ab55d10` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_0d182474f1e081919a00a93d9c376309&account_id=personal) | GitHub artifact 15669844139, 15,537 bytes, 9 entries. SHA-256 `5910e988406249e0cd86647ff28ee4b1daf44a58cf646f3034060f90efc527a3` |
| [Original RED archive](https://chatgpt.com/library?file_id=libfile_b88f7fdf34248191a12c4679a1a7d354&account_id=personal) | GitHub artifact 15671485969, 16,630 bytes, 11 entries. SHA-256 `5ce45c607882a9c09ed3884a2ec5dae18ae262c84dc475ec4737b6f6be6fd96b` |
| [Decoded job log](G18HBD42_R5_original_job_143897655823.log) | Git blob `59cfbd371d8e0a9fd9c4674396243dc4273d94e9` |

Both ZIPs match GitHub's recorded byte sizes and SHA-256 digests and passed ZIP integrity checks.
