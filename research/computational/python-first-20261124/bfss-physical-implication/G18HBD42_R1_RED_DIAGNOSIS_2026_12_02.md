# G18HBD42 R1 RED diagnosis

[Run #46983254331, attempt 1](https://github.com/etblink/math/actions/runs/46983254331) tested `c423f506cbcb38a34d2c2b47bc4f9bb6ec276fe1` on `main`. The 480-pin preflight passed and all 9,111 dependency jobs completed. The dependency checkpoint was saved before direct native compilation.

The native command reached its 150-second wall-clock limit and exited 124. The native log contains package checkout warnings. It contains no declaration error or axiom report from the candidate. The independent consumer step was skipped. The failure is a controlled native-command timeout. The available log gives no declaration-level location.

| Evidence | Exact locator |
| --- | --- |
| Tested native source | Git blob `4dcce490e5280591623fd81dbe91bdf2406f4635` |
| Tested independent consumer | Git blob `5f424e20838ea386357c5f2604178556cd5a6b5f` |
| Tested workflow | Git blob `c68dbc16c7c2e19dddc8f817464c627e746b1a99` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_a1939c15cc008191bdd1811107933a7d&account_id=personal) | GitHub artifact 15662855313, 15,639 bytes, 9 ZIP entries. SHA-256 `ae61540bbbd838bb4c22d5043a23556dbcaa39ff17d1f5bf2034d8ae5eda4756` |
| [Original RED archive](https://chatgpt.com/library?file_id=libfile_b3a9e5991fb881918b15254ea5717281&account_id=personal) | GitHub artifact 15662725706, 16,159 bytes, 11 ZIP entries. SHA-256 `fac7f0a5e57e891e3e8fed1710149794114d8327b7b0ab3b69b230fc2d1305b0` |
| [Decoded original job log](G18HBD42_R1_original_job_143829919012.log) | Git blob `85d97bcb81f989212bcc82ca9ef59b7a83996e0c` |

Both archives match the provider's digests and pass ZIP integrity checks. The [R2 contract](G18HBD42_R2_REGULATED_GENERATOR_ESTIMATE_CONTRACT_2026_12_02.md) records the typed finite-sum evaluation and native checkpoints for the next attempt.
