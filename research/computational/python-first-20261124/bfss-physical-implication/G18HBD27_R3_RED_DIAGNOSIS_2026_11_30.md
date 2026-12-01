# G18HBD27 R3 strict RED diagnosis

November 30, 2026 Pacific. [Run 46579700666](https://github.com/etblink/math/actions/runs/46579700666), [job 142410868790](https://github.com/etblink/math/actions/runs/46579700666/job/142410868790), tested `main` commit `360653477d8c4cfda706a46c4a1d286c5252c29b`. **RED_NATIVE.**

Exact checkout accepted 217 frozen pins and dependency restoration passed. Lean reported a deterministic `whnf` timeout at the declaration of `transport_physicalClosedGraph` on line 51 after 200,000 heartbeats. The diagnostic identifies the whole declaration. The native log reported no separate error at the abstract range helper. Both public declarations then reported an unknown private theorem during kernel checking. The independent consumer was skipped.

R4 replays the same proof with a bounded 2,000,000-heartbeat allowance on that private declaration. Its outcome will show whether that allowance is sufficient for the current proof.

| Tested object | Git blob |
| --- | --- |
| Workflow | `b11adf88a4e831fe02bf9a7c5ba15a395f29db6d` |
| Native source | `a39e5892638ddca59d5f7c181c235be58aa22e9d` |
| Independent consumer | `a8c6c51da920901bd785d8d37539be5abb3b8b27` |

[Original job log](G18HBD27_R3_original_job_142410868790.log) · [Original artifact ZIP](https://chatgpt.com/library?file_id=libfile_b11b7850dcbc81918d7a3467171fe6b9&account_id=personal). Artifact `15455198171`, 26,472 bytes, SHA-256 `c3c4229964780b49655c80d54e490ba2713b03d2bd386e294ece584810d0f14d`.
