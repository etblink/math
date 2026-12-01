# G18HBD29 R3 strict RED diagnosis

December 1, 2026 Pacific. [Run 46604469925](https://github.com/etblink/math/actions/runs/46604469925), [job 142493645233](https://github.com/etblink/math/actions/runs/46604469925/job/142493645233), tested `main` commit `234b14c143dd4501c5770e78d50196aaf22905c1`. **RED_CONSUMER.**

Exact checkout, all 328 frozen pins, and pinned Lean and Mathlib restoration passed. The native build completed 9,207 jobs. Both native theorems reported exactly `propext`, `Classical.choice`, and `Quot.sound`.

The independent consumer hit a deterministic `isDefEq` timeout at 200,000 heartbeats on line 30, which assembles the two concrete existential witnesses after component extraction. Its axiom report included `sorryAx`. The strict qualification checker was skipped.

R4 moves the existential witness construction into a generic lemma and checks the two concrete directions as separate goals. This is a consumer proof change with the same independent statement, native source, and heartbeat settings.

| Tested object | Git blob |
| --- | --- |
| Workflow | `f3aa8e8db8a96a37e431d5255b64954a50aed308` |
| Native source | `0250ea63464650c3f3deec45ccc0e8c786433b9f` |
| Independent consumer | `b9fe67d4e76fd2072faa91dd05c47606c71fa927` |

[Original job log](G18HBD29_R3_original_job_142493645233.log) · [Original artifact ZIP](https://chatgpt.com/library?file_id=libfile_84627a91a48c8191b82712455df00d76&account_id=personal). Artifact `15466972435`, 29,972 bytes, SHA-256 `eacc5e85f3b0a2adb80fb70a4d15ffc12555cc0b9a6c2b9aeab1740ac26a5f12`.
