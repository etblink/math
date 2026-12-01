# G18HBD29 R2 strict RED diagnosis

December 1, 2026 Pacific. [Run 46600930611](https://github.com/etblink/math/actions/runs/46600930611), [job 142481669708](https://github.com/etblink/math/actions/runs/46600930611/job/142481669708), tested `main` commit `6f3c92e71a1a55d0539ae8227c4aae3f1635a7f0`. **RED_CONSUMER.**

Exact checkout, all 326 frozen pins, and pinned Lean and Mathlib restoration passed. The native build completed 9,207 jobs. Each of the two native theorems reported exactly `propext`, `Classical.choice`, and `Quot.sound`.

The independent consumer timed out at `isDefEq` after 200,000 heartbeats at line 26, where the proof assembled the two existential witnesses and projected their component equalities in the same expression. Its axiom report included `sorryAx`. The strict qualification checker was skipped.

R3 extracts the two component equalities through a generic lemma and then assembles the independent witness statement. The native source and heartbeat settings are unchanged.

| Tested object | Git blob |
| --- | --- |
| Workflow | `408c111d651abf09b058ebf9fb0717bf4e14d48d` |
| Native source | `0250ea63464650c3f3deec45ccc0e8c786433b9f` |
| Independent consumer | `8ec15ecbecda438c5767ab0518bb566c45706683` |

[Original job log](G18HBD29_R2_original_job_142481669708.log) · [Original artifact ZIP](https://chatgpt.com/library?file_id=libfile_e15a316e04bc819188bcd1d8dd6d8ea9&account_id=personal). Artifact `15463654844`, 30,094 bytes, SHA-256 `5d8a3941446d544fc87501827d891346031691adeea0c9431526ae1a370f581f`.
