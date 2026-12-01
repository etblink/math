# G18HBD28 R1 strict RED diagnosis

November 30, 2026 Pacific. [Run 46590122369](https://github.com/etblink/math/actions/runs/46590122369), [job 142445639247](https://github.com/etblink/math/actions/runs/46590122369/job/142445639247), tested `main` commit `051a49a6fa95c8a0e58ea67c20a7535b064e2e40`. **RED_NATIVE.**

Exact checkout, all 240 frozen pins, and pinned Lean and Mathlib restoration passed. The first native error was `Unknown identifier «T₀».domain` at line 62. Lean treated each unparenthesized projection as a qualified identifier, producing the same error at lines 63, 72, and 73. The two native axiom reports then included `sorryAx`. The native build stopped before the independent consumer and strict axiom checker.

R2 writes `(T₀).domain` in the two native statements and the independent consumer. RD1B already uses this parenthesized projection syntax for its local Hamiltonian notation.

| Tested object | Git blob |
| --- | --- |
| Workflow | `608672bed316207ac2308cb2e46f5a456aee530d` |
| Native source | `eec10db4541200e7a2324c8eba894a3609b1b9cd` |
| Independent consumer | `e52af1426951fcf8358c0d0b022d2ebf03d28485` |

[Original job log](G18HBD28_R1_original_job_142445639247.log) · [Original artifact ZIP](https://chatgpt.com/library?file_id=libfile_8fc8643db050819187a282f975c0f47c&account_id=personal). Artifact `15459657566`, 27,215 bytes, SHA-256 `5e461ab0c695821f940d1f5fd7c6dc438df4fb52f91b7c2a125b3b2c56d1ee16`.
