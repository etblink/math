# G18HBD32 R2 RED diagnosis

G18HBD32 R2 is **RED**. The strict workflow tested `c698dde2cd8201d1714ae6ceef60b8e11c76477a` on `etblink/math:main`. The 353 frozen pins and pinned toolchain restoration passed. The G18HBD32 native target failed, all seven reports included `sorryAx`, and the independent consumer was skipped.

| Location in the tested source | Diagnostic |
| --- | --- |
| 50 | The unitary subtype rewrite did not match the ambient matrix product `↑a * star ↑a`. |
| 85 and 87 | Strict warnings rejected deprecated `if_pos` and `if_neg`. |
| 97 | Definitional equality timed out while elaborating the uncurried orbital evaluation. |
| 121 | The unused-tactic linter identified a redundant `change` in the identity proof. |

R3 uses the ambient unitary identities stated for members, updates the two conditional rewrites, and types the continuous argument and evaluation maps separately. A scoped heartbeat allowance applies to the continuity proof. It also removes the redundant tactic.

| Evidence | Verified value |
| --- | --- |
| [Run 46714210300](https://github.com/etblink/math/actions/runs/46714210300) and [job 142881707614](https://github.com/etblink/math/actions/runs/46714210300/job/142881707614) | Native target failed and original evidence upload succeeded |
| Original source blob | `8cf5fcd3c401c7f94217361ad7b20acadc5e9e1a` |
| Original independent consumer blob | `6d89f7d120ce984c33f48d7913e3f93a811b3ae2` |
| Original workflow blob | `b433694fb5dd3a28497b9bc2bc4d17a62707f05d` |
| Original artifact | GitHub artifact 15526411085, 30,500 bytes, eight entries passed CRC verification |
| Artifact SHA-256 | `358ee3a63abc238d89ed07a93a3489f6c2fcdd28f7f3b4529c96246028c49d50` |
| [Decoded original job log](G18HBD32_R2_original_job_142881707614.log) | Git blob `b6ebe47b6f5c8ba5c92d08ead529131e2f65ef1b` |

[Original RED archive](https://chatgpt.com/library?file_id=libfile_222a926ab7ac8191893e63a82bdad3bc&account_id=personal)
