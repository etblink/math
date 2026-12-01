# G18HBD32 R1 RED diagnosis

G18HBD32 R1 is **RED**. The strict workflow tested `6acbee9175c160fca80ca28e633daa2c2b90c6e2` on `etblink/math:main`. Checkout, all 351 frozen pins, and restoration of Lean 4.34.1 and the pinned Mathlib passed. The G18HBD32 native target failed after its dependencies built. All seven native reports included `sorryAx`, and the independent consumer was skipped.

| Location in the tested source | Diagnostic |
| --- | --- |
| 26 | The rewrite for `Matrix.blockDiagonal 1` did not match a constant function with value the identity matrix. |
| 42, 51, 56, 58, 64 | The implicit matrix index and scalar left the coercion of `Matrix.toEuclideanCLM` to a function unresolved. |
| 76, 87 | Elaboration failed to identify the continuous entry and the uncurried orbital map with the corresponding composed functions. |
| 112 | The identity rewrite did not match the projected spatial component of the unit rotation triple. |
| 178 | The strict linter rejected unnecessary goal focusing in the plane generator proof. |

R2 supplies the finite orbital index and real scalar explicitly, uses the typed identity on the color-indexed family, and spells out the reductions for the continuity and unit proofs. It replaces goal focusing in the generator proof with equality transport. The original action, theorem statements, independent consumer, and axiom allowlist are carried into R2.

| Evidence | Verified value |
| --- | --- |
| [Run 46707379942](https://github.com/etblink/math/actions/runs/46707379942) and [job 142857153250](https://github.com/etblink/math/actions/runs/46707379942/job/142857153250) | Native target failed and original evidence upload succeeded |
| Original source blob | `62f37423c77f410f59321137bf7e6dead8d932cf` |
| Original independent consumer blob | `6d89f7d120ce984c33f48d7913e3f93a811b3ae2` |
| Original workflow blob | `1fc59575b3ced9830ad5ae3c0f9f6d0dd44d1d46` |
| Original artifact | GitHub artifact 15521667842, 32,180 bytes, eight entries passed CRC verification |
| Artifact SHA-256 | `c4d34ed70cb6bfedd1d7105b2297a23c70a21622436509529ccd96ce49173690` |
| [Decoded original job log](G18HBD32_R1_original_job_142857153250.log) | Git blob `810d61de3cf1bae4d45124b6f98804d966a64951` |

[Original RED archive](https://chatgpt.com/library?file_id=libfile_5028fc40a8d48191a138ad9c93cb1492&account_id=personal)
