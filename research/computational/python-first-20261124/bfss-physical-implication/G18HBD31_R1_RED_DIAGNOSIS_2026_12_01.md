# G18HBD31 R1 strict RED diagnosis

December 1, 2026 Pacific. [Run 46687757824](https://github.com/etblink/math/actions/runs/46687757824), [job 142786371917](https://github.com/etblink/math/actions/runs/46687757824/job/142786371917), tested `main` commit `d0df8d75fb338b61e7728a07d947be128266bdbb`. **RED_NATIVE.**

Exact checkout, all 342 frozen pins, and pinned Lean and Mathlib restoration passed. The style linter rejected six uses of `letI` for propositional goals. Elaboration also rejected the two `Matrix.mem_orthogonalGroup_iff.mpr` applications and could not synthesize `IsTopologicalGroup RotationAmbient` for the mixed carrier. The closedness proof and the declarations that use the closure then produced downstream errors. All three native reports included `sorryAx`. The build halted before the independent consumer or the strict axiom checker.

R2 uses `let` for the local propositional instances. It presents the real orthogonal factors as unitary groups of real matrices, using `Unitary.mem_iff` and the equality of the real conjugate transpose with the transpose. This lets Mathlib use the topological unitary-group instances on all three factors. The generating matrices, signed word interpretation, and concrete orbit-closure assertion are the same.

| Tested object | Git blob |
| --- | --- |
| Workflow | `2f8a5b62cb62ecc9e3ef2f282f82356e3c5d5abb` |
| Native source | `c99b1663e41ef999437fcbe724c58835ad584f31` |
| Independent consumer | `9b55917f31ae907363b29e734651f5af06a1559e` |

[Original job log](G18HBD31_R1_original_job_142786371917.log) · [Original artifact ZIP](https://chatgpt.com/library?file_id=libfile_a91e3b8ac67c8191a584fb5ca6907ea8&account_id=personal). Artifact `15509968830`, 30,541 bytes, SHA-256 `e2b0ceb1e0354faa5f43d2c17168a6727ca6c3bd79d8b4180ea9ffa46157b962`.
