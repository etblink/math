# G18HBD38 R6 RED diagnosis

[Run 46930260734](https://github.com/etblink/math/actions/runs/46930260734) tested `5f2117aa6f6c2ebea56b9cf1161d28379b254f84`. All 452 frozen pins passed. Lake completed all 9,107 dependency jobs, and GitHub uploaded both evidence archives.

The symmetry theorem reported the three allowed axioms, and Lean reached both abstract pairing helper checkpoints. The concrete pointwise anticommutator lemma hit a deterministic `whnf` timeout at line 109 after 800,000 heartbeats. The integrated proof then lacked that declaration. Separately, the diagonal proof reached the equality of real parts after rewriting the integrated theorem but Lean rejected the `change Complex.reCLM _ = _` conversion. The native command exited 1. The independent audit did not run.

R7 moves finite-sum transport into a lemma over abstract fermion-valued lists. The native specialization supplies each exact summand and its equality explicitly, then reuses the G18HBD37 pointwise theorem. The diagonal proof distributes the real part through the sum using `map_sum` for `Complex.reCLM` and abstract complex-valued lists. Public statements, the independent audit, and command limits carry forward.

| Evidence | Verified value |
| --- | --- |
| [Original job 143636614807](https://github.com/etblink/math/actions/runs/46930260734/job/143636614807) | Deterministic Lean timeout, diagonal conversion error, and native exit 1 |
| Native source blob | `9fc0eb0f3914fc9b2c7e4fddfee29437bd6944cb` |
| Paired audit blob | `21b0fa25fced8c5f230620a5751bbb9ca2fc418f` |
| Workflow blob | `c05d8e712d87adde2c368ad1020f9060b21924a4` |
| [Original RED archive](https://chatgpt.com/library?file_id=libfile_4d610ec09e848191b6e62d92e373a5ee&account_id=personal) | Artifact 15634423922, SHA-256 `ad29b57768ab4c6d0729945560a3c52492bc4db3ba945092a0da5f5611dd0fcc` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_9bad29f6ea988191a0f8e00284d97158&account_id=personal) | Artifact 15634373584, SHA-256 `53865294ca07d894d52c3779f7b79486f35b08e22028922737fbd89690ac6673` |
| [Decoded original job log](G18HBD38_R6_original_job_143636614807.log) | Git blob `9dd0f4487fc7600e27d949fcb3b678b428a4c57d` |
