# G18HBD38 R3 attempt 2 RED diagnosis

[Run 46864369597, attempt 2](https://github.com/etblink/math/actions/runs/46864369597/attempts/2) tested `52c276e072c642aadc468b7440f86a743c416528`. All 446 frozen pins and the pinned Lean and Mathlib setup passed. Lake completed all 9,107 dependency jobs and GitHub uploaded the dependency checkpoint.

The direct Lean compilation reported that the four-plane tau rewrite had no matching subterm in the weighted-tau symmetry proof. Unfolding `realCutoff` had exposed a dependent smoothness proof whose function expression could not be matched at the tactic's transparency level. The remaining simplification lemmas were unused after the cutoff evaluation failed to match. The diagnostic command reached the 150-second wall-clock limit and returned 124. The consumer was skipped. The available log does not identify what occupied the remaining compile time.

R4 gives the weighted tau a pointwise application lemma proved by definitional equality. The symmetry proof evaluates the multiplier through that lemma, uses the existing G15 fiber symmetry, and transports the real weight by congruence. The pairing proof reuses the application lemma for each spinor summand. Axiom reports now follow their native declarations so an interrupted compile can expose completed checks. The public theorem statements, independent paired audit, and diagnostic timeout carry forward.

| Evidence | Verified value |
| --- | --- |
| [Original job 143585729458](https://github.com/etblink/math/actions/runs/46864369597/job/143585729458) | Direct Lean error and controlled exit 124 |
| R3 native source | `9e12d1d9b14fc4c17b727b6e89afa9c3ae4bc34d` |
| R3 paired audit | `21b0fa25fced8c5f230620a5751bbb9ca2fc418f` |
| R3 workflow | `664a7cc2a996e923a650ff6ed60360468d86803e` |
| [Original RED archive](https://chatgpt.com/library?file_id=libfile_5cfd612b4fa08191a7fcff6b824b50c9&account_id=personal) | Artifact 15627995139, 11 entries, SHA-256 `ca184aa9aa6977a4a708313692f62a3eed868f4122f640d1cc38055bd8095ff9` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_c61aa44c465881918b84699ae325ea48&account_id=personal) | Artifact 15627136167, 9 entries, SHA-256 `aeebf075408615f0c818e47e64f039950dd15685d8d5d0e7fd2e750402c61086` |
| [Decoded original job log](G18HBD38_R3_A2_original_job_143585729458.log) | Git blob `ee8438e269974893243376b40981c2f412b90127` |
