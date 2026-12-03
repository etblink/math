# G18HBD44 R1 RED diagnosis

[Run #47015623640, attempt 1](https://github.com/etblink/math/actions/runs/47015623640) tested `9d29d66212dc9398c75b04302ea15f23fa416d41` on `main`. The 495-pin frozen preflight passed, and Lake completed all 9,039 dependency jobs.

The native source emitted both expected axiom reports with `propext`, `Classical.choice`, and `Quot.sound`. Under warnings-as-errors, Lean 4.34.1 rejected the deprecated `if_neg` call at line 86 and recommended `ite_eq_right`. The native step exited 1, and the independent consumer and qualification were skipped. The independent consumer contains the same deprecated call.

| Evidence | Exact locator |
| --- | --- |
| Native source | Git blob `e57139bb2372947a5c9f532c02639fb196221c7d` |
| Independent consumer | Git blob `cfbd271e96291b74bc904fe9d0fe6b1dc7889a87` |
| Workflow | Git blob `5126f43309c38101d2828e9c8ce8ba81ca9c0119` |
| [G18HBD44_R1_DEPENDENCIES_47015623640.zip](run-evidence/G18HBD44_R1_DEPENDENCIES_47015623640.zip) | GitHub artifact 15676682807, 15,698 bytes, 9 entries. SHA-256 `837b045c0dbb0ef7eabe1d7005677ca4fdf6cc501bc582587eb09aba56020156` |
| [G18HBD44_R1_RED_47015623640.zip](run-evidence/G18HBD44_R1_RED_47015623640.zip) | GitHub artifact 15676782620, 16,644 bytes, 11 entries. SHA-256 `36ca4b86ec7b14d4e754bcb2147ddd9b36fc1d772553b57da73b2cd6db4292f4` |
| [Decoded job log](G18HBD44_R1_original_job_143944285580.log) | Git blob `28d405ef212d2fc17720f3c529fba3fb7279e54a` |

Both archives match the recorded sizes and SHA-256 digests. All ZIP entries passed integrity checks.
