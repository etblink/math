# G18HBD45 R2 RED diagnosis

[Run #47025825128, attempt 1](https://github.com/etblink/math/actions/runs/47025825128) tested `3ac7ec16180855a9d1e27af3b9a023308757dc93` on `etblink/math:main`. All 511 frozen pins passed and Lake completed all 9,041 dependency jobs.

The R1 algebra errors were resolved. Both native orbital roots reported exactly `propext`, `Classical.choice`, and `Quot.sound`. The native compile exited 1 because the strict linter rejected unnecessary tactic sequencing at lines 45 and 89. The independent consumer was skipped.

R3 places `abel` on its own line after each of the two simplifier calls. The original theorem statements, consumer, and strict checks are preserved.

| Evidence | Exact locator |
| --- | --- |
| Native source | Git blob `179f089845b5fd3a6d50361b878aeb4d002dcd67` |
| Independent consumer | Git blob `4469d13391e073abd6176b8992c2fc0d5fa112b3` |
| Workflow | Git blob `ad8678dde1148d2ee5377a5d1331ea54186e9084` |
| [G18HBD45_R2_DEPENDENCIES_47025825128.zip](run-evidence/G18HBD45_R2_DEPENDENCIES_47025825128.zip) | GitHub artifact 15682426401, 15,669 bytes, 9 entries. SHA-256 `9856f97c9361f157d898fff7bae75792b0e4e379cd5dc4c353d08933836289c8` |
| [G18HBD45_R2_RED_47025825128.zip](run-evidence/G18HBD45_R2_RED_47025825128.zip) | GitHub artifact 15681472741, 16,698 bytes, 11 entries. SHA-256 `29f2c41c32194b00b62a2893642afe8ea796d202d3b669e213866a2a4c2ff7aa` |
| [Decoded original Actions log](G18HBD45_R2_original_job_143978367542.log) | Git blob `70de26f5729a8e725ef992f98cf0b99b4bbed887` |

The original ZIPs match both recorded digests and sizes and passed entry integrity checks. Both tested-blob manifests match the exact run.
