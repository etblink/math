# G18HBD38 R2 regulated weighted pairing candidate

G18HBD38 R2 is **STAGED_UNTESTED**. The [R1 attempt 3 diagnosis](G18HBD38_R1_ATTEMPT_3_RUNNER_SHUTDOWN_2026_12_02.md) records a runner shutdown before the build reported a G18HBD38 proof result. The previous two attempts also ended at the runner level.

The [R1 contract](G18HBD38_REGULATED_WEIGHTED_PAIRING_CONTRACT_2026_12_01.md) still describes the exact native theorem and independent paired SU(2) check. R2 imports the pinned paired theta module directly in the consumer and builds that module before the audit. It defines the same `pairedAlgebraData` that the audit uses. The native Lean module and the independent theorem statement and proof are identical to R1.

Strict qualification requires the pinned Lean and Mathlib, exact frozen blobs, a successful native build and independent audit, and axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.
