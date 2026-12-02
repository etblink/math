# G18HBD38 R3 regulated weighted pairing candidate

G18HBD38 R3 is **STAGED_UNTESTED**. The [R2 shutdown record](G18HBD38_R2_RUNNER_SHUTDOWN_2026_12_02.md) preserves the last completed dependency and the runner exit. The [R2 contract](G18HBD38_R2_REGULATED_WEIGHTED_PAIRING_CONTRACT_2026_12_02.md) describes the native theorem and independent paired SU(2) audit, which carry forward byte-for-byte.

The [procedure review](G18HBD38_VERIFICATION_PROCEDURE_REVIEW_2026_12_02.md) compares the prior repairs and runner outcomes. The strict workflow builds the pinned direct imports with Lake, uploads a dependency checkpoint, then invokes the pinned Lean compiler directly in Lake's environment with synchronous elaboration and a 150-second command timeout for the G18HBD38 source. It saves the native diagnostics and requires a freshly generated, nonempty compiled module before running the independent audit against it. The dependency build log, candidate log, audit log, compiled module checksum, and qualification marker are retained in the evidence archive when the runner reaches upload.

Qualification still requires exact frozen source pins, a successful native compile and independent audit, and axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.
