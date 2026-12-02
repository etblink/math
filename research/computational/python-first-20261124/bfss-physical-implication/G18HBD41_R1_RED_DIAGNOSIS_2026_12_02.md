# G18HBD41 R1 RED diagnosis

[Run #46973649621, attempt 1](https://github.com/etblink/math/actions/runs/46973649621) tested `c6957b21febe094e9dd1dc7ac6d33f3cb4596f42` on `main`. The 473-pin frozen preflight passed, and Lake completed all 9,110 dependency jobs. The native source compiled with exit code 0. Both native roots reported exactly `propext`, `Classical.choice`, and `Quot.sound`.

The independent consumer stopped with a deterministic `isDefEq` timeout at the default 200,000-heartbeat budget in both public declarations. Lean reported the failures at lines 24 and 32. The independent compilation exited 1 before the qualification checks. The native evidence and failed audit are preserved together.

Both R1 declarations relied on direct conversion between the consumer's `literalCorrection` and the native correction inside the integral. The bound also passed the literal ninth-axis moment directly. R2 isolates the correction conversion in one pointwise equality and explicitly folds the moment hypothesis.

| Evidence | Exact locator |
| --- | --- |
| Tested native source | Git blob `a464f1cd56e6445db636ec0cc471881c8143603f` |
| Tested independent consumer | Git blob `ba7ea908dc5f80fa6d504e3f7266dfffd056dce0` |
| Tested workflow | Git blob `e5ba1bb56fcc3b0789cc8477a7d89c6276c798e2` |
| Native compiled module | SHA-256 `b05782e9725a1306f741c562f2a0dd713fb5b8753f1fe9d1266a28fce36826b6` |
| [Dependency checkpoint](run-evidence/G18HBD41_R1_DEPENDENCIES_46973649621.zip) | GitHub artifact 15656758699, 16,412 bytes, 9 entries. SHA-256 `a992cdf496558887462d81f9fb342b4145a2649fa81b43931f2d62d7269f89f0` |
| [Original RED archive](run-evidence/G18HBD41_R1_RED_46973649621.zip) | GitHub artifact 15656004115, 17,989 bytes, 13 entries. SHA-256 `9e1e9620692aef1b52de396fa7e4929af6bb71e843a00d32ce051860d3afcee8` |
| [Decoded job log](G18HBD41_R1_original_job_143795015809.log) | Git blob `e8ace4d18b73bb767ca32da3e34dac853ecd9c0f` |

Both archives match GitHub's recorded size and SHA-256 digest, and all ZIP entries pass their integrity checks.
