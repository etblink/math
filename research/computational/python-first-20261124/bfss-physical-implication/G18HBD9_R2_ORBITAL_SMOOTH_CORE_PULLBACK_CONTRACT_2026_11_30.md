# G18HBD9 R2 orbital smooth-core position repair

November 30, 2026 Pacific. Baseline `af5e01fa9d1145aea1ab0ed10d80d54d4b1cf1df`. **STAGED_UNTESTED.** The [R1 diagnosis](G18HBD9_R1_RED_DIAGNOSIS_2026_11_30.md) records the clean forward and inverse pullback reports and the position-name failure. The [R1 contract](G18HBD9_ORBITAL_SMOOTH_CORE_PULLBACK_CONTRACT_2026_11_30.md) gives the intended original-core statements.

R2 qualifies every position reference in the production source and the independent consumer as `AlgebraData.position (N := 2)`, the operator defined in the pinned `Core.lean`. The orbital maps, coefficient orientation and proof strategy are retained.

Candidate source blob `2d1dc571c8fcdb5123a0291be4c2c4a5a817edb1` and consumer blob `53b7735aa7b5099150894735a1e219db7f2c7a2b`. The [manual workflow](../../../../.github/workflows/bfss-g18hbd9-orbital-smooth-core-pullback-strict.yml) requires the exact main SHA, 75 frozen pins, native build, independent consumer and the same five exact allowed-axiom reports.
