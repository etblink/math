# G18HBD49 R3 pointwise Haar average contract

**Status.** R3 candidate pending strict manual CI on `etblink/math:main`.

[G18HBD48 R1](G18HBD48_R1_GREEN_QUALIFIED_2026_12_03.md) identifies the L² image of each individual smooth orbit and bounds its support by a common closed ball. G18HBD49 checks joint continuity of the pointwise orbit, continuity of its normalized Haar average, and square integrability under that support bound.

R3 uses named maps and explicit composition in the orbital and Fock evaluation proof. This follows the composition pattern already qualified in G18HBD32. It then applies the pinned Mathlib theorem `continuous_parametric_integral_of_continuous` on the compact paired rotation group, with integration over the whole group. The finite-sum evaluation from R2 and all three public statements carry forward. See the [R2 failure record](G18HBD49_R2_RED_DIAGNOSIS_2026_12_03.md).

- Native roots `pairedSmoothColumnOrbit_jointContinuous` and `pairedPointwiseColumnAverage_continuous`.
- Independent root `original_pointwise_column_average_memLp`.
- Manual workflow `bfss-g18hbd49-pointwise-haar-average-strict.yml` on `main` with the exact candidate SHA and 565 frozen Git blob pins.
- Compile the exact native and consumer sources with Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Accept the declared axiom reports only when each is restricted to `propext`, `Classical.choice` and `Quot.sound`. The native timeout remains 150 seconds.
- Preserve both artifact checkpoints and require `BFSS_G18HBD49_SOURCE_INDEPENDENT_STRICT_GREEN`.

Smoothness, identification of the pointwise average's L² class with G18HBD47, physical gauge equivariance and graph-norm approximation remain open.
