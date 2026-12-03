# G18HBD49 R2 pointwise Haar average contract

**Status**. R2 candidate, pending strict manual CI on canonical `etblink/math:main`.

## Mathematical scope

[G18HBD48 R1](G18HBD48_R1_GREEN_QUALIFIED_2026_12_03.md) identifies the original smooth orbit columns in full L² and bounds their supports by a common closed ball. G18HBD49 uses the same orbital action, inverse spin coefficients and normalized Haar measure to show that the orbit depends continuously on both rotation and bosonic coordinate. The compact rotation group lets us curry the orbit into continuous functions of rotation. Passing through Haar L¹ makes pointwise integration continuous in the bosonic coordinate.

The independent consumer applies the common support bound and continuity on the original bosonic space to obtain `MemLp` at exponent 2. The next obligations are smoothness, identification of the pointwise average's L² class with G18HBD47, physical gauge equivariance and graph-norm approximation.

## R2 changes

Assign explicit domains to the orbital-coordinate projection, the rotation slice, and the L¹ integration operator. Close the finite-sum evaluation with definitional reduction of the evaluation map. Give the two affected continuity proofs local heartbeat limits of 600,000 while retaining the 150-second native compile timeout. The original statements and independent audit carry forward from R1.

## Exact qualification

- Native roots `pairedSmoothColumnOrbit_jointContinuous` and `pairedPointwiseColumnAverage_continuous`.
- Independent root `original_pointwise_column_average_memLp`.
- Manual workflow `bfss-g18hbd49-pointwise-haar-average-strict.yml` on `main` with the exact candidate SHA. Frozen preflight checks 560 Git blob pins including the G18HBD48 source, audit, workflow and qualification. The preflight also pins the [R1 diagnosis](G18HBD49_R1_RED_DIAGNOSIS_2026_12_03.md), R1 contract, original job log and both original artifacts.
- Compile the exact native source with Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Check the independent consumer against that compiled artifact with strict warnings. Accept only the declared axiom reports, each restricted to `propext`, `Classical.choice` and `Quot.sound`.
- Preserve the dependency checkpoint and original attempt artifacts. The marker `BFSS_G18HBD49_SOURCE_INDEPENDENT_STRICT_GREEN` is required for qualification.
