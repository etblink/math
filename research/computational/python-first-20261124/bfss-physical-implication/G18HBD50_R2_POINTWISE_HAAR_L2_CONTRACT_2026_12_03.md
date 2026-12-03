# G18HBD50 R2 pointwise Haar average in L²

**Status.** R2 candidate pending strict manual CI on `etblink/math:main`.

The [G18HBD48 orbit representation](G18HBD48_R1_GREEN_QUALIFIED_2026_12_03.md) identifies the Hilbert-space average as the integral of the L² images of the smooth orbit columns. The [G18HBD49 pointwise construction](G18HBD49_R3_GREEN_QUALIFIED_2026_12_03.md) gives a continuous, square-integrable average under the common support bound.

G18HBD50 uses joint continuity and the common compact support to apply Fubini to the orbit. Pairing the Hilbert integral with constant indicators of finite-measure sets gives the same set integrals as the pointwise average. These set integrals determine the representative almost everywhere. The independent consumer checks equality of the resulting L² element with the original G18HBD47 spin-column Haar average.

R2 uses the pinned `memLp_congr_ae` theorem with the native almost-everywhere equality to construct the independent consumer's `MemLp` witness. The native source and theorem statements carry forward from R1. See the [R1 diagnosis](G18HBD50_R1_RED_DIAGNOSIS_2026_12_03.md).

- Native roots `pairedSmoothColumnOrbit_coreToL2_integrable` and `pairedSpinColumnAverage_ae_eq_pointwise`.
- Independent root `original_pointwise_column_average_toLp_eq`.
- Manual workflow `bfss-g18hbd50-pointwise-haar-l2-strict.yml` on `main` with the exact candidate SHA and 578 frozen Git blob pins.
- Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Strict warnings and exact native module. Each axiom report is restricted to `propext`, `Classical.choice` and `Quot.sound`.
- Preserve the original dependency and run evidence. Require `BFSS_G18HBD50_SOURCE_INDEPENDENT_STRICT_GREEN` for qualification.

Smoothness of the pointwise average, physical gauge equivariance and simultaneous graph-norm approximation remain open.
