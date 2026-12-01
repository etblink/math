# G18HBD24 R3 original paired fermionic plane generator and gauge action

November 30, 2026 Pacific. Baseline `e09a7e93ba721ebabbe37cc5a1a7458741c82607`. **STAGED_UNTESTED.** The [R2 diagnosis](G18HBD24_R2_RED_DIAGNOSIS_2026_11_30.md) records a single blocked typeclass inference at the off-diagonal zero-scalar equality.

R3 gives `zero_smul ℂ` the exact product of the two normalized source generators with type `Op`. The existing real-to-complex scalar conversion, equal-color normalization, native declarations, and independent consumer carry over from R2.

This gate matches the original fermionic plane generator to the existing BIL-0C gauge-commuting quadratic. Exponential commutation and transport to the gauge-invariant smooth core remain separate obligations.

Native source blob `88371c85fbfc9ba9c46e15ec55a2c36b344bdb0b`. Independent consumer blob `6b05f5829f117648e0970764c708f0b42da36219`. The [strict workflow](../../../../.github/workflows/bfss-g18hbd24-paired-fermion-generator-gauge-commutation-strict.yml) checks the exact main SHA, 195 frozen pins, the three-entry blob manifest, and three named axiom reports.
