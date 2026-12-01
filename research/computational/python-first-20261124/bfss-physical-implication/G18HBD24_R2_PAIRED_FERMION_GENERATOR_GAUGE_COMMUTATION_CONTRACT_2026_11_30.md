# G18HBD24 R2 original paired fermionic plane generator and gauge action

November 30, 2026 Pacific. Baseline `147f2649e270517fc96270194105fc9fca7dc8e6`. **STAGED_UNTESTED.** The [R1 diagnosis](G18HBD24_R1_RED_DIAGNOSIS_2026_11_30.md) records the scalar rewrite and the deprecated simp argument.

R2 converts real scalar multiplication to the corresponding complex scalar multiplication in the off-diagonal branch, using the original Fock operator conversion. It then applies `zero_smul ℂ`. The diagonal branch removes the redundant deprecated simp argument and retains the original source coefficients and normalization. The native declarations and independent consumer carry over from R1.

The staged result identifies the original generator with the BIL-0C color-contracted quadratic and uses the existing theorem for the original paired gauge action. Exponential commutation and transport to the gauge-invariant smooth core remain separate obligations.

Native source blob `39785fbaf9c1d5ef0b5a603377024693a7628850`. Independent consumer blob `6b05f5829f117648e0970764c708f0b42da36219`. The [strict workflow](../../../../.github/workflows/bfss-g18hbd24-paired-fermion-generator-gauge-commutation-strict.yml) checks the exact main SHA, 193 frozen pins, the three-entry blob manifest, and three named axiom reports.
