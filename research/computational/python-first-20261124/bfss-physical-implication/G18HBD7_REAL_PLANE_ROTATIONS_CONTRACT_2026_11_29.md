# G18HBD7 real orthogonal plane rotations

November 29, 2026 Pacific. Baseline `0df76cf1322d5f0447fbcb7f2599a50b3d59771d`. **STAGED_UNTESTED.** [G18HBD6](G18HBD6_R1_GREEN_QUALIFIED_2026_11_29.md) supplies the original gammaTwo half-commutator under the exact D5 spin and spatial factors. D7 identifies those factors as the complex images of real orthogonal rotations.

The spatial generator is the real elementary-matrix difference `Eᵢ₈ − E₈ᵢ`, and the spin generator is the literal real `sourceSpinPlaneGenerator i 8`. Skew transpose identifies the transpose of each exponential with the negative-angle exponential and supplies both inverse identities. The continuous real-to-complex matrix ring homomorphism preserves the exponential and takes the real scalar multiple of each generator to the exact complex coefficient used in the previous gates. The paired consumer spells out both real generators. The formulas include the degenerate generator case `i = 8`.

Candidate source blob `711828286070d2991c5b3decdbb4598b32788c73` and consumer blob `9f6381cfe89ec94d56b71613d051062e1da5a487`. [Source](../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD7RealPlaneRotations.lean) · [Independent consumer](../../../../lean/diagnostics/P3AuxHardyG18HBD7PairedRealPlaneRotationsAudit.lean) · [Manual workflow](../../../../.github/workflows/bfss-g18hbd7-real-plane-rotations-strict.yml). Qualification requires exact main SHA, 63 frozen pins, native build, independent paired consumer and six exact allowed-axiom reports.

The real spatial factor and its transpose are the data for the original bosonic coordinate isometry. The literal pullback, derivative and potential contractions are downstream source obligations.
