# G18HBD13 kinetic gamma contraction

November 30, 2026 Pacific. Baseline `78f4b603606fb539078d1a4f636c662dbea4eec2`. **STAGED_UNTESTED.** [G18HBD12](G18HBD12_R1_GREEN_QUALIFIED_2026_11_30.md) provides the original smooth-core orbital operator identities. [G18HBD5](G18HBD5_R3_GREEN_QUALIFIED_2026_11_29.md) and [G18HBD7](G18HBD7_R1_GREEN_QUALIFIED_2026_11_29.md) supply gamma intertwining and its real rotation factors.

The real spin and spatial generators are skew under transposition. The transpose of either forward exponential equals the negative-angle exponential. Substitution in the qualified single-gamma intertwining gives the kinetic coefficient identity `Sᵀ Γ_j = (∑ k, O j k • Γ_k) Sᵀ`, with real entries embedded in the complex coefficient matrices. The independent paired consumer checks the identity with the original gamma matrices and the forward orbital row.

Candidate source blob `bbc5bd32842fc2c49b23d5a97f0013e3e8c9d774` and consumer blob `4e4a0d52d718cb4ac04fc407650e2298efeb6cd2`. [Source](../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD13KineticGammaContraction.lean) · [Independent consumer](../../../../lean/diagnostics/P3AuxHardyG18HBD13PairedKineticGammaContractionAudit.lean) · [Manual workflow](../../../../.github/workflows/bfss-g18hbd13-kinetic-gamma-contraction-strict.yml). Qualification requires exact main SHA, 97 frozen pins, native build, independent consumer and four exact allowed-axiom reports.

This supplies the matrix orientation for joining the original derivative and fermion operator sums in the kinetic charge. The complete kinetic and potential operator contractions are subsequent obligations.
