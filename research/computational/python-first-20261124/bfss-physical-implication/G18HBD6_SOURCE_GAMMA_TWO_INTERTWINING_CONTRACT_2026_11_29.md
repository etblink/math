# G18HBD6 finite source gammaTwo intertwining

November 29, 2026 Pacific. Baseline `caf4fc38c4e245fc64866c83a6d7ec178a93d372`. **STAGED_UNTESTED.** [G18HBD5](G18HBD5_R3_GREEN_QUALIFIED_2026_11_29.md) supplies finite gamma intertwining by the same spin factor used in G18HBD4 paired theta conjugation.

D6 checks the original `AlgebraData.gammaTwo` from the charge potential. The source real split into a difference of gamma products is complexified by a ring homomorphism, with the exact real factor `1/2` transported entrywise. Each single gamma has the D5 spatial column. Existing `SemiconjBy` lemmas transport the two ordered products and their difference, so the output is the half-commutator of the two transformed columns. The independent paired SU(2) consumer writes the original gamma entries and the original gammaTwo field explicitly.

Candidate source blob `08d3883bc2b54fa92cfe03b9eed2d6e6ab495775` and consumer blob `b640977b071f949fe9f55f85c7e88136de9358da`. [Source](../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD6SourceGammaTwoIntertwining.lean) · [Independent consumer](../../../../lean/diagnostics/P3AuxHardyG18HBD6PairedGammaTwoIntertwiningAudit.lean) · [Manual workflow](../../../../.github/workflows/bfss-g18hbd6-source-gamma-two-intertwining-strict.yml). Qualification requires exact main SHA, 58 frozen pins, native build, independent paired consumer and three exact allowed-axiom reports.

This proves the finite matrix coefficient identity targeted by the potential term, subject to native qualification. The spatial pullback and the contraction in the kinetic and potential expressions remain source obligations before passage to the closed graph.
