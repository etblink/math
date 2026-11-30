# G18HBD8 original orbital plane isometry

November 29, 2026 Pacific. Baseline `3cab0dd2bd04a08c849bd095ad5e41ceb7343f44`. **STAGED_UNTESTED.** [G18HBD7](G18HBD7_R1_GREEN_QUALIFIED_2026_11_29.md) gives the real spatial factor and its two transpose inverse identities. D8 realizes that factor on the original `Boson 2` configuration space.

For the color-by-space row convention, the forward map is `X ↦ XO`. On the actual `SpaceIndex × ColorIndex 2` labels, the block-diagonal matrix of the linear map uses the transpose of the real spatial matrix on every color. Its transpose is the inverse block matrix. The Euclidean linear maps are inverse by matrix multiplication, and the transpose is the real adjoint, giving a linear isometry equivalence. The coordinate proof collapses the color sum. The independent check gives the forward coefficient `O l k` and the inverse coefficient `O k l` on the same input color, for every angle.

Candidate source blob `70d1ebf828977d687122c2b854188480eb09ced0` and consumer blob `16cc002a96a59079a6838793d31ee9e96a67525c`. [Source](../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD8OrbitalPlaneIsometry.lean) · [Independent consumer](../../../../lean/diagnostics/P3AuxHardyG18HBD8OriginalBosonPlaneIsometryAudit.lean) · [Manual workflow](../../../../.github/workflows/bfss-g18hbd8-orbital-plane-isometry-strict.yml). Qualification requires exact main SHA, 68 frozen pins, native build, independent consumer and three exact allowed-axiom reports.

The actual linear isometry is the domain map for the smooth-core pullback. Its derivative and position intertwining, the fiber-unitary join and the subsequent charge contraction remain source obligations.
