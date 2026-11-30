# G18HBD15 original paired kinetic covariance

November 30, 2026 Pacific. Baseline `a5de20485396dbd759a24ab278894c7148ff80ec`. **STAGED_UNTESTED.** [G18HBD14](G18HBD14_R1_GREEN_QUALIFIED_2026_11_30.md) supplies the entrywise kinetic gamma contraction and the rotated original fermion-after-derivative operator.

D15 isolates the first summand of the literal `pairedAlgebraData.charge` in its source order, keeping the `-Complex.I` factor. At each color, it applies the composed operator identity termwise, exchanges the finite spatial and spin sums, and contracts the coefficient with the qualified gamma entry identity. The outer color sum is then reassembled into the spin column of the original kinetic charges. The independent consumer spells out the literal source kinetic summand and checks covariance under the exact combined action.

Candidate source blob `e6257f19f0ceac28e00e33e28ac08ca8553de801` and consumer blob `10f075e50d1a4832be1049ac98cb5f117af88d84`. [Source](../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD15PairedKineticCovariance.lean) · [Independent consumer](../../../../lean/diagnostics/P3AuxHardyG18HBD15OriginalPairedKineticCovarianceAudit.lean) · [Manual workflow](../../../../.github/workflows/bfss-g18hbd15-paired-kinetic-covariance-strict.yml). Qualification requires the exact main SHA, 107 frozen pins, native build, independent consumer and three exact allowed-axiom reports.

The result concerns the kinetic summand on the original full smooth core for nondegenerate `(i,8)` planes. The potential covariance, gauge-invariant core and passage to the closed graph are downstream.
