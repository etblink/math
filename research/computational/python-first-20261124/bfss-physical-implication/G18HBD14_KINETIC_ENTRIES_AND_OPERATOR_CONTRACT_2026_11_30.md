# G18HBD14 kinetic entries and original composed operator

November 30, 2026 Pacific. Baseline `2f5e0379f3c3f1d3ca709d04c26ff9a8aeffd570`. **STAGED_UNTESTED.** [G18HBD13](G18HBD13_R1_GREEN_QUALIFIED_2026_11_30.md) gives the kinetic gamma contraction. [G18HBD11](G18HBD11_R1_GREEN_QUALIFIED_2026_11_30.md) and [G18HBD12](G18HBD12_R1_GREEN_QUALIFIED_2026_11_30.md) give the source operator transformations under the same combined action.

D14 takes a literal entry of the kinetic gamma matrix equation and expands the two finite indices into the scalar order of the kinetic charge. It separately transports the original composition of fermion action after coordinate derivative on `SmoothCore 2`. The paired consumer checks both the scalar contraction and the composed operator on the exact source data, with the input and output indices explicit.

Candidate source blob `a9b4cba1817662b7317308dc7fc3c46c73b6929e` and consumer blob `acd502cdbb1bd7bca9170459327f057cd603d184`. [Source](../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD14KineticEntriesAndOperator.lean) · [Independent consumer](../../../../lean/diagnostics/P3AuxHardyG18HBD14PairedKineticEntriesAndOperatorAudit.lean) · [Manual workflow](../../../../.github/workflows/bfss-g18hbd14-kinetic-entries-and-operator-strict.yml). Qualification requires the exact main SHA, 102 frozen pins, native build, independent consumer and four exact allowed-axiom reports.

The subsequent kinetic proof must reindex the full color, spatial and spin sums and retain the original factor `-Complex.I`. The potential term and the closed graph have their own remaining obligations.
