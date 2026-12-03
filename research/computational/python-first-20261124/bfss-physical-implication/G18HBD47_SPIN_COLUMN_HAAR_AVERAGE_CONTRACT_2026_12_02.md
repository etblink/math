# G18HBD47 R1 spin-column Haar average candidate

**STAGED_UNTESTED.** The reviewed parent is `e028de7a452eb1960324e666c98d0a101c005cd9` on `etblink/math:main`.

The [compact-flow source audit](COMPACT_FLOW_COLUMN_HARDY_SOURCE_AUDIT_2026_11_28.md) uses the average $\int W(g)T S(g)^{-1}\,dg$ to construct covariant smooth approximants. This gate constructs its coordinatewise Bochner integral on the original full Hilbert space. It uses the normalized Haar measure of [G18HBD33](G18HBD33_R2_GREEN_QUALIFIED_2026_12_01.md) and the original spinor matrix and covariance of [G18HBD34](G18HBD34_R2_GREEN_QUALIFIED_2026_12_01.md). The native roots check that the average intertwines and fixes columns that already intertwine. The independent consumer verifies fixedness for the actual second-charge column of a rotation-fixed state in the original Hamiltonian domain.

The next steps are to identify the averaged smooth representatives and prove convergence of the columns and their charge outputs. [G18HBD46](G18HBD46_R3_GREEN_QUALIFIED_2026_12_02.md) applies once the smooth representatives with Hilbert-space covariance are available. The strict manual workflow verifies two native roots and one independent root with 538 frozen blob pins.
