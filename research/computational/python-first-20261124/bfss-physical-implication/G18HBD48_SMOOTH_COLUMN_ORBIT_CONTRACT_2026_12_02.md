# G18HBD48 R1 smooth column orbit candidate

**STAGED_UNTESTED.** The reviewed parent is `377fac3c293246fbebd5efc01e9f76f4ecba1046` on `etblink/math:main`.

This gate constructs an original smooth test-function representative for one paired rotation. It uses the same block-transposed orbital matrix as [G18HBD32](G18HBD32_R3_GREEN_QUALIFIED_2026_12_01.md), followed by the original Fock factor. It checks agreement with the original Hilbert-space action and applies finite inverse-spin mixing. The second native root identifies [G18HBD47](G18HBD47_R2_GREEN_QUALIFIED_2026_12_02.md)'s Haar average of smooth columns with the Bochner integral of the smooth orbit images in the original Hilbert space.

If the starting columns vanish outside one ball, each orbit column vanishes there as well. The independent audit checks that the pointwise integral vanishes there. The subsequent proof must establish smoothness of the pointwise integral, identify its Hilbert-space representative with the qualified average, preserve physical gauge equivariance, and prove convergence of columns and charge outputs. The [compact-flow source audit](COMPACT_FLOW_COLUMN_HARDY_SOURCE_AUDIT_2026_11_28.md) gives the analytical route. The manual strict workflow checks three native roots and one independent root against 549 frozen blob pins.
