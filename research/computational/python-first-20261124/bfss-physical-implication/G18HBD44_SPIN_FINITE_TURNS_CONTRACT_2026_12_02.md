# G18HBD44 R1 spin half- and quarter-turn candidate

**STAGED_UNTESTED.** The reviewed parent is `501b558bb83dcf0d36953712898d653817105432` on `etblink/math:main`.

[G18HBD43](G18HBD43_R1_GREEN_QUALIFIED_2026_12_02.md) establishes the ninth-axis moment under explicit signed-turn intertwining equations. This gate checks the spin factors used in those equations. For each nondegenerate plane \((i,8)\), let \(J=\gamma_i\gamma_8\). [G18F](G18F_R2_GREEN_QUALIFIED_2026_11_29.md) checks the source bivector square and the exact signed-turn matrices. [G18HBD7](G18HBD7_R1_GREEN_QUALIFIED_2026_11_29.md) gives the finite real spin rotation using the source generator \(J/2\).

The candidate applies the complex exponential through a continuous real-algebra homomorphism sending the imaginary unit to the source bivector. The generic formula is \(\exp(sJ)=\cos(s)I+\sin(s)J\). At the spatial angles \(\pi\) and \(\pi/2\), the spin arguments are \(\pi/2\) and \(\pi/4\). The complexified finite spin factors therefore match the original half-turn bivector and the positive quarter-turn matrix. The independent consumer states both exact formulas for the literal paired SU(2) gamma data.

The orbital identification and the smooth-column graph approximants remain open. The manual workflow builds the exact donor modules and the paired-data provider. It checks 495 frozen blob pins, uses the pinned Lean and Mathlib, and requires two native and two independent axiom reports with original artifact preservation.
