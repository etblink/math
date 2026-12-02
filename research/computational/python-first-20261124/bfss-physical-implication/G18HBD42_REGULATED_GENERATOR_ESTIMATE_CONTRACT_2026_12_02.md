# G18HBD42 R1 regulated generator estimate candidate

**STAGED_UNTESTED.** The reviewed parent is `b52f9e90587cbe6558a0e16542fc90c8fcfbd7c9` on `etblink/math:main`. The candidate estimates the generator term left after subtracting the literal cutoff correction from the exact [regulated anticommutator](G18HBD38_R8_GREEN_QUALIFIED_2026_12_02.md).

Write \(G\) for the regulated four-plane generator integral, \(C\) for the literal cutoff correction integral, \(A\) for the squared norm of the original bounded reciprocal action, and \(E\) for the original smooth-core charge form. The proposed estimate is
\[
\operatorname{Re}G\le 8\sqrt{EA/28}+2\sqrt{8/28}\,A.
\]
The [G18HBD37 unweighted anticommutator](G18HBD37_R5_GREEN_QUALIFIED_2026_12_01.md) realizes the generator on the original smooth core. Applying the positive regulator gives its integrability. Composing the qualified weighted Xi and tau maps realizes the correction on the smooth core and gives its integrability. The exact complex total integral then splits as \(G+C\).

The diagonal pairing and [G18HBD39](G18HBD39_R1_GREEN_QUALIFIED_2026_12_02.md) bound \(\operatorname{Re}(G+C)\). [G18HBD41](G18HBD41_R2_GREEN_QUALIFIED_2026_12_02.md) bounds \(|\operatorname{Re}C|\). Subtracting the correction yields the displayed estimate. The complex splitting requires a positive regulator. The estimate also assumes the exact ninth-axis moment. The independent consumer restates the literal regulated generator and the moment in the original paired SU(2) coordinates.

The ninth-axis moment and generator eigenvalue for the required spinor columns, and the convergent graph approximants, remain open.

## Strict check

Use the exact approved `main` SHA, 480 frozen blob pins, Lean 4.34.1 and the pinned Mathlib revision. Preserve the dependency checkpoint and the bounded direct compile of the native source. The compiled module must feed the separate paired consumer. Require two native and one independent axiom report under the existing allowlist. GitHub Actions dispatch is manual.
