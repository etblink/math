# G18HBD41 R1 regulated cutoff correction candidate

**STAGED_UNTESTED.** The reviewed base is `cdbcd4331318e99fc26f560c8802bfa87b85b34c` on `etblink/math:main`. [G18HBD40 R2](G18HBD40_R2_GREEN_QUALIFIED_2026_12_02.md) bounds a weighted Hilbert pairing. This candidate identifies that pairing with the literal cutoff summand in [G18HBD38](G18HBD38_R8_GREEN_QUALIFIED_2026_12_02.md).

Write \(r(x)=(\|x\|^2+\varepsilon^2)^{-1}\), \(T_a f=\mathrm{Tau}_a f\), and \(X_a(x)=\mathrm{Xi}_a(x)\). On the original smooth core, the proposed complex identity is

\[
\int \left\langle f(x),2i r(x)^2\sum_a X_a(x)(T_a f)(x)\right\rangle\,dx
=2i\sum_a \langle rX_a f,rT_a f\rangle_{L^2}.
\]

Each \(X_a(x)\) is the real-coefficient Clifford linear combination in the original principal symbol. Its self-adjointness moves it from the second inner-product argument to the first. Since \(r(x)\) is real, the two scalar actions contribute \(r(x)^2\) after conjugating the first argument. The factor \(2i\) stays on the right. The original smooth-core inner products are integrable, so the finite spin sum commutes with the integral.

The equality assumes a positive regulator. The bound on the absolute real part additionally assumes the same ninth-axis moment as G18HBD40 R2. It keeps the constant \(2\sqrt{8/28}\) times the squared norm of the original bounded reciprocal action. The independent paired SU(2) consumer restates the literal correction and the ninth-axis moment in the original coordinates.

The generator estimate, the moment and generator eigenvalue on the required spinor columns, and graph approximation remain open.

## Strict check

- Candidate and checkout must identify the same exact `main` commit and descend from the reviewed base above.
- Preserve the 468 frozen G18HBD40 pins. Add the qualified G18HBD40 workflow and receipt, the G18HBD41 source and paired consumer, and this contract.
- Use Lean 4.34.1, the pinned Mathlib revision, a separate dependency checkpoint, a bounded direct native compile, and an independent consumer that imports the compiled module. Require two native and two independent axiom reports with the existing strict allowlist.
- The workflow is manual-dispatch only, with read-only repository permissions. Record original artifacts for each outcome.
