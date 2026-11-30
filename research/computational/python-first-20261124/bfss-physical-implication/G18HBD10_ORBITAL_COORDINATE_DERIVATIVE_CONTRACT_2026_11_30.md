# G18HBD10 original orbital coordinate derivative

November 30, 2026 Pacific. Baseline `54c101bcd6a55f8436f051153cc76c97fc7c4835`. **STAGED_UNTESTED.** [G18HBD9](G18HBD9_R2_GREEN_QUALIFIED_2026_11_30.md) supplies the exact smooth-core pullback and its original position intertwining. D10 gives the matching derivative identity on the same test-function carrier.

The inverse orbital isometry takes the unit direction `(k,C)` to the sum of unit directions `(l,C)` with real coefficients `O l k`. The proof uses the qualified inverse coordinate formula and evaluates the single-coordinate vectors. The real Fréchet chain rule then identifies the derivative of the pullback. Applying the derivative to the inverse direction cancels the forward orbital map. The source `AlgebraData.coordinateDerivative` equality follows by linearity and the canonical agreement between real scaling and its complex image.

Candidate source blob `0594b0501e8f9105a0dec8fb76561c702b196c58` and consumer blob `7c27a4e09e008dc5a8669b2a57f3bb9f7a351b6d`. [Source](../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD10OrbitalCoordinateDerivative.lean) · [Independent consumer](../../../../lean/diagnostics/P3AuxHardyG18HBD10OriginalCoordinateDerivativeAudit.lean) · [Manual workflow](../../../../.github/workflows/bfss-g18hbd10-orbital-coordinate-derivative-strict.yml). Qualification requires the exact main SHA, 80 frozen pins, native build, independent consumer and three exact allowed-axiom reports.

This gate supplies the derivative factor for the literal kinetic charge. The fiber-unitary action and the original charge contractions are the remaining source joins on the smooth core.
