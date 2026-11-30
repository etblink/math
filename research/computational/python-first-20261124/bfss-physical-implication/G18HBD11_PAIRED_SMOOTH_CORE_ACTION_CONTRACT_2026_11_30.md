# G18HBD11 original paired smooth-core plane action

November 30, 2026 Pacific. Baseline `6fea593c52167797c54f5429c9c7d141845cf4f3`. **STAGED_UNTESTED.** [G18HBD9](G18HBD9_R2_GREEN_QUALIFIED_2026_11_30.md) and [G18HBD10](G18HBD10_R2_GREEN_QUALIFIED_2026_11_30.md) give the orbital pullback, position intertwining and derivative chain rule. [G18HBD4](G18HBD4_R2_GREEN_QUALIFIED_2026_11_29.md) gives finite paired theta conjugation.

D11 composes the original orbital pullback with postcomposition by the original fermion plane isometry on `SmoothCore 2`. The inverse uses both original inverses. The forward and inverse evaluations are stated pointwise. Right-unitary cancellation transports the D4 operator conjugation to intertwining. Evaluating this identity on the orbital pullback of a test function gives the original `pairedAlgebraData.fermionAction` intertwining with its exact complex spin column and preserved color.

Candidate source blob `4f3bc1ebcca06e22078fb0ac5de88b067cb247e5` and consumer blob `1ca8b362b244de8ab742daab58505b876a1d6637`. [Source](../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD11PairedSmoothCoreAction.lean) · [Independent consumer](../../../../lean/diagnostics/P3AuxHardyG18HBD11OriginalSmoothCoreActionAudit.lean) · [Manual workflow](../../../../.github/workflows/bfss-g18hbd11-paired-smooth-core-action-strict.yml). Qualification requires exact main SHA, 87 frozen pins, native build, independent consumer and five exact allowed-axiom reports.

The kinetic and potential charge contractions remain the next source joins on the full smooth core. The gauge-invariant core and closed graph are later obligations.
