# G16 D1B3 R1 — reviewed bounded candidate

Use the qualified G15 four-plane half-CAR identity, the [qualified D1B2 R3 Frobenius identity](G16_D1B2_R3_GREEN_QUALIFIED_2026_11_28.md) and the D0 exact incidence weights. The only new bridge expands `trace(B.transpose * B)` into squared entries and reorders the finite spin and color sums. Here `B` is the sum of the four literal `originalHardyY` matrices at one color.

For arbitrary original `AlgebraData 2`, `Boson 2` and `Fermion 2`, the sum over spin of the squared action norms of the literal four-plane tau sum equals the sum of weighted squared bosonic coordinates over colors and axes, multiplied by the squared fermion norm. The half-CAR factor gives weight `61/1568` on axes 0–7 and `16/1568` on axis 8. The independent consumer instantiates the identical conclusion on actual `pairedAlgebraData`.

Require exact main checkout and frozen source and Mathlib pins, warning-as-error builds, both source axiom reports and the independent consumer report. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Manual dispatch uses the exact staged commit. The individual Hardy estimate and physical fidelity certificate remain open.
