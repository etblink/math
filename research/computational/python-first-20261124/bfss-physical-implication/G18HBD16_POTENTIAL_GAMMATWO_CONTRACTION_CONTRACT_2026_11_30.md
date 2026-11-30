# G18HBD16 potential gammaTwo contraction contract

November 30, 2026 Pacific. Baseline `2c2afa6a59f632c892025de30e42315109b268f7`. **STAGED_UNTESTED.** [G18HBD15 R5](G18HBD15_R5_GREEN_QUALIFIED_2026_11_30.md) qualifies the kinetic summand and the literal split of the original paired charge.

G18HBD16 uses the qualified G18HBD6 gammaTwo intertwining at angle `-t` and the G18HBD13 transpose identities to put both spatial indices in the forward orbital row convention. Distribute the two products in the half-commutator and exchange the order of the index sums in the reverse product. The resulting coefficient is the double weighted sum of the literal original `AlgebraData.gammaTwo`. The independent consumer specializes the full displayed matrix equality to the original paired data.

This is the coefficient identity needed for potential covariance. The entrywise contraction, rotation of the composed position operators and assembly of the potential summand remain ahead.

Source blob `4062ec86fe7d1511176d14c1eead5efb449ab489` and independent consumer blob `520b7e809380153ad1727820e8440ac07af4abe8`. The [manual workflow](../../../../.github/workflows/bfss-g18hbd16-potential-gammatwo-contraction-strict.yml) checks the exact main SHA, 120 frozen pins, pinned Lean and Mathlib, native source, independent consumer, and two named axiom reports.
