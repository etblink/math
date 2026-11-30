# G18HBD16 R3 potential gammaTwo contraction contract

November 30, 2026 Pacific. Baseline `769d6bca0924cfc255192446e094829a895c60a8`. **STAGED_UNTESTED.** The [R2 diagnosis](G18HBD16_R2_RED_DIAGNOSIS_2026_11_30.md) identifies the reversed order of the sums in `weighted_gamma_product`.

R3 distributes the left matrix sum explicitly and fixes the outer index with `Finset.sum_congr` before distributing the right matrix sum. The innermost proof compares terms with the same matrix product order and moves only their scalar coefficients. The coefficient theorem and independent paired consumer retain their R2 statements.

Candidate source blob `e23c92f044d9d263fa048ec1173ff19522be7a70`, independent consumer blob `520b7e809380153ad1727820e8440ac07af4abe8`. The [strict workflow](../../../../.github/workflows/bfss-g18hbd16-potential-gammatwo-contraction-strict.yml) requires the exact main SHA, 124 frozen pins, all three manifest entries, the native build, the independent consumer and the two allowed axiom reports.
