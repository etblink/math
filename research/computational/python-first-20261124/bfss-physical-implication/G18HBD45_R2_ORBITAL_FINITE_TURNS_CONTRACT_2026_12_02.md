# G18HBD45 R2 orbital half- and quarter-turn candidate

**STAGED_UNTESTED.** The reviewed parent is `3121002d26292d6eb88eebbdecdfad902129e3be` on `etblink/math:main`.

The [R1 diagnosis](G18HBD45_R1_RED_DIAGNOSIS_2026_12_02.md) records two localized native algebra goals and two strict lint errors after successful dependency compilation. R2 expands the product-algebra map using a scaled-product identity that fixes the coefficient order. It closes the additive matrix identity and removes the two unused simplifier arguments.

The [R1 contract](G18HBD45_ORBITAL_FINITE_TURNS_CONTRACT_2026_12_02.md) specifies the original orbital isometry, the row convention, and the independent smooth-core pullbacks at the half- and positive quarter-turn angles. R2 checks the same two native and two independent roots with 511 frozen blob pins, the pinned toolchain, strict warnings and manual dispatch. The original R1 evidence is preserved.
