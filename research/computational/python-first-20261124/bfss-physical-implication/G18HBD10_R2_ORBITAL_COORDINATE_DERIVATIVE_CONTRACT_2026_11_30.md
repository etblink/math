# G18HBD10 R2 orbital coordinate derivative repair

November 30, 2026 Pacific. Baseline `bbba28a29291a7ba9b306dcc627b56cf050de4c2`. **STAGED_UNTESTED.** The [R1 diagnosis](G18HBD10_R1_RED_DIAGNOSIS_2026_11_30.md) records the clean inverse-direction declaration and the single residual chain-rule goal. The [R1 contract](G18HBD10_ORBITAL_COORDINATE_DERIVATIVE_CONTRACT_2026_11_30.md) gives the original-core statements.

R2 supplies explicit reflexivity after the chain-rule rewrites. The continuous linear map and the orbital isometry have the same underlying function, so their evaluation at the test point gives the same argument of the Fréchet derivative. Both public theorem statements and the independent original-coordinate consumer match R1.

Candidate source blob `ba3d82a74099b1c19a2d90dfd4cff5367dcaa7ab` and consumer blob `7c27a4e09e008dc5a8669b2a57f3bb9f7a351b6d`. The [manual workflow](../../../../.github/workflows/bfss-g18hbd10-orbital-coordinate-derivative-strict.yml) requires the exact main SHA, 82 frozen pins, native build, independent consumer and the same three allowed-axiom reports.
