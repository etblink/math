# G18HBD18 R4 paired potential covariance contract

November 30, 2026 Pacific. Baseline `0b0d3ca7afaa47bc4adb1725196dc1d9d82a16a5`. **STAGED_UNTESTED.** The [R3 diagnosis](G18HBD18_R3_RED_DIAGNOSIS_2026_11_30.md) records the repeated recursion-limit failure at the final application of the abstract sum lemma.

R4 assembles the fixed-color covariance in explicit steps. It applies the operator identity termwise, exchanges the input and output sums, contracts the scalar coefficients termwise, and restores the spin sum. The literal potential binding, coefficient and operator proofs, public statements and independent audit retain their R3 form. The proof limits match R3.

Candidate source blob `baf710b46cbd7b9dabdae02cfb0bff8808ffc6f4` and independent consumer blob `df95874cce57ba2b8cfe427444db94aae0576d75`. The [strict workflow](../../../../.github/workflows/bfss-g18hbd18-paired-potential-covariance-strict.yml) checks the exact main SHA, 142 frozen pins, the three-entry manifest, native source, independent audit and all three named axiom reports.
