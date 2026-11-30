# G18HBD18 R5 paired potential covariance contract

November 30, 2026 Pacific. Baseline `af2422a7b3b20ea9c58a07ba1649278d32bf7a30`. **STAGED_UNTESTED.** The [R4 diagnosis](G18HBD18_R4_RED_DIAGNOSIS_2026_11_30.md) records the unsolved termwise operator rewrite.

R5 applies the proved operator identity under scalar multiplication by `congrArg` before distributing that scalar over the sum. This separates the substitution from the subsequent sum simplification. The proof limits, public theorem statements and independent audit retain their R4 form.

Candidate source blob `93e83261a7d2a7cd84306ab7cad4788485a1911e` and independent consumer blob `df95874cce57ba2b8cfe427444db94aae0576d75`. The [strict workflow](../../../../.github/workflows/bfss-g18hbd18-paired-potential-covariance-strict.yml) checks the exact main SHA, 144 frozen pins, the three-entry manifest, native source, independent audit and all three named axiom reports.
