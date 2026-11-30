# G18HBD18 R3 paired potential covariance contract

November 30, 2026 Pacific. Baseline `affcc69e7572b14d90c56c8422f94276414b1934`. **STAGED_UNTESTED.** The [R2 diagnosis](G18HBD18_R2_RED_DIAGNOSIS_2026_11_30.md) identifies the final specialization as the only reported proof failure.

R3 uses a complex linear equivalence as the action in the abstract sum lemma. The final application passes the original `pairedPlaneCoreAction` directly, supplies the input, output and spin index types and the smooth-core module explicitly, and spells the action and spin factor as they occur in the target. The abstract sum calculation and the local coefficient and operator identities retain their R2 proofs.

Candidate source blob `881459d2d898a1a376f6ed3775e2019292d26ce3` and independent consumer blob `df95874cce57ba2b8cfe427444db94aae0576d75`. The [strict workflow](../../../../.github/workflows/bfss-g18hbd18-paired-potential-covariance-strict.yml) checks the exact main SHA, 140 frozen pins, the three-entry manifest, native source, independent audit and all three named axiom reports.
