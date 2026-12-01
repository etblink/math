# G18HBD31 R2 paired compact rotation group

December 1, 2026 Pacific. Baseline `d0df8d75fb338b61e7728a07d947be128266bdbb`. **STAGED_UNTESTED.** [R1 diagnosis](G18HBD31_R1_RED_DIAGNOSIS_2026_12_01.md).

Both real orthogonal factors use Mathlib’s unitary groups of real matrices. The original two orthogonality identities supply exactly the two unitary membership equations by identifying adjoint with transpose. Mathlib’s topological unitary-group instance then applies to each factor. The proof of compactness uses local instances in linter-approved form. The spinor and Fock factors, the signed word interpretation, and the independent simultaneous closure theorem are as specified in the [R1 contract](G18HBD31_PAIRED_COMPACT_ROTATION_GROUP_CONTRACT_2026_12_01.md).

Native source blob `e4ecb76c6270eb2a3374c0f3b394ecf6db68f05c`. Independent consumer blob `9b55917f31ae907363b29e734651f5af06a1559e`. The [strict workflow](../../../../.github/workflows/bfss-g18hbd31-paired-compact-rotation-group-strict.yml) checks the exact manual candidate SHA and 344 frozen pins and requires all five axiom reports.
