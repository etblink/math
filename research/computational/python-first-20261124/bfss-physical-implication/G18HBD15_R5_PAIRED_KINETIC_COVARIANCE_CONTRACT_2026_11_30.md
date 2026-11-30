# G18HBD15 R5 independent kinetic covariance audit

November 30, 2026 Pacific. Baseline `a7d7fe6f6fff14d60308457df00e1d38dd0912d2`. **STAGED_UNTESTED.** The [R4 diagnosis](G18HBD15_R4_RED_DIAGNOSIS_2026_11_30.md) records the successful native build and the independent consumer timeout.

R5 exposes the existing rank-parametric kinetic definition so that the independent consumer can compare it to its own finite sum. The equality is proved with rank and algebra data left abstract, then specialized to the original paired SU(2) data. The independent proof rewrites the native covariance theorem by that equality. The original factors, index order, rotation action and theorem statements are preserved.

Candidate source blob `72aca86717eee78c01b1708fd8f8fba452f03e01` and consumer blob `e3a854a185d71c12281836dbcd1e2ee09f9d5edb`. The [manual workflow](../../../../.github/workflows/bfss-g18hbd15-paired-kinetic-covariance-strict.yml) checks the exact main SHA, 115 frozen pins, the native source, the independent consumer and all three named axiom reports.
