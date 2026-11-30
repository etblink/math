# G18HBD15 R4 source charge decomposition and kinetic covariance

November 30, 2026 Pacific. Baseline `a9fb45a8d919f06bd5f9e959f982066e47239774`. **STAGED_UNTESTED.** The [R3 diagnosis](G18HBD15_R3_RED_DIAGNOSIS_2026_11_30.md) records the timeout in the concrete decomposition and the allowed axiom report for kinetic covariance.

R4 defines the two literal summands for arbitrary rank and algebra data. It proves the decomposition by reflexivity with those parameters abstract and instantiates the resulting theorem at the original paired SU(2) algebra data. This keeps the concrete Fock-space reduction out of the reflexivity proof. The kinetic covariance calculation still uses the same coefficients, finite sums and original smooth-core action. Its evaluation lemma unfolds one extra definition to recover the same finite sum. The independent consumer still writes out that sum directly.

Candidate source blob `07fb035bf0e2b60b3f3b80ba791e3d32d06318aa` and independent consumer blob `10f075e50d1a4832be1049ac98cb5f117af88d84`. The [manual workflow](../../../../.github/workflows/bfss-g18hbd15-paired-kinetic-covariance-strict.yml) checks the exact main SHA, 113 frozen pins, the native source, the independent consumer and all three named axiom reports. A clean kinetic axiom report by itself leaves this gate unqualified.
