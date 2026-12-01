# G18HBD25 original finite paired fermionic gauge commutation

November 30, 2026 Pacific. Baseline `5fa4344fda39496190295c56116d0768b94e2b47`. **STAGED_UNTESTED.** [G18HBD24 R3](G18HBD24_R3_GREEN_QUALIFIED_2026_11_30.md) qualifies commutation of the exact original plane generator with the paired fermionic gauge action.

The native proof turns pointwise generator commutation into a bounded-operator equality, uses Mathlib's `Commute.smul_right` and `Commute.exp_right`, and evaluates the result on the original Fock space via the G18G fiber formula. Applying the forward fiber isometry and its injectivity gives commutation of the inverse. The independent consumer states the forward equation using the literal exponential and also checks the inverse equation.

The candidate covers the original paired gauge action at every space index and real angle. With the bosonic commutation from G18HBD23, the next obligation is to transport the gauge-invariant smooth core in both directions and then its physical closed charge graph.

Native source blob `e7a071a5d76e59ec37d8c8721971bcedb85801a0`. Independent consumer blob `f8316320a83e7d7b7062ae1c47774969033b899b`. The [strict workflow](../../../../.github/workflows/bfss-g18hbd25-paired-fermion-fiber-gauge-commutation-strict.yml) checks the exact main SHA, 200 frozen pins, the three-entry blob manifest, and three named axiom reports.
