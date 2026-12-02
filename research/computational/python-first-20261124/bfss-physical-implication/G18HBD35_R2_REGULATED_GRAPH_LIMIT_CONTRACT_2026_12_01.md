# G18HBD35 R2 regulated Hardy graph limit candidate

Candidate status is **STAGED_UNTESTED**. The native source formalizes the scalar rearrangement in the [analytical second-charge Hardy argument](local-exact/FIXED52_COMPACT_REDUCTION_AND_SECOND_CHARGE_HARDY_2026_11_29.md). For nonnegative squared norms \(a,e\), the mixed bound \(2a\le 8\sqrt{ea/28}+2\sqrt{8/28}\,a\) gives \(a\le \kappa e\) with \(\kappa=(36+8\sqrt{14})/25<66/25\).

R2 supplies the concrete graph pair explicitly and scopes a higher elaboration budget to the second-charge specialization. The [R1 RED diagnosis](G18HBD35_R1_RED_DIAGNOSIS_2026_12_01.md) records the normalization timeout and the original evidence.

For a fixed positive regulator, the original bounded reciprocal multiplier makes this estimate closed under simultaneous convergence in \(L^2\) of the state and its charge output. The candidate applies this to a core pair of the original gauge-invariant smooth core when the pair satisfies the mixed inequality. For an original Hamiltonian-domain state \(u\), it gives Hardy on \(Q_a u\) when \((Q_a u,Hu)\) belongs to the closure of those core pairs. The independent consumer checks the aggregate bound of RD1B and the qualified compact spinor covariance of G18HBD34 at that same Haar-fixed input.

The smooth-core mixed inequality and the construction of approximating core pairs that satisfy it remain open. Both are needed to remove the graph closure premise for the actual second-charge inputs.

Strict qualification requires the pinned toolchain, Mathlib, exact source and evidence blobs, a successful native build and independent audit, and axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.
