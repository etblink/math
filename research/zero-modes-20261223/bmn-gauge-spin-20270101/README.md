# Gauge covariance of finite rotations

Parent a75db2fdbe31a7708b77726368aa88e785f98ba1. Research only.

For each fixed plane write L for its 24 signed Clifford bivectors.
GaugeSpin.at_zero differentiates the ordered product at zero and gives
one quarter of their sum. In finite_commute, for a bounded operator F
commuting with the sum, g(t) = U(t) F U(-t) has derivative zero at
zero. The addition law transports this derivative to every point.
Constancy and the inverse law then imply commutation for all real t.
This proof uses no invariance of individual color factors.

The contraction theorem applies the linear covariance law twice and
contracts the two color coefficients using sum_a U_ba U_ea = delta_be.
There is no complex conjugation in this identity. The intended U is
the real adjoint matrix cast to complex scalars. The theorem total
regroups the three color lists in the generator sum. spin_gauge then
uses the original M.theta, including its sqrt(2) normalization.

PhysicalLift.constraint is the boson pullback minus the fiber action
on FullL2 for a single pair of isometries. The proof of constraint_iff
uses continuous representatives to recover pointwise equivariance from
almost-everywhere equality and proves the converse. The theorem preserve
transports the kernel condition for each pair under combined rotation.
It assumes a common linear row action on the bosons, the row orthogonality
above, and the pointwise fermionic covariance law. Commutation of the
finite spin rotation is now derived.

For the original GaugeData the intended substitution is B = G.boson g,
F = G.fermion g and U b a = M.adjointCoefficient g a b cast to complex.
Its fermion_adjoint field supplies the pointwise law. The concrete row
and orthogonality proofs and the intersection over g remain to be linked.
GaugeCore was consulted at the parent but is outside the import cone.
This checkpoint makes no assertion about uniqueness or graph density.

Run bash replay.sh from the completed parent workspace using its Lean
environment. The strict builds reused the parent objects. Earlier
development fixes included vector-valued derivative composition,
associating the three color sums and replacing a deprecated evaluation
lemma. The script was syntax checked separately.
