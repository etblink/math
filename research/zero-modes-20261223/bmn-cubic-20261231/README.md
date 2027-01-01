# BMN cubic contraction and evaluated smooth-core square

Local Lean result (L), 2026-12-31. Parent d4d90054a28abc97f5f2adcc1d1ab44749df9c7f.
Uses the parent's Lean 4.34.1 and Mathlib environment. No qualification change.

For any N, algebra datum with the specified literal gamma table, each of
the three unit spinors and real m, square_evaluated (namespace
FCP.BMNMassCore, file BMNSquare.lean) gives, at h=1,

    (Q + m L)² = Q² + m (K - 6 W(0,1,2)) + (m²/2) massRadius.

Q is sourceAllSpinorCharge. K is the explicit coordinate-momentum and
spin-bilinear expression in the statement, in x_j p_i order. W(i,j,k)
is the sum of f_abc x_ka (x_ib x_jc) over a,b,c. The sign refers to this
exact order. No identification of K with a differently signed rotation
generator is assumed.

## Argument

1. BMNCubic obtains skewness from the original gammaTwo commutator and
   transports the sorted certificate to all orderings, including ties.
   Only the cyclic sum agrees with the cyclic sum of the model tensor.
2. BMNCubicSum pairs against a cyclic weight. Rotating dummy indices
   triples the pairing. The model has entries -6 at 012 and +6 at 102.
   Skewness of the weight there gives -12 before the charge factor 1/2.
3. BMNCubicCore proves the needed symmetries from the actual trace
   bracket and commutation of core coordinates.
4. BMNChargeSplit and BMNPotential split Q using CoreRotation.charge_eq,
   evaluate the quadratic row and apply the CAR anticommutator.
   BMNReorder permutes seven finite sums. BMNEvaluated binds the result
   to the potential-mass cross term. BMNSquare adds the parent identities.

## Checks and limits

Run bash replay.sh /path/to/etblink-math in the pinned environment.
The script verifies the parent files and extends its temporary replay.
The recorded checks were incremental with reused donor objects. A full
clean rebuild was not run. The helper reorder has no separate axiom
print and is used by potential_evaluated. The log contains the actual
strict compiler output and a summary of checker exits.

The first expansion of both distributivity rules at once placed the
mass index last. Staging sum_mul before mul_sum matches the permutation
lemma. The earlier exhaustive triple computation was unnecessary.

Next identify K with the angular and common fermion terms, checking the
rotation sign. The h-dependent extension, form and domain arguments,
odd-sector bound and rank transfer remain separate. No existence or
uniqueness result follows here.
