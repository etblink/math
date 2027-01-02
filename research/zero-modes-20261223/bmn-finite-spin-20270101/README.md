# BMN finite spin action and full-turn orientation

Research checkpoint following a4195edec49dffe1da7a1b159a4df2e0132dbd45.
It concerns the spin factor only, not the entire physical rotation
operator or the uniqueness theorem. The independent existence replay is
not used or changed. No qualification promotion.

## Mathematical content

Put d_p = sqrt(2) theta_p, so d_p^2 = 1 and d_p d_q = -d_q d_p
for distinct labels. Use A = G_i G_j (i < j); its upper nonzero signs
specify K = A_pq d_p d_q in each of three colors. Every factor K
squares to -1. The 24 factors commute, are skew-adjoint for self-adjoint
d, and their ordered product gives

    U_ij(t) = product_K (cos(t/4) 1 + sin(t/4) K).

RotCore proves the factor addition and inverse equations, conjugation
by a factor on a commuting or anticommuting operator, and the product
addition and inverse equations. CARPlane proves the normalization,
disjoint pair commutation, the two incident anti-commutations and the
nonincident commutation, as well as the adjoint and unitary identities.
The conjugation formula for an anticommuting a is

    F_K(t) a F_K(-t) = cos(t/2) a + sin(t/2) K a.

In particular for a=d_p and K=A_pq d_p d_q the sign is
K d_p = -A_pq d_q. The full 24-factor application of this formula
to each source Majorana is separate from the local factor lemma.

## Exact full turn

The pair lists are calculated from the actual two signed permutation
tables in SU2RealGammaProbe (copied verbatim, with public row accessors).
For each of the 36 ordered increasing planes, a kernel-reduced
decidable certificate proves eight pairs, no duplicate spin label,
and signed normalization to [0,...,15] with net positive sign.
A second check verifies the signed involution row structure.

WordParity proves a signed insertion normalizer by CAR only: each
insertion is a permutation, each crossing contributes a minus sign,
and the evaluator is unchanged when the sign is included. It takes
a nodup hypothesis explicitly; it never cancels repeated labels.

PlaneTable.exact_plane_volume applies this theorem to every increasing
plane. PhysicalSpin separately checks all 24 signed color pairs,
their disjointness and the within-pair inequality, using a finite
Boolean membership checker and a Pairwise certificate. It assembles
the exact identities

    U_ij(s+t) = U_ij(s) U_ij(t)
    U_ij(2 pi) = V
    U_ij(4 pi) = 1

where V is the same ordered product of all 48 normalized Majoranas
in color-major, then spin order for all 36 planes. For self-adjoint
d, U is unitary. This is not an exhaustive computation of operators
in the dimension-2^24 Fock space, and is valid for any CAR representation
with the prescribed labeling. The signed word proofs are parametric
in the target ring, and the small finite certificates use decide,
not native_decide.

The color-major choice is deliberate: the consecutive spin labels
2j and 2j+1 are the two Majoranas for the same complex mode (j,c).
Preserving the order is essential for the full-turn sign.

## Scope and next bridge

Even after the spin action is established, a complete physical
rotation on the original SmoothCore requires orbital pullback,
the derivative/generator and finite charge-energy covariance binding.
The respective actions must preserve gauge invariants and the
difference-circle fixed subspace. Fourier projections, their domain
closure and equality with the physical graph domain still require
work. No positive gap as the mass tends to zero, or uniqueness of
the BFSS threshold state, follows merely from the common full turn.

## Reproduction

Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52), Mathlib
d13f23b723b8a846827a245b89c10fc7d3f11612. The Mathlib objects and
toolchain are prebuilt, not independently rebuilt. The two original
project files are pinned by Git blob hash in source.pins.
Run bash replay.sh REPO MATHLIB LEAN_BIN NEW_WORK.

## Physical labeling notes

The paired source uses the mode label (j,c) with the exact map
3*j+c (SU2BFSSG1APairedThetaProbe, blob
152204ef15a6569534e0503824a697cb9ae8e4ce). The creator/annihilator
real and imaginary phase laws are in SU2BFSSG4GMajoranaModeCovarianceProbe
(blob 3714b1042583d91d02c6a39b8e1e8b045e42f1be). These two source files
were read for the labeling and phase; they are not imports of the new
direct source cone.

For normalized adjacent Majoranas d_even = c+a and d_odd = i(c-a),
using c²=a²=0 and ca+ac=1 gives d_even*d_odd = i(1-2ca).
There are exactly 24 such modes. The product of the 24 factors of i is
+1. Thus on these hypotheses V is the product of the 24 occupation sign
operators (1-2ca), in color-major mode order. The direct application
to the actual pairedTheta and creator/annihilator definitions and a
comparison to any independently named physical fermion parity are
distinct source-binding obligations.

OccupationParity proves the displayed local mode identity and the
24-mode product identity, including a direct grouping of the 48
labels and the i^24 scalar calculation. It does not assume that
the abstract c,a are the project's actual creator and annihilator;
that specialization requires the two paired-source lemmas and
their CAR, as noted above.

SourceBinding identifies the copied rows and the sparse product
with the literal FCP.BFSSGamma9.gamma from the unmodified source,
using definitional equality for row values and a single finite-sum
entry for the product. For the original OAI.BFSSQuantum.AlgebraData 2,
it constructs sourceMajorana from M.theta, without selecting a new
representation, and uses the actual theta_CAR and theta_selfAdjoint.
The resulting sourceSpin is a unitary periodic spin action with
common full turn. In particular on v with Vv = -v it satisfies

    sourceSpin(t+2 pi)v = -sourceSpin(t)v.

This gives the spin half-period on the candidate odd subspace and
fixes the sign needed by the earlier half-integer Fourier calculation.
It is not yet the orbital-spin action on the physical Hilbert space.
The interpretation of the selected gamma planes for general M also
requires M.gamma = FCP.BFSSGamma9.gamma, just as in the prior named
operator binding.

## Execution evidence and development controls

All seven new modules and the two original pinned project modules
compiled with warnings as errors and passed stock leanchecker.
The 51 new printed axiom reports (57 including six original gamma
reports) use only subsets of propext, Classical.choice and Quot.sound.
These counts refer only to the printed reports, not every declaration.
No native_decide, sorry or extra axiom is in the accepted new sources.

The build was incremental across the new modules, starting with the
prebuilt pinned Mathlib objects. Core and SU2RealGammaProbe were
compiled from the exact pinned project sources in this new workspace.
The replay script is a source-first recipe for the same small cone;
it was syntax-checked but was not itself run end to end.

During development the first allPairs certificate was interrupted:
the universally quantified membership form was unnecessarily costly.
The accepted certificate uses List.all to reduce over the 24-element
list before deriving the bounded quantifier. Earlier unsuccessful
build logs include lint/deprecation failures, omitted definitional
reductions and checker PATH/module-name mistakes. They are preserved
apart from the accepted .build and .check logs. An earlier result
containing sorryAx in a failed proof is not accepted evidence.
