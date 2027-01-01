# BMN abstract uniqueness lemmas — checkpoint 2026-12-31

Baseline: main bed5241a907eb1404a3307a7962ff08e59389b33.
Review synthesis: 4549e9d9f820664ea04a3f35df2bc01b11248ccc.
Local Lean (L), not qualified. These are independent Hilbert-space lemmas,
not a BFSS uniqueness proof. No change to main.

## Closed-range transfer (BMNClosedRange, BMNClosedRangeConsumer)
For a densely defined closed complex-linear operator B: O -> E, with O and E
complete, assume g > 0 and ||By|| >= g ||y|| on its domain.
- range_closed: the range is closed, by the graph and a Cauchy-sequence argument.
- range_orthogonal_eq_ker: the orthogonal complement of the range is precisely
  the kernel of the adjoint, including domain membership.
- adjoint_projection_gap: g ||P_range(B) x|| <= ||B* x|| on the adjoint domain,
  given an orthogonal projection onto the range.
- kernel_approximation: a kernel vector k of B* exists with
  g ||x-k|| <= ||B* x||. Closedness and completeness supply the projection,
  so no projection assumption is imposed on the consumer.

The intended application is the odd-to-even block B of the massive charge,
where the odd bound gives g = sqrt(2), after proving the literal domain and
adjoint identifications on the torus-fixed parity spaces. No compact resolvent
or massless spectral gap is assumed.

## Finite-vector comparison (BMNFiniteProjection)
Let K and U be finite-dimensional projection spaces with dim K <= dim U,
and d_j an orthonormal basis of U. If sum ||(1-P_K)d_j||² <= eta², eta >= 0,
then
  ||P_K w|| <= ||P_U w|| + eta ||(1-P_U)w||.
The proof interchanges finite Parseval sums and uses Cauchy-Schwarz on U-perp.
For unit w with ||(1-P_K)w||² <= r, finite_test implies
  1 <= r + (||P_U w|| + eta ||(1-P_U)w||)².
rank_two_excluded formalizes the quarter-overlap endpoint in the synthesis:
dim K <= 2, two reference vectors with individual projection errors <= 1/8,
||P_U w|| <= 1/4, and squared complement norm <= 3/4 contradict 1 <= 241/256.
The charge residuals and cutoff vector remain to be bound.

kernel_rank_le proves finite-dimensionality of K and dim K <= dim U when U
is finite-dimensional and the projection error of every x in K is bounded by
c||x||, c < 1. The source is not assumed finite-dimensional. For an upper bound
from h to k, apply this theorem with K=K_k and U=K_h, not the reverse.
approximation_error avoids requiring graph membership for the original
reference vector.

## Reproduction

Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52);
Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Use a pinned Lean/Mathlib
environment (LEAN_PATH contains the Mathlib and package library paths). Run:
  bash replay.sh

The script compiles all three new modules from freshly copied sources with
warnings as errors, checks the 15 printed axiom lists against the standard
three axioms, runs leanchecker separately on each, and tests the relaxed
overlap and doubled gap as rejected changes. check_controls.py provides exact
rational counterexamples to both changes and to replacing c<1 by c<=1.
It is not a BFSS numerical calculation.

## Limits and next work
The initial scratch workspace was reset after interruption. The first
finite-projection source was lost, and the modules here were reconstructed
and recompiled. Prior strict output is not used as evidence. The recovered
closed-range source needed a coercion rewrite and a positive-factor
cancellation fix; the consumer needed a local completeness instance and
non-recursive rewriting of the orthogonal decomposition. No heartbeat
limits were raised. Only Mathlib objects are reused: no archived BFSS
objects or project donor modules enter these three proofs.

The remaining literal obligations are in BMN_LITERAL_OPERATOR_AND_VACUA and
BMN_RANK_TRANSFER (2026-12-31): massive selected-charge realization, grading,
torus-fixed R1 gap, quantitative cross-domain variation, small-h two-well
rank upper bound, and R2 normalized separated trial with controlled overlap.
The latter is still the decisive analytical risk, including chart transitions,
corrected lift/domain, and tails. The source-only existence replay continues
separately. There is no assertion of existence or uniqueness in these modules.

The complete replay returned exit 0, including both rejected controls at
the intended linarith steps (not timeouts). All 15 printed declarations
use only propext, Classical.choice and Quot.sound. All three new modules
passed leanchecker. This was a fresh build of these sources, not a
source-from-scratch build or replay of Mathlib itself. See replay.log.
