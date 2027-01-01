# BMN abstract uniqueness lemmas — checkpoint 2026-12-31

Baseline: main bed5241a907eb1404a3307a7962ff08e59389b33.
Review synthesis: 4549e9d9f820664ea04a3f35df2bc01b11248ccc.
This branch contains independent Hilbert-space lemmas, not a BFSS uniqueness proof.

## Closed-range transfer
For a densely defined closed complex-linear operator B: O -> E, with O complete,
assume g > 0 and ||By|| >= g ||y|| on its domain.
- range_closed: the range is closed, by the graph and a Cauchy-sequence argument.
- range_orthogonal_eq_ker: the orthogonal complement of the range is precisely
  the kernel of the adjoint, including domain membership.
- adjoint_projection_gap: g ||P_range(B) x|| <= ||B* x|| on the adjoint domain,
  assuming the range has an orthogonal projection. With E complete, the
  closed-range result supplies that projection. This is not yet composed in Lean.

The intended application is the odd-to-even block B of the massive charge,
where the odd bound gives g = sqrt(2), after proving the literal domain and
adjoint identifications on the torus-fixed parity spaces. The result does not
assume compact resolvent or a spectral gap of the massless Hamiltonian.

## Evidence
Strict local Lean compile passed for BMNClosedRange.lean, with only propext,
Classical.choice and Quot.sound reported for all three declarations. The
successful compiler output is preserved as closed-range.log. No independent
leanchecker run has yet been completed. No qualification is requested.

Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52);
Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
Use the pinned project Lean/Mathlib environment, e.g. set LEAN_PATH to the
pinned Mathlib build and its package builds. In this directory:
  lean -DwarningAsError=true -o BMNClosedRange.olean BMNClosedRange.lean
  LEAN_PATH="$PWD:$LEAN_PATH" leanchecker -v BMNClosedRange

The working directory was reset after interruption. The prior finite-projection
module passed strict compile, but its source and log were lost before publication;
it is being reconstructed, and is not evidence relied on by this checkpoint.
The closed-range file was recovered from the prior tool output, corrected and
compiled again. We did not raise heartbeats. No archived BFSS objects are needed
for these abstract lemmas. The source-backed existence replay is a separate task.

## Finite-vector comparison (subsequent checkpoint)
The reconstructed BMNFiniteProjection.lean now compiles strictly. Let K and U
be finite-dimensional projection spaces with dim K <= dim U, and d_j an
orthonormal basis of U. If sum ||(1-P_K)d_j||² <= eta², eta >= 0, then
  ||P_K w|| <= ||P_U w|| + eta ||(1-P_U)w||.
This follows by interchanging finite Parseval sums and Cauchy-Schwarz on U-perp.
For unit w with ||(1-P_K)w||² <= r, finite_test implies
  1 <= r + (||P_U w|| + eta ||(1-P_U)w||)².
rank_two_excluded formalizes the quarter-overlap endpoint in the synthesis:
dim K <= 2, two reference vectors with individual projection errors <= 1/8,
||P_U w|| <= 1/4, and squared complement norm <= 3/4 contradict 1 <= 241/256.
The actual charge residuals and cutoff vector remain to be bound.

kernel_rank_le proves finite-dimensionality of K and dim K <= dim U when U
is finite-dimensional and the projection error of every x in K is bounded by
c||x||, c < 1. The source is not assumed finite-dimensional. This is the
abstract finite-mesh injection step. approximation_error avoids requiring
graph membership for the original reference vector.

Strict compilation passed for all eleven printed declarations, with only
the three standard axioms. See finite-projection.log. Replay with
  lean -DwarningAsError=true -o BMNFiniteProjection.olean BMNFiniteProjection.lean
  LEAN_PATH="$PWD:$LEAN_PATH" leanchecker -v BMNFiniteProjection
