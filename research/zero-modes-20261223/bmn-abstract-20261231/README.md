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
