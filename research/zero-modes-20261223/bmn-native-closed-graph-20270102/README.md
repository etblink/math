# Deformed native smooth-core graph: closability and conditional rotation transport

Parent f25869d0c629de3a2fca44b74a8745e5c8a2fec6. Same pinned Lean and
Mathlib and previously checked NativeMass / NativeCoreTransport. The
original Core was rebuilt and checked in the ongoing byte-exact donor
replay (see its receipt). No new project object supplied.

NativeClosedGraph uses the actual native CoreSymmetric lemmas to prove
nativeOrdered and nativeCharge symmetric for all N and real r. It defines
the joint 16-charge graph as a range and its closure as a submodule.
Using the original coreToL2 density and symmetric pairing it proves
the vertical fiber is zero and the graph is single-valued. This proves
closability of the displayed joint operator on the full-space core.
The graph pullback argument adapts the literal G18HBD21 structure:
continuity and the two displayed compatibility hypotheses (inverse
L2/core action and forward charge-column covariance) imply mapping the
core graph and its closure to themselves. Consequently the joint zero
kernel is preserved by the inverse action. No symmetry of the inverse
spin rotation is needed for that inclusion. This is a conditional
transport statement for the actual deformed native core, not yet a
paired-source instantiation.

JointEnergy proves the finite real-orthogonal column norm-square
identity for arbitrary real inner product space, then its complex L2
application by restriction of scalars. Under row orthogonality of S
the graph pullback preserves the sum of the squared norms of all
16 outputs. It does not establish invariance of the distinguished
single-spinor energy. That requires the separate physical/torus and
common-square bindings in the earlier angular and graph-parseval work.

Both modules compiled with warnings as errors, lean -j 1, and passed
stock leanchecker. Eleven printed theorem roots have only the three
standard axioms. Failed initial drafts are preserved (type inference
in continuous scalar multiplication, zero function definitional
equality, inner product orientation and strict style linter).

Replay after NativeCoreTransport and the parent chain:
  lean -j 1 -DwarningAsError=true -o NativeClosedGraph.olean NativeClosedGraph.lean
  leanchecker -v NativeClosedGraph
  lean -j 1 -DwarningAsError=true -o JointEnergy.olean JointEnergy.lean
  leanchecker -v JointEnergy

PairedGraphConsumer.lean.txt is an uncompiled candidate for use after
PairedMassConsumer and the source donor G18HBD20. The exact donor
signature pairedPlaneL2Action_symm_core was read at
37a740297b4384a8d01ec8803aec9baa5f005786. Both G18HBD20 and 21
sources have been acquired locally and match their pinned blob hashes.
The active replay targets G18HBD19 (132 modules); after completion,
extend the previous native_resume.py root to G18HBD21 (134 modules)
and reuse its hash-checked receipts.

The included snapshot records 36/132 module builds and checker passes
with no recorded failure as of capture. These are actual tool logs
and object hash receipts. Objects remain in the local worker only,
which may reset. The full replay has not completed. The graph proof
does not yet establish the gauge-invariant physical domain, named
upstream deformedCoreCharge equality, circle Fourier projections,
or the odd-sector estimate. Scope L; no qualification promotion.
