# Paper angular operator on the original smooth core

Parent 551592c332e232fa3ee150bcac08d12843364dac. Research evidence only.

Bind.paper_core in namespace FCP.BMNFinite proves the endomorphism equality

    FCP.BMNMassCore.paperJ M i j = Complex.I • coreRate i j M

for i < j, N = 2 and M.gamma pointwise equal to FCP.BFSSGamma9.gamma.
It uses no gauge hypothesis or specific theta realization. The real
linear postcomposition map preserves multiplication. Transport of the
three color lists identifies the signed normalized fiber sum with
compressed on the original TestFunction space. Distinct-spin
anticommutation follows from M.theta_CAR. gamma_plane supplies the
sparse product. The parent paper_match then closes the entire equality
including position and momentum by definitional reduction.

Restricted.paper_angular evaluates this equality on the gauge invariant
subtype. The angular definition is extracted from ModeRate with the
rate_invariant proof supplied as an explicit section parameter of the
previously proved type. The identity works for any such proof. No
axiom is introduced. The full-space equality does not depend on it.

The exact BFSS Core file was compiled as Core. Endpoints uses source
extracts with adjusted imports, namespaces, type aliases and binders.
The paperJ, rotation, J and coreRate bodies are taken from the pinned
files. The angular body is reproduced in Restricted.lean. This checks
the mathematical link under reduced imports. Replaying the original
separate upstream modules together and applying their actual
rate_invariant declaration remains a separate integration test.

Core, Endpoints, Bind and Restricted passed strict Lean compilation
and stock leanchecker using the parent Table, Ordered and Compare
objects and existing Mathlib. The four printed reports use propext,
Classical.choice and Quot.sound. An early Endpoints invocation before
Core.olean existed failed to import Core and was retried after compilation.
Run bash replay.sh REPO MATHLIB LEAN_BIN NEW_WORK. The script was
syntax checked only. The prior pointwise derivative result still needs
an L2 limit argument. No finite charge covariance or uniqueness follows.
