# Literal smooth-core BMN ordered mass evaluation

Parent a6287b5be3770091f0cc9fbcab99e93efe70f6f8.

Native donor: commit 37a740297b4384a8d01ec8803aec9baa5f005786,
lean/OAI/MathematicalPhysics/BFSS/Core.lean, Git blob
9882359ced78b0a3bd7e2f057974bd0a031b3e60. This is the actual original
AlgebraData, position, fermionAction, charge and SmoothCore. The fetch matched
the blob after removing an extra trailing newline introduced by the shell
copy (while compilation was underway). Strict compilation and stock
leanchecker succeeded. No project .olean files supplied for Core.

NativeMass.lean defines the ordered operator on this actual SmoothCore for
any N and any spin index a, with the coefficients in the earlier
MassColumn.lean bmnRow at v(j)=delta(j,a). The color-first nested sum
corresponds to orderedField's product-index sum by finite sum reordering.
nativeRow_entry proves the exact orientation of G_i (G_0 G_1 G_2) b a.
native_mass_eval proves the mass evaluation equation for actual native
position and fermionAction, using the original complex scalar multiplication
and real restriction. Both theorem roots passed strict compilation and
leanchecker. Failed first and second drafts retained.

NativeCoreTransport.lean specializes public_theta_transport to actual
AlgebraData.charge, nativeOrdered and literal SmoothCore. It proves
covariance of the deformed charge with real parameter r, for every spin
index, given the five explicitly supplied rotation/fermion/charge hypotheses
(hg, hq, hp, hw, hQ). The native mass evaluation,
separation of core evaluations and complex-to-real scalar step are discharged.
The theorem passed strict compilation and leanchecker, with the three
standard axioms. No numerical approximation or choice of mass scale.

## Pending native binding

PairedMassConsumer.lean.txt is a candidate for the final instantiation at
reference plane 7,8 and pairedAlgebraData, using the original G18HBD19
directly. It has NOT been compiled; the 132-project-module dependency cone
is still outstanding. The remaining operator hypotheses correspond to
G18HBD5 finite_source_gamma_intertwining, G18HBD7 rotation map lemmas,
G18HBD8 orbitalPlaneIsometry_apply, G18HBD11 pairedPlaneCoreAction_apply
and pairedPlaneCoreAction_fermionAction, G18HBD19 pairedCharge_covariance.
The source signatures were inspected at the pinned donor commit. The
consumer may need elaboration repairs when those sources are built.

The earlier graph-parseval MassColumn.lean defines orderedField and bmnRow
at a general real spinor v. The newly checked operator uses the unit-basis
version of those coefficients. Equality to the imported orderedField
declaration and to the intended deformed/closed Hamiltonian remain to be
bound. No odd-sector estimate or uniqueness follows from covariance alone.

## Replay

Use the same pinned Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612
as the earlier modules. Build the standalone chain in order MassCov,
PlaneWeights, SpinPolar, ChargeColumn, AssembleMass, RealBridge,
CoreTransport, PublicTheta. Retrieve the pinned Core source and place it
under OAI/MathematicalPhysics/BFSS/Core.lean in the working directory.
With current directory and the pinned Mathlib cache on LEAN_PATH, run:

    lean -j 2 -DwarningAsError=true -o OAI/MathematicalPhysics/BFSS/Core.olean OAI/MathematicalPhysics/BFSS/Core.lean
    leanchecker -v OAI.MathematicalPhysics.BFSS.Core
    lean -j 2 -DwarningAsError=true -o NativeMass.olean NativeMass.lean
    leanchecker -v NativeMass
    lean -j 2 -DwarningAsError=true -o NativeCoreTransport.olean NativeCoreTransport.lean
    leanchecker -v NativeCoreTransport

The actual steps above were run in the existing research workspace.
A separate fresh-directory replay has not been conducted. Build the
pinned donor cone with the recipe in bmn-native-mass-20270102 before
attempting PairedMassConsumer.lean.txt as a Lean source. Status L.
