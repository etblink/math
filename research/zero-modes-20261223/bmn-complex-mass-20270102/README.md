# Complex coefficients in BMN mass transport

Parent 771d30ff664393901159c4674899da2764a967e0. Lean 4.34.1 and Mathlib as pinned there.
Replay the parent's bmn-mass-column-20270102/replay.sh with RealBridge.lean copied into its source directory and RealBridge added after AssembleMass in the build loop.

At 37a740297b4384a8d01ec8803aec9baa5f005786 under lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler:
* P3AuxHardyG18HBD5SourceGammaIntertwining.finite_source_gamma_intertwining gives complex gamma covariance.
* P3AuxHardyG18HBD7RealPlaneRotations gives both rotation map lemmas. Its generator at i=7 is E78 - E87.
* P3AuxHardyG18HBD11PairedSmoothCoreAction.pairedPlaneCoreAction_fermionAction gives pointwise action with the output spin index first.

The file names above identify sources. The new proof takes the rewritten complex identities as hypotheses and derives the real mass-column result. The scalar tower matters because the real action obtained by restriction of scalars need not be definitionally identical to the given action. The two failed drafts are recorded for that reason. Only bridge.log and bridge.check refer to the final source.

Pending native imports, conversion of the pointwise fermion identity to an endomorphism equality, transport of position multiplication across the orbital pullback, and identification with the literal smooth-core charge. No qualification change.
