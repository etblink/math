# Core fermion transport using the public theorem

Parent d7fd367703a3195664e6797e06be48cfcae13130. After CoreTransport in the same environment run lean -j 2 -DwarningAsError=true -o PublicTheta.olean PublicTheta.lean and leanchecker -v PublicTheta. Both passed locally.

At 37a740297b4384a8d01ec8803aec9baa5f005786 G18HBD11 plane_theta_intertwining is private. Use pairedPlaneCoreAction_fermionAction after realSpinPlaneRotation_map and restriction of scalars. The new theorem takes this core identity in hq. Evaluating it at y gives ht at P y directly, eliminating the fiber operator hypothesis without needing surjectivity of evaluation. The matrix product then contracts the spin sums. M and Q can be functions.

At a0a919348081aa69106071347f4e0546fd62e15d research/zero-modes-20261223/bmn-mass-square-20261231/lean/BMNMassCore.lean defines massiveCharge using m times massOp for k : Fin 3. The graph-parseval MassColumn.lean uses m times orderedField for arbitrary v at the original scale. Keep r free. No automatic identification with a physical mu/6 or extension of the three selected charges to a spin multiplet.

Pending actual source instantiation including hm (evaluation of the ordered position and fermion sum), spin and orbital bindings, and normalization against the intended deformation. Conditional local proof only.
