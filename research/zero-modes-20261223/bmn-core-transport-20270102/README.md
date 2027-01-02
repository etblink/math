# Evaluation and transport of the deformed charge

Parent 568706017ca2682bda87b7a05a418ac957b17214. Local conditional Lean result. Build after RealBridge in the same pinned environment with lean -j 2 -DwarningAsError=true -o CoreTransport.olean CoreTransport.lean and leanchecker -v CoreTransport. Both passed.

core_transport proves covariance of Q + r M for any real r given the listed evaluation and covariance laws. Evaluation at y reduces W M to the fiber action at P y. The orbital coordinate formula supplies the transposed rotation in source_style_mass_column. Separating evaluations then give equality on the core. This avoids assuming position multiplication commutes with W.

Source interfaces inspected at 37a740297b4384a8d01ec8803aec9baa5f005786 under lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD*:
8 orbitalPlaneIsometry_apply gives hp with x y i c = y (i,c).
11 pairedPlaneCoreAction_apply gives hw. Its fermion theorem is on core functions, while hq here is a fiber identity.
19 pairedCharge_covariance gives the complex version of hQ.
These references guide instantiation. This module imports only the standalone proof chain. Native application still needs restriction of scalars, fiber theta transport, literal mass evaluation with normalization, and these core laws. No domain extension or uniqueness claim.
