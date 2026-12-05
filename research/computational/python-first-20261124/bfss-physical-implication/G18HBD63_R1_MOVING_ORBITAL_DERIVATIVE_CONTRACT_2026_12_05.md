# G18HBD63 R1 — original moving orbital argument and smooth-column derivative

December 5, 2026 Pacific. Baseline 827f561994cabf532b3569f579f7e1c924f5d34c. First scoped native candidate after [knowledge-network maintenance release](../../../maintenance/MAINTENANCE_EXIT_NETWORK_REVIEW_2026_12_05.md). CANDIDATE_PENDING_CI, no local Lean execution or dispatch. Reuse [G18HBD62 R6 strict qualification](G18HBD62_R6_GREEN_QUALIFIED_2026_12_05.md), [active-route review](../../../maintenance/rska-pilot/NETWORK_V3_ACTIVE_ROUTE_REVIEW_2026_12_05.md), network frontier KN-MOVING-COLUMN. No reopening D1/D2 or qualified rotation factors.

## Analytical contract

Use literal row convention X O(t). Define v_i(X) in the original Boson 2 by v_i(X)_(k,C) = sum_l B_i(l,k) X_(l,C), B_i=E_i8-E_8i. Hence at i=0, v_(0,C)=-X_(8,C), v_(8,C)=X_(0,C). For the actual orbitalPlaneIsometry, O(0)=I and d/dt X O(t)|0 = v_i(X). Obtain the entire Euclidean vector derivative by composing the qualified matrix derivative with the finite-dimensional real-linear evaluation into Boson 2. Do not substitute a column-action convention. For f : SmoothCore 2, its real Frechet derivative exists by smoothness. The chain rule gives d/dt f(orbitalPlaneIsometry i t X)|0 = Df(X)[v_i(X)]. No global parameter differentiability, mixed-field operator differentiation, domain extension or generator covariance inferred.

## Gate scope and reuse

- Native four roots: orbitalVelocity_apply, orbitalCurve_hasDerivAt_zero, orbitalCurve_zero, movingSmoothColumn_hasDerivAt_zero.
- Independent three roots: exact (0,8) signs of the actual vector velocity and chain rule on literal smooth columns with expanded row-sum velocity.
- Source G18HBD62 e650411f314a0561aa26528646f8befb374e34b0; G18HBD61 bf478a92ab4aede3fce050aa5b631da4596a8e97; G18HBD8 70d1ebf828977d687122c2b854188480eb09ced0; Core 9882359ced78b0a3bd7e2f057974bd0a031b3e60. The direct linear map follows G18HBD62's qualified scalar-coordinate method. Pinned Mathlib PiLp and Deriv/Comp interfaces reviewed; no new external dependency.
- Candidate native b1b9d8da370eb366dc1b84afeb39156e6cb73c6a, audit bfcacbc49e29ea6954954297151c3cab611dfe73, workflow 758beb41ad307f9962ab1c5bd9ac57056abf477a. Frozen parent and unchanged Lean tree except two new files, exact native/consumer import and root lists, source donor pins, pinned Lean/Mathlib, strict warnings and permitted axioms. Manual dispatch only with exact candidate SHA on main. No resource increase relative to G18HBD62.

If green, next isolate the real-angle derivative of the moving Fock application using qualified planeUnitary derivative and this chain rule, then join spin-coefficient derivative of G18HBD61. Ultimately match the literal generator in G18HBD37, not merely a representation-equivalent expression. If red, preserve evidence and identify first causal failure; stop after repeated same-family failures and use smaller diagnostics rather than cycling full dependency builds. No source binding or physical-existence promotion. Exotic Hopf and ART remain canonical but separate from the physical-existence dependency route.
