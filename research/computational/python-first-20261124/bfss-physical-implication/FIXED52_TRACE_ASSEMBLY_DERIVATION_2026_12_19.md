# FIXED52 trace assembly — analytic derivation, not Lean qualified

Baseline: 733c7785fd417cc18e23d3528ec814b9562dc964. Status: paper derivation; no new kernel replay or CI.

Let W(x)=averaged a b x * averaged c b x, G_jk=sum_i x_ij x_ik, K=pairMatrix a b c z, Z=(sqrt(pi))^27/(sqrt(det K))^9. Assume 0<b<=a,c.

For each j,k apply weighted_integrable to gramPoly j k. Fubini's integrable marginal theorem gives integrability of x -> integral_z weighted (gramPoly j k) a b c z x. The pointwise identity used in averaged_gram (integral_const_mul, integral_prod_mul, exp_add) identifies this marginal with G_jk W. The opposite marginal is integrable by the same product integrability theorem and equals (9/2)*K^-1_jk*Z by FirstGram.gram. Thus both finite diagonal sums can be interchanged with their integrals, without additional width assumptions.

Sum averaged_gram over j; distribute multiplication and extract 9/2. Unfold pairMatrix and Matrix.trace. For rational widths apply trace_gaussian. With gamma=(a+c)/2, h=(a-b)/2, k=(c-b)/2, the result is

integral_x trace(G) W = (9/2)*gaussianCommonScale b * (rationalOrientation a b c 0 0 1 + (2*gamma-h-k)*rationalOrientation a b c 0 1 0),

where rational quantities are cast to real. This is not the complete mass or energy assembly.

## Higher contractions: independent analytic controls

For fixed orientation the normalized Gaussian has nine independent rows with covariance S=K^-1/2. Hence E[G_ab]=9 S_ab and E[G_ab G_cd]=81 S_ab S_cd + 9(S_ac S_bd + S_ad S_bc). These follow by separating equal and unequal row indices and applying the fourth Gaussian moment identity. Consequently E[(tr G)^2]=81(tr S)^2+18 tr(S^2), and E[tr(G^2)]=90 tr(S^2)+9(tr S)^2. Multiply by Z before orientation integration. Isotropic control K=gamma I gives both contractions from S=I/(2 gamma); the first equals 783/(4 gamma^2), the second 351/(4 gamma^2). These are proposed regression controls, not archived replay results.

Reuse matrix_moment and weighted_reduction before introducing a new recurrence. Check exact literal contraction requirements against the archive before selecting higher-degree targets. No claim of physical endpoint closure.

## Next formal gate

Prove the two marginal integrability lemmas using the pinned Mathlib product-integral API, then finite-sum assembly and rational specialization. Check exact theorem signatures locally; no untested Lean source is promoted here. Require kernel replay and axiom report before changing qualification status.
