# FIXED52-BE R1 RED; R2 bounded repair

Run [49758061411](https://github.com/etblink/math/actions/runs/49758061411), attempt 1, candidate 92233ea0f6c822206f508e06e85b83b276160d5f, job 153285766519. Frozen preflight, 9400 dependency jobs, existing PackedSeedAudit build/replay and exact BD closure restoration passed. The two new seed roots originalSeed_eq_scaled_frozen and originalSeed_actualGauge_fixed reported only propext, Classical.choice, Quot.sound. The module failed and there was no fresh module kernel replay or final BE sentinel; these individual reports do not constitute a qualified checkpoint. BD remains GREEN_QUALIFIED. The K roots reported sorryAx from failed declarations.

Actual errors:
- line 44:44: rewrite zero_smul failed after off-color CAR reduced to 0 • 1, with an implicit scalar instance.
- line 61:6: reverse Complex.coe_smul rewrite did not match the real-scaled continuous-linear-map product.
- line 173:4: max recursion depth at specialized spinPair_forward_generic invocation.

Diagnostics receipt artifact [16981274468](https://github.com/etblink/math/actions/runs/49758061411/artifacts/16981274468), SHA256 b446c5da05c268c58dcc2aa28dcba22b1acf0243508500257a3b9a5e90a41cad, 165203 bytes. Full failure artifact 16982221774, SHA256 12ddbc8802011838c62322aa6379c4503a92a88452b440af3cabf698279f7b2d, 253373979 bytes, diagnostic only, not a qualified BE closure.

R2 source repair f0a85ef2277c726c1f77dce3ff9246f482e6158a:
1. Separate the CAR conditional reduction from its typed zero-scalar simplification.
2. Reuse the exact Majorana normalization_square from BFSSMSYPackedBilinear and the qualified YukawaAnchor normalizedComposition proof pattern, working pointwise on continuous linear maps and using extensionality.
3. Elaborate the ordered spin and signed K transport with abstract AlgebraData, unitary and coefficients before source specialization; restrict unfolding of pairedAlgebraData locally and rewrite the exact pairedGaugeData fermion field. No new hypothesis in any public root, no operator reordering, no altered normalization.
All six original theorem statements, existing strict guard, source pins, archive checks, heartbeat and recursion defaults remain unchanged. No tracked lean tree changes. Dispatch existing BE workflow at exact current main SHA. Source repair reviewed but not compiled here. No K covariance or physical-membership qualification until successful strict run.
