# FIXED52-U R1 RED; R2 explicit empty-branch repair

[Run 48213179846](https://github.com/etblink/math/actions/runs/48213179846), job 147994326183, exact candidate 7e1346569f21cfca567489325774c480b95dba47. Frozen preflight, 9,058 dependency jobs and ten independent donor rebuilds passed. Three of nine native roots report only permitted axioms: merge_controls, blockPhaseRecords_bounded, blockPhaseTree_sum. Primary failure in SparseAccumulator.get_merge at lines 40 and 44: deprecated if_true; unfolding isEmpty prematurely replaces the predicate on t by a match, making the nonempty hypothesis unusable and leaving an unsolved goal. Six roots including get_merge inherit recovery sorryAx; independent consumer skipped. Native exit 1, not timeout. All three kernel computational controls pass; no mathematical counterexample established.

Both raw ZIPs independently downloaded, rehashed using Python hashlib, CRC tested, tested-sha exact, all 20 common members byte-identical. Permanent repository custody pending.

| Artifact | Bytes | SHA256 |
|---|---:|---|
| [RED 16241434417](https://github.com/etblink/math/actions/runs/48213179846/artifacts/16241434417) | 27480 | e3b3e12fe03687ca75dca6d512a3f65ebc99da82819d894781b87e117dd2ba4b |
| [Dependencies 16241199731](https://github.com/etblink/math/actions/runs/48213179846/artifacts/16241199731) | 26325 | 3ae4fe905194f08d66a9dbecbef39e94ac78e7bce90c10659d8766ec6ab6139e |

## R2

Use the actual existing Boolean equality or inequality hypotheses to eliminate merge conditionals by ite_eq_left/ite_eq_right before substituting the empty tree. Then use qualified get_empty and additive identity. Avoid global unfolding of isEmpty and deprecated simp lemmas. Only two branches of get_merge changed. Nonempty recursive case, definitions, theorem statements, controls, roots and independent audit are unchanged. Native blob 895e942147be7c45a2c2250f284b5317db2150dc; audit b70ab79410dbc2215e23302443ebe169d0a1fdc1. No changed computational limits or previously qualified sources. No local Lean execution; strict CI pending. Source-bound performance pilots, exact eight-plane cancellation and exponential invariance remain open. ABC-INTAKE-01 remains deferred.
