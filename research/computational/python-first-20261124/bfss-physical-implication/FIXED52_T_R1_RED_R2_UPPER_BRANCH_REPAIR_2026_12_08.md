# FIXED52-T R1 RED; R2 explicit upper-branch induction repair

[Run 48193728709](https://github.com/etblink/math/actions/runs/48193728709), job 147927936102, exact candidate 518250f00b5ad4d9b89172131462a0085a61eb1a. Frozen preflight, 9,057 dependency jobs and nine independent donor rebuilds passed. Nine of fourteen native roots reported only permitted axioms, including structural zero-test soundness, all three controls, keyed sum append/flatMap and exact row and plane phase record sums/bounds. One primary error at line 83 in SparseAccumulator.get_add: rewriting fails to match the induction hypothesis after simp unfolds t.high to a match on t. Four other roots inherit the recovery sorryAx from get_add; independent consumer skipped. Native exit 1, not timeout. No counterexample established.

Both raw ZIPs independently downloaded and rehashed with Python hashlib, CRC checked, tested-sha exact, all 19 common members byte-identical. Permanent repository custody pending.

| Artifact | Bytes | SHA256 |
|---|---:|---|
| [RED 16234742617](https://github.com/etblink/math/actions/runs/48193728709/artifacts/16234742617) | 26680 | 60fd28cfbc94879d024676e9964b64cf9cc79894f1e27aa71e74ca1510276340 |
| [Dependencies 16233423453](https://github.com/etblink/math/actions/runs/48193728709/artifacts/16233423453) | 25552 | e3a3d9d419f511552073bb96477079a20981a059a8d9935b0eeadf9f8ea32028 |

## R2

Only the upper/upper branch of get_add is repaired: restore the accessor expression with change, apply the induction hypothesis directly in a calc chain, and discharge the two remaining integer conditionals via explicit key equality/inequality and omega. Avoid matching-based rewrite of the unfolded tree accessor and avoid rewriting the condition through its dependent instance. All definitions, theorem statements, root list, controls and independent audit are unchanged. Native blob c1a5d465c6435df4df671e1671a375523283388a; audit 858cbdfa81e09054a33ee604bd9f7eda881ed30a. No increased computational limits, no changes to qualified sources. Local Lean execution unavailable; strict CI pending. Compositional aggregation, complete eight-plane cancellation and exponential seed invariance remain open. ABC-INTAKE-01 remains deferred.
