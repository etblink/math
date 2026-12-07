# FPQ-1F R2 RED — sole linter diagnostic; R3 repair

Run [47758173492](https://github.com/etblink/math/actions/runs/47758173492), job 146426193676, launch 0f23a5f5b4459ba60bd6bd45a8360717c65dc5bd, candidate dde91070cc09d963a72dbaaed86f20b109649a82. Artifact [16033197644](https://github.com/etblink/math/actions/runs/47758173492/artifacts/16033197644) downloaded and independently SHA256 checked: 97d2a3370e21af1d15aeb074e634aad984e20df0fe7693c8e3e85fe67f5accda, matches provider. The isolated environment passed exact Mathlib and eight dependency pins/cleanliness, Lean version, 3/12 validator controls and both exact computational replays. Native exit 1 after 4030 ms. Exact diagnostic and reports:

```
/tmp/fpq1f-IuWPwo/FPQPolarCore.lean:49:4: error: try 'simp' instead of 'simpa'

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
'FPQPolarCore.sylvester_pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FPQPolarCore.sylvester_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FPQPolarCore.orthogonal_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FPQPolarCore.polar_gap_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**RED_LINTER**, not strict qualification. No unsolved goals reported; independent consumer not reached. Four reported roots with allowed axioms are partial evidence, not GREEN. R3 changes exactly line 49 from `simpa [hs] using (norm_nonneg (A.comp X + X.comp B))` to `simp [hs]`; source blob b3d76aa85c65535d19a7297bd38b923252514126. No linter disabled. Consumer unchanged. R3 runner blob 3b65ee4f60b7fe0a303a8c9c1997be415bd01ccb, adds failed-stage log echo and exact historical launcher allowlist; 3 positive and 12 negative parser controls replayed. Same dependencies, math statements, consumer requirements, axiom whitelist, exact controls, and fail-closed exit. Main unchanged. Historical R2 workflow and runner remain intact.
