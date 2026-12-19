# FIXED52-BU R1 failure and R2 repair

December 19, 2026 Pacific. Project Lead record.

[Run 50512177473](https://github.com/etblink/math/actions/runs/50512177473), attempt 1, job 155858684741, candidate `e582a101d4a1abfaa755d70b0447bbea90549a74`, under the [BU contract](FIXED52_BU_COMBINED_ENDPOINT_CONTRACT_2026_12_19.md). The run took 16:38 to 17:52 UTC. The owner dispatched it manually.

**Conclusion: RED at the consumer's strict compile.** It is a linter failure. No mathematical error, closure error or axiom error was reported.

## Steps 1–21: all succeeded

The [decoded job log](FIXED52_BU_R1_original_job_155858684741.log) is preserved byte for byte. Its SHA-256 is `663e85853de8cd9bf40fcb693841abe8e73e02f2c1ca9c0d196ce9a7ce33db72`. It shows the following.

- **Custody restore.** `BFSS_FIXED52_BU_CUSTODY_RESTORE_PASS`, with all 98 inner ZIPs checked against the custody receipt.
- **AL reproduced from custody.** AL's verbatim steps printed the following, the same results AL recorded on December 10, now rebuilt from custody copies instead of the original artifacts:
  - `BFSS_FIXED52_AJ_UNCONDITIONAL_GLOBAL_ANNIHILATION_STRICT_GREEN`
  - `BFSS_FIXED52_AK_ORIGINAL_ALL_ANGLE_FIXEDNESS_STRICT_GREEN`
  - `BFSS_FIXED52_AL_CONDITIONAL_HAAR_BRIDGE_PASS`
  - `BFSS_FIXED52_AL_NORMALIZED_ORIGINAL_HAAR_FIXEDNESS_STRICT_GREEN`
- **G18HBD68E rebuilt from source.** `BFSS_FIXED52_BU_68E_SOURCE_REBUILT`.
- **BT closure restored.** `BFSS_FIXED52_BU_BT_CLOSURE_RESTORED_GREEN`. Of BT's 1,242 objects, 1,238 were added. The other four already existed and were **byte-identical**: `BFSSFixed52GaussianProfileAudit`, `HilbertMassAudit`, `PolynomialCoresAudit` and `YukawaAnchorAudit`. AL compiled them from source in this run, and BT's lineage compiled them in other runs. This is direct evidence that `.olean` output is reproducible for these modules.
- **AL hashes re-checked.** After the restore, all of AL's object hashes passed `sha256sum -c` again.

## Step 22: the failure

The consumer elaborated in the combined environment. All five roots printed axiom reports using only `propext`, `Classical.choice` and `Quot.sound`:

- `normalized_native_input_unit`
- `normalized_native_input_haar_fixed`
- `quarter_weighted_kernel`
- `quarter_literal_kernel`
- `quarter_margin_nonzero_kernel`

Compilation still exited with status 1, because of two errors at `BFSSFixed52CombinedEndpoint.lean:36:6` and `37:6`: "this tactic is never executed". In `normalized_native_input_unit`, a `first` block had three alternatives. The first one (`exact … normalized_fixed52_native_unit.2`) succeeded, so the `rw` and `simpa` alternatives never ran. Under `warningAsError`, `linter.unreachableTactic` turns that into an error.

**First cause:** the candidate's defensive fallback alternatives. When I wrote them I assumed unused `first` alternatives don't trigger warnings. That assumption was wrong. No `.olean` was written, so no replay or closure upload happened. Because the module failed, its axiom reports are evidence that it elaborated, not qualification.

## R2 repair

R2 makes the smallest change: it keeps only the alternative R1 actually executed (`exact FCP.BFSSFixed52WeakPairing.normalized_fixed52_native_unit.2`), updates the candidate header, and renames the workflow to "R2". No check is weakened. Every other line of the candidate, the qualifier and the workflow steps is unchanged. R2 repeats the full pipeline, because R1 uploaded no closure.

The two receipt artifacts uploaded by R1 are listed below. Both expire 2027-03-19.

| Artifact | Contents | Bytes |
|---|---|---:|
| 17322169286 | BU receipt | 93,856 |
| 17322193257 | AL reconstruction evidence | 19,233,166 |
