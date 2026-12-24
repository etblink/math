# FIXED52-BX GREEN: weakest-statement endpoint qualified (2026-12-21)

**Run.** [50978201610](https://github.com/etblink/math/actions/runs/50978201610), attempt 1, `workflow_dispatch` on `main`.
- Head `af57257bb5a36b81c4631aebd149c21b0c83b64d`: the SHA given to the owner for dispatch under the [contract](FIXED52_BX_AUX_ENDPOINT_CONTRACT_2026_12_21.md).
- Workflow: `.github/workflows/bfss-fixed52-bx-aux-endpoint-strict.yml`.
- Conclusion: **success**. The owner reported it at 22:30 Pacific, and it was confirmed through the GitHub API in this session.

**Job 157379707102 `fixed52bx-aux-endpoint`.** Every step concluded `success` (times UTC, 2026-12-22):

| Step | Window |
| --- | --- |
| Checkout of the exact candidate | 05:08:42–05:09:23 |
| Preflight | 05:09:23 |
| Restore Lean and Mathlib | 05:09:23–05:12:53 |
| OAI build (57 targets) | 05:12:53–06:27:35 (75 min) |
| BU closure restore (custody-checked artifact 17327040900) | 06:27:35–06:28:03 |
| Strict build and leanchecker replay of the candidate | 06:28:03–06:29:18 |
| Evidence upload | 06:29:18–06:29:20 |

**Markers seen in the [job log](fixed52_bx_run_50978201610/job-157379707102.log), preserved in this repository:**

- `BFSS_FIXED52_BX_PREFLIGHT_PASS`, `BFSS_FIXED52_BX_OAI_PASS`, `BFSS_FIXED52_BX_RESTORE_PASS` and `BFSS_FIXED52_BX_BUILD_PASS`;
- `MODULE BFSSFixed52AuxMarginEndpoint PASS secs=76 roots=5`;
- the final sentinel `BFSS_FIXED52_BX_AUX_ENDPOINT_STRICT_PASS`.

The build mode asserts that every `#print axioms` root uses only `propext`, `Classical.choice` and `Quot.sound`, and that all five key roots are present. The step's success means those assertions held.

**Receipt artifact.** 17518488460 `bfss-fixed52-bx-receipt-af57257bb…-1`: 79,648 bytes, provider digest `sha256:d4a462be175f232e7a03c78d6cbfa551e8fcf08d5704f8e4cfe0c1955af36323`, expires 2027-03-22.
- Its contents were **not** inspected: the artifact storage host is not on this session's network allowlist.
- Still to do: compare its `bx-summary.json` `.olean` hash with the local value `357632fe…` in the [receipt](local-exact/candidates/BFSSFixed52AuxMarginEndpoint.receipt.json). This is a determinism cross-check, not a qualification requirement.

## Qualified (Q)

Namespace `FCP.BFSSFixed52AuxMarginEndpoint`, source blob `5a40b598…`:

- `aux_margin_nonzero_kernel`: if `regulatedHardyConstant · literalA < literalMass`, then ∃ k in the domain of the original minimal physical normalized Hamiltonian with H₀ k = 0 and k ≠ 0.
- `aux_rational_margin_nonzero_kernel`: the same conclusion from `66 · literalA < 25 · literalMass`.
- `literal_kernel_at`: the endpoint floor at every ε > 0.
- `small_regulator_step`: real analysis; no hypothesis on `literalH`.
- `quarter_margin_implies_aux`: if `literalH ≥ 0`, BU's ε = 1/4 margin implies the BX premise.

**Trust boundary.** As in BW: the candidate is compiled with strict flags and replayed with stock `leanchecker`. Its imports come from the custody-checked BU closure, and the OAI modules are compiled from source in the run.

## Not qualified

- The inequality `66 · literalA < 25 · literalMass`. On the frozen reconstruction (**C**) it holds with slack about 0.01135.
- The O5 identities and the identification of `literalA` and `literalMass` with BV's local integrals.
- Any physical claim.

BX qualifies an endpoint, not an existence result. Existence still needs the margin itself natively.

## Independent review packet

A reviewer can check this result without trusting the Project Lead's account:

1. At `af57257bb`, run `git ls-tree` and confirm the blobs:
   - candidate `5a40b5984d2125b625c14a6051db6985641d62eb`;
   - BX qualifier;
   - BW qualifier `490347e76def7ff720565a44223188688db7742e`;
   - workflow.

   The preflight step wrote these four lines and asserted their count.
2. Read the [candidate](local-exact/candidates/BFSSFixed52AuxMarginEndpoint.lean), about 140 lines. It imports only `diagnostics.BFSSFixed52CombinedEndpoint` and uses only the qualified donors:
   - G18HBD68E `original_kernel_of_fixed_weighted_trial`;
   - BS `normalized_weighted_graph`;
   - BT `normalized_weighted_energy_integral` and `literalMass_pos`;
   - G18HBD35 `regulatedHardyConstant_nonneg` and `regulatedHardyConstant_lt_rational`;
   - BU `normalized_native_input_unit` and `normalized_native_input_haar_fixed`.
3. Diff the workflow against BW's. The only changes are names, the qualifier path, the four pinned blobs, the module count and the build timeout. This was checked when the workflow was prepared.
4. Replay locally: `python3 -I local-exact/qualify_fixed52_bx_aux_endpoint.py preflight OUT`, then `build OUT`, with `OUT/root` holding the restored BU closure. Expected `.olean` SHA-256: `357632fed4ae0fb1e6d492d4d054923af1ecf52e8931ae5ed6c19529d64f388d`.

**Mathematical content in one line.** The qualified endpoint holds at every regulator ε > 0 with one constant. As ε → 0, the floor 1 − C·(A + ε²H)/M tends to 1 − C·A/M for any real H, so `literalH` drops out.

## Addendum (2026-12-23): artifact read

The owner supplied the ZIP; it is preserved as [bfss-fixed52-bx-receipt-af57257bb5a36b81c4631aebd149c21b0c83b64d-1.zip](fixed52_bx_run_50978201610/bfss-fixed52-bx-receipt-af57257bb5a36b81c4631aebd149c21b0c83b64d-1.zip). Its SHA-256 equals the provider digest. I read its 5 `#print axioms` reports. Every report lists only `propext`, `Classical.choice`, `Quot.sound` or a subset. All 5 key roots are reported, no log has an error or `sorry`, and every module has a `leanchecker` replay log. The pinned sources equal the blobs at the tested commit and are unchanged today. The `.olean` hash equals the local value `357632fe…`, which closes the comparison left open above. Check: [script](../../../maintenance/housekeeping-20261223/checks/axiom_reports_check.py). This replaces the statements above that the artifact was not inspected. Scope and limits are unchanged.
