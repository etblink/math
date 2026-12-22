# FIXED52-BX candidate contract: weakest-statement endpoint (2026-12-21)

Project Lead record, prepared at the owner's request of 2026-12-21 20:32 ("Preserve and qualify the endpoint improvement … Keep this obligation separate from O5 discharge"). **Status: prepared, not dispatched.** Nothing in this record is qualified until a run is verified. The owner dispatches manually after review.

## Target

The candidate is [`local-exact/candidates/BFSSFixed52AuxMarginEndpoint.lean`](local-exact/candidates/BFSSFixed52AuxMarginEndpoint.lean), module `BFSSFixed52AuxMarginEndpoint`, namespace `FCP.BFSSFixed52AuxMarginEndpoint`, Git blob `5a40b598…`. It has five key roots.

1. `literal_kernel_at`. For every ε > 0, G18HBD68E's `original_kernel_of_fixed_weighted_trial`, applied to BS's `normalized_weighted_graph hε` and BU's unit and Haar-fixedness lemmas and rewritten by BT's `normalized_weighted_energy_integral hε`, gives a domain vector k with H₀ k = 0 and

   `1 − regulatedHardyConstant·((literalA + ε²·literalH)/literalMass) ≤ ‖k‖²`.
2. `small_regulator_step`. Pure real analysis: if 0 < M, 0 ≤ C and C·A < M, then C·((A + ε²H)/M) < 1 for some ε > 0, for every real H.
3. `aux_margin_nonzero_kernel`. **If `regulatedHardyConstant · literalA < literalMass`, then ∃ k, H₀ k = 0 ∧ k ≠ 0.**
4. `aux_rational_margin_nonzero_kernel`. The same conclusion from `66 · literalA < 25 · literalMass`, using `regulatedHardyConstant_lt_rational`.
5. `quarter_margin_implies_aux`. If `literalH ≥ 0`, BU's ε = 1/4 margin implies the hypothesis of root 4. So the new premise is never stronger than the old one.

## What GREEN qualifies, and what it does not

- **Qualified on GREEN (Q).** The implication from a scalar inequality involving only `literalA` and `literalMass` to existence of a nonzero normalizable zero-energy vector of the original minimal physical normalized Hamiltonian. `literalH` needs no evaluation, bound or identification.
- **Not qualified.**
  - The inequality itself.
  - The O5 identities.
  - The identification of `literalA` and `literalMass` with BV's local integrals.

  On the frozen reconstruction (**C**), A/M ≈ 0.37449, so the slack 1 − (66/25)·A/M is about 0.01135, against 0.00445 for BU's ε = 1/4 margin. This is a statement about frozen data, not a native result.
- **Independence from O5.** The candidate uses no O5 hypothesis and no local-exact chain module. Its only import is `diagnostics.BFSSFixed52CombinedEndpoint` (BU, Q).
- **Relation to BW.** BW's theorem remains as qualified. BX is a separate, weaker premise for the same conclusion. A later composition can feed the native A and mass bridges into BX instead of BU's quarter margin. That composition is not part of this gate.
- **No physical claim.** Mathematical qualification implies nothing about physical validity.

## Pinned inputs

- **Qualifier.** [`local-exact/qualify_fixed52_bx_aux_endpoint.py`](local-exact/qualify_fixed52_bx_aux_endpoint.py) pins the candidate blob and the BW qualifier blob `490347e7…`. It reuses BW's `oai` and `restore` modes unchanged; these are the ones that ran GREEN in run 50716249847.
- **Workflow.** [`.github/workflows/bfss-fixed52-bx-aux-endpoint-strict.yml`](../../../../.github/workflows/bfss-fixed52-bx-aux-endpoint-strict.yml) was derived mechanically from BW's workflow. The diff against BW contains only names, the qualifier path, the four pinned blobs, the module count (1) and the build timeout (60 min).
  - Dispatch-only and main-only; requires `candidate_sha == GITHUB_SHA` and checks the workflow identity.
  - Lean 4.34.1, Mathlib `d13f23b7`.
  - Permissions `contents: read` and `actions: read`; the token is used only to read the BU artifact. Actions are pinned as in BW.
- **BU closure.** Exactly as in BW: run 50520343201, attempt 1, job 155884079610, head `4a9c037c…`. Artifact 17327040900 has size 1,240,024,073 bytes, digest `sha256:be88ab59…`, and expires 2027-03-19.

## Gate steps (markers)

1. `preflight` → `BFSS_FIXED52_BX_PREFLIGHT_PASS`.
   - Pins the candidate and the BW qualifier.
   - Scans the candidate for `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` and `extern`.
   - Requires the import list to be exactly `[diagnostics.BFSSFixed52CombinedEndpoint]` and requires `#print axioms` for all five roots.
   - Checks that the 57 OAI target sources exist.
2. `oai` → `BFSS_FIXED52_BX_OAI_PASS`. BW's `lake build` of the same 57 targets.
3. `restore` → `BFSS_FIXED52_BX_RESTORE_PASS`. BW's custody check and merged search root; no relative path may occur in both trees.
4. `build` → `BFSS_FIXED52_BX_BUILD_PASS`.
   - Compiles the module with `-DElab.async=false -DautoImplicit=false -DwarningAsError=true` and replays it with stock `leanchecker`.
   - Every root may use only `propext`, `Classical.choice` and `Quot.sound`, and all five key roots must be present.
   - `git diff --exit-code HEAD -- lean` must pass.
   - The workflow counts one `MODULE … PASS` line and writes `BFSS_FIXED52_BX_AUX_ENDPOINT_STRICT_PASS`.

## Local evidence before dispatch (L)

On 2026-12-21, the qualifier's `preflight` and `build` modes ran locally. The search root was the restored BU closure from the BW local replay (`/home/claude/bwq/root`, from artifact 17327040900).

- Both markers passed.
- Compile took 74 s; compile plus replay took 106 s.
- The `.olean` SHA-256 is `357632fe…`, byte-identical to the earlier standalone replay, recorded in the [receipt](local-exact/candidates/BFSSFixed52AuxMarginEndpoint.receipt.json).
- All five roots use only the standard axioms.

The `oai` and `restore` modes were not re-run locally; they are BW's GREEN code, pinned by blob.

## Known risks

- Runtime should be dominated by the OAI build and the restore, as in BW: about 1–2 h. The candidate itself takes under 2 minutes.
- If BW's qualifier file changes, BX's preflight fails by design. Update the pin only after review.
- The BU artifact expires on 2027-03-19.
