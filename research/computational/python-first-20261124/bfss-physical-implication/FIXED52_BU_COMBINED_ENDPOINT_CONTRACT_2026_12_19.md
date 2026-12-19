# FIXED52-BU R1 — combined conditional endpoint consumer contract

December 19, 2026 Pacific. Project Lead record. This is a proof-gate contract for manual dispatch. Nothing is qualified until a run is verified.

## Target

The [consumer candidate](local-exact/candidates/BFSSFixed52CombinedEndpoint.lean) is module `diagnostics.BFSSFixed52CombinedEndpoint`, namespace `FCP.BFSSFixed52CombinedEndpoint`. It has five roots.

1. `normalized_native_input_unit`: BQ's `normalizedNativeInput` has unit norm in the physical space.
2. `normalized_native_input_haar_fixed`: AL's `normalized_fixed52_haar_fixed`, read on that same physical vector.
3. `quarter_weighted_kernel`: G18HBD68E's `original_kernel_of_fixed_weighted_trial`, applied at ε = 1/4 to BS's `normalized_weighted_graph`. It gives a domain vector `k` with `H₀ k = 0` and `1 − κ·‖z‖²/16 ≤ ‖k‖²`.
4. `quarter_literal_kernel`: the same floor, rewritten by BT's `normalized_weighted_energy_integral` as `1 − κ·(A + H/16)/M`.
5. `quarter_margin_nonzero_kernel`: **if** `66(A + H/16) < 25M`, then `k ≠ 0`. This uses BT's `fixed52_quarter_energy_iff` and G18HBD35's `regulatedHardyConstant_lt_rational`.

**What a GREEN means.** Within the native Lean development, the open premise of the fixed-regulator existence route is now exactly the literal scalar margin. It doesn't prove the margin. It doesn't prove existence, uniqueness, a gap, or anything physical.

**What it adds.** BT, AL and G18HBD68E were each qualified separately and have never been compiled together. A previous local import probe stopped on a missing module. BU is the first run that composes them in one environment.

## Exact donors

| Donor | Source of the closure | Run and candidate |
|---|---|---|
| BT, 1,242 objects | custody copy of artifact 17270529900, SHA-256 `7f8d24ef…` | 50391328310, `30fabb1b` |
| AL, with AJ and AK | rebuilt from custody copies of the AF, AG, AH and AI artifacts by AL's own steps | AL 48683264259, `e4311692` |
| G18HBD68E | rebuilt from source on `main` by its own commands | 47680604891, `81715245` |
| Custody | outer artifact 17318936734, SHA-256 `8f5f0b9f…`, checked against [the receipt](fixed52_donor_custody_receipt_2026_12_19.json) | 50510177934, `99910de6` |

Preflight pins:

- `lean/` is byte-identical to BT's tested tree (`a04d9ec7…`).
- Compared with the AL and G18HBD68E candidates, `lean/` has only added files.
- AL's 14 `research/` source pins hold.
- Toolchain `v4.34.1` and Mathlib `d13f23b7…`.

A local check on December 19 found all 93 of AL's pins unchanged at `HEAD`.

## Workflow

The workflow is [`bfss-fixed52-bu-combined-endpoint-strict.yml`](../../../../.github/workflows/bfss-fixed52-bu-combined-endpoint-strict.yml), using [`qualify_fixed52_combined_endpoint.py`](local-exact/qualify_fixed52_combined_endpoint.py). It is dispatch-only, read-only and pinned, and runs as one job of up to 360 minutes.

1. **Preflight**, as above.
2. **Custody restore.** Verify the custody run, its job and the outer digest. Extract only the 98 needed inner ZIPs, check each against the receipt's SHA-256 and its CRCs, and lay them out exactly as AL's `download-artifact` steps did. That's 3 AF, 62 AG and 31 AH directories, AI, and the BT closure ZIP. AL's AG checks are repeated.
3. **AL's steps, from "Verify exact received artifact inventory" through "Consume AK and qualify unconditional normalized Haar fixedness".** These are copied byte for byte, with two edits checked by diff:
   - The one lake build adds the BT and G18HBD68E donor targets, 38 in all. Static import analysis found that none of them imports `BFSSFixed52ByteParity` (which AL compiles natively) or the G18HBD68E native module.
   - The AG coverage sentinel now comes from the custody restore.
4. **G18HBD68E.** Its six smooth-graph donors, its native endpoint, and its independent audit (now compiled to `.olean`), built from source.
5. **BT closure restore.** Same checks as BT's own restore of BS: job steps, tested blobs, sentinels, 1,242 objects, the 12 root reports, and the template bytes. Any object that already exists must be **byte-identical**; overlaps are listed in the receipt. Every AL object hash is checked again afterwards.
6. **Consumer.** Compile with strict options. The five root reports may use only `propext`, `Classical.choice` and `Quot.sound`. Then fresh `leanchecker` replays of the consumer and of the G18HBD68E audit, and `git diff --exit-code HEAD -- lean`. The sentinel is `BFSS_FIXED52_BU_COMBINED_ENDPOINT_STRICT_GREEN`.
7. **Artifacts**, all with 90-day retention:
   - BU receipt and AL reconstruction evidence, uploaded always.
   - The combined closure (every manually compiled or restored object plus `bu-final-hashes.json`), uploaded on success, for the margin gate later.

## Known risks, to be recorded as found

- **The consumer has not been elaborated.** No local Lean was available, so its tactic steps are untested. The likeliest R1 REDs are these:
  - the coercion `show` steps;
  - `rw [hq, hsq]` pattern matching in `quarter_literal_kernel`;
  - the final `linarith` after `zero_pow`.
- **Two copies of one module may differ.** AL's from-source diagnostics may not be byte-identical to BT's restored copies. That would fail as "overlap differs", which would itself be evidence that `.olean` output isn't reproducible. A repair would restore BT first and skip AL's recompilation of the shared modules.
- **Disk.** The run handles roughly 1.7 GB of custody data plus the Mathlib cache and both closures. Disk usage is logged at each stage.

Expected runtime is about 2 to 3 hours, since AL took 56 minutes and BT 58. Treat a failure as a first-causal diagnosis, then repair with R2. Don't weaken a check.
