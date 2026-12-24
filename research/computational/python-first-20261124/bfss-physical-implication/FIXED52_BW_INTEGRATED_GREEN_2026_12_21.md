# FIXED52-BW GREEN: integrated conditional existence qualified (2026-12-21)

**Run.** [50716249847](https://github.com/etblink/math/actions/runs/50716249847), attempt 1, `workflow_dispatch` on `main`, head `bd69da1b6e01fe180f7f810aaefd73b320cbdc8e`. This head equals the candidate SHA reported under the [contract](FIXED52_BW_INTEGRATED_CONTRACT_2026_12_20.md).
- Workflow: `.github/workflows/bfss-fixed52-bw-integrated-strict.yml`.
- Conclusion: **success**, reported by the owner and confirmed through the public API on 2026-12-21.

**Job 156497992364 `fixed52bw-integrated`.** Every step concluded `success` (times UTC):

| Step | Window |
|---|---|
| Preflight | 02:44:42–02:44:46 |
| Restore Lean/Mathlib | 02:44:46–02:48:00 |
| OAI build | 02:48:01–03:20:13 (32 min) |
| BU closure restore | 03:20:13–03:22:05 |
| Strict build and leanchecker replay of the 115 modules | 03:22:05–05:20:28 (118 min) |
| Evidence upload | 05:20:28–05:20:30 |

The build step's own assertions are the BW markers, the count of 115 `MODULE … PASS` lines, and `BFSS_FIXED52_BW_INTEGRATED_STRICT_PASS`. The step's success means all of them held.

**Receipt artifact.** 17409877169 `bfss-fixed52-bw-receipt-bd69da1b6…-1`: 198,132 bytes, provider digest `sha256:7db5b8025dbe67da90ee083d1963a4e9f1631cb98a0debb5dc149a2e03c00ae9`, expires 2027-03-21.
- Its contents were **not** inspected here: the artifact storage host is not on this session's network allowlist.
- Still to do: compare its `bw-summary.json` `.olean` hashes with the [local full replay receipt](fixed52_bw_local_full_replay_receipt_2026_12_20.json). Do this once the host is allowed or the owner provides the zip.
- This comparison is a determinism cross-check, not a qualification requirement.

## Qualified (Q)

`FCP.BFSSFixed52LiteralBoundary.fixed52_conditional_nonzero_kernel`. For every real `N`, the seven O5 identities at `originalFixed52Seed` (`hmass`, `hy`, `htau`, `hnu`, `ht`, `hb`, `hv`, with that common `N`) imply

> ∃ k ∈ domain(originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData), H₀ k = 0 ∧ (k : physicalSpace) ≠ 0.

Also qualified:
- `literal_margin_seed`, `fixed52_conditional_quarter_energy`, and `literalMass/H/A_eq_lit`;
- the native chain: `native_charge_A`, `native_charge_ibp_s`, `corrS_eq`, `literal_margin`, `native_charge_H`, `gaussian_mass_bridge`;
- BV's `trial_local_margin`.

All of them use only `propext`, `Classical.choice` and `Quot.sound`.

**Trust boundary (unchanged from the contract).** `leanchecker` replays the 115 local modules. The BT/BU `.olean` files come from the custody-checked BU closure 17327040900, and the OAI modules are compiled from source in the run.

## Not qualified

- **The O5 identities.** They remain explicit hypotheses (H). This GREEN is the first-existence milestone *conditional* on exactly those seven polynomial identities.
- **Physical validity.** Nothing here implies physical validity.

**O5 work.** The current route is option (b); see the [singlet reduction analysis](FIXED52_O5_SINGLET_REDUCTION_ANALYSIS_2026_12_20.md).

## Addendum (2026-12-23): artifact read

The owner supplied the ZIP; it is preserved as [bfss-fixed52-bw-receipt-bd69da1b6e01fe180f7f810aaefd73b320cbdc8e-1.zip](fixed52_bw_run_50716249847/bfss-fixed52-bw-receipt-bd69da1b6e01fe180f7f810aaefd73b320cbdc8e-1.zip). Its SHA-256 equals the provider digest. I read all 300 `#print axioms` reports of the 115 modules. Every report lists only `propext`, `Classical.choice`, `Quot.sound` or a subset. All 13 key roots are reported, no log has an error or `sorry`, and every module has a `leanchecker` replay log. The pinned sources equal the blobs at the tested commit and are unchanged today. All 115 `.olean` hashes equal the local full replay, which closes the comparison left open above. Check: [script](../../../maintenance/housekeeping-20261223/checks/axiom_reports_check.py). This replaces the statements above that the artifact was not inspected. Scope and limits are unchanged.
