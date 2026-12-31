# FIXED52: directional integration and the final consumer

2026-12-30 Pacific. Project Lead. Baseline `43218d24ccd5cbc729a38ed02c88444aaaf955f4`; Assistant delivery `1e4a1045ee4e78e8b48634c9f9d5dca688a8fd17`. Evidence L for the delivered proofs and A+C for the Lead's statement/receipt audit and scalar arithmetic. No new Q, no zero-mode theorem, no workflow.

## 1. Directional delivery

[Assistant report](../zero-modes-claude-directional-20261230/DIRECTIONAL_SOURCES_2026_12_30.md) and its [receipt](../zero-modes-claude-directional-20261230/LOCAL_RECEIPT_2026_12_30.json). The branch adds 52 paths in one directory only. The common ancestor is `311e2f5ecc1676b0a037dcc2af6559e3a76a19eb`. The canonical angular checkpoint remains intact. All 41 source SHA-256 digests match the committed source, the receipt has 41 zero checker returns, standard axioms throughout, and 17 altered statements/data files rejected (four weak form-mismatch controls, as the report says; no timeout recorded). 934 donors were reused; two generated modules remain archive-dependent. This is a receipt/source audit, NOT a new independent Lean replay. [Audit JSON](directional_integration_audit.json).

The global O5 premises `FCP.DirTables.O5_nu_all`, `O5_t_all`, `O5_v_all` and `FCP.BetaRight.O5_beta_right_one` bind with N = 1 to the unchanged consumer. `FCP.ConsumerLeft.commonS_of_tau` and `corr_of_beta` identify exactly the two still-open families. 1,568/1,792 ordered premises (87.5% by count, not cost); 224 open, 112 each in tau and beta. Five of seven families complete. A+C reconstruction of all frozen rows is already preserved.

## 2. No new spectral or Hardy step is needed for the primary existence route

The decisive existing theorem is [BW](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BW_INTEGRATED_GREEN_2026_12_21.md), `FCP.BFSSFixed52LiteralBoundary.fixed52_conditional_nonzero_kernel`, tested at `bd69da1b6e01fe180f7f810aaefd73b320cbdc8e`. Its only premises are seven O5 universal identities for the original seed with one N. The exact conclusion is existence of a member k of the domain of the original minimal physical normalized Hamiltonian (pairedAlgebraData, pairedGaugeData), with H₀ k = 0 and its value in physicalSpace nonzero.

Read the statements of [LiteralBoundary](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52LiteralBoundary.lean), [NativeLiteralMargin](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52NativeLiteralMargin.lean), [TrialMargin](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52TrialMargin.lean), and [AuxMarginEndpoint](../computational/python-first-20261124/bfss-physical-implication/local-exact/candidates/BFSSFixed52AuxMarginEndpoint.lean). All four current blobs equal the respective BW/BX tested source blobs; pinned in the audit JSON. Also read `ConsumerBridge.lean` (`secs` abbreviates the original TrialRows.sections), `MixedRecords.lean`, `ConsumerNTV.lean`, `ConsumerLeft.lean`, `BetaRight.lean`, `NativeABridge.lean` and `SharpFixed52.lean`. The newest five family proofs visibly match BW's premises at N=1, including the factors 2 and sqrt(2); this is a statement comparison, not a kernel composition.

`literal_margin_seed` already proves the strict quarter-margin from those seven premises. `litMass_eq`, `litH_eq`, `litA_eq` reduce the literal integrals to the same common-scale quantities. `trial_local_margin` proves the strict inequality without a new numerical certificate. Once the tau/beta proofs exist, bind all seven directly to BW, with the declared seed, N=1, no further free hypotheses. Prefer that qualified endpoint over adding the sharper but still local Hardy donor closure to the first unconditional consumer. Keep the sharper route as a robustness cross-check. The BX alternative (`66 literalA < 25 literalMass`) removes H but adds a separate margin assembly; it is not necessary to finish BW.

## 3. Scalar arithmetic cross-check (C)

[Script](check_bw_margin.py) reads the byte-pinned BW TrialMargin source, checks the 1,9,13 rational chunk sums and verifies signs and intervals using Python Fraction. This is NOT another source-to-trial certificate. [Output](check_bw_margin.json). Results for the frozen totals:
- A/M = 0.3744878271; H/M = 0.0418339193 (rounded).
- (A+H/16)/M = 0.3771024471.
- 1 − (66/25)(A+H/16)/M = 0.0044495397.
- 1 − (66/25)A/M = 0.0113521364.
- 1 − (23/10)A/M = 0.1386779976.

Wrong regulator power and 2% auxiliary increase fail the BW strict inequality. These are rational slack values, not unconditional overlap claims. Reproduction from root: `python research/zero-modes-20261223/check_bw_margin.py`. Source SHA-1 checked as a Git blob. No Lean executed by the Lead; the existing BW receipt is the theorem evidence.

## 4. Next native task (Assistant)

Start at integrated main including this record. Use [angular blocks](FIXED52_ANGULAR_BLOCKS_2026_12_30.md), `triangle-angular-20261230/pair_pilot.py`, and the directional array engine. First bind one rectangular spare-row transition at (1,2,3), occupations k=2 and k=3, including both incoming terms, with exact signed tensor phases and interference. Compare row-1 color-0 rotation and B pairings to the stored pilot. Benchmark one large block; record time/own memory and controls (omit one incoming level, wrong phase/sign). Use general-space lemmas before concrete binding. Avoid expanding the full 2^24 carrier.

Then select the cheaper verified path: shared core Gram/derivative pairings and full section assembly, or the 50-input divergence/section reduction if it demonstrably reduces native work. Use `gn_Co`, `gt_Co`, earlier parity and Ward proofs; no reproof of mass/y/nu/t/v. Tau symmetry and beta's orientation and factor 2 must be preserved. Prove universal `O5_tau_all`, `O5_beta_all` (same original N=1), in exactly the form used by `ConsumerLeft` and BW; pointwise finite samples alone are insufficient. Use an exact reconstruction theorem, not extrapolation.

At completion attempt the short unconditional wrapper applying BW `fixed52_conditional_nonzero_kernel 1` to all seven proofs. Strict local compile, stock leanchecker, print axioms for the root, retain exact source and proof dependencies, and report any failure to compose separately from successful family results. No new gate, no CI dispatch, no Q claim. Keep expensive operations bounded, checkpoint reproducibly, use the existing archive digest and expiration (2027-03-19). If the wrapper imports extra BW donors, build/reuse their pinned closure, not a changed Hamiltonian.

**Working rule:** decompose the mathematics before raising resource limits. Apply it to actual bottlenecks, including kernel elaboration; prefer explicit parameters and small generic lemmas. Retain the failed attempts.
