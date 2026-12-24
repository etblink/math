# Assessment of the December 23 housekeeping audit

Mathematics Project Lead, 2026-12-23. Audit: [report](housekeeping-20261223/REPORT.md), [Claim A crosswalk](housekeeping-20261223/CLAIM_A_DONOR_CROSSWALK_2026_12_23.md).
**Accepted and merged.** Labels: Q, L, A, C as on the [current-state page](../CURRENT_STATE.md).

## 1. What I checked before merging

- 118 files; no Lean source, workflow, contract or receipt touched. No token-shaped strings, also inside the log bundles.
- `research/foundations/`: 76 files byte-identical to `986fcbb53`, plus the new index.
- All 224 preserved job logs match their recorded SHA-256.
- `network.mjs check` passes on the merged tree; the finite check of the crosswalk reproduces its output.
- Donor statements read in source: linear-moment compactness (both forms), `originalMasslessFermionField_inner_lower`, `potential_ge`, `slice_kinetic_le`. They say what the crosswalk says.

**Not checked:** the 755-run ledger row by row, or the November manuscript line by line.

## 2. Mathematical findings

**The sharp fermion constant is not needed: agreed (A, now read by two).** On a cell around `n`, `x = u ⊗ n + y` with `y ⊥ n` in colour and `|y| ≤ η|u|`. With `T, V ≥ 0`, `V ≥ V_n`, `T ≥ T_n`, `B` linear and `B(x) ≥ −K|x|`:

    T + V + B(x) ≥ δT + ( (1−δ)√2 (N−2) − (δ + η)K ) |u|.

Every step holds, and `√2 (N−2) ≥ √2` for `N ≥ 3`, so `δ, η` depend on `K` only. The bound `B(y) ≥ −8√2|y|` for rank ≤ 2 is **dropped from the Claim A route**. The price is a smaller `c` and more cells.

**Are the constants uniform in the type? Yes (A). My audit was wrong to say they depend on `λ`.** In the estimate above `λ` enters only through `N ≥ 3`; the cells, their gradients and the outer region do not see it. So Claim A, if proved, holds with one `c` and one `C`
for all types with `λ₂ + λ₃ ≥ 3`. Different types do not mix, because `q` and `∫|x||f|²` are rotation invariant.

With `NonsingletEscape` (**L**, uniform in the type) this would give one positive lower bound for all those sectors together, by contradiction and without a value. **This is conditional on Claim A, which is unproved, and is not a conclusion of the programme.**
It would not be a gap of the Hamiltonian: the singlet and all types with `λ₂ + λ₃ ≤ 2` are untouched. The owner's boundary stands.

**Non-radial cut-offs: a real gap in the plan.** Cells need `J_ij(χf) = χ J_ij f` for `χ` a function of `xᵀx`. The hypothesis `Σ_a (x_ia ∂_ja − x_ja ∂_ia) χ = 0` suffices. It also settles something the route had left vague: if `X` generates `W`, then
`χX` generates `χW` with the same weights. So the cut pieces stay in the class covered by `direction_bound`, and no projection onto a type is needed. **Proved in Lean the same evening (L):** `rotation_cutoff` and `cut_class` in [AngularCutoff](../claim-a-20261223/lean/AngularCutoff.lean).

**The November 23 manuscript** reached the same sectors by Spin(8) branching. It stays **A**, internally reviewed only. I use its idea of finitely many fixed colour directions; the frozen step stays with CLA1.

**Colour-rotation surjectivity** is no longer needed: `direction_bound` (**L**, after the audited commit) covers every colour vector through rotated frames.

**Rediscoveries.** Linear-moment compactness was qualified on November 6. My colour-cell assessment denied that and is corrected. `network.mjs find` is now the first step before new mathematics.

## 3. Decisions on the recommendations

| # | Decision |
|---|---|
| 1 | **Done by the owner on December 23, 222 of 222, see section 4.** This session cannot reach the artifact host. [`download_zips.py`](housekeeping-20261223/tools/download_zips.py) saves and verifies all 222 listed ZIPs (22 MB), including the five with unread axiom reports. The first expires **2026-12-29 00:34 UTC, December 28 at 4:34 pm Pacific**. |
| 2 | Done, section 2. An independent reader is still welcome. |
| 3 | Merged, with the restored folder. |
| 4 | Agreed: side branches are never deleted. **No tags pushed.** The branches already hold the commits, and a tag push can start old workflows found at the tagged commit. |
| 5 | Done: [new handoff](PROJECT_LEAD_HANDOFF_2026_12_23.md); the current-state page is replaced at each session end; `check_navigation.py` runs before each push. |
| 6 | Agreed for new qualifiers, starting with the next gate. |
| 7 | [Ledger](../counterfactual-gut/README.md) restored, since it is negative evidence. The other files stay on their branch. |

**Corrected in place, with the old wording noted or in Git history:** BX contract header, compactness row of the colour-cell assessment, uniformity remark in the zero-mode audit. **Left as they are:** the massless source gate header and the order of the roadmap's December 22 entries.

## 4. Artifact custody (2026-12-23, evening)

**Outcome.** The owner cloned the repository, ran `download_zips.py` with an authenticated GitHub CLI, and reported **222 of 222 saved and verified, no failed downloads**. The script counts a file only if its SHA-256 equals the provider digest in
[ARTIFACTS_TO_DOWNLOAD.tsv](housekeeping-20261223/data/ARTIFACTS_TO_DOWNLOAD.tsv) (SHA-256 of that list: `2f87bf7bc96c0fde1cf4863fa1538dbd2e610374225a4a5fcfedcb289b3ef0c1`). Everything on the list, 22,085,238 bytes, is therefore safe from the
December 28 and later expiries. Custodian: the owner, outside this repository. Files are named `<run>-<artifact>.zip`. This is the owner's report; I have not seen the files.

**Correction: that list was not everything.** It holds ZIPs under 2 MB, from 144 of the 150 runs. I had described the script as saving all the ZIPs at risk. Another **39 larger ZIPs from 26 runs, 6.8 GB**, FIXED52-AJ to BU, still exist only at GitHub:
[LARGE_ARTIFACTS_TO_DOWNLOAD.tsv](housekeeping-20261223/data/LARGE_ARTIFACTS_TO_DOWNLOAD.tsv).

- First expiry **2027-01-09 21:32 UTC**, most by January 17; the two from FIXED52-BU on 2027-03-19.
- By their names they are mostly assembled or compiled donor archives. The job log of each of the 26 runs is in Git, and so are the tested sources. Losing them would cost rebuild time and the original bytes, not the record of what was proved.
- `download_zips.py --large` saves them with the same check. Status: **done**, see the next paragraph.

**Large archives saved (2026-12-24).** The owner ran `download_zips.py --large`: **39 of 39 saved and verified**, no failures (the output was given to me; I have not seen the files). He also saved, with its digest checked, the ZIP of
CSQF2 (run 46094976004, artifact 15243354904, SHA-256 `a9706542a8d35705e8c75174803c65954318908a6cad10b0a640957ff1b1bf8e`). Git held it only on the branch `archive/pre-gc-evidence-20261128`. The owner's folder now holds **262 ZIPs**.

**Second correction: older runs and failed runs (2026-12-24).** The audit's provider data begins on November 27, and both lists cover accepted runs only. GitHub still held 128 ZIPs of runs from November 24 to 26 (UTC). Of these, 91 are in Git, most of them only on
the archive branch, and **37 were nowhere else: 15 accepted runs (twelve MSY gates, UGC0, UGC1, UGC2), 19 failed and 3 other runs**. Later failed or unmatched runs were never listed either.

| List | ZIPs | Size | First expiry | Status |
|---|---|---|---|---|
| [REMAINING](housekeeping-20261223/data/REMAINING_ARTIFACTS_TO_DOWNLOAD.tsv), `--remaining` | 437 | 68 MB | **2026-12-25 04:22 UTC, December 24 at 8:22 pm Pacific** | **done:** 437 of 437 saved and verified, reported by the owner on 2026-12-24, before the first expiry |
| [REMAINING_LARGE](housekeeping-20261223/data/REMAINING_LARGE_ARTIFACTS.tsv), `--remaining-large` | 187 | 10.4 GB | 2027-01-08 21:10 UTC | open, optional: failed runs and unmatched successes, mostly build products by size |

With these the owner's folder holds **699 ZIPs** (222 + 39 + 1 + 437). I have the script's report, not the files.

**Logs saved now.** I fetched the job logs of all 135 runs in these two lists that had none in Git under their run number: 227 of 228 jobs, [index](housekeeping-20261223/job-logs/UNMATCHED_RUN_LOGS.tsv). The one missing is job 144837342943 of the failed run 47272229441, for which GitHub returned
nothing. ZIPs that Git holds only on an archive branch depend on that branch, which must never be deleted.

**Axiom reports: read, all clean (2026-12-23, late).** The audit's finding "five receipts rest on unread axiom reports" is closed. The owner supplied the five ZIPs below; all match the provider digests and are now stored beside their run logs.

| Gate | Modules | Reports read | Key roots | `.olean` hashes equal to local runs |
|---|---|---|---|---|
| FIXED52-BV | 83 | 188 | 17 of 17 | 83 of 83 |
| FIXED52-BW | 115 | 300 | 13 of 13 | 115 of 115 |
| FIXED52-BX | 1 | 5 | 5 of 5 | 1 of 1 |
| FIXED52-BY | 35, plus 309 segments | 51, plus 309 in summary form | 10 of 10 | 344 of 344 |
| W0C2B3 | 3 | 15 | 13 of 13 | 3 of 3 |

Only `propext`, `Classical.choice` and `Quot.sound` occur. No log has an error or `sorry`; every module has a replay log; pinned sources equal the tested commits and today's files. Each record has an addendum. Reproduce with
[`axiom_reports_check.py`](housekeeping-20261223/checks/axiom_reports_check.py) ([output](housekeeping-20261223/checks/axiom_reports_check_output.txt)). **No qualification status or scope changed.** BW is still conditional on O5, BX on its margin.

| Receipt | File | Bytes | SHA-256 |
|---|---|---|---|
| FIXED52-BV | `50566577644-17345556426.zip` | 92,042 | `5925a6898725aace427e45ec381ba4a39b508d40b8a8af04b95c1fc2650beb73` |
| FIXED52-BW | `50716249847-17409877169.zip` | 198,132 | `7db5b8025dbe67da90ee083d1963a4e9f1631cb98a0debb5dc149a2e03c00ae9` |
| FIXED52-BX | `50978201610-17518488460.zip` | 79,648 | `d4a462be175f232e7a03c78d6cbfa551e8fcf08d5704f8e4cfe0c1955af36323` |
| FIXED52-BY | `51232966025-17629089786.zip` | 137,152 | `a8f1aeda8542da3cd81bc9c0b00c0f93002189b3c0992d40df4935f7960b44b6` |
| W0C2B3 | `51220489437-17616853581.zip` | 26,477 | `b30262511428d25795b7fda106efca3eedae2145f5cfa0044ede61aabfaf127e` |
