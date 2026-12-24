# Housekeeping audit, December 23, 2026

For the Mathematics Project Lead. Audited commit `f0c341a2682f5d9784f10e8c6e14e7a6826fd451` (`main`). Branch `housekeeping/research-audit-20261223`, not merged.
No Lean source, workflow, contract, receipt or qualification status was changed. No workflow was dispatched. CLA1 (run 51503355189) was not opened or assessed. Data and tools: [README](README.md).

## Answer

**Can a newcomer efficiently reconstruct what we know?** The evidence allowed it, but the entry path did not. Provenance is very good: every accepted run ties to an exact commit, and wherever
the audit could match its sources they are unchanged, apart from two harmless diagnostics. Finding things was poor: the prescribed reading was about 200 KB, two front pages described the frontier of December 19, and the network described that of December 11. As a result
known results were derived again, and an earlier route to Claim A went unseen.

This branch gives a one-page entry, a current network and a searchable index of declarations. No cold reader has tested them.

## Findings that matter for current research

1. **Claim A was reached independently on November 23, and `main` never received it.** The manuscript was on an unmerged branch. Its sectors are exactly `λ₂ + λ₃ ≥ 3`. It is analytical and
   internally reviewed only. [Crosswalk](CLAIM_A_DONOR_CROSSWALK_2026_12_23.md), sections 1 and 5.
2. **Qualified donors that Claim A's route note does not cite:** surjectivity of SU(2) onto colour rotations (43782546758), `potential_ge` (51435670941), a fermion growth bound (43174015946), and the November compactness
   lemmas. Section 2.
3. **The sharp rank-two fermion constant may be unnecessary** for Claim A with some positive constant (analytical, mine, unreviewed). Section 3.
4. **`rotation_realCutoff` handles radial cut-offs only.** Cells need the non-radial version. Section 2.
5. **Question for you:** are Claim A's constants uniform in the rotation type? The zero-mode audit says no; the manuscript and my reading suggest yes. Section 4. No gap conclusion is drawn.
6. **CELL1's linear-moment compactness was already qualified** on November 6 (42318037096, 42320696105) and used by GM5E5. The colour-cell assessment says only the quadratic case was. CELL1's general confining weight is new.
   The Project Lead had already noted a second rediscovery: the rotation operator was in our September 24 preprint.

## Qualification provenance

| Check | Result |
|---|---|
| Accepted runs matched to a record | 755 |
| Provider head SHA appears in the run's own evidence | 755 of 755 |
| Axiom reports re-read from logs and kept ZIPs | 282,022 reports in 744 runs. Only `propext`, `Classical.choice`, `Quot.sound`, except two diagnostic runs whose records already say RED (43554665838, 43556707461) |
| Tested sources against today's bytes | 734 runs matched to Lean sources by name; 732 unchanged. The other two are diagnostics that named a draft later replaced by its GREEN revision (G12 D0, G15 D0) |
| Not matched to sources by the tool | 21: 15 FPQ gates, which the network pins separately, and 6 that are not theorem gates |
| Records naming no source blob | 241. The binding is recoverable from the workflow at the tested commit, and is now recorded |
| Status labels | No analytical, local or RED result found presented as Q |

**Five receipts rest on unread axiom reports:** FIXED52-BV, BW, BX, BY and W0C2B3. Their logs show only that the qualifier passed; the per-root reports are in artifacts that nobody has opened. The receipts mostly say so. The ZIPs
expire from 2027-03-20.

**Eighteen accepted runs were tested on commits outside `main`'s history** (17 Incidence, 1 Spin(9) outline). They are reachable only through side branches, listed in [SIDE_BRANCHES.json](data/SIDE_BRANCHES.json).

**Evidence custody.** The original ZIPs of 150 accepted runs exist only at GitHub; 15 expire on **December 29**, the rest from December 30. Their job logs are all in Git now: 88 accepted and 136 failed-run logs had no other copy and are stored here
with checksums. This session's network settings block the artifact host, so I could not save the ZIPs. The small ones are [listed with links](data/ARTIFACTS_TO_DOWNLOAD.tsv).

## Stale, redundant or contradictory records

| Record | Problem | Action |
|---|---|---|
| Root README, research README | Margin called the last premise; FIXED52-BW reduced it to seven identities | Fixed |
| Network V6 frontier | Eight obligations closed December 15 to 21 still shown as next | V7 added |
| Atlas O-02 (fermion growth) | Open, though P2-C2 proved a non-sharp form on November 12 | Linked in V7 |
| Atlas O-04 | The same estimate as Claim A, unlinked | Linked in V7 |
| Roadmap: range duality row, item 3 | Said G18HBD68E awaits inputs; V7 to do | Fixed |
| Roadmap: December 22 entries follow December 23 | Order | Left to you |
| [Colour-cell assessment](../../colour-cell-20261223/COLOUR_CELL_ASSESSMENT_2026_12_23.md), compactness row | Finding 6 | Left to you |
| [BX contract](../../computational/python-first-20261124/bfss-physical-implication/FIXED52_BX_AUX_ENDPOINT_CONTRACT_2026_12_21.md) | Says not dispatched; BX is GREEN | Left to you |
| [Massless source gate](../../../contributions/bfss-kotler/BFSS_SPECTRAL_MASSLESS_SOURCE_FORMAL_GATE_2026_11_06.md) | Header says pending; its own acceptance is lower down | Left unchanged |
| Operating procedure, section 4; handoff, section 2 | Workflow counts are out of date: 196 dispatch-only, 26 with push as well, 1 push-only that cannot be dispatched | Reported here |
| December 19 handoff | 82 KB, 55 sections, used as a running log | Recommendation 5 |
| 174 theorem statements in more than one file | Mostly superseded candidates, kept as negative evidence | None. Do not delete |

## Work that exists only off `main`

- **Evidence-led unification**, 76 files: restored byte for byte in [research/foundations](../../foundations/README.md), with an index.
- **Hopfion counterfactuals**, 176 files, branch `research/bfss-hopfion-gut-counterfactuals-20261121`: not restored. The sources of 14 of its 22 GREEN gates are on `main` and were built
  together in run 45059474635. The other eight (ADJ-A0 to A2d, D1S0, D1S3) are not there;
  the ADJ chain re-proves an upstream theorem. Its `COUNTERFACTUAL_LEDGER.md` holds rejected Hopf and GUT claims that `main` lacks.
- **Eleven other branches** hold workflows, superseded drafts or community notes. One holds the full diagnosis of a RED (43791435059) that `main` records in a single line.

## Underused qualified results

Of 1,718 downstream modules, 178 are imported by no other proof. Most are goals or superseded candidates. Those worth attention: colour-rotation surjectivity (`IBIG0CSO3Hom`); the compact source Spin(9) group with its axis stabiliser covering SO(8)
(42452043377), useful if types must be named; and the tight-sequence existence criterion GM5E6 (45191316189), an alternative endpoint if a trial sequence is ever preferred to O5.

## Context loading, measured against ICM

ICM asks for a small always-loaded layer, a routing layer, and reference material loaded on demand, with one home per fact.

| | Before | Now |
|---|---|---|
| Prescribed reading before work | six files, 199 KB, roughly 50,000 tokens | `AGENTS.md` and [current state](../../CURRENT_STATE.md), 16 KB, roughly 4,000 |
| Finding a result by part of its name | not possible; the network held 19% of audited declarations by exact name | `network.mjs find`, 8,907 declarations |
| Noticing that a page is stale | by reading | [`check_navigation.py`](tools/check_navigation.py) |

I did not renumber or move folders. ICM's staged layout suits repeated workflows, and thousands of pinned paths here would break.

## Recommendations, in order

1. **Before December 29:** download the 15 ZIPs at the top of the list, then the five that hold unread axiom reports.
2. Read crosswalk sections 2 to 4 before designing the Claim A cells. Have someone independent check section 3.
3. Decide whether to merge this branch. The restored folder is a separate commit and can be dropped.
4. Never delete the side branches that hold the 18 tested commits. A tag on each tip would be safer.
5. Start a new dated handoff, and replace the current-state page in place at each session end. Run `check_navigation.py` before pushing.
6. Make qualifiers print axiom reports to the job log, so that a receipt does not depend on an expiring artifact.
7. Choose whether to restore the counterfactual ledger.

## Limits

- Logs and hashes were re-read. No proof was replayed and no Lean was compiled.
- Matching is heuristic. 258 successful runs have no matched acceptance record: 223 are cited in memos, 35 nowhere. They form a [review queue](data/SUCCESS_RUNS_WITHOUT_ACCEPTANCE_RECORD.json), not findings.
- I checked theorem scopes closely for the Claim A donors and gates after FIXED52-AR, not for all 755.
- FIXED52-BU's closure and other large donor archives expire in January and March; I did not test any restoration.
- `check_navigation.py` currently reports one error, the BX contract header, on purpose.
