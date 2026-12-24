# Qualification ledger and audit data

Generated on 2026-12-23 against `f0c341a2682f5d9784f10e8c6e14e7a6826fd451`. Descriptive only: nothing here assigns, promotes or withdraws a status. Findings are in the [report](REPORT.md).

| File | Question it answers |
|---|---|
| [QUALIFIED_DECLARATION_INDEX.tsv](data/QUALIFIED_DECLARATION_INDEX.tsv) | Has this already been proved, and in which run first? (8,907 declarations, 8,396 of them from runs with a matched acceptance record; search with `network.mjs find`) |
| [QUALIFICATION_LEDGER.json](data/QUALIFICATION_LEDGER.json) | Which record accepts run X, at which commit, naming which blobs? |
| [SOURCE_BINDINGS.json](data/SOURCE_BINDINGS.json) | Which sources did the workflow test, and are they still the same bytes? |
| [LOG_AUDIT.json](data/LOG_AUDIT.json) | What did CI print: axiom reports, commit, sentinels, and the SHA-256 of each job log? |
| [ARTIFACTS_TO_DOWNLOAD.tsv](data/ARTIFACTS_TO_DOWNLOAD.tsv) | Which small original ZIPs exist only at the provider, by expiry date, with links? |
| [LARGE_ARTIFACTS_TO_DOWNLOAD.tsv](data/LARGE_ARTIFACTS_TO_DOWNLOAD.tsv) | Which larger original ZIPs exist only at the provider? Added after the audit. |
| [axiom_reports_check.py](checks/axiom_reports_check.py) | What do the axiom reports of FIXED52-BV to BY and W0C2B3 say? Added after the audit. |
| [REMAINING_ARTIFACTS_TO_DOWNLOAD.tsv](data/REMAINING_ARTIFACTS_TO_DOWNLOAD.tsv), [REMAINING_LARGE_ARTIFACTS.tsv](data/REMAINING_LARGE_ARTIFACTS.tsv) | What else exists only at the provider, failed runs included? Added after the audit. |
| [ARTIFACT_CUSTODY.json](data/ARTIFACT_CUSTODY.json) | Where does the original ZIP survive, and when does the provider copy expire? |
| [SUCCESS_RUNS_WITHOUT_ACCEPTANCE_RECORD.json](data/SUCCESS_RUNS_WITHOUT_ACCEPTANCE_RECORD.json) | Which successes have no acceptance record of their own? A review queue |
| [REUSE_GRAPH.json](data/REUSE_GRAPH.json), [DUPLICATE_STATEMENTS.json](data/DUPLICATE_STATEMENTS.json) | Which modules does no proof import? Which statements appear twice? |
| [SIDE_BRANCHES.json](data/SIDE_BRANCHES.json) | What exists only off `main`? |
| [job-logs/](job-logs/) | 88 logs of accepted runs and 136 of failed runs with no other copy in Git, each with a SHA-256 row |
| [CLAIM_A_DONOR_CROSSWALK](CLAIM_A_DONOR_CROSSWALK_2026_12_23.md) | Donors for Claim A's open rows |

## Refresh

Needs history, all remote branches and `gh` read access. Every step is read-only toward GitHub. Run from the repository root with `H=research/maintenance/housekeeping-20261223`:

```sh
git fetch origin '+refs/heads/*:refs/remotes/origin/*'
python3 $H/tools/collect_provider.py 2026-11-27 $H/data
python3 $H/tools/build_ledger.py COMMIT $H/data && python3 $H/tools/bind_sources.py $H/data
python3 $H/tools/artifact_custody.py $H/data
python3 $H/tools/fetch_logs.py $H/data /tmp/logs && python3 $H/tools/audit_logs.py $H/data /tmp/logs
python3 $H/tools/reuse_graph.py COMMIT $H/data && python3 $H/tools/side_branches.py COMMIT $H/data
python3 $H/tools/build_network_v7.py $H/data      # after adding the new gate to its table
node research/maintenance/rska-pilot/network.mjs check && python3 $H/tools/check_navigation.py
```

**Known limits of the matching.** Receipts are found by file name and header. Source names are matched textually. Provider data starts on 2026-11-27; earlier runs come from the November 28 catalogue, which has no artifact data.
