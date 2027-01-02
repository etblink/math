# Recovery layer validation — 2027-01-02

Baseline `eb31f85448f5cd25db6200228e52870111ad16cc`; candidate `9c5e5c76e892e1e13f6235108f27805c51380638`; loader integration `75cceb4533cb8cdf4baa4bdf842939ec64f2c6d4`.

Executed the literal pure `network` and `suite` functions extracted from the baseline network.mjs in a JavaScript isolate with connector-fetched original four historical inputs and three network layers. Merged recovery using existing merge semantics, preserving v7 frontier metadata. All 10 candidate blob pins independently matched baseline fetches; no pin conflicts.

| Metric | Before | After |
|---|---:|---:|
| Records | 464 | 480 |
| Editorial dependencies | 801 | 801 |
| Typed relations | 88 | 105 |
| Lookup keys | 6732 | 6788 |

All existing lookup associations, literal records, and prerequisite closures preserved; all candidate aliases and relations retrievable. Historical suite passed. Three additional malformed graph mutations rejected: duplicate ID, dangling relation, missing receipt pin. Initial full frontier object equality failed because detail objects expose new related edges; frontier metadata equality passed on follow-up, as did original record and closure equality. No qualification promotions.

Loader now snapshots recovery, merges it after v7 with the v7 frontier, and checks original record/closure and lookup preservation plus candidate aliases. Native Node checkout wrapper (`node research/maintenance/rska-pilot/network.mjs check`) has NOT been run; no CI or Lean replay. Pure engine validation is not native checkout validation. Existing report metadata still describes v7 baseline; recovery baseline is separately recorded here. Historical frontier is not a current mathematics status assessment. Semantic deduplication and wider recovery remain incomplete. No main changes.
