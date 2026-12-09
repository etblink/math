# FIXED52-AC R1 RED; R2 strict lint repair

[Run 48355544915](https://github.com/etblink/math/actions/runs/48355544915), job 148487638842, exact candidate 8c16fa868aaa7a7591ed5f0feb4b5c58e8656b26. Frozen preflight, 9074 dependency jobs and 15 independent audit donor rebuilds passed. Native exit 1 solely due to line 30 of BFSSFixed52CompactRows.lean: unnecessarySimpa linter requests simp in place of simpa. All four native reports (recursivePopcount_eq, compactSign_eq, compactRow_eq, compact_pilot_controls) contain exactly permitted axioms, no recovery sorryAx. Small and maximal bucket pilots skipped; no timing or full-bucket cancellation result claimed. R1 remains RED.

Raw evidence independently downloaded and verified with Python hashlib and zipfile: published SHA256, CRC, exact tested-sha, native exit 1, all 25 common entries byte-identical. Permanent repository custody pending.

| Artifact | Bytes | SHA256 |
|---|---:|---|
| [RED 16309034953](https://github.com/etblink/math/actions/runs/48355544915/artifacts/16309034953) | 34207 | 6791c98ca07a68246f71e673aa1233cae022a8a028b8aa4fa3ae3f15101e6e03 |
| [Dependencies 16310988504](https://github.com/etblink/math/actions/runs/48355544915/artifacts/16310988504) | 33445 | 912a19603e05a1a11644dcd91f6ce4d7d3e43b480cd4ed7acb2462cd1733aef0 |

## R2

Replace only `simpa only [Fin.val_castSucc, Fin.val_last, ih]` with `simp only [Fin.val_castSucc, Fin.val_last, ih]`. Native bridge blob 3e4ded7640cafc122ffd7d7a3186c33cd9f697c0, commit 7121f8e6ddcc6ecac70bf77ece47f218cf7296fd. Preserve all other source bytes, theorem statements, pilot data and independent consumers. Strict warnings-as-errors and 150-second individual invocation limits remain unchanged. No local Lean execution; strict CI pending. If either compact evaluation exceeds limits, preserve diagnostic and split exact computation or use qualified AA/AB literal method. Nine distinct active buckets qualified cumulatively; no further bucket promoted by R1. Full eight-plane cancellation, exponential fixedness and physical existence remain open. ABC-INTAKE-01 remains deferred.
