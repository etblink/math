# FIXED52-P R1 general decoder roots PASS; strict RED; R2 kernel ordering pilot

December 8, 2026 Pacific. [Run 48013221758](https://github.com/etblink/math/actions/runs/48013221758), [job 147295938754](https://github.com/etblink/math/actions/runs/48013221758/job/147295938754), candidate 27be67220a5476669fd32ad107b07661df18fe02. Frozen preflight, 9,054 dependency jobs and all six rebuilt independent donors passed. Native roots lookupBlock_eq_recordSum, orderedBlock_pairwise, seedCoefficient_eq_recordSeed report exactly propext, Classical.choice, Quot.sound. Native exit 1: fixedSeed_block41_order at line 107 hits deterministic whnf timeout at 200000 heartbeats, recovery sorryAx appears only in this root. Independent consumer skipped. No counterexample established.

Both raw ZIPs independently downloaded, Python hashlib rehashed, CRC checked, tested-sha matched exactly; all 16 shared members byte-identical. Permanent repository custody pending.

| Artifact | Bytes | SHA256 |
|---|---:|---|
| [RED 16148110051](https://github.com/etblink/math/actions/runs/48013221758/artifacts/16148110051) | 24395 | 82ca16bd7b14d0b847f5b06b256fe701ac1a4b8fb5aa62cc3900487c43acdc48 |
| [Dependencies 16147487914](https://github.com/etblink/math/actions/runs/48013221758/artifacts/16147487914) | 23514 | 3bdfdc8185009c5335722a2da32be4d228d0056ae05bf0e849e750b630c668dd |

## R2
Replace only the maximal-block pilot's decide tactic with decide +kernel. The pinned [Lean v4.34.1 implementation](https://github.com/leanprover/lean4/blob/v4.34.1/src/Lean/Elab/Tactic/Decide.lean) confirms doElab first weak-head-normalizes the decidable instance and then the kernel recomputes it; doKernel instead checks the decidable proof as an auxiliary kernel lemma, without the preliminary elaborator reduction. No external evaluator trust, native decision axiom, heartbeat increase, wall-time extension, changed theorem statement, frozen decoder modification or changed audit. Same full block 41 (130 records), no reduced target. Native blob dc6ebf33e0f0ce1871aa30ae26215cd23becb039; audit 1c4483912486a7ebbef5fea2f689bb3666b21130 unchanged. If kernel evaluation remains too costly, split the concrete certificate into aligned six-character record chunks and prove adjacent boundary inequalities plus coverage. No local Lean executable; strict qualification pending. All-block ordering, forward sparse aggregation, cancellation and original exponential seed invariance remain open.
