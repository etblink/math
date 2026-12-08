# FIXED52-S R1 RED; R2 explicit conditional repair

[Run 48137950977](https://github.com/etblink/math/actions/runs/48137950977), job 147731444318, exact candidate d82a06ef145387798f92b8fac8121963447353e8. Frozen preflight, 9,056 dependency jobs and eight independent donor rebuilds passed. Four native roots (rowPredecessor_destination, rowDestination_predecessor, rowDestination_eq_iff, globalizeRecord_key) report only permitted axioms. Native exit 1; independent consumer skipped. Two primary errors, lines 88 and 148: dependent rewrite motive is ill typed when rewriting an if predicate using the destination/predecessor equivalence or the global key equivalence, because its Decidable instance depends on the original predicate. Five affected native root reports contain recovery sorryAx. No timeout or counterexample. Same failure class as the earlier FIXED52-L conditional rewrite.

Both raw ZIPs independently downloaded, rehashed using Python hashlib, CRC tested, tested-sha exact, all 18 shared entries byte-identical. Permanent repository custody pending.

| Artifact | Bytes | SHA256 |
|---|---:|---|
| [RED 16205065990](https://github.com/etblink/math/actions/runs/48137950977/artifacts/16205065990) | 26592 | e73eb3e9c312fa10d2a591ce66e77c7e93b14cf342f4b1175366bc5da8fe5386 |
| [Dependencies 16204337042](https://github.com/etblink/math/actions/runs/48137950977/artifacts/16204337042) | 24749 | 30abf52447e52e566231311ccbf90d0012c62ba06a7aa941172342072e3ab1e7 |

## R2

In forwardRecordRow_weight, split on predecessor equality and obtain the destination equality or inequality through rowDestination_eq_iff, then eliminate both conditionals using their actual propositions. In occupationRecordSeed_globalize, split on block equality and suffix equality, transport these cases through globalizeRecord_eq_iff, and eliminate each conditional with ite_eq_left or ite_eq_right. No proposition rewriting through dependent instances, changed arithmetic, modified definitions, altered theorem statements or changed budgets. Native blob e4b8fcbff3c085854b4e78cb24328a74795f148d; independent consumer 63e760fcba138d016eb0e4cf87ecc0eccf49bc0b unchanged. No local Lean executable; strict CI pending. R all-block certificate remains qualified; efficient forward aggregation and cancellation, exponential fixedness and physical existence remain open.
