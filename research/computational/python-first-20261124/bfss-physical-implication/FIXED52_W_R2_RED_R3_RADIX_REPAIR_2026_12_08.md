# FIXED52-W R2 RED; R3 structural radix evaluator repair

[Run 48227654041](https://github.com/etblink/math/actions/runs/48227654041), job 148043304573, exact candidate a0ea2dda8e95549d938c4666ba0ec55fb3917925. Frozen preflight, 9,060 dependency jobs and twelve independent donor rebuilds passed. All eleven mathematical roots reported only permitted axioms: seven partition roots, zeroRuns_sound, keyedSum_perm, sortedZero_sound, bucketSortedZero_sound. Two computational roots failed at lines 228 and 255: decide +kernel cannot reduce sortedZero on concrete lists. Both report recovery sorryAx; independent consumer skipped. Native exit 1, not timeout. Pinned Lean v4.34.1 Init/Data/List/Sort/Basic.lean implements mergeSort with well-founded recursion and a runtime replacement. Kernel reduction obstruction is consistent with that implementation; no computed false proposition or cancellation counterexample was reported.

Both raw ZIPs independently downloaded, Python hashlib rehashed, CRC tested, tested-sha exact, all 22 common entries byte-identical. Permanent repository custody pending.

| Artifact | Bytes | SHA256 |
|---|---:|---|
| [RED 16250170109](https://github.com/etblink/math/actions/runs/48227654041/artifacts/16250170109) | 28581 | 91dd2e56c806f8b6e90e66b1897aec10351c85666a97b2a6d7d4af81f14e8c39 |
| [Dependencies 16249298757](https://github.com/etblink/math/actions/runs/48227654041/artifacts/16249298757) | 27477 | e5503df6664898d9d85ceee0221fa631ddee7bd72db8154115d9b2230797ad4f |

## R3

Replace mergeSort inside sortedZero with a descending high-bit-first radix partition, structurally recursive on depth, terminating immediately on empty branches. Prove radixRecords_perm by depth induction using pinned List.filter_append_perm and List.Perm.append. The two complementary filters preserve all multiplicities for arbitrary keys; the sorted-run soundness argument needs only permutation, not a sortedness premise. On 24-bit occupation keys the intended partition groups identical keys. Retain the existing five controls and unchanged zeroRuns, keyedSum_perm, sortedZero_sound statement, original bucket correspondence and two independent consumers. Fourteen native roots and two independent roots. Native blob 5a5d510601f2ff99cd6fc79db37cb9712e4dc6f2; audit 5ff53d9ff59e1a97e2d8e532932a682df1334f1b unchanged. Full bucket computation remains a separate obligation and no speedup is claimed without CI measurement. No local Lean compile, strict CI pending. No changed prior qualified sources or computational limits. Permanent evidence custody, full eight-plane cancellation and exponential invariance remain open. ABC-INTAKE-01 stays deferred.
