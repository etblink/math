# FIXED52-Q R1 RED; Q R2 aligned chunk repair

[Run 48021693399](https://github.com/etblink/math/actions/runs/48021693399), job 147324091981, exact candidate 0eecdae4b4efad12069208e9b345232ea972b0fd. Frozen preflight, 9,055 dependency jobs and seven rebuilt independent audit donors passed. Native soundness failed at Bool.and_eq_true.mp (the lemma is an equality, not an iff; pinned Lean exposes Bool.and_eq_true_iff); recursive termination hint and recovery axiom reports cascaded. The native wall-time limit expired while checking the full-block Boolean pilot; native exit 124, independent consumer skipped. This disproves the operational expectation that the original monolithic Boolean formulation would be efficient enough within the existing budget; it does not disprove block ordering.

Both raw ZIPs independently downloaded and verified with Python hashlib and zipfile: SHA256, CRC, exact tested-sha, all 17 shared members byte-identical. Permanent repository custody pending.

| Artifact | Bytes | SHA256 |
|---|---:|---|
| [RED 16151542213](https://github.com/etblink/math/actions/runs/48021693399/artifacts/16151542213) | 25103 | 48554b53437282c004992834d230d20473a83eb0dbd58d5b5a4431f601a69658 |
| [Dependencies 16150328977](https://github.com/etblink/math/actions/runs/48021693399/artifacts/16150328977) | 24339 | e9bb6acb340d000d153f263f3c17b2b2a7242140fb5b4cd224d86daa525da3ae |

## R2

Use Bool.and_eq_true_iff.mp (verified in pinned Lean v4.34.1 Init/Data/Bool.lean). Introduce checkBlockTo prev last, with a checked final shifted index, and prove checkBlockTo_append: a successful complete chunk transports the original Boolean checker to the given boundary for an arbitrary suffix. Incomplete tails rejected. Partition the exact 780-character block 41 into thirteen 60-character chunks, each ten complete records. Each has its own kernel-checked Boolean certificate and links its final shifted key to the next initial key. Separately kernel-check exact equality of the reconstructed string to the frozen seedBlocks[41] value; String.toList_append and boundary transport establish the original fixedSeed_block41_check statement. No reliance on the external chunk generation for correctness. Retain original negative controls and audit. Native blob 6d7f79ca4121879c48751c75d6105521cfe570d9; independent audit de17f2828f8a8b7290e663fa2b2e70bc7105e62a unchanged. No heartbeat or per-native wall-time increase; no qualified source changed. Full-block ordering from P R2 remains qualified. Q R2 is uncompiled locally; CI pending. If text-equality or compositional proof still hits resource limits, isolate these from the chunk computation before scaling.

ABC-INTAKE-01 remains deferred until seed annihilation and exponential fixedness.
