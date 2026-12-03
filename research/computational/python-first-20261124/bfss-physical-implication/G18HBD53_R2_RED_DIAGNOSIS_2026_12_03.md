# G18HBD53 R2 red diagnosis

December 3, 2026 Pacific. [Run #47209113771](https://github.com/etblink/math/actions/runs/47209113771), attempt 1, tested `2fd3b581551408f71cafeb6ba2e9ece723095b5b` on `etblink/math:main`. [Job 144621432166](https://github.com/etblink/math/actions/runs/47209113771/job/144621432166) passed frozen preflight and completed 9,262 dependency jobs. The native compile exited 1 and the independent consumer was skipped.

The diagonal Hamiltonian identity again reported the expected three axioms. The sole native error was a deterministic heartbeat timeout at `isDefEq` on line 66, while `rfl` tried to equate the original physical core graph with the explicitly named concrete range. The reported `sorryAx` follows from the failed proof. R3 uses the existing graph equality for arbitrary algebra and gauge data. It selects a nearby point directly from the original physical core graph set, then recovers its invariant-core seed.

| Evidence | Verified provider receipt |
| --- | --- |
| [Original RED archive](run-evidence/G18HBD53_R2_RED_47209113771.zip) | Artifact 15777876889, 35,616 bytes, 11 entries. SHA-256 `dc64d9ebbfb2ca0a0167c5acb9f81326cdd5c072833b0be46d7fdded35865fee` |
| [Original dependency checkpoint](run-evidence/G18HBD53_R2_DEPENDENCIES_47209113771.zip) | Artifact 15777799074, 34,761 bytes, 9 entries. SHA-256 `61cc7306fdfc977ed652b0de0b29aff32d84219b34fba0889c20eb867b18db1a` |
| [Decoded original job log](G18HBD53_R2_original_job_144621432166.log) | Git blob `17baf2910a224de55c9fd6dee0dd84b7992477e2` |

Both archives match the provider digests and sizes, pass ZIP integrity checks, and contain the same tested SHA and blob manifest.
