# G18HBD60 Integrated Join R1 RED — R2 namespace-only repair

Provider timestamps December 5, 2026 UTC; December 4 Pacific. Canonical main baseline 2bf36fab7c311dcc3c8154ca53fbe8fc93be1a5c. R1 RED; R2 CANDIDATE_PENDING_CI. All prior strict qualifications remain unchanged.

## First causal boundary

[Run 47494794496](https://github.com/etblink/math/actions/runs/47494794496), attempt 1, job 145595360637, tested 2bf36fab7c311dcc3c8154ca53fbe8fc93be1a5c. Frozen preflight and all 9,114 dependency jobs succeeded. The pointwise_for_integral checkpoint printed successfully at 07:49:03.077 UTC. The first native error, at 07:49:03.144 UTC, is:

    P3AuxHardyG18HBD60IntegratedJoin.lean:31:39:
    error(lean.unknownIdentifier): Unknown identifier `coreToL2`

The mass_integral_eq checkpoint subsequently printed a type containing a recovery sorry in the norm argument. Native command exited 124 at 07:51:18.880 UTC; no public integrated axiom report, independent consumer skipped. Classification: NAMESPACE_ERROR_THEN_TIMEOUT. This is not clean evidence of a mathematical incompatibility or an intrinsic elaboration bottleneck in the join, because the first error preceded the timeout. Do not qualify the recovered declaration.

## Evidence custody

[Full decoded original job log](G18HBD60_INTEGRATED_JOIN_R1_original_job_145595360637.log), Git blob 5772ec31c944eb301e1212771c9d409fa23ea333. Both original ZIPs downloaded and independently checked for ZIP integrity, exact byte sizes, SHA-256 and tested source/consumer blobs. Final archive records native exit 124. Binary payloads are not committed in this checkpoint; original files remain separately available. Provider expiration January 4, 2027 UTC.

| Provider archive | Bytes | SHA-256 | Computed Git blob (not stored) |
|---|---:|---|---|
| [15922522383 RED](https://github.com/etblink/math/actions/runs/47494794496/artifacts/15922522383) | 17031 | 10fc3861ae3fdf40ea0d1a8b1f118efb8d726498db859b6df885bbe63d4d305c | 13aaec73fabb54dd5e5f44dbe3888fe6e8e7b209 |
| [15923041213 dependencies](https://github.com/etblink/math/actions/runs/47494794496/artifacts/15923041213) | 16013 | 9c167648ee1bfba099aa028d09ef3f7f091d6696fafd15010086401e6f9ac593 | 01f801bca3094e93e32cf9531cf670faf084577a |

## R2 exact bounded repair

The definition is in lean/OAI/MathematicalPhysics/BFSS/Core.lean, line 102, inside OAI.BFSSQuantum.AlgebraData. That namespace was open in the accepted G18HBD36 source and historical Integral R3; it was inadvertently omitted in both Integrated Join R1 source and consumer. Fully qualify all four occurrences of coreToL2 in the new revision (three native, one consumer). Preserve R1 source, consumer and workflow byte-identically. The only other changes to the Lean files are the new revision namespace and consumer import. No new theorem, tactic, coefficient, hypothesis, carrier or mathematical proof-body change is introduced. The strict preflight explicitly reconstructs both R2 files from the frozen R1 blobs by those substitutions and tests equality. Core.lean is pinned.

| Input | Exact Git blob |
|---|---|
| R1 source (frozen) | 34e243430f71f37bcbf98054e5b5ac8f01ff3709 |
| R1 consumer (frozen) | 5ebc13649d8fc6e7b76d0d07c3a67fa21feb9327 |
| R1 workflow (frozen) | 6b0baeee1cbbc04149aa2df175d092b76a82c96a |
| Core.lean | 9882359ced78b0a3bd7e2f057974bd0a031b3e60 |
| R2 source | 9373338cc1c27b19aa9a8609f676b4f07bac1892 |
| R2 independent consumer | fb7c53ff959eb62d1cd6318c5c92b4ed8f6c2763 |
| R2 workflow | b6eea96d7e67cde9394168a86bca2a3d7d24f470 |

Retain the exact three qualified imports, reciprocal norm donor and previous pins, strict warnings, synchronous elaboration, 150-second limits, fresh olean hash and two named axiom reports. No local Lean compilation or dispatch. If R2 again fails after both checkpoints without a namespace or other declaration error, stop this direct composite architecture and isolate the final application boundary with typed named scalar interfaces before any further repair. A GREEN R2 qualifies the conditional integrated diagonal identity and paired specialization only. Mixed Hardy, literal generator premise, graph transfer and fixed trial binding remain open. No change to the physical endpoint or audited lower bound.
