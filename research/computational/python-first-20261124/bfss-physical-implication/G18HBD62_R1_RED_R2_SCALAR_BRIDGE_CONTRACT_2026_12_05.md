# G18HBD62 R1 RED diagnosis — R2 bounded scalar bridge repair

December 5, 2026 Pacific. R1 [run 47531493551](https://github.com/etblink/math/actions/runs/47531493551), job 145709475578, exact candidate 772085abbe14aabb48d4807889a3640a65601bc4. RED, native exit 1; independent consumer skipped. Frozen preflight, pinned dependencies and evidence upload succeeded. Three native roots (spatialRotation_hasDerivAt_zero, spinRotation_hasDerivAt_zero, orbitalCoordinate_hasDerivAt_zero) reported only propext, Classical.choice and Quot.sound; the failed fourth root reported sorryAx. The module is NOT qualified.

First causal failure, line 79: generic RCLike real scalar simplification did not reconcile the original CLM scalar actions in the exponential curve. The original red source and workflow remain accessible at the tested commit. No timeout or mathematical counterexample.

R2: use the already available exact originalFockOperator_real_smul_eq_complex_smul declaration from S1V52L9E5B0 (also used in G18HBD24). Transport through exp by congrArg, then funext and rewrite the entire real-angle curve. No change to theorem statement, other native proofs, independent consumer, dependencies, toolchain or resource limits. Pin the exact bridge blob as well. R2 remains CANDIDATE_PENDING_CI; no local Lean execution.

## Evidence

- [Original decoded job log](G18HBD62_R1_original_job_145709475578.log), Git blob 3a78a1fdccc213c81269a5a6487f5d2a109ec86b.
- [R1 failure artifact](https://github.com/etblink/math/actions/runs/47531493551/artifacts/15939501588), 49332 bytes, provider SHA-256 3037587eb46a3a21e9dd2d919ad5b994a66465e34eb43cddf2fb8f039319b2fa.
- [R1 dependencies](https://github.com/etblink/math/actions/runs/47531493551/artifacts/15938419410), 48471 bytes, provider SHA-256 268c26cbbd4e8aed6802d4276fb7321bf01d0c1769798d389608486d738db0db.
- Provider metadata checked; binary archives not independently downloaded or CRC-checked here.

## R2 exact candidate pins

| Input | Blob |
|---|---|
| Native | c063fa2ee4ad2129eccf663b1f66739d8d169033 |
| Independent consumer (unchanged) | 939441ab2204529af3f04ac67a65e5e88c079195 |
| Workflow | 0f8137cecd065669cee66142ea8c2649b19f01dd |
| Original scalar bridge | a02f767ebf1f569302e27676b8d426850db37af1 |

Strict success requires all eight expected root reports, no forbidden axioms, fresh native olean, and independent consumer. Manual dispatch on main with exact approved candidate SHA. Physical endpoint and all previously qualified milestones remain unchanged.
