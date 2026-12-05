# G18HBD62 R5 RED — R6 independent consumer deprecation-only repair

December 5, 2026 Pacific. [Run 47557166989](https://github.com/etblink/math/actions/runs/47557166989), job 145789942613, exact tested commit 279ee43a7adc2b98ccfb150441f6e2312232038c. Frozen preflight, pinned Lean/Mathlib restoration, dependencies (9357 jobs), native compilation and native olean hash check passed. Native exit 0; olean SHA256 adfba21395d7e84c18ae1c13e1311c5fbc4c1a2121b588a947e2b811c42df839.

All four native roots and all four independent roots reported only propext, Classical.choice, Quot.sound. The independent strict consumer exited 1 solely on four deprecation diagnostics, lines 30 and 39: if_false -> ite_false, if_true -> ite_true. No reported mathematical elaboration/type error, no recovery sorryAx in the eight reports. Final strict qualification sentinel absent. R5 remains RED, not GREEN_QUALIFIED. D1 and D2 retain independent qualified statuses.

- [Decoded original job log](G18HBD62_R5_original_job_145789942613.log), blob 6039648601fd8c511ebf7ba6487228528f2afbc7.
- [Original RED archive](https://github.com/etblink/math/actions/runs/47557166989/artifacts/15949013476), 50125 bytes, provider SHA256 2a72af5a238e966510895fdd21973811e39c5a32ce6b451dcc4557753ab1d291.
- [Dependency archive](https://github.com/etblink/math/actions/runs/47557166989/artifacts/15949208347), 48586 bytes, provider SHA256 c00f2828234236554a37c36242468cd50051633b89c531df83241d7e0c61bac4. Original ZIP bytes not independently downloaded or rehashed.

## R6 candidate contract

Exact four token substitutions in independent consumer only (two if_false -> ite_false, two if_true -> ite_true), explicitly requested by pinned compiler diagnostics. Native blob e650411f314a0561aa26528646f8befb374e34b0 unchanged, consumer old 939441ab2204529af3f04ac67a65e5e88c079195, new 291270f3ee59f0be7d87f9a4b056ccd0f5a575cf, workflow 2760d83cecd76a65627f64b954c9c553f2190478. All statements, proof structure, imports, root list, warning-as-error policy, resource limits and frozen donor pins unchanged. No new mathematics or instance modification. Workflow parent and consumer pin rebound, R6 labels updated. Original R5 source and consumer preserved by Git history and raw job log. No local Lean execution; CANDIDATE_PENDING_CI, manual dispatch on exact main candidate SHA. Strict all-eight qualification still required. No physical-existence promotion. Once G18HBD62 qualifies, proceed with the owner-approved bounded knowledge-network housekeeping checkpoint before further generator work.
