# G18HBD4 R1 red diagnosis

November 29, 2026 Pacific. **FAILED_NATIVE_BUILD.** [Run #46360933761](https://github.com/etblink/math/actions/runs/46360933761) and [job 141655701787](https://github.com/etblink/math/actions/runs/46360933761/job/141655701787) tested exact main commit `b1e559bd90b727dcef9947309cc2a3a69b98699b`. The 41 frozen pins and pinned toolchain passed. The native source failed before the independent paired consumer ran.

The first and only source error is in the off-color branch of `plane_majorana_spin_column`. Lean rewrote the coefficient using the qualified exponential entry formula and reached the expected goal `(0 : ℂ) • sourceNormalizedGamma (pairedLabelEquiv (a, A)) = 0`. The untyped `zero_smul` rewrite failed to match. The separate `normalized_paired_theta` declaration reported the three allowed axioms. The downstream conjugation report inherited `sorryAx` from the failed branch.

Tested source blob `acbbcbd8322accec64cc2182650eedb92c77ef9d`, independent consumer blob `b6a28ddb6f2a56ecd1678fdbb252dbb583224576` and workflow blob `25ccf70b7531827a22fbdc87fb1db99afa44b7b7` match the tested-blob receipt. [R1 contract](G18HBD4_PAIRED_THETA_CONJUGATION_CONTRACT_2026_11_29.md).

[Original artifact 15351201583](https://github.com/etblink/math/actions/runs/46360933761/artifacts/15351201583) and [preserved ZIP](https://chatgpt.com/library?file_id=libfile_47ea36477e68819180a1cf317bab71df&account_id=personal), 19,968 bytes, eight CRC-checked entries, SHA-256 `3edf8b8cad9f31b4de6cf6d1d631f376f7e5babac55347885900835e5160158e`. [Decoded job log](G18HBD4_R1_original_job_141655701787.log) is retained at Git blob `54d618e244bc840f1e71b559837afb9d6f3234de`.
