# G18HBD5 R1 red diagnosis

November 29, 2026 Pacific. **FAILED_NATIVE_BUILD.** [Run #46365109764](https://github.com/etblink/math/actions/runs/46365109764) and [job 141668915517](https://github.com/etblink/math/actions/runs/46365109764/job/141668915517) tested exact main commit `234d8ffd9722fb98708e30f294f201510f88befd`. The 49 frozen pins and pinned toolchain passed. The native source failed before the independent paired consumer ran.

| Failing proof | Observed cause |
| --- | --- |
| `single_column_sum` | The call to the pinned `Matrix.single_apply_of_col_ne` omitted the explicit output row argument. |
| `source_gamma_commutator` | A single simplifier invocation reached the recursion limit while transporting the real commutator through complexification. The axis-case rewrites then reduced the first matching conditional and left copies on the opposite side. |

Both source axiom reports inherited `sorryAx` from these errors. The [R1 contract](G18HBD5_SOURCE_GAMMA_INTERTWINING_CONTRACT_2026_11_29.md) states the finite intertwining identity and the exact signed generator.

Tested source blob `7ce8556359e7da732e9d601313376527d5b49932`, consumer blob `8c0eec3c34554e2a5efe0b3df7cec0c9247e7610` and workflow blob `2bf61e56e237ce406b0d1717210da69c2e26435e` match the tested-blob receipt. [Original artifact 15352632179](https://github.com/etblink/math/actions/runs/46365109764/artifacts/15352632179) and [preserved ZIP](https://chatgpt.com/library?file_id=libfile_d99de37424c481918d7efd02b3777e0b&account_id=personal), 16,585 bytes, eight CRC-checked entries, SHA-256 `6ec328c15dd7c16ccb80da9704f2f0ad52fa2199a5151ff63811a39f60cd49c0`. [Decoded job log](G18HBD5_R1_original_job_141668915517.log) is retained at Git blob `2d99db1d07b1e825a7066527eef05cc947eab5dc`.
