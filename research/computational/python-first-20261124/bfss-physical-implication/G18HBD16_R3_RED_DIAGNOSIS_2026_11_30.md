# G18HBD16 R3 audit invocation failure

November 30, 2026 Pacific. **RED.** [Run #46481221992](https://github.com/etblink/math/actions/runs/46481221992), [job 142068764033](https://github.com/etblink/math/actions/runs/46481221992/job/142068764033), tested main commit `e353e70774d74c3ca1869e1acc00a948e2cf9561`.

The exact preflight and pinned Lean and Mathlib restoration passed. The native build completed all 9,042 jobs. The native `potential_gammaTwo_contraction` reported exactly `propext`, `Classical.choice` and `Quot.sound`. The ordered matrix-sum expansion therefore compiled successfully.

The next command exited with `no such file or directory (error code: 2)` because it invoked `diagnostics/P3AuxHardyG18HBD16OriginalPairedKineticCovarianceAudit.lean`. Preflight and the blob manifest had correctly checked `diagnostics/P3AuxHardyG18HBD16PairedPotentialGammaTwoContractionAudit.lean`. The paired audit and strict qualification did not run.

The [original Actions artifact 15407493800](https://github.com/etblink/math/actions/runs/46481221992/artifacts/15407493800) and the [preserved ZIP](https://chatgpt.com/library?file_id=libfile_94f9237a558c8191bcf1306ca2626b77&account_id=personal) have SHA-256 `1365ff88790d32cb56923c5535e6801c33aa51d7296224aef4f225b69240c929`. All nine ZIP members passed the CRC check. The tested source, consumer, and workflow blobs were `e23c92f044d9d263fa048ec1173ff19522be7a70`, `520b7e809380153ad1727820e8440ac07af4abe8` and `db69ff4afa1427b8fad946f12c587a0e44edf923`. The [original decoded job log](G18HBD16_R3_original_job_142068764033.log) is Git blob `01bffe1c8a4087c49f2a44acbe0055b45e3801bb`.
