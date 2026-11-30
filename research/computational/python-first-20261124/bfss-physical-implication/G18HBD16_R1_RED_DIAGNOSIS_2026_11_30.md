# G18HBD16 R1 potential gammaTwo contraction failure

November 30, 2026 Pacific. **RED.** [Run #46473473906](https://github.com/etblink/math/actions/runs/46473473906), [job 142041272702](https://github.com/etblink/math/actions/runs/46473473906/job/142041272702), tested main commit `af9747608512017f97190538526c425be2cf06f4`.

The exact preflight and the pinned Lean and Mathlib restoration passed. At the final native target (9042/9042), Lean could not resolve `SpinMatrix` at line 15 or `complexSourceGamma` at line 28. Both identifiers are declared in `FCP.BFSSP3AuxHardyG18HBD5`. The module was present transitively, but the new file had opened G18HBD3 in place of G18HBD5. The unresolved names caused subsequent goals and a `sorryAx` report. The independent consumer did not run.

The tested source and consumer hashes match the artifact manifest at `4062ec86fe7d1511176d14c1eead5efb449ab489` and `520b7e809380153ad1727820e8440ac07af4abe8`. That original manifest lists two paths because its workflow path still used the kinetic workflow filename. The actual R1 workflow blob at the tested commit is `7a61323fef8dd6b7b5faafd17fa1667fa009c4fe`.

The original [Actions artifact 15404769520](https://github.com/etblink/math/actions/runs/46473473906/artifacts/15404769520) and the [preserved ZIP](https://chatgpt.com/library?file_id=libfile_692ac6f3e5fc8191990ceb83e3f9f309&account_id=personal) have SHA-256 `d646b23961aaee243f05dbb0dc0afd4d6c090a8518632a52efbf55a71a63ae8c`. All eight archive entries passed the CRC check. The [original decoded job log](G18HBD16_R1_original_job_142041272702.log) is Git blob `27425a21a5d271e4f4e85a3e486de95780ff047e`.
