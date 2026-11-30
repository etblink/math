# G18HBD3 R1 red diagnosis

November 29, 2026 Pacific. **FAILED_NATIVE_BUILD.** [Run #46356927356](https://github.com/etblink/math/actions/runs/46356927356) and [job 141643085954](https://github.com/etblink/math/actions/runs/46356927356/job/141643085954) tested exact main commit `c32e50fdbffddfa70a904f4cca33a35ada0a88d6`. The 34 frozen pins and pinned tooling passed. The new native source failed before the independent consumer ran.

| First failing declaration | Observed cause |
| --- | --- |
| `planeCoefficients_reindex` | `if_pos` and `if_neg` are deprecated in Lean 4.34.1. The equal-color branch also needs explicit entrywise scalar multiplication and real-to-complex matrix mapping. |
| `plane_exp_paired_entry` | Block exponential rewriting reaches the correct family exponential, and `Pi.exp_def` needs the operator-norm instances on each spin matrix. The final congruence still expresses its left side through the reindexing equivalence. |

The [R1 contract](G18HBD3_SPIN_COLOR_EXPONENTIAL_CONTRACT_2026_11_29.md) identifies the intended source theorem and independent consumer. Tested source blob `7e089442fe9c153f5f7ce8b78035d3fb0b08fbdf`, consumer blob `0070745d839701d84e34f334bdff4536ae3158e0` and workflow blob `ebb72037d0c0f80faa2f97f243e9b8f0c26fa176` match the archived tested-blob receipt.

[Original artifact 15349106484](https://github.com/etblink/math/actions/runs/46356927356/artifacts/15349106484) and [preserved ZIP](https://chatgpt.com/library?file_id=libfile_b8ce8f9d130081918f4e46b32ce64d40&account_id=personal), 16,408 bytes, eight CRC-checked entries, SHA-256 `f129106126a25c2bb2ca2f633bfd75019a93fb9339837cf97db14c889af85c5c`. [Full decoded job log](G18HBD3_R1_original_job_141643085954.log) is retained at Git blob `6c0a8a2114260fed0210dc83148fe21410dbc8c1`.
