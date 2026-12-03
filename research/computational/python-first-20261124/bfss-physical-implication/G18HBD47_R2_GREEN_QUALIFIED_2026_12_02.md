# G18HBD47 R2 green qualification

G18HBD47 R2 is **GREEN_QUALIFIED** as of December 2, 2026 Pacific. Strict attempt 1 tested `2dcd7847cf656d3e49ee40ab8f95e50fbd14f3cf` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 47053166751](https://github.com/etblink/math/actions/runs/47053166751) and [job 144069905603](https://github.com/etblink/math/actions/runs/47053166751/job/144069905603) passed |
| Frozen preflight | All 543 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Dependencies and native compilation | Lake completed 9,351 dependency jobs. The direct native compile exited 0 |
| Native compiled module | SHA-256 `4f6023e87dd02d6d7549dac736e2018fc0d731632fdfe1b72f819fe5ba59b142`. The workflow verified the module before the independent audit |
| Axiom reports | Two native roots and one independent root each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD47_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_79f34be75c108191bad040efe7818984&account_id=personal) | GitHub artifact 15696400925, 48,950 bytes, 14 entries. SHA-256 `3f74031b207c1a8447c36806f743fca01832ece0fecad38838ecb612ec83577a` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_1a2ab2656b088191973ee866029a56c1&account_id=personal) | GitHub artifact 15695517199, 47,268 bytes, 9 entries. SHA-256 `ae702533096a60062692464d4847cea1b0f0dfeac85da7b23f0d052cf007eda9` |
| [Decoded original Actions log](G18HBD47_R2_original_job_144069905603.log) | Git blob `50ec2c53391eeaecfe14e8e0f29b9e16802ee0d6` |

Both original ZIPs match GitHub's recorded sizes and SHA-256 digests. Their tested-blob manifests agree with the exact R2 candidate, and all ZIP entries passed integrity checks.

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD47SpinColumnHaarAverage.lean` | `808231c8769275e3a97e13cc37cf035e19b35ce3` |
| `lean/diagnostics/P3AuxHardyG18HBD47OriginalSecondChargeAverageAudit.lean` | `613f907d4e520a59614caff2bf7a44a5efa48f82` |
| `.github/workflows/bfss-g18hbd47-spin-column-haar-average-strict.yml` | `c9301aad5abb43bcceb499f37af670cd52603095` |
| [R2 contract](G18HBD47_R2_SPIN_COLUMN_HAAR_AVERAGE_CONTRACT_2026_12_02.md) | `2e3131dfa1761083b908479e791baacdb0688c24` |

The normalized Haar average acts on the original \(L^2\) columns by integrating the output rotation with the inverse spin matrix on the input labels. Lean proves covariance of the averaged columns and fixedness of columns that already intertwine. The independent consumer checks fixedness for the actual second-charge column of a rotation-fixed state in the original Hamiltonian domain.

The next obligations are to construct original smooth compactly supported representatives of the averaged columns and to prove simultaneous convergence of their columns and charge outputs. [G18HBD46](G18HBD46_R3_GREEN_QUALIFIED_2026_12_02.md) applies to the smooth representatives once they have been identified with the covariant \(L^2\) columns. The [R1 diagnosis](G18HBD47_R1_RED_DIAGNOSIS_2026_12_02.md) preserves the original integrability elaboration failure.
