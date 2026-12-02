# G18HBD35 R2 green qualification

G18HBD35 R2 is **GREEN_QUALIFIED** as of December 1, 2026 Pacific. The strict workflow tested commit `c593d35b4ecbb1dda2c4bbba5acd744315f6a67d` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 46775817122](https://github.com/etblink/math/actions/runs/46775817122) and [job 143100882646](https://github.com/etblink/math/actions/runs/46775817122/job/143100882646) succeeded |
| Frozen preflight | All 394 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Strict native build | 9,352 jobs completed |
| Axiom reports | Four native roots and one independent consumer root each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD35_SOURCE_INDEPENDENT_STRICT_GREEN` |
| Original artifact | [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_28fd3885c51c8191a02965a0c54c39e9&account_id=personal), GitHub artifact 15557182433, 48,087 bytes, all ten ZIP entries passed CRC verification |
| Artifact SHA-256 | `28824f9336b89952969fa34118336a526d75687491ebcbcf314166e1f8981800` |
| Original job log | [Decoded GitHub Actions log](G18HBD35_R2_original_job_143100882646.log) with Git blob `730725aa4060a332c8ea2e6314a3f4cfd33d64e5` |

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD35RegulatedGraphLimit.lean` | `c5701d73f58cc382701da1f427229fbae3d81399` |
| `lean/diagnostics/P3AuxHardyG18HBD35OriginalRegulatedGraphLimitAudit.lean` | `c1de5fae6c4e6f27932931338860a6d6fa51c016` |
| `.github/workflows/bfss-g18hbd35-regulated-graph-limit-strict.yml` | `5c3501b3f0cdf6dd93930d76168a6c7fbf4b06f0` |
| [R2 contract](G18HBD35_R2_REGULATED_GRAPH_LIMIT_CONTRACT_2026_12_01.md) | `9e012fc7e5b7bfe77b3c346cd0a1b3dd10c735cc` |

The native source derives the regulated Hardy bound from the mixed squared-norm inequality with exact constant \(\kappa=(36+8\sqrt{14})/25<66/25\). It proves that the bound passes to simultaneous \(L^2\) limits of the original smooth-core inputs and their charge outputs.

For the original Hamiltonian input \(u\), the native specialization applies the estimate to \(Q_a u\) when \((Q_a u,Hu)\) lies in the closure of core pairs satisfying the mixed inequality. The independent consumer combines that premise with G18HBD34 covariance and the RD1B aggregate bound with factor \(16\kappa\). Establishing the smooth-core mixed inequality and constructing the required approximating pairs remain open.

The [R1 RED diagnosis](G18HBD35_R1_RED_DIAGNOSIS_2026_12_01.md) preserves the earlier timeout and the original evidence.
