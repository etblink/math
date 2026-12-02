# G18HBD36 R2 green qualification

G18HBD36 R2 is **GREEN_QUALIFIED** as of December 1, 2026 Pacific. The strict workflow tested commit `aa239ad911c7206429ce821b69f6e9f0d2003239` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 46799202643](https://github.com/etblink/math/actions/runs/46799202643) and [job 143180999642](https://github.com/etblink/math/actions/runs/46799202643/job/143180999642) succeeded |
| Frozen preflight | All 420 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Strict native build | 9,279 jobs completed, including the independent consumer's native charge-form import |
| Axiom reports | Four native roots and one independent consumer root each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD36_SOURCE_INDEPENDENT_STRICT_GREEN` |
| Original artifact | [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_fec54806947081919aba530b6ef63fed&account_id=personal), GitHub artifact 15566223339, 36,143 bytes, all ten ZIP entries passed CRC verification |
| Artifact SHA-256 | `79fed80e67f2f234abc79ca50512973032f13428bfe6c350a29a986d9b36920c` |
| Original job log | [Decoded GitHub Actions log](G18HBD36_R2_original_job_143180999642.log) with Git blob `7ba3069761d19338ad8c051440c3f50f8ebf7a64` |

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD36RegulatedCoreCoefficients.lean` | `ef66256593f41969676735053a81de0b1a607283` |
| `lean/diagnostics/P3AuxHardyG18HBD36OriginalRegulatedCoreCoefficientsAudit.lean` | `48f9291cb85d3a669a884400d5f57ae12e4d8c8d` |
| `.github/workflows/bfss-g18hbd36-regulated-core-coefficients-strict.yml` | `2faa27bac30d19c7e257faa02940359cc9a9f59a` |
| [R2 contract](G18HBD36_R2_REGULATED_CORE_COEFFICIENTS_CONTRACT_2026_12_01.md) | `495984c2241204f373a157a1889a5f448b0b5da6` |

For positive regulator, Lean identifies the original reciprocal norm squared on smooth-core vectors with its regulated integral and bounds the weighted radial moment by that norm squared. Compact support supplies the needed integrability.

The integrated original \(\Xi\) bound has coefficient \(8\) on every original smooth-core vector. The integrated four-plane \(\tau\) bound has coefficient \(1/28\) under the explicit one-ninth moment identity. The independent consumer checks both for the literal paired SU(2) coefficients. The moment identity on the required spinor columns, the weighted anticommutator pairing, and construction of graph approximants remain open.

The [R1 RED diagnosis](G18HBD36_R1_RED_DIAGNOSIS_2026_12_01.md) preserves the evidence for the missing compiled audit import.
