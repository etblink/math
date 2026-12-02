# G18HBD40 R2 green qualification

G18HBD40 R2 is **GREEN_QUALIFIED** as of December 2, 2026 Pacific. Strict attempt 1 tested `e3e16fff89321849272244c51b74b73e319446c3` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 46952773758](https://github.com/etblink/math/actions/runs/46952773758) and [job 143718489892](https://github.com/etblink/math/actions/runs/46952773758/job/143718489892) succeeded |
| Frozen preflight | All 468 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Dependencies and native source | Lake completed all 9,109 dependency jobs. The direct native compile exited 0 |
| Native module SHA-256 | `a765fd0788052a0408b0805380dbe72067499ad38462e80e85b883b5acb69c95`. The workflow checked the compiled module before the independent audit |
| Axiom reports | Two native roots and one independent consumer each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD40_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_c10dd6be4bac81919acb35a537884b89&account_id=personal) | GitHub artifact 15644194928, 18,199 bytes, 14 entries. SHA-256 `f2db095ee463d2b1080960a1dde8964b346e12fb9a5184b18e8e2c67e94c2eb3` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_1d310c8a5dc881919ee05949ca9bfcee&account_id=personal) | GitHub artifact 15644519471, 16,638 bytes, 9 entries. SHA-256 `e37e09c8f2bbbcb915eaaa5b8eaf1378559b40f29695a412acbb694822b855b6` |
| [Decoded original Actions log](G18HBD40_R2_original_job_143718489892.log) | Git blob `ba46919b9f4acf1d110bb7316bd02f9160becf45` |

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD40RegulatedXiTauBound.lean` | `6808cd2bad20a3a7ae73f3689882defc4bc3d7fe` |
| `lean/diagnostics/P3AuxHardyG18HBD40OriginalRegulatedXiTauBoundAudit.lean` | `dfc6561e7304e76f378f1cbb3e3cf85bc31cd487` |
| `.github/workflows/bfss-g18hbd40-regulated-xi-tau-bound-strict.yml` | `9168afd137cc009baa511067a7f5d636dd1a6cd0` |
| [R2 contract](G18HBD40_R2_REGULATED_XI_TAU_BOUND_CONTRACT_2026_12_02.md) | `5726d343ec6738331007113b634e6f77fe09f81c` |

For a positive regulator, Lean bounds the summed squared Hilbert norms of weighted Xi by \(8A\), with \(A\) the squared norm of the original bounded reciprocal action on the smooth-core vector. Under the exact ninth-axis moment premise, the Xi and tau norm bounds give \(2\sqrt{8/28}\,A\) as a bound for twice the absolute real part of the Xi–tau Hilbert pairing with the factor \(i\). The independent consumer checks the same pairing bound for the original paired SU(2) algebra data, with the moment premise stated explicitly.

The next source identity must identify this Hilbert pairing with the literal cutoff correction integral. The generator estimate, the moment and generator eigenvalue on the required spinor columns, and the graph approximants remain open.

The [R1 diagnosis](G18HBD40_R1_RED_DIAGNOSIS_2026_12_02.md) records the cutoff theorem name-resolution failure. The original R1 ZIPs were checked against the recorded SHA-256 digests. [R1 RED archive, artifact 15642099959](https://chatgpt.com/library?file_id=libfile_6bf28ceb92d081918e55561a36b1d0fa&account_id=personal) · [R1 dependency checkpoint, artifact 15645015989](https://chatgpt.com/library?file_id=libfile_10db3e2943088191b919c4d6e0e5946a&account_id=personal)
