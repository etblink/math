# G18HBD56 R1 green qualification

G18HBD56 R1 is **GREEN_QUALIFIED** on December 3, 2026 Pacific. [Run #47248797119](https://github.com/etblink/math/actions/runs/47248797119), attempt 1, tested `7eea16cd44f4b44a24283f0045cdca380048c182` on `etblink/math:main`. The [job](https://github.com/etblink/math/actions/runs/47248797119/job/144758853727) passed frozen preflight, built 9,354 dependency jobs, and passed native compilation and the independent consumer.

| Check | Verified evidence |
| --- | --- |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Native module | Exit 0. Compiled module SHA-256 `ddc9b5b687df0047337fdc90be5147b71e6ce442fbeb2e98645b4c5564e89a31` |
| Axiom reports | The native root and independent root report exactly `propext`, `Classical.choice`, and `Quot.sound`. |
| Qualification marker | `BFSS_G18HBD56_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original green archive](run-evidence/G18HBD56_R1_GREEN_47248797119.zip) | Artifact 15802503454, 49,381 bytes, 14 entries. SHA-256 `950349d3a3de97ff4f23d7ee485596af9161142363f15b0f02dfe5a464f8cdb3` |
| [Original dependency checkpoint](run-evidence/G18HBD56_R1_DEPENDENCIES_47248797119.zip) | Artifact 15802898266, 47,839 bytes, 9 entries. SHA-256 `8248f38ff683ce1a23e0c9afd2ff6b33589c8c7588406ce1c159fccdd95cc85e` |

Both archives passed ZIP integrity checks and matched the provider digests, tested commit, and Git blob manifest.

| Tested file | Git blob |
| --- | --- |
| `.github/workflows/bfss-g18hbd56-joint-graph-haar-estimate-strict.yml` | `6f6c81ebfd27dc3761c696b3e3521b647119edcf` |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD56JointGraphHaarEstimate.lean` | `a8e8747f015ea1b4277669c8f942fa4742fbb8d9` |
| `lean/diagnostics/P3AuxHardyG18HBD56OriginalJointGraphHaarEstimateAudit.lean` | `914e1649e56baaf1f19bd28f2a7652c8c314a21a` |

The native theorem bounds the distance between any two original joint graph averages by 256 times the maximum distance of their seed columns. The independent consumer checks the distance of the input and every charge-output coordinate. This supplies the uniform estimate needed to transfer seed approximations through the compact Haar average.
