# G18HBD31 R3 green qualification

G18HBD31 R3 is **GREEN_QUALIFIED** as of December 1, 2026. The strict workflow tested commit `b940687bac522d784982884e5bdc492a3999c4a6` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 46700379686](https://github.com/etblink/math/actions/runs/46700379686) and [job 142831939524](https://github.com/etblink/math/actions/runs/46700379686/job/142831939524) succeeded |
| Preflight | All 346 frozen blob pins matched the tested commit |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Native build | 9,209 jobs completed with strict warnings enabled |
| Axiom reports | Three native roots and two independent consumer roots each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD31_SOURCE_INDEPENDENT_STRICT_GREEN` |
| Original artifact | GitHub artifact 15518395226, 31,165 bytes, ten ZIP entries passed CRC verification |
| Artifact SHA-256 | `a0f1f41f41da5c090b27b38d73edd8c214b035092a2b6b2ac351620ed3347722` |
| Original job log | [GitHub Actions log](G18HBD31_R3_original_job_142831939524.log) with Git blob `730adad226b8c8f30b2cb8a99a48d26eb053eec2` |

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD31PairedCompactRotationGroup.lean` | `bbba71552d63d5da160f5aa94227be60a34f169b` |
| `lean/diagnostics/P3AuxHardyG18HBD31OriginalPairedCompactRotationGroupAudit.lean` | `9b55917f31ae907363b29e734651f5af06a1559e` |
| `.github/workflows/bfss-g18hbd31-paired-compact-rotation-group-strict.yml` | `edaba527dca869a578b8a2c8ef0179615e093db1` |
| [R3 contract](G18HBD31_R3_PAIRED_COMPACT_ROTATION_GROUP_CONTRACT_2026_12_01.md) | `5d0a14fe0f47f60b0d529032e27220884605256f` |

The native results establish that the closed subgroup of the original real spatial, real spinor, and Fock unitary rotation triples is compact and equals the closure of the signed plane words used in G18HBD30. Continuous evaluation sends each group element into the closure of the corresponding two-vector evaluations with a shared word. The independent consumer checks the compact carrier and this simultaneous closure statement against the original rotation data.

The next step is to construct the literal action on the physical \(L^2\) carrier, prove its strong continuity, and match its signed words to those already qualified. The Haar projection identities and second-charge Hardy estimates remain open.

The [original GREEN archive](https://chatgpt.com/library?file_id=libfile_58d23434dd84819198079012d9b502a2&account_id=personal) contains the preflight, build, and axiom reports. The earlier failures remain documented in the [R1 diagnosis](G18HBD31_R1_RED_DIAGNOSIS_2026_12_01.md) and [R2 diagnosis](G18HBD31_R2_RED_DIAGNOSIS_2026_12_01.md).
