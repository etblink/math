# G18HBD46 R3 green qualification

G18HBD46 R3 is **GREEN_QUALIFIED** as of December 2, 2026 Pacific. Strict attempt 1 tested `bc048ba0f08d668e7f70d0c970e19c5e87bbc41c` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 47040760202](https://github.com/etblink/math/actions/runs/47040760202) and [job 144028227108](https://github.com/etblink/math/actions/runs/47040760202/job/144028227108) passed |
| Frozen preflight | All 532 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Dependencies and native compilation | Lake completed 9,357 dependency jobs. The direct native compile exited 0 |
| Native compiled module | SHA-256 `198de79c5f76b8c42a480398958e5b8412f7e4ae75f69cc0db37995fac0928af`. The workflow verified the module before the independent audit |
| Axiom reports | Both native roots and the independent root reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD46_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_e45c28cb8c708191824a64c06c917ad7&account_id=personal) | GitHub artifact 15690775095, 50,009 bytes, 14 entries. SHA-256 `8e659648da0b0c9efba19bb807e87835842ea8f45f79b7f6cf596d90c59a29ec` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_b23bf57ef0548191b011da882dfdd025&account_id=personal) | GitHub artifact 15688543944, 48,207 bytes, 9 entries. SHA-256 `9963c275c2a12f17a82b0d70f65eefeffb11e564e0870b909f8b9ffdc57ade25` |
| [Decoded original Actions log](G18HBD46_R3_original_job_144028227108.log) | Git blob `359b1c2cdcf2dffb7f25e2fc4518949712ca26cc` |

Both original ZIPs match GitHub's recorded sizes and SHA-256 digests. Their tested-blob manifests agree with the exact R3 candidate, and all ZIP entries passed integrity checks.

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD46SmoothColumnTurns.lean` | `e2dae9d9d022f70971cbc44c4a02db127825df1c` |
| `lean/diagnostics/P3AuxHardyG18HBD46OriginalSmoothColumnMomentAudit.lean` | `bf0e929421308b3949b8cb8609e40c158067662e` |
| `.github/workflows/bfss-g18hbd46-smooth-column-turns-strict.yml` | `217c49a163d4723536dbf26a1443eabba3718621` |
| [R3 contract](G18HBD46_R3_SMOOTH_COLUMN_TURNS_CONTRACT_2026_12_02.md) | `0f37951f0df294f1969169d4532231a875fc8a7f` |

For original smooth columns whose \(L^2\) images intertwine the compact paired rotation action, Lean derives the literal pointwise half- and positive quarter-turn equations. The proof uses the original plane action and equality of continuous representatives from almost-everywhere equality. It applies the exact [spin](G18HBD44_R2_GREEN_QUALIFIED_2026_12_02.md) and [orbital](G18HBD45_R3_GREEN_QUALIFIED_2026_12_02.md) identifications. The independent consumer supplies the two equations to [G18HBD43](G18HBD43_R1_GREEN_QUALIFIED_2026_12_02.md) and obtains the regulated one-ninth moment for every linear combination of those columns at positive regulator.

The next obligation is to construct the covariant smooth graph approximants themselves and prove convergence of their columns and charge outputs. The [R1 diagnosis](G18HBD46_R1_RED_DIAGNOSIS_2026_12_02.md) and [R2 diagnosis](G18HBD46_R2_RED_DIAGNOSIS_2026_12_02.md) preserve both earlier failures.
