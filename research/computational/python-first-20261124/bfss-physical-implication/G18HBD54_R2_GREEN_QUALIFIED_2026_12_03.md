# G18HBD54 R2 green qualification

G18HBD54 R2 is **GREEN_QUALIFIED** on December 3, 2026 Pacific. [Run #47236210616](https://github.com/etblink/math/actions/runs/47236210616), attempt 1, tested `466dffc80bc6a06d37a811b725fc8828ea012986` on `etblink/math:main`. The [job](https://github.com/etblink/math/actions/runs/47236210616/job/144715956760) passed frozen preflight, built 9,351 dependency jobs, and passed native compilation and the independent consumer.

| Check | Verified evidence |
| --- | --- |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Native module | Exit 0. Compiled module SHA-256 `d2deb5e6c432f17e893b70f1ca5ae6ca388e65926f718fd4e76f049d701a1de4` |
| Axiom reports | Three native roots and the independent root report exactly `propext`, `Classical.choice`, and `Quot.sound`. |
| Qualification marker | `BFSS_G18HBD54_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original green archive](run-evidence/G18HBD54_R2_GREEN_47236210616.zip) | Artifact 15791610986, 48,030 bytes, 14 entries. SHA-256 `14d6a6c6e42c0dd7d94ffc0cd8066b59b5f9a05be44fd559417dce3e28f3f4c0` |
| [Original dependency checkpoint](run-evidence/G18HBD54_R2_DEPENDENCIES_47236210616.zip) | Artifact 15791092042, 46,463 bytes, 9 entries. SHA-256 `cfd4a250517c96024fd0010fa2f45e8b890235a723a97631b7945cd0608854f5` |

Both archives passed ZIP integrity checks and matched the provider digests, tested commit, and Git blob manifest.

| Tested file | Git blob |
| --- | --- |
| `.github/workflows/bfss-g18hbd54-compact-joint-graph-action-strict.yml` | `b4435449861688fee3b404267a1613452660df07` |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD54CompactJointGraphAction.lean` | `33d3e95fdf521760d2cc82a1d8d9588d7d792889` |
| `lean/diagnostics/P3AuxHardyG18HBD54OriginalCompactJointGraphActionAudit.lean` | `8310f5fb7362ebca22fecb66d678ec8092333ba6` |

The compact paired action rotates the original full-L² input and transforms the row of all sixteen rotated charge outputs by the original spin matrix. The action is continuous along each group orbit, respects multiplication, and preserves the original minimal closed joint graph. The independent consumer checks the explicit rotated input and output row. The [R1 diagnosis](G18HBD54_R1_RED_DIAGNOSIS_2026_12_03.md) preserves the previous failures.
