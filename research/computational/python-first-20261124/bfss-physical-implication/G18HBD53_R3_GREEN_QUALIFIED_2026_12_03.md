# G18HBD53 R3 green qualification

G18HBD53 R3 is **GREEN_QUALIFIED** on December 3, 2026 Pacific. [Run #47217836812](https://github.com/etblink/math/actions/runs/47217836812), attempt 1, tested `e658550c1005ad60f6b8ff5dabaefc1ba898010e` on `etblink/math:main`. The [job](https://github.com/etblink/math/actions/runs/47217836812/job/144651940569) passed frozen preflight, built 9,262 dependency jobs, and passed native compilation and the independent consumer.

| Check | Verified evidence |
| --- | --- |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Native module | Exit 0. Compiled module SHA-256 `c2467f867296e0e45002513477af8fdf32acbc460136228ddde4073d7b16d1ea` |
| Axiom reports | The two native roots and the independent root report exactly `propext`, `Classical.choice`, and `Quot.sound`. |
| Qualification marker | `BFSS_G18HBD53_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original green archive](run-evidence/G18HBD53_R3_GREEN_47217836812.zip) | Artifact 15783067718, 37,025 bytes, 14 entries. SHA-256 `179153a1f6c7193f0ee8573569d77783b8eb12c42e1baac73cb21dff0c6eb790` |
| [Original dependency checkpoint](run-evidence/G18HBD53_R3_DEPENDENCIES_47217836812.zip) | Artifact 15781493943, 35,463 bytes, 9 entries. SHA-256 `a02db2f591371e987cf30db51eb71aab27f4c3c4fa189ddf6b40a38bdcb8727f` |

Both archives pass ZIP integrity checks and match the provider digests. The tested commit and blob manifest agree across the two archives.

| Tested file | Git blob |
| --- | --- |
| `.github/workflows/bfss-g18hbd53-second-charge-joint-approximation-strict.yml` | `f0684cba3c85ca6f697a16602fe8249d23a1e1cd` |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD53SecondChargeJointApproximation.lean` | `9a731d1e2b33f031bf238b390e52bfbc01788236` |
| `lean/diagnostics/P3AuxHardyG18HBD53OriginalSecondChargeJointApproximationAudit.lean` | `14829fa1eb5cde5d20a7b6dc96219bc8df2c198f` |

For each original Hamiltonian-domain input and common positive tolerance, the native theorem supplies invariant-core seeds approximating each second-charge input and every coordinate of its joint charge output. The independent consumer checks the common support ball and the diagonal approximation to the original Hamiltonian output. Compact-group transport of these graph pairs is the next obligation. The [R1 diagnosis](G18HBD53_R1_RED_DIAGNOSIS_2026_12_03.md) and [R2 diagnosis](G18HBD53_R2_RED_DIAGNOSIS_2026_12_03.md) remain part of the record.
