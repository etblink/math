# G18HBD55 R1 green qualification

G18HBD55 R1 is **GREEN_QUALIFIED** on December 3, 2026 Pacific. [Run #47243043370](https://github.com/etblink/math/actions/runs/47243043370), attempt 1, tested `1e969d54eacb29f5e15247f191e7f6dc16023912` on `etblink/math:main`. The [job](https://github.com/etblink/math/actions/runs/47243043370/job/144738304401) passed frozen preflight, built 9,353 dependency jobs, and passed native compilation and the independent consumer.

| Check | Verified evidence |
| --- | --- |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Native module | Exit 0. Compiled module SHA-256 `a8b7ebd81efb9b08d934fa64e70a2f6564a7fc6ee4b717040fdc5bcb528fedf1` |
| Axiom reports | Three native roots and the independent root report exactly `propext`, `Classical.choice`, and `Quot.sound`. |
| Qualification marker | `BFSS_G18HBD55_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original green archive](run-evidence/G18HBD55_R1_GREEN_47243043370.zip) | Artifact 15794703662, 48,851 bytes, 14 entries. SHA-256 `59c84d048e086a2fabae4441dcb70ae2466bef04db7f99bbacc8dc2b23ad836c` |
| [Original dependency checkpoint](run-evidence/G18HBD55_R1_DEPENDENCIES_47243043370.zip) | Artifact 15794906080, 47,285 bytes, 9 entries. SHA-256 `431cc62a4a02e4c3b2a1b2118230dd9e780b438cddf66ae9f736e538913703dd` |

Both archives passed ZIP integrity checks and matched the provider digests, tested commit, and Git blob manifest.

| Tested file | Git blob |
| --- | --- |
| `.github/workflows/bfss-g18hbd55-joint-graph-haar-average-strict.yml` | `1e2c7e948011129b15f1ea680c8bfc6ac75a7044` |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD55JointGraphHaarAverage.lean` | `037878839cc8f57a742f8065d20bf5f23ac4b005` |
| `lean/diagnostics/P3AuxHardyG18HBD55OriginalJointGraphHaarAverageAudit.lean` | `38bdfc65654c41b24138a046d55a1afcb8111522` |

The compact Haar average of original joint graph columns lies in the original minimal closed graph. Its first projection equals the existing spin-column average. The independent consumer places that input together with the averaged charge output row in the original graph. The next obligations are quantitative control of the whole average and identification of the outputs of the invariant smooth representatives.
