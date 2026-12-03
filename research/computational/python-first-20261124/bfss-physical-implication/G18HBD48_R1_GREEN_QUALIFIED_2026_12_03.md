# G18HBD48 R1 green qualification

G18HBD48 R1 is **GREEN_QUALIFIED** as of December 3, 2026 Pacific. Strict attempt 1 tested `86e01a32e9f50da5e41429dd1e6082e1e3fdd42a` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 47060058545](https://github.com/etblink/math/actions/runs/47060058545) and [job 144093034622](https://github.com/etblink/math/actions/runs/47060058545/job/144093034622) passed |
| Frozen preflight | All 549 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Dependencies and native compilation | Lake completed 9,352 dependency jobs. The direct native compile exited 0 |
| Native compiled module | SHA-256 `1d020300ea558a5d13461e99d7c23aef4511631082ce5a9af7bfe603b2541bdf`. The workflow verified the module before the independent audit |
| Axiom reports | Three native roots and one independent root each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD48_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_f514159376e081919c5294f3364d6a6e&account_id=personal) | GitHub artifact 15699302247, 48,858 bytes, 14 entries. SHA-256 `40149bca614688dbb87dd71f428374a2ec70b7add1f5924878f63e333ba8f4c3` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_01bce5bfea448191b1c635c4d33e7275&account_id=personal) | GitHub artifact 15699121998, 47,262 bytes, 9 entries. SHA-256 `4f3fe71696b7ea3e4d7e6599df4b201a4c657191cf0ca9b727ceb98a40349bb1` |
| [Decoded original Actions log](G18HBD48_R1_original_job_144093034622.log) | Git blob `7db16b67fed0b82d4bc35860308a4a2ad3b25e86` |

Both original ZIPs match GitHub's sizes and SHA-256 digests, contain the exact tested-blob manifests, and pass entry integrity checks.

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD48SmoothColumnOrbit.lean` | `b8feb82582eda3912070c2ea8c7aaa82227fcdca` |
| `lean/diagnostics/P3AuxHardyG18HBD48OriginalColumnOrbitSupportAudit.lean` | `61571386a940cec8cd84ad47a6c9d54ce8d59dd1` |
| `.github/workflows/bfss-g18hbd48-smooth-column-orbit-strict.yml` | `48d774c665de3a4358f0e56d371e8620a399b17d` |
| [R1 contract](G18HBD48_SMOOTH_COLUMN_ORBIT_CONTRACT_2026_12_02.md) | `20dcc1da4a265168f6f7e11b26f0b5f17489e055` |

For every ambient paired rotation, Lean identifies the \(L^2\) image of the original smooth-core action with the qualified Hilbert-space action. After inverse spin mixing, the Bochner integral of the \(L^2\) images of the smooth orbit columns gives the [G18HBD47](G18HBD47_R2_GREEN_QUALIFIED_2026_12_02.md) Haar average. Each orbit column vanishes outside any ball containing the starting columns' supports. The independent audit proves the same bound for the pointwise integral.

The next obligations are smoothness of the pointwise integral, identification of its \(L^2\) representative with the Haar average, preservation of physical gauge equivariance, and simultaneous convergence of the smooth columns and their charge outputs.
