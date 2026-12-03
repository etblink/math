# G18HBD45 R3 green qualification

G18HBD45 R3 is **GREEN_QUALIFIED** as of December 2, 2026 Pacific. Strict attempt 1 tested `a7c97d93df89ccf414b4f37b1c6bbbd7338e8f84` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run 47027915984](https://github.com/etblink/math/actions/runs/47027915984) and [job 143985349211](https://github.com/etblink/math/actions/runs/47027915984/job/143985349211) passed |
| Frozen preflight | All 516 blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Dependencies and native compilation | Lake completed 9,041 dependency jobs. The direct native compile exited 0 |
| Native compiled module | SHA-256 `92b148c2285c18a78f62b5b13fae8ee6679339e6389807ba81bda2b246ef4ad7`. The workflow verified the module before the independent audit |
| Axiom reports | Two native and two independent roots each reported exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD45_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original GREEN archive](https://chatgpt.com/library?file_id=libfile_5ecbb128fa088191b9b30e77caa22ce7&account_id=personal) | GitHub artifact 15683305752, 17,467 bytes, 14 entries. SHA-256 `1154d35b6a6eccfbb3f5132fe29a6e5ccdf76157077fd58a5396b144f1bcfe9d` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_3fe80a3c98288191824670c6e73951b9&account_id=personal) | GitHub artifact 15682048036, 15,685 bytes, 9 entries. SHA-256 `1de6de03f3015a3d217037e6bf936000083f19dbc49d13726a108819506de004` |
| [Decoded original Actions log](G18HBD45_R3_original_job_143985349211.log) | Git blob `c6d88abb417d28130080d512b22a3726dd0a7028` |

Both original ZIPs match GitHub's recorded sizes and SHA-256 digests. Their tested-blob manifests agree with the exact R3 candidate, and all ZIP entries passed integrity checks.

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD45OrbitalFiniteTurns.lean` | `03a26f1cac39c278f741724b2f21f3cc334161fc` |
| `lean/diagnostics/P3AuxHardyG18HBD45OriginalOrbitalFiniteTurnsAudit.lean` | `4469d13391e073abd6176b8992c2fc0d5fa112b3` |
| `.github/workflows/bfss-g18hbd45-orbital-finite-turns-strict.yml` | `28b7e22840fa402cedafae614e0da541a76cc9b7` |
| [R3 contract](G18HBD45_R3_ORBITAL_FINITE_TURNS_CONTRACT_2026_12_02.md) | `9c2b1a6adfee0e0f601587e0fffe223f27a6f3b0` |

On the original bosonic carrier, Lean identifies the orbital isometry at \(\pi\) with the literal half turn and at \(\pi/2\) with the literal positive quarter turn. In the row convention the positive turn sends \((X_i,X_8)\) to \((-X_8,X_i)\) for \(i\ne8\). Both isometries give the identity for the degenerate plane at \(i=8\). The independent audit checks both pullbacks on the original smooth core.

Together with [G18HBD44](G18HBD44_R2_GREEN_QUALIFIED_2026_12_02.md), this supplies the exact finite orbital and spin factors in [G18HBD43](G18HBD43_R1_GREEN_QUALIFIED_2026_12_02.md). The next proof obligation is to establish the literal pointwise intertwining equations on smooth graph approximants to the actual charge columns and prove the required convergence. The regulated generator estimate remains open. The [R1 diagnosis](G18HBD45_R1_RED_DIAGNOSIS_2026_12_02.md) and [R2 diagnosis](G18HBD45_R2_RED_DIAGNOSIS_2026_12_02.md) preserve both failures.
