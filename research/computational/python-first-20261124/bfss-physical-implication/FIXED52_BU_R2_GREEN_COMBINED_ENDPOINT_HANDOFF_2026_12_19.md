# FIXED52-BU R2 GREEN — combined conditional endpoint consumer

December 19, 2026 Pacific. Project Lead record.

[Run 50520343201](https://github.com/etblink/math/actions/runs/50520343201), attempt 1, job 155884079610 (`fixed52bu-combined-endpoint`), candidate `4a9c037c64ef51f481294a94fe4a1f55a459f233` on `main`. The owner dispatched it manually. It ran from 17:57:05 to 19:33:17 UTC, about 96 minutes. Every step succeeded, including the closure upload. This qualifies under the [BU contract](FIXED52_BU_COMBINED_ENDPOINT_CONTRACT_2026_12_19.md), with the [R1 repair](FIXED52_BU_R1_FAILURE_R2_UNREACHABLE_TACTIC_REPAIR_2026_12_19.md) applied.

## Qualified roots

Module `diagnostics.BFSSFixed52CombinedEndpoint`, namespace `FCP.BFSSFixed52CombinedEndpoint`. The tested source is the [candidate](local-exact/candidates/BFSSFixed52CombinedEndpoint.lean) at blob `ad2807084b707fe1cb42b9f7c7ced32df603d492`. All five root reports use only `propext`, `Classical.choice` and `Quot.sound`. A fresh `leanchecker -v` replay of the module ran (`replaying diagnostics.BFSSFixed52CombinedEndpoint`), as did one of the G18HBD68E independent audit, now compiled to `.olean`.

| Root | Statement |
|---|---|
| `normalized_native_input_unit` | ‖BQ native input‖ = 1 in the physical space |
| `normalized_native_input_haar_fixed` | AL Haar-fixedness, on that same physical vector |
| `quarter_weighted_kernel` | ∃ k in the domain of H₀ with H₀ k = 0 and 1 − κ·‖z‖²/16 ≤ ‖k‖², where z is the BS weighted output at ε = 1/4 |
| `quarter_literal_kernel` | the same, with floor 1 − κ·(A + H/16)/M from BT's literal integrals |
| `quarter_margin_nonzero_kernel` | **if** 66(A + H/16) < 25M, then ∃ k in the domain of H₀ with H₀ k = 0 and k ≠ 0 |

Here κ is G18HBD35's `regulatedHardyConstant`, and A, H, M are BT's `literalA`, `literalH`, `literalMass`.

**What this proves.** Within the native Lean development, the fixed-regulator route to a nonzero normalizable zero-energy physical state has exactly one open premise left: the strict literal scalar margin `66(A + H/16) < 25M`, which is BT's `fixed52_quarter_energy_iff` condition. Nothing is assumed beyond the qualified donors and the three standard axioms.

**What it doesn't prove.** The margin is still not proved in Lean. It rests on the exact Python and C++ replay and the reviewed analytical premises, as in the [final analytical audit](local-exact/FINAL_ANALYTICAL_AUDIT.md). So native existence is still conditional. Nothing here is a claim about uniqueness, a gap, threshold behaviour or physics.

## Tested sources and closure evidence

**Tested blobs at the candidate:**

| File | Blob |
|---|---|
| Candidate | `ad280708…` |
| Qualifier | `527811f1…` |
| Workflow | `9b96d5d7…` |
| Custody receipt | `1916401d…` |
| BT template | `6d2033ea…` |

**Pins:** the `lean/` tree equals BT's tested tree (`a04d9ec7…`); AL's research pins all hold.

**What happened inside the run:**

- **Custody restore:** `BFSS_FIXED52_BU_CUSTODY_RESTORE_PASS`. All 98 inner ZIPs matched the [custody receipt](fixed52_donor_custody_receipt_2026_12_19.json).
- **AL rebuilt from custody** with AL's verbatim steps, for the second time after R1. The run printed AJ `…UNCONDITIONAL_GLOBAL_ANNIHILATION_STRICT_GREEN`, AK `…ORIGINAL_ALL_ANGLE_FIXEDNESS_STRICT_GREEN` and AL `…NORMALIZED_ORIGINAL_HAAR_FIXEDNESS_STRICT_GREEN`.
- **G18HBD68E rebuilt from source:** the six donors, the native endpoint and the audit.
- **BT closure restored:** 1,242 objects, of which 1,238 were added. Four already existed and were byte-identical: `GaussianProfileAudit`, `HilbertMassAudit`, `PolynomialCoresAudit` and `YukawaAnchorAudit`. That's the same result as R1. Every AL object hash passed `sha256sum -c` again after the restore.
- **Lean tree unchanged:** `git diff --exit-code HEAD -- lean` passed at the end.

**Artifacts.** Each expires on 2027-03-19.

| Artifact | Contents | Bytes | Provider digest |
|---|---|---:|---|
| 17327040900 | combined closure: 6,182 `.olean` files and `bu-final-hashes.json` | 1,240,024,073 | `sha256:be88ab591dcae427270ee570f88312e7a6c5bda02ed1d45e3f3439d94efccafc` |
| 17326626888 | BU receipt | 349,500 | `sha256:20941f7af90f33e9b4c6bd7091c486edfc329a93bf0f7d286854ff31ddc8461e` |
| 17326229154 | AL reconstruction evidence | 19,232,168 | `sha256:9d83101edd7c40e6ce5dfe5d4fd68f68af3445850ef8b291e8a5c1837580ddb7` |

The [decoded job log](FIXED52_BU_R2_original_job_155884079610.log) is preserved byte for byte, with SHA-256 `07d9846342c74598714c3a642629674541cc90c14d578253527f86ed5559e934`. I read the run metadata and the log through the public API. I couldn't download the artifacts, because the blob storage host isn't on this session's allowlist. The per-object closure hashes are inside artifact 17327040900, and I haven't reproduced them here.

## Next: the native scalar margin

A margin gate can now import `diagnostics.BFSSFixed52CombinedEndpoint` by restoring closure artifact 17327040900 with a digest check, without rebuilding AL. If it proves `66 * (literalA + literalH / 16) < 25 * literalMass` natively, then `quarter_margin_nonzero_kernel` gives native existence. Two routes are possible:

- **Exact rational evaluation of the seven contraction families.** Continue the December 19 [local Gaussian and orientation lemmas](FIXED52_SCALAR_MARGIN_AND_ENDPOINT_HANDOFF_2026_12_19.md) and the staged [trace assembly](local-exact/candidates/BFSSFixed52TraceAssembly.lean).
- **A certified enclosure** within the [error budget](FIXED52_ENDPOINT_ERROR_BUDGET_2026_12_19.md).

Before relying on either route, compare the literal contraction degrees against the archive.
