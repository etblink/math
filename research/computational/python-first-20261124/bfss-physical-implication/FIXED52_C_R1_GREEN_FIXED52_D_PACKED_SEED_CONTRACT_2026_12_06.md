# FIXED52-C R1 — GREEN_QUALIFIED

December 6, 2026 Pacific. [Run 47688054593](https://github.com/etblink/math/actions/runs/47688054593), [job 146204007193](https://github.com/etblink/math/actions/runs/47688054593/job/146204007193), attempt 1. Tested [exact candidate `bae39ecfd3775b45c870b5d6c602fe30e11b1f1b`](https://github.com/etblink/math/commit/bae39ecfd3775b45c870b5d6c602fe30e11b1f1b) on `main`.

Frozen preflight, 8,973 dependency jobs, four native roots, the rebuilt polynomial derivative consumer and the independent Gaussian trial derivative passed. All six checked roots report only `propext`, `Classical.choice` and `Quot.sound`. The final sentinel is `BFSS_FIXED52_C_GAUSSIAN_PROFILE_SOURCE_INDEPENDENT_STRICT_GREEN`.

| Tested source | Git blob |
|---|---|
| `BFSSFixed52GaussianProfile.lean` | `aeeabef7f50128c70aa6c5267de01e3eed099c29` |
| `BFSSFixed52GaussianProfileAudit.lean` | `36eb94af4f6fdec3da6390f362e2b1fdaa6d30b5` |
| `bfss-fixed52-c-gaussian-profile-strict.yml` | `98200882c84d4b1c26b005a6d255046d6f97c663` |

The normalized sphere Gaussian supplies the two frozen profiles, their values and ray derivatives at zero, and their Gaussian decay bound. The qualified assembled first derivative along (X) is the fixed coefficient (-867986944485942649421824) times the original (Y(X)) applied to the supplied Fock seed. [R1 contract](FIXED52_B_R1_GREEN_FIXED52_C_GAUSSIAN_PROFILE_CONTRACT_2026_12_06.md)

## Original evidence

Both provider ZIPs passed SHA-256, ZIP CRC and tested-commit verification. Their eleven shared members match byte-for-byte.

| Original ZIP | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [Qualification artifact 16003834859](../../../maintenance/artifact-audit/originals/run_47688054593_artifact_16003834859.zip) | 10,587 | `2e44966fc0a014850097d22c9fb56c98578e5db70d0c58e62135f550ce9f1119` | `98ad4e15ea2101ba4201ad863857bb7266fd15cc` |
| [Dependency artifact 16004690184](../../../maintenance/artifact-audit/originals/run_47688054593_artifact_16004690184.zip) | 9,036 | `e83ff889bf8dcd77199e77d6f682539bc323b443f2056905dd5e4b1c5b240a42` | `4a37ee0c2290f5242731b7ee51fc52134e06c1a2` |

## FIXED52-D R1 — packed seed and diagonal coefficient

Status **CANDIDATE_PENDING_CI**. The seed is the exact real occupation table from the [frozen seed archive](../bfss-seed-transport/source_seed_integer.npz). Preflight decodes the Lean data and compares every one of the 19,136 occupied masks and coefficients with that archive. It independently checks the zero imaginary part and squared integer norm (8{,}072{,}064). The independent consumer uses the qualified packed-carrier isometry and the archived normalization factor to define the original Fock seed and proves that this seed is nonzero using occupation mask 41600.

For a direct route to a nonzero linear derivative, take the diagonal gamma on spatial axis eight with cyclic color pair ((1,2)), using zero-based labels. The other cyclic color label is zero. The integer formula reads only the sixteen predecessor gathers required at output mask 41728. The signed contributions from spin labels 4, 5, 8 and 9 are each (-21), and the remaining contributions vanish. Lean proves their sum is (-84) before the common factor of (i).

The [strict workflow](../../../../.github/workflows/bfss-fixed52-d-packed-seed-strict.yml) checks both native coefficient roots and the independent original Fock seed. Local Lean checked the exact data and both finite coefficient calculations. The consumer compiled against the qualified packed-carrier interface and original `Core.lean`. Full repository qualification is pending.

The remaining source check for this route is to identify the backward gathers with the qualified packed Majorana bilinear and transport the coefficient to the original (Y) action. This offers a linear alternative to proving nonvanishing through the ordered (H_3) anchor. Seed fixedness, trial admissibility and the original weighted-form bound remain open.
