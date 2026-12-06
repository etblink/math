# G18HBD68E R1 — GREEN_QUALIFIED

December 6, 2026 Pacific. [Run 47680604891](https://github.com/etblink/math/actions/runs/47680604891), [job 146180517488](https://github.com/etblink/math/actions/runs/47680604891/job/146180517488), attempt 1. Tested [exact candidate `8171524518b94458e472e10335deecffc3ace1e0`](https://github.com/etblink/math/commit/8171524518b94458e472e10335deecffc3ace1e0) on `main`.

Frozen preflight, 9,398 dependency jobs, three native roots, two independent roots and six rebuilt Hardy and approximation roots passed. All eleven checked roots report only `propext`, `Classical.choice` and `Quot.sound`. The final sentinel is `BFSS_G18HBD68E_WEIGHTED_RANGE_ENDPOINT_SOURCE_INDEPENDENT_STRICT_GREEN`.

| Tested source | Git blob |
|---|---|
| `P3AuxHardyG18HBD68EWeightedRangeEndpoint.lean` | `0a324bcf2a0f36db25735f1cb1c101d5668e4711` |
| `P3AuxHardyG18HBD68EWeightedRangeEndpointAudit.lean` | `fdf78fb7de68bbb819e3db4668475caa356f13a9` |
| `bfss-g18hbd68e-weighted-range-endpoint-strict.yml` | `3650594ceb932d92639c825695aefd51b2d652bc` |

For any positive regulator, a normalized Haar-fixed trial in the original native charge domain with a weighted output `z` in the literal original weighted graph yields a kernel vector `k` whose squared norm is at least `1 - regulatedHardyConstant * (‖z‖² / 16)`. A positive bound implies a nonzero kernel vector. [R1 contract](G18HBD68D_R1_GREEN_G18HBD68E_WEIGHTED_RANGE_ENDPOINT_CONTRACT_2026_12_06.md)

## Original evidence

Both provider ZIPs passed SHA-256, ZIP CRC and tested-commit verification. Their sixteen shared members match byte-for-byte.

| Original ZIP | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [Qualification artifact 16002238790](../../../maintenance/artifact-audit/originals/run_47680604891_artifact_16002238790.zip) | 56,798 | `45344a6a81b14ce20db834f0c9fb18d7c3be74b3c3b3db9d9d3e7d237024a009` | `497e9a49d5fe347e84b0e6a3a7a4a9a6d193b8ae` |
| [Dependency artifact 16001844883](../../../maintenance/artifact-audit/originals/run_47680604891_artifact_16001844883.zip) | 55,144 | `4320d63485db1dcf4ec373b3694ff3ab0551a61cb1ae44fa636a6df02080b330` | `d8283007b3151c37f0a145eba56bf82969072902` |

## FIXED52-A R1 — literal rows and first derivative

Status **CANDIDATE_PENDING_CI**. The native assembly uses the frozen signed coefficients in manifest order, the powers of the two scalar invariants, the specified core family and power, and the two exact physical width pairs. Preflight compares every field of every row and both width pairs to the [original manifest](LITERAL_FIXED52_TRIAL_001.json). The finite Lean check verifies 52 rows with positive degrees, the polynomial grading, and zero determinant powers.

The ray derivative theorem takes the homogeneous invariant and core functions and profiles that are differentiable along the ray and equal one at zero. Only row 1 and row 425 contribute. Both use `S:1`, and their coefficients sum to `-867986944485942649421824`. The independent consumer shows that a nonzero value of the `S:1` core along one ray forces the assembled function on the original boson and Fock carriers to be nonzero.

[Strict workflow](../../../../.github/workflows/bfss-fixed52-a-literal-first-jet-strict.yml) uses two native roots and one independent consumer. The module and consumer compiled locally with pinned Lean and Mathlib and the original `Core.lean`. Exact repository qualification is pending.

The literal core and Gaussian profile definitions, their homogeneity and covariance, and native certification of the ordered H3 anchor are open. The existing analytical anchor implication explains how that check will supply the nonzero `S:1` ray. The weighted graph membership and the source identification of the exact weighted-form ratio remain separate obligations. [Analytical nonzero argument](LITERAL_FIXED52_NONZERO_AND_SCALAR_MASS_2026_11_28.md) · [Weighted charge source review](local-exact/FIXED52_WEIGHTED_FORM_SOURCE_REVIEW_2026_11_29.md)
