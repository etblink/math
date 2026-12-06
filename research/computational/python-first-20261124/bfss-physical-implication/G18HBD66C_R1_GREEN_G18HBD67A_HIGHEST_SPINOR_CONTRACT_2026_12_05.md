# G18HBD66C R1 — GREEN_QUALIFIED

December 5, 2026 Pacific. [Run 47592115666](https://github.com/etblink/math/actions/runs/47592115666), [job 145900656187](https://github.com/etblink/math/actions/runs/47592115666/job/145900656187), attempt 1. Tested [exact candidate `10f232504c71eb27a5cfc7bf54fc4cbdf565bb18`](https://github.com/etblink/math/commit/10f232504c71eb27a5cfc7bf54fc4cbdf565bb18) on `main`.

Frozen preflight and all 9,363 dependency jobs passed. `pairedInfinitesimalNonStarColumn` and the independent `original_zero_one_infinitesimal_column` both report only `propext`, `Classical.choice` and `Quot.sound`. The final sentinel is `BFSS_G18HBD66C_INFINITESIMAL_NON_STAR_COVARIANCE_SOURCE_INDEPENDENT_STRICT_GREEN`.

| Tested source | Git blob |
|---|---|
| `P3AuxHardyG18HBD66CInfinitesimalNonStarCovariance.lean` | `51e479a1b438b2bc455bd7a6cb5abe4a9d07e858` |
| `P3AuxHardyG18HBD66CInfinitesimalNonStarCovarianceAudit.lean` | `c34b2bc894c5ec21fdcdb2070603aa91ecab372a` |
| `bfss-g18hbd66c-infinitesimal-non-star-covariance-strict.yml` | `ee24af53765a9fe46d8d19cd1b829339a37e48c9` |

The native result gives the full pointwise infinitesimal column covariance on the original smooth core for distinct axes `i,j < 8`, under `PairedSmoothColumnIntertwines`. The independent `(0,1)` consumer writes the original Fock and spin coefficients and both signed orbital components explicitly. The [R1 contract](G18HBD66B_R1_GREEN_G18HBD66C_NON_STAR_COVARIANCE_CONTRACT_2026_12_05.md) records how G18HBD65, G18HBD66A and G18HBD66B supply the three inputs.

## Original evidence

Both provider ZIPs passed local SHA-256 and ZIP CRC verification. Both embed the exact tested commit, and all ten shared members agree byte-for-byte.

| Original ZIP | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [Qualification artifact 15964152113](../../../maintenance/artifact-audit/originals/run_47592115666_artifact_15964152113.zip) | 50,866 | `0e628841b4f947407500f4b0af46ff4ac8eeca3ee685d8650d4c42826b2f9052` | `2a73da8647e7d4c8f6400e4aec0670a0e230ac59` |
| [Dependency artifact 15964490677](../../../maintenance/artifact-audit/originals/run_47592115666_artifact_15964490677.zip) | 49,267 | `f8bb71c6c0dd41255fd0b4f5c8499dbef4a786203ebacc893bd59860417a2920` | `cf68825954c3416c892203d62d0e155d087b47e4` |

## G18HBD67A R1 — original four-plane highest spinor

Status **CANDIDATE_PENDING_CI**. The [exact projector audit](local-exact/FIXED52_COMPACT_REDUCTION_AND_SECOND_CHARGE_HARDY_2026_11_29.md) fixes the orientation of the positive joint weight. For `P_t = γ_(2t) γ_(2t+1)`, the column at index `8` of the Gaussian-integer numerator `∏_t (I − i P_t)` is nonzero. Dividing that column by two gives the primitive Gaussian-integer vector used in the candidate. Its squared coordinate norm is eight and its coordinate at index `8` is one.

The candidate extracts the integral matrices underlying the original public `FCP.BFSSGamma9.gamma` through its cast definition. Kernel reduction verifies `P_t Re(w) = −Im(w)` and `P_t Im(w) = Re(w)` on all four planes. The paired source gamma bindings transport the result to `sourceSpinPlaneGenerator = P_t / 2`. Each spin term therefore acts on `w` by `+i/2`, and summing the four terms with the original `−i` normalization gives `2w`.

The three native roots check each plane's eigenvalue, the summed weight, and the coordinate at index `8`. The independent consumer checks the nonzero witness and the literal normalized four-plane spin sum. The [strict workflow](../../../../.github/workflows/bfss-g18hbd67a-four-plane-highest-spinor-strict.yml) requires three native and one independent permitted-only axiom report at the exact approved `main` commit, with frozen source and toolchain pins. It dispatches manually.

The local interface check uses the exact original signed-permutation gamma definitions on the pinned Lean and Mathlib revision. The exact repository import build and strict qualification remain pending CI. The next source obligation is to contract G18HBD66C against this spinor and identify the result with G18HBD37's literal `originalFourPlaneGeneratorValue` on the original smooth-core combination. That binding is the hypothesis needed by the already-qualified mixed estimate.
