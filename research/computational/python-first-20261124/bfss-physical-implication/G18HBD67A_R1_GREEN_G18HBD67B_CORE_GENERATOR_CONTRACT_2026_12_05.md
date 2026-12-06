# G18HBD67A R1 — GREEN_QUALIFIED

December 5, 2026 Pacific. [Run 47595429995](https://github.com/etblink/math/actions/runs/47595429995), [job 145911181946](https://github.com/etblink/math/actions/runs/47595429995/job/145911181946), attempt 1. Tested [exact candidate `6177f02ec6000dba864ef68f98c42bf1df8c26ac`](https://github.com/etblink/math/commit/6177f02ec6000dba864ef68f98c42bf1df8c26ac) on `main`.

Frozen preflight and 8,973 dependency jobs passed. All three native roots and the independent nonzero certificate report only `propext`, `Classical.choice` and `Quot.sound`. The final sentinel is `BFSS_G18HBD67A_FOUR_PLANE_HIGHEST_SPINOR_SOURCE_INDEPENDENT_STRICT_GREEN`.

| Tested source | Git blob |
|---|---|
| `P3AuxHardyG18HBD67AFourPlaneHighestSpinor.lean` | `7a8e2aae26f635a633805935882dbfdd2d62ad42` |
| `P3AuxHardyG18HBD67AFourPlaneHighestSpinorAudit.lean` | `c69b40a99145caf4f4a7e2d377f710a275ad1dfe` |
| `bfss-g18hbd67a-four-plane-highest-spinor-strict.yml` | `1ce294ad5d6c9cc0d73e21ed0add1b4898823a13` |

The qualified spinor is nonzero, has eigenvalue `+i/2` in each original paired plane, and has eigenvalue `2` for the sum with the original `−i` normalization. The [R1 contract](G18HBD66C_R1_GREEN_G18HBD67A_HIGHEST_SPINOR_CONTRACT_2026_12_05.md) records the original integral gamma binding and sign choice.

## Original evidence

Both provider ZIPs passed local SHA-256 and ZIP CRC verification. Both embed the tested commit, and all ten shared members agree byte-for-byte.

| Original ZIP | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [Qualification artifact 15964472825](../../../maintenance/artifact-audit/originals/run_47595429995_artifact_15964472825.zip) | 10,072 | `847658fc9ea782da7a6bcd89977502222c42be34e8eb16aded7325f4fa505fbc` | `6c9c9bdaa98e75b6ce717f0623e7012edfa2f7c2` |
| [Dependency artifact 15964158758](../../../maintenance/artifact-audit/originals/run_47595429995_artifact_15964158758.zip) | 8,469 | `7f8c2ced4b81e102c1876e2d6d1caa009712b800c72b3199a9b6cf0c08de2473` | `95f20e1f1f912e3dbac16f6a355545712f43ed4e` |

## G18HBD67B R1 — literal smooth-core generator binding

Status **CANDIDATE_PENDING_CI**. For an original smooth intertwining column `η`, form the actual smooth-core vector `f = ∑ a, fourPlaneHighestSpinor a • η a`. The candidate proves `originalFourPlaneGeneratorValue pairedAlgebraData f X = 2 • f X` at each original bosonic point `X`.

The orbital bridge expands the G18HBD66B velocity in original Euclidean coordinate vectors and uses `coordinateDerivative_apply` to recover the exact coordinate derivatives in G18HBD37. The Fock bridge uses the paired theta binding and regroups the original color contraction. The G18HBD66C infinitesimal column identity then gives the action on every column. Complex linearity contracts that identity against the G18HBD67A eigenvector, and the four normalized plane contributions sum to `2 • f X`.

The native roots are `nonStarOrbitalDerivative_eq_coordinateSum` and `pairedHighestSpinorCore_eigen`. The independent root combines the pointwise eigenvalue with the G18HBD59 regulated ninth-axis moment on the same literal smooth-core vector. Those are the two hypotheses used by the existing named mixed estimate. The [strict workflow](../../../../.github/workflows/bfss-g18hbd67b-highest-spinor-core-generator-strict.yml) uses the frozen parent, pinned sources and toolchain, and two native and one independent permitted-only axiom report. It dispatches manually on the exact approved `main` SHA.

The local source-interface check uses the exact G18HBD37 generator formula and the qualified donor statements. Strict repository qualification remains pending CI. The follow-on obligations are the named mixed inequality and scalar compression on the actual second-charge approximants, then closure on the second-charge graph limits.
