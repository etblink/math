# G18HBD68C R2 — GREEN_QUALIFIED

December 6, 2026 Pacific. [Run 47670068326](https://github.com/etblink/math/actions/runs/47670068326), [job 146146887783](https://github.com/etblink/math/actions/runs/47670068326/job/146146887783), attempt 1. Tested [exact candidate `b476286ebf162828a7957de0eb9a6697936006f5`](https://github.com/etblink/math/commit/b476286ebf162828a7957de0eb9a6697936006f5) on `main`.

Frozen preflight, 9,384 dependency jobs, three native theorem roots and the independent invariant-core consumer passed. The four roots report only `propext`, `Classical.choice` and `Quot.sound`. The final sentinel is `BFSS_G18HBD68C_CORE_ENERGY_COMPRESSION_SOURCE_INDEPENDENT_STRICT_GREEN`.

| Tested source | Git blob |
|---|---|
| `P3AuxHardyG18HBD68CCoreEnergyCompression.lean` | `8505fe645728f16105e0abc903e0f90198cdef3c` |
| `P3AuxHardyG18HBD68CCoreEnergyCompressionAudit.lean` | `afb2ffbe891b35b20dc6c66a9eed583136855a68` |
| `bfss-g18hbd68c-core-energy-compression-strict.yml` | `c67ffa0e796207b935c31bff2171b1af02729644` |

The original paired rotations preserve the normalized core energy. The core energy of any combination of an intertwining smooth column is the squared coefficient norm times the energy of any one column. Combining this with reciprocal mass compression proves the regulated Hardy estimate for each smooth column at every positive regulator. The independent consumer reads out the original normalized sixteen-charge sum on the invariant core. [R1 failure and R2 repair](G18HBD68C_R1_RED_R2_ABSTRACT_CHARGE_NORM_REPAIR_2026_12_06.md)

## Original evidence

Both provider ZIPs passed SHA-256, ZIP CRC and tested-commit verification. Their ten shared members match byte-for-byte.

| Original ZIP | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [Qualification artifact 15998067372](../../../maintenance/artifact-audit/originals/run_47670068326_artifact_15998067372.zip) | 52,549 | `49c38310c8194c17a11f80fe5b16237c5e09a7c0ebc24575ccc4363fde8aeeac` | `acbc5c13ea40bdeb8b5706d31430eb33d5c0c071` |
| [Dependency artifact 15997294823](../../../maintenance/artifact-audit/originals/run_47670068326_artifact_15997294823.zip) | 50,941 | `e5a64d122ebe6576464ffb46407fa2b6a9e9bb1c54229d6904306745ff59ea4e` | `df30738bb75b0fa8f975dc7a8286ad7b8c537420` |

## G18HBD68D R1 — original second-charge Hardy transfer

Status **CANDIDATE_PENDING_CI**. CSQE0 identifies the normalized original core energy with the squared output norm of any one original charge on the invariant core. This converts the G18HBD68C bound to the selected diagonal charge. At each positive regulator the reciprocal operator is continuous, so the norm inequality defines a closed set of input-output pairs. Simultaneous approximation by the covariant smooth columns places the target pair in that closed set.

The independent consumer uses the qualified G18HBD58 approximation theorem for (u) in the original Hamiltonian domain fixed by the paired rotation Haar projection. Its graph limit has input (Q_a u) and diagonal output (H u), with the original domains supplied by RD1B. It gives the individual regulated Hardy premise for RD1B on those Haar-fixed states.

The [strict workflow](../../../../.github/workflows/bfss-g18hbd68d-second-charge-hardy-transfer-strict.yml) pins both new sources and their donors, rebuilds the qualified approximation diagnostics, and checks two native roots and one independent consumer. Local interface checks used the pinned Lean and Mathlib with the original core definitions. Full repository qualification is pending CI.

The next obligation is to apply the RD1B aggregate bound on the Haar-fixed domain and bind it to the weighted range argument and the exact fixed trial.
