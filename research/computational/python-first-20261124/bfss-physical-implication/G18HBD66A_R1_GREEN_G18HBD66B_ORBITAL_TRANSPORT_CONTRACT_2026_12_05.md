# G18HBD66A R1 — GREEN_QUALIFIED

December 5, 2026 Pacific. [Run 47584779587](https://github.com/etblink/math/actions/runs/47584779587), [job 145877159673](https://github.com/etblink/math/actions/runs/47584779587/job/145877159673), attempt 1. Tested [exact candidate `dc57fdad328d20eb82719173eff4f8a2ddcd33ad`](https://github.com/etblink/math/commit/dc57fdad328d20eb82719173eff4f8a2ddcd33ad) on `main`.

Frozen preflight and the pinned dependency build passed with 9,135 jobs. The native source exited 0. All three native roots and the independent root report only `propext`, `Classical.choice` and `Quot.sound`. The final sentinel is `BFSS_G18HBD66A_ORIGINAL_FOCK_TRANSPORT_SOURCE_INDEPENDENT_STRICT_GREEN`.

| Tested source | Git blob |
|---|---|
| `P3AuxHardyG18HBD66AOriginalFockTransport.lean` | `a4f843bb68a1e4c43f680f6972558618a36b77f6` |
| `P3AuxHardyG18HBD66AOriginalFockTransportAudit.lean` | `6d65848e5a704b64a2cbc932f8a990658f74095e` |
| `bfss-g18hbd66a-original-fock-transport-strict.yml` | `5d0d4fb3d4b4d5c5c69a9ad2157ba6ee2e7bbdeb` |

The qualified operator theorem transports the original `(i,8)` Fock generator through the positive `(j,8)` quarter turn for distinct `i,j < 8`. The output is the literal `originalColorQuadratic` with coefficient `sourceSpinPlaneGenerator i j / 2`. The independent consumer checks the exact `(0,1)` instance. The [R1 contract](G18HBD66A_R1_ORIGINAL_FOCK_TRANSPORT_CONTRACT_2026_12_05.md) records the three native statements and their source donors.

## Original evidence

Both provider ZIPs passed local SHA-256 and ZIP CRC checks. Both embed the exact tested commit. All ten shared members agree byte-for-byte.

| Original ZIP | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [Qualification artifact 15960398206](../../../maintenance/artifact-audit/originals/run_47584779587_artifact_15960398206.zip) | 25,255 | `9ce88c971bd63a4ce2c770a4173602ea5472df62047d9d1d211417cedcbb4ee5` | `da034583b64c08a6923897caa6be7231c77f8a55` |
| [Dependency artifact 15960338248](../../../maintenance/artifact-audit/originals/run_47584779587_artifact_15960338248.zip) | 23,630 | `7a1a91e1df6e994bb5a3b68c898f3a7a31a5001491dd7d5a9f9283c740fbc678` | `13b4c2a999cc44fd1e32a1afb580f8da9cb6bd03` |

## G18HBD66B R1 — original orbital transport candidate

Status **CANDIDATE_PENDING_CI**. The orbital derivative in the original `(i,8)` plane comes from [G18HBD63 R1](G18HBD63_R1_GREEN_G18HBD64_MOVING_FOCK_DERIVATIVE_CONTRACT_2026_12_05.md). Write `q X = XQ` for the positive `(j,8)` orbital quarter turn. G18HBD45 and its G18E coordinate theorem identify `q` with the literal signed exchange. The candidate shows that the velocity of `q⁻¹(orbitalPlaneIsometry i t (q X))` at zero is the original bosonic vector with axis `i` equal to `−X_j`, axis `j` equal to `X_i`, and all other axes zero, at every color.

| Native root | Exact claim |
|---|---|
| `quarterTurn_orbitalVelocity` | Conjugation sends the G18HBD63 star-plane velocity to the two signed non-star coordinate components. |
| `conjugatedOrbitalCurve_hasDerivAt_zero` | The transported velocity is the derivative of the actual original isometry curve, conjugated by `q` and `q⁻¹`. |
| `movingNonStarSmoothColumn_hasDerivAt_zero` | The derivative of an original smooth-core function along the conjugated curve is its Fréchet derivative acting on that velocity. |

The independent consumer states the original curve for `(0,1)` and writes the three coordinate cases explicitly for every color. The [strict workflow](../../../../.github/workflows/bfss-g18hbd66b-original-orbital-transport-strict.yml) uses manual dispatch on the exact approved `main` candidate, with a frozen parent, source and donor pins, three native roots, one independent root and a strict sentinel. Local checks elaborate the proof bodies and consumer with the qualified donor interfaces on the pinned Lean and Mathlib revision. Strict qualification requires the complete CI dependency and source checks.

The [G18HBD65 R1 star-plane identity](G18HBD65_R1_GREEN_QUALIFIED_2026_12_05.md) and G18HBD66A Fock transport supply the other two ingredients for the smooth-column covariance join. The full non-star column identity, four-plane highest-weight identity, scalar compression and Hardy closure remain open.
