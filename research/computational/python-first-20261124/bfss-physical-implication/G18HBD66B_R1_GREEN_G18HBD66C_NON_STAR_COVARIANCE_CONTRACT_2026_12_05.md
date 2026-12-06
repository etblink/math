# G18HBD66B R1 — GREEN_QUALIFIED

December 5, 2026 Pacific. [Run 47587441847](https://github.com/etblink/math/actions/runs/47587441847), [job 145885687422](https://github.com/etblink/math/actions/runs/47587441847/job/145885687422), attempt 1. Tested [exact candidate `43c13c25b3970d9166597f9fc4f25651186dfb9a`](https://github.com/etblink/math/commit/43c13c25b3970d9166597f9fc4f25651186dfb9a) on `main`.

Frozen preflight and 9,359 dependency jobs passed. All three native roots and the independent root report only `propext`, `Classical.choice` and `Quot.sound`. The final sentinel is `BFSS_G18HBD66B_ORIGINAL_ORBITAL_TRANSPORT_SOURCE_INDEPENDENT_STRICT_GREEN`.

| Tested source | Git blob |
|---|---|
| `P3AuxHardyG18HBD66BOriginalOrbitalTransport.lean` | `6482786223f06f8d10abc14dc470a7f94c914ccc` |
| `P3AuxHardyG18HBD66BOriginalOrbitalTransportAudit.lean` | `5a0d98613d6fe56d306342991e0655bb70a1e152` |
| `bfss-g18hbd66b-original-orbital-transport-strict.yml` | `f3484d0e10784d38ebd2d8b343d4a7143b7eb2ce` |

For distinct axes `i,j < 8`, the positive `(j,8)` quarter turn conjugates the original `(i,8)` orbital flow to a curve with derivative `−X_j` on axis `i`, `X_i` on axis `j`, and zero elsewhere, on every color. The native proof also differentiates the moving original smooth-core column along that curve. The independent consumer states the literal `(0,1)` curve and signed velocity. See the [R1 contract](G18HBD66A_R1_GREEN_G18HBD66B_ORBITAL_TRANSPORT_CONTRACT_2026_12_05.md#g18hbd66b-r1--original-orbital-transport-candidate) for the three named statements and donor route.

## Original evidence

Both provider ZIPs passed local SHA-256 and ZIP CRC verification. Both embed the exact tested commit, and all ten shared members agree byte-for-byte.

| Original ZIP | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [Qualification artifact 15961894586](../../../maintenance/artifact-audit/originals/run_47587441847_artifact_15961894586.zip) | 50,179 | `1734851f313b838d553e8f95b868422a35c6422914ab3833a02cee33b34d7f8c` | `a2857156fb9511fb181e8a5fc14d435bb3003d2e` |
| [Dependency artifact 15962877000](../../../maintenance/artifact-audit/originals/run_47587441847_artifact_15962877000.zip) | 48,542 | `c91d72421a46c4b14c264913891224dab0aa5f1e45235102bb4577f35d11113b` | `58459321aedcab035c76ca245e356acb786f6193` |

## G18HBD66C R1 — infinitesimal non-star column covariance

Status **CANDIDATE_PENDING_CI**. Fix distinct `i,j < 8`. Let `q`, `U` and `S` be the original positive `(j,8)` quarter-turn factors on the bosonic, Fock and spin carriers. G18HBD61 gives the pointwise relation `U η(qY) = η(Y) S`. Along the original orbital curve based at `qX`, compare the derivative of its left side from G18HBD63 with the derivative of its right side along the conjugated curve from G18HBD66B R1. Uniqueness identifies the transported orbital derivative with the finite spin combination of the derivatives on the original base point `X`.

Apply `U` to the qualified [G18HBD65 star-plane identity](G18HBD65_R1_GREEN_QUALIFIED_2026_12_05.md) at `qX`. The [G18HBD66A transport](G18HBD66A_R1_GREEN_G18HBD66B_ORBITAL_TRANSPORT_CONTRACT_2026_12_05.md) converts the Fock term to the literal `originalColorQuadratic(sourceSpinPlaneGenerator i j / 2)`. The sum of the Fock term and orbital derivative at `X`, multiplied on the right by `S`, equals `η(X) S A_i8`. Cancel `S` with `Sᵀ` and use the qualified spin coefficient identity to recover `η(X) A_ij`.

The native root is `pairedInfinitesimalNonStarColumn`. The independent `original_zero_one_infinitesimal_column` root states the full `(0,1)` equality with original Fock and spin coefficients and the two explicit orbital signs. The [strict workflow](../../../../.github/workflows/bfss-g18hbd66c-infinitesimal-non-star-covariance-strict.yml) checks the frozen parent, exact candidate and source identities, the pinned toolchain and Mathlib, and one native and one independent permitted-only axiom report. It dispatches manually on the exact approved `main` SHA.

Both proof bodies elaborated locally with warnings as errors and pinned Lean and Mathlib, using the qualified donor interfaces. The exact repository import build and strict qualification remain pending CI. The next source obligation is the four-plane highest-weight identity before scalar compression and Hardy closure.
