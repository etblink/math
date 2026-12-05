# G18HBD65 R1 — GREEN_QUALIFIED

December 5, 2026 Pacific. [Run 47579497471](https://github.com/etblink/math/actions/runs/47579497471), [job 145860454276](https://github.com/etblink/math/actions/runs/47579497471/job/145860454276), attempt 1. Exact `main` candidate [`a9c160e632be7399f74d4753af151727c5b0ea32`](https://github.com/etblink/math/commit/a9c160e632be7399f74d4753af151727c5b0ea32).

| Check | Result |
|---|---|
| Frozen preflight and pinned environment | Passed |
| Dependency build | 9,360 jobs passed |
| Native source | Exit 0, 2/2 roots |
| Independent original-source consumer | 1/1 root |
| Axiom reports | All three use only `propext`, `Classical.choice` and `Quot.sound` |
| Qualification sentinel | `BFSS_G18HBD65_INFINITESIMAL_STAR_COVARIANCE_SOURCE_INDEPENDENT_STRICT_GREEN` |

| Tested file | Git blob |
|---|---|
| [Native source](https://github.com/etblink/math/blob/a9c160e632be7399f74d4753af151727c5b0ea32/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD65InfinitesimalStarCovariance.lean) | `289130ed7ee65473d2b6853213587e013876597b` |
| [Independent consumer](https://github.com/etblink/math/blob/a9c160e632be7399f74d4753af151727c5b0ea32/lean/diagnostics/P3AuxHardyG18HBD65InfinitesimalStarCovarianceAudit.lean) | `1737e102fec0d28622a968fa10845e300a661c47` |
| [Strict workflow](https://github.com/etblink/math/blob/a9c160e632be7399f74d4753af151727c5b0ea32/.github/workflows/bfss-g18hbd65-infinitesimal-star-covariance-strict.yml) | `5b3b02327e21623954298f7d450e4cf8fb419524` |

The two native declarations are `FCP.BFSSP3AuxHardyG18HBD65.spinColumn_hasDerivAt_zero` and `FCP.BFSSP3AuxHardyG18HBD65.pairedInfinitesimalStarColumn`. The independent declaration `FCP.BFSSP3AuxHardyG18HBD65Independent.original_star_zero_column` specializes to `(0,8)` and checks the literal `originalColorQuadratic` coefficient, orbital derivative and spin sum. Eligible smooth columns satisfy `PairedSmoothColumnIntertwines`. The qualified identity holds for each star plane `(i,8)` and each column and bosonic point. It joins [G18HBD61 all-angle covariance](G18HBD61_R1_GREEN_QUALIFIED_2026_12_05.md), [G18HBD62 factor derivatives](G18HBD62_R6_GREEN_QUALIFIED_2026_12_05.md), the [G18HBD63 orbital derivative](G18HBD63_R1_GREEN_G18HBD64_MOVING_FOCK_DERIVATIVE_CONTRACT_2026_12_05.md) and the [G18HBD64 Fock derivative](G18HBD64_R2_GREEN_G18HBD65_INF_STAR_CONTRACT_2026_12_05.md) by uniqueness of the derivative. The G18HBD64 R1 RED remains recorded in the preceding gate history.

## Original CI evidence

Both ZIPs passed local SHA-256 and ZIP CRC verification and contain the tested candidate SHA. All ten shared members agree byte-for-byte. The full qualification ZIP contains the native and independent axiom reports and strict sentinel.

| Original ZIP | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [Qualification artifact 15958074919](../../../maintenance/artifact-audit/originals/run_47579497471_artifact_15958074919.zip) | 50,062 | `8e18ed885fad14da380a37c895a6489253f7ac7c499878e5c3c290fca0e58bef` | `b433daba7b9706d7cc0aabc9c9cf87fdc7fa69c1` |
| [Dependency artifact 15958144721](../../../maintenance/artifact-audit/originals/run_47579497471_artifact_15958144721.zip) | 48,468 | `337b35bee09cca1e6b1f68a801ea3e50a3575af1cafb7a884a4c98e1def1b1a3` | `76a703ad566c77bae06f7feba2fc383b12e1695a` |

## G18HBD66 — analytical target for non-star transport

For distinct `i,j < 8`, use the positive `(j,8)` quarter turn. Write its original orbital, Fock and spin factors as `Q`, `U` and `S`, with `(Tf)(X) = U f(XQ)`. Conjugate the qualified star-plane differential operator `L_i f(X) = K_i f(X) + Df(X)(X J_i8)` by `T`. For the orbital part, the chain rule gives `X Q J_i8 Q⁻¹`, where `Q J_i8 Q⁻¹ = E_ij − E_ji`. In particular, the resulting velocity has components `v_i = −X_j` and `v_j = X_i`.

For the spin part, specialize G18HBD6 `finite_source_gammaTwo_intertwining` and its G18HBD5 gamma-column donor using the G18HBD44/G18HBD45 positive quarter-turn formulas. Conjugation fixes `γ_i` and sends `γ_8` to `γ_j`, so `S A_i8 S⁻¹ = A_ij = γ_i γ_j / 2`. For the Fock part, use G18HBD4 `paired_theta_conjugation` on both theta factors in `originalColorQuadratic`, with `pairedAlgebraData_theta` identifying the literal `pairedTheta` factors. Unitary cancellation between the factors and finite sum regrouping give the coefficient transform `C ↦ S C Sᵀ`, with color fixed. G18HBD24 supplies `K_i = originalColorQuadratic(A_i8/2)`. Orthogonality then yields the literal Fock operator `originalColorQuadratic(A_ij/2)`.

For a covariant smooth column, G18HBD61 gives `Tη = ηS`, hence `T⁻¹η = ηS⁻¹`. Apply G18HBD65 to `L_iη` and use linearity with the constant spin coefficients to obtain `(T L_i T⁻¹)η = η S A_i8 S⁻¹`. The independent consumer should specialize to `(0,1)` and state the literal paired color-quadratic term, the two signed orbital velocity components and the source spin sum.

An exact integer check used the signed permutations in [`SU2RealGammaProbe.lean`](https://github.com/etblink/math/blob/a9c160e632be7399f74d4753af151727c5b0ea32/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean), blob `b9b8192055c70f0d001d7982669b9823c55562ed`. It checked all 56 ordered non-star planes for the orbital and spin conjugations and all 168 corresponding color coefficient blocks. Reversing the quarter turn negated the generator in all 56 ordered planes. For the spin check, the integer matrix `B = I + γ_jγ_8` satisfies `S = B/√2`; the checked equation was `B (γ_iγ_8) Bᵀ = 2γ_iγ_j`. The matrix check covers the signs and coefficients. The native operator identity, independent consumer, four-plane highest-weight identity, scalar compression and Hardy closure remain open.
