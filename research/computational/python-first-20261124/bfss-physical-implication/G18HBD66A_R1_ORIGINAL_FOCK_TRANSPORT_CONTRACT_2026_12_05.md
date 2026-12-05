# G18HBD66A R1 — original Fock generator transport

December 5, 2026 Pacific. Status **CANDIDATE_PENDING_CI**. The parent on `main` is `a4234ad862a4bdc5731c5fe09a5993beb5d4e835`.

G18HBD66A isolates the Fock operator identity needed for non-star-plane covariance. It generalizes G18HBD4 theta conjugation to the original color-contracted quadratic at any angle and for any real spin coefficient matrix. For distinct `i,j < 8`, conjugating the original `(i,8)` generator by the positive `(j,8)` quarter turn gives the literal color-contracted quadratic with coefficient `sourceSpinPlaneGenerator i j / 2`.

## Proof obligations

| Native root | Proof and original-source inputs |
|---|---|
| `pairedColorQuadratic_conjugation` | Regroup the finite sums one spin index at a time in an abstract complex algebra, then use G18HBD4 and G18HBD7 on the actual paired theta and unitary. The coefficient transforms as `S C Sᵀ`. |
| `quarterTurn_generator_coefficient` | Use the G18HBD44 positive quarter-turn formula and source Clifford relations. With `A = γ_iγ_8`, `B = γ_jγ_8` and `D = γ_iγ_j`, the identities `BA = D` and `DB = A` intertwine `A` and `D` by `I + B`. G18HBD7 orthogonality turns this into conjugation. The source coefficient on each side is one quarter of the corresponding Clifford product. |
| `pairedNonStarFockGenerator` | Use G18HBD24 to identify the input `planeK` with the literal color quadratic, then transport its coefficient with the first two results. |

The independent consumer states the equality between the actual color quadratics in `(0,8)` and `(0,1)`, with the original positive `(1,8)` unitary and its adjoint on the left. It binds the input and output coefficients directly to `pairedAlgebraData`.

## Qualification contract

The [strict workflow](../../../../.github/workflows/bfss-g18hbd66a-original-fock-transport-strict.yml) is manually dispatched on `main` with the candidate's full commit SHA. It pins the two source blobs, direct imports, key donor blobs, Lean 4.34.1 and the existing Mathlib revision. Qualification requires a dependency build, all three native and one independent axiom reports, permitted axioms only, and the `BFSS_G18HBD66A_ORIGINAL_FOCK_TRANSPORT_SOURCE_INDEPENDENT_STRICT_GREEN` sentinel. The workflow preserves dependency and final evidence on success or failure.

Local checks use the pinned Mathlib cache. The abstract finite-sum proofs compiled, and the complete candidate proof bodies and consumer elaborated in a source-interface check with the qualified donor signatures supplied as assumptions. The exact repository dependency build and strict source qualification remain pending CI.

The [G18HBD65 R1 qualification](G18HBD65_R1_GREEN_QUALIFIED_2026_12_05.md) supplies the pointwise star-plane identity and records the exact sign checks. The orbital velocity transport and the full smooth-column conjugation remain the next obligations before the four-plane highest-weight identity.
