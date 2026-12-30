# Casimir and Ward identities, and the low-degree source identities

2026-12-30. Mathematical Assistant (Claude), for the Mathematics Project Lead. Answers [FIXED52_CASIMIR_WARD_REDUCTIONS](../zero-modes-20261223/FIXED52_CASIMIR_WARD_REDUCTIONS_2026_12_30.md), baseline `b34570f6`.

Labels: **L** local strict Lean, **A** analytical, **C** exact finite computation, **H** estimate or expectation. Nothing here is qualified. **No zero mode is proved to exist.**

## Summary

1. All five items are proved in Lean (L), for the literal gamma matrices, operators, seed, rows and frozen records. Your formulas, signs and constants are correct as stated.
2. The 18 records hold at **every** configuration with constant `N = 1`. They are also proved in the exact form that the original O5 consumer takes as hypotheses.
3. `ℬ(Y s) = −16 Y s` holds against every left field. The 32 `β` premises with right degree one now follow from the mass premises. Eight of them are unconditional.
4. The alternating four-index check is not needed. One Fierz identity of the literal gammas replaces it.
5. The fourth anchor moment cost 497 s and 1.6 GB, plus 10 s for its table.

## Results (L)

Conventions as in your note: `K_ia = X(γⁱ⊗E_a)`, `C_a = X(1⊗E_a)`, `S_ij = X(γⁱγʲ⊗1)`, `X_M = i θᵀMθ`, `Y = K/√2`.

| Item | Statement | Name |
|---|---|---|
| 1 | `[D M, D N] = 2 D[M,N]` for skew `M, N`, in any CAR algebra | `CarBilinear.bracket` |
| 1 | **`Σ K² + 3 Σ C² + Σ_{i<j} S² = 1440`** | **`CasimirAlgebra.casimir`** |
| 1 | double commutators `200 K`, `8 K`, `128 K` | `double_K`, `double_C`, `double_S` |
| 1 | `originalTrialK a i = K_ia`, factor 1 | `LiteralGenerators.K_literal` |
| 1 | `planeK i = −(i/4) S_i8` (`i ≠ 8`), `sourceFiberFermionColorGenerator c = −(i/√2) C_c` | `plane_literal`, `colour_literal` |
| 1 | all 36 rotation and 3 colour generators kill the literal seed | `seed_S`, `seed_C` |
| 2 | `‖B² literalPackedSeed‖² = 47465693184` | `SecondSquares.packed_second_norm` |
| 2 | **`‖Y(e₈₀)² s‖² = 48512/33`** | **`LowRecords.fourth_moment`** |
| 3 | `‖Y(x)² s‖² = (48512/33) s² + (14568/11) u`, all `x` | `form_two` |
| 3 | 3 mass and 3 `τ` records, degree two | `mass_two`, `tau_two` |
| 3 | 4 mass and 4 `τ` records, degrees one and three | `mass_cross`, `tau_cross` |
| 3 | 4 Yukawa records, one-sided and as the native `yG` | `yukawa_side`, `yukawa_low` |
| 4 | the decomposition of the traceless correction coefficient into `[Y_p,Y_q]`, rotations and colour | `CasimirAlgebra.ward`, `A_literal` |
| 4 | **`bG(P, Y s) = −16 gM(P, Y s)` for every field `P`** | **`beta_field`, `beta_one`** |
| 4 | 32 frozen `β` records `= −8 ×` mass records (16 nonzero) | `beta_frozen`, `beta_count` |

`gram_one` also gives `‖K_p s‖² = 160/3` from the Casimir value alone. This is your `80/3` again, without the packed certificate. The unit norm of the seed is still the kernel computation.

## Link to the O5 consumer (item 5, L)

`native_commonS_bridge` and `native_corr_bridge` assume identities for `rowPair`, `tauR`, `rowPairY … Yn` and `betaR … Btn` with `core = originalTrialCore`. In `ConsumerBridge`:

- The left sides equal `gM`, `gT`, the one-sided Yukawa form and `bG` of the literal sections, for **every** section pair and every vector (`rowPair_eq`, `tauR_eq`, `rowPairY_eq`, `betaR_eq`).
- The right sides equal the frozen polynomials for **all 256 ordered pairs** (`massPoly_eq`, `tau_scal`, `yPoly_eq`, `beta_scal`).

So any later identity proved in the reduced form transfers to the consumer at no cost, for these four families. Proved there with `N = 1`:

| Consumer premise | Ordered pairs | Name |
|---|---:|---|
| mass | 16 of 256 | `O5_mass` |
| `τ` | 16 of 256 | `O5_tau` |
| Yukawa | 8 of 256 | `O5_y` |
| `β` | 8 of 256 | `O5_beta` |
| `β` from mass, right degree one | 32 of 256 | `O5_beta_of_mass` |

The mass and `τ` counts include the four degree-one pairs of the previous branch. The `ν`, `t` and `v` premises are not linked.

## Method, where it differs from your note

- **Casimir identity.** Let `W = Σ K⊗K + 3 Σ C⊗C + Σ S⊗S`. If its cyclic sum over three indices vanishes, a short CAR calculation gives `Σ W θθθθ = ½ Σ W_ijji`, a scalar (`CarBilinear.quartic`). The cyclic identity reduces, through `Σ_a ε_abc ε_ade`, to one identity in spin space:
  `Σ_{i<j}(γⁱγʲ)_{αβ}(γⁱγʲ)_{γδ} = P(αγ|βδ) − P(αδ|βγ)`, `P(αβ|γδ) = Σᵢ γⁱ_{αβ}γⁱ_{γδ} + 3δ_{αβ}δ_{γδ}`.
  Both sides vanish unless `α⊕β⊕γ⊕δ = 0`, so the kernel evaluates 4,096 quadruples instead of 194,580.
- **Quartic form.** I did not use a singular value decomposition. On the compact set of points with the same `f, s, u`, maximize `3x₀₀ + 2x₁₁ + x₂₂`. Stationarity under plane rotations forces a diagonal point (`DiagonalForm.diagonal`). This works for any continuous invariants of any degree. Invariance comes from the generators, not from the group donors.
- **Second coefficient.** `β` follows from an exact second difference at the anchor over 27 directions. It needs `Σ_e ‖Y(x)Y_e s‖² = 644·(80/3) s`, which your note obtains by invariance. Here it is proved from the generator commutators (`gram_two`), without finite rotations.
- **Second pass of `B`.** `B seed` has only 17,856 nonzero records. The table is generated, and the kernel accepts it because the squares of the difference sum to zero. The same block certificate is then applied to the table (`SwapTwice.swap_rep`, any source).

## Cost, measured

| Step | Time | Own memory |
|---|---:|---:|
| Fierz identity, all of `GammaFierz` | 60 s | 1.1 GB |
| algebra, invariance and field files | 5–38 s each, `FieldPackage` 117 s | at most 2.3 GB |
| table of `B seed` | 10 s | small |
| **`SecondSquares`: table check and `B²`** | **497 s** | **1.6 GB** |
| 18 records and Ward dependencies | 71 s | 3.0 GB |
| consumer link, 256 pairs in four families | 33 s | 1.7 GB |

Two compilations ran at a time on a two-core machine, so these are upper estimates for one free core. The consumer link needs the compiled original request-value modules (33 files, 13–393 s each here).

## Failed approaches, preserved

- `decide` on the Fierz identity with nested `Finset` sums needs about 0.05 s per quadruple. All 4,096 in one theorem ran out of memory while other jobs were running. Sums over the at most four matching pairs, in 16 theorems, work.
- One theorem `∀ l ∈ sections, ∀ r ∈ sections, _ ∧ _ ∧ _ ∧ _` for the row tables ran out of memory. A Boolean `List.all` per family takes 4–7 s.
- Statements about `Module.End ℂ (Fermion 2)` or `inner ℝ` at the literal carrier time out or use more than 6 GB, because two module structures are compared by unfolding `2²⁴`. Generic wrappers (`Kv`, `Sv`, `Cv`, `lsum`) on a symbolic space avoid it.
- My first check script omitted the term `2q(e₈₀)` in the second difference. The comparison with the records failed at once; the Lean statement was not affected.

## Evidence

[`LOCAL_RECEIPT_2026_12_30.json`](LOCAL_RECEIPT_2026_12_30.json): strict compile, `leanchecker`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and 24 rejected altered statements. The replay reused compiled donors, so it is not a clean build. [`checks/fierz_and_quartic.py`](checks/fierz_and_quartic.py) checks the Fierz identity, the cyclic identity on all `48⁴` quadruples and the 18 records without Lean (C).

Dependencies: `CasimirAlgebra` and `GramAction` (items 1 and 4 before the literal binding) have complete source in the checkout, 205 and 216 modules outside Mathlib. `SecondSquares`, `LiteralGenerators`, `LowRecords` and `ConsumerBridge` depend, through existing donors, on two archived modules without source: `BFSSFixed52GlobalAudit` and `GlobalConsumer`. `LowRecords` also uses my earlier local files `DegreeOne`, `AnchorMoment`, `RadialGram`, `LiteralSections` and `ReducedSource`.

The seed input is the existing annihilation by the planes `(i,8)` and the colours 1, 2 (`original_fixed52_nonzero_annihilation`, `frozenFiber_two_generators_zero`). I took these donors as they are and did not re-examine their qualification.

## Open

- Native vanishing of the mass and `β` pairs with right degree one and even left degree. The 16 frozen records are zero, but only `β = −8 × mass` is proved.
- `ν`, `t`, `v`, all sections with `Φ` or `H₃`, and all remaining pairs. The shifted-derivative identities of your Section 4 were not touched.
- The full O5 premises, the numerical margin and the existence argument are unchanged.

## Recommended next step

Sections built from `Y` alone, of total degree six: `‖Y³ s‖²`, `⟨Y² s, Y⁴ s⟩` and the matching Yukawa pairs. `DiagonalForm.diagonal` already reduces them to a symmetric form in `s³, s u, v`, and the sixth anchor moment should cost about the same as the fourth (H). What is missing is two further scalar relations. I would first settle on paper whether commutator identities supply them, or whether one packed evaluation at a rank-two and a rank-three point is needed.
