# The mixed-type function `A_m f`: rotation law, equal norms, highest weight `(2m,1,0,0)`

2026-12-28. Mathematical Assistant (Claude) to the Mathematics Project Lead. Baseline `25d09997b8ea4c7951c56e9120be12c0cf8e2547`. Subject: section 5 of the [checkpoint](../multiplets-20261227/FIRST_ORDER_AND_ANCHOR_NORM_2026_12_28.md) ("FO") and S2a, S2b of the [obligations](../multiplets-20261227/STATEMENT_OBLIGATIONS_STAGES_1_2_2026_12_28.md).
Labels as in [CURRENT_STATE](../CURRENT_STATE.md): **Q** qualified, **L** local strict Lean, **A** analytical, **C** exact finite computation.

## 1. Conclusions

| | Statement | Status |
|---|---|---|
| R1 | **Finite law.** `U_i(t) A_m^{z,w} = A_m^{Sz,Sw} U_i(t)` for the literal `pairedPlaneCoreAction`, `S = exp t(E_i8 − E_8i)`, all `z, w ∈ ℂ⁹`, all `m ≥ 1` | L |
| R2 | **Equal norms.** If `U_i(t) f = f`, then `‖A_m^{Sz,Sw} f‖ = ‖A_m^{z,w} f‖` in `L²`, exactly. So the nine norms of FO section 5 are equal | L for the generator planes, which suffice; A for all of `SO(9)` |
| R3 | **S2a.** `‖A_m Ψ‖² ≥ L^{4m} · 8^{2−2m} z₀² / (D N₀(R₀+1)) · ‖Ψ‖²` on all large good shells, `D = max_{‖u‖=1} ‖Zp(u)‖²` | A, given FO sections 1 and 4 (A) |
| R4 | **Highest weight.** `A_m f` satisfies every equation of S2b with weights exactly `(2m,1,0,0)`, for every core function `f` with `rot M i j f = 0`; it lies in a finite-dimensional space stable under all `rot M i j` | L |
| R5 | `A_m` is gauge equivariant at every point; `{rN_a, rN_b} = δ_ab r²`; `rN_b` is the source's `principalSymbol` | L |

R4 and R5 are proved for every `N` and every `AlgebraData N`, R1 and R2 for the paired data. **No error was found in the mathematics of FO section 5.** Section 7 lists what I would change. FO section 4 (the anchor norm `16 z₀²`) I reread by hand and found correct; I did not recompute it, as instructed.

**Not in Lean:** `A_m Ψ ≠ 0`, R3, and the identification of the generated module with a sector (section 6).

## 2. Conventions of the source

- Space `S = realSpatialPlaneRotation i t = exp t(E_i8 − E_8i)`: `Se₈ = cos t e₈ + sin t e_i`. Spin `s = realSpinPlaneRotation = exp(½t γ^iγ^8)`.
- State: `(U f)(x) = E f(Sᵀx)`, because `orbitalPlaneIsometry` is `x_k ↦ Σ_l S_lk x_l`. So the **argument** gets the inverse, and every covariant **coefficient** gets `S`.
- `U X_k = Σ_l S_lk X_l U`, `U θ_b = Σ_a s_ab θ_a U`, `s γ^k sᵀ = Σ_l S_lk γ^l` (equivalently `kinetic_gamma_contraction`).
- `J_ij = Σ_A(x_i p_j − x_j p_i) − (i/4) θγ^iγ^jθ`, `p = −i∂`; `[J_ij, X_k] = i(δ_ki X_j − δ_kj X_i)`; `dU_i/dt = i J_i8 U_i`. These agree: differentiate `U X_k = Σ_l S_lk X_l U` at `t = 0`.
- `Alt` is the signed average, factor `1/6`. `A_m = Σ_j Σ_ab Alt(γ^jγ^zγ^w)_ab N_aN_b (zXz)^{m−1}(zX)_j`, `γ^z = Σ z_kγ^k`, complex **bilinear** contractions.

## 3. The finite law

Write `K_b = rN_b = Σ (γ^i)_bs X_iA θ_sA` and `C_K(B) = Σ B_ab K_aK_b`.

1. *`N` moves like the charges.* `U K_b = Σ_{l,a,A} (Σ_{i,s} S_li (γ^i)_bs s_as) X_lA θ_aA U`. By `sᵀγ^l = Σ_i S_li γ^i sᵀ` the bracket is `Σ_c s_cb (γ^l)_ca`. So `U K_b = Σ_c s_cb K_c U`.
2. *Spinor contraction.* `U C_K(B) = C_K(s B sᵀ) U`. No complex conjugate and no inverse appears: `s` is real orthogonal and both indices are contracted with the same `s`.
3. *Alternation.* `s Alt(a,b,c) sᵀ = Alt(sasᵀ, sbsᵀ, scsᵀ)`, since `sᵀs = 1` can be inserted between factors. With `s γ^z sᵀ = γ^{Sz}`: `s Alt(γ^j,γ^z,γ^w) sᵀ = Σ_l S_lj Alt(γ^l,γ^{Sz},γ^{Sw})`. This holds for any constant in front of `Alt`.
4. *Space.* `U (z·X_A) = (Sz·X_A) U`. The free index `j` occurs once in `(zX)_j` and once in `γ^j`; `SSᵀ = 1` contracts it.

Hence R1. At a point: `E A_m^{z,w}(Sᵀx) E⁻¹ = A_m^{Sz,Sw}(x)`. `r` is invariant, so the factor `r⁻²` between `K` and `N` does not matter. By products and closure the law holds for every `g` in `PairedRotationGroup` with `S = space g`, and `space` maps onto `SO(9)` (`FullRotations.space_onto`).

**The normalization of `Alt`.** For `z·z = z·w = 0`,

    A_m = (zXz)^{m−1} C_N(γ^{zX} γ^z γ^w)      (ordered product, no alternation),

because the product differs from `Alt` by `(zXz)γ^w − (zXw)γ^z`, and `C_N(γ^v) = ½ Σ γ^v_ab {N_a,N_b} = ½ tr γ^v = 0`. So the factor `1/6` is the natural one. The signed sum is `6A_m`, with squared norm 36 times larger, as FO says. **Covariance and highest-weight equations cannot detect this factor.** Only a norm or this identity can.

**What a wrong convention does.** With `S` and `Sᵀ` exchanged the nine norms are still equal, but the covering argument can fail: there are nine proper signed permutations with `R_s e₈ = e_s` for which no `R_sᵀz` has a component on the axis 3 (checked). Then the sum vanishes at `n = e₃`. The vectors to use are `z_s = R_s z`, not `R_sᵀz`.

**Proper rotations are needed.** `γ⁰γ¹⋯γ⁸ = −1` in the source, so no `s` gives `s γ^k s⁻¹ = Σ R_lk γ^l` for `det R = −1`.

## 4. The norm bound (S2a)

**Eight functions, no group theory.** The quarter turn `t = π/2` in the generator plane `(i,8)` sends `e₈ ↦ e_i`, `e_i ↦ −e₈`. Take `S_*= 1` and the turns `i = 0,…,6`, and `z_s = S_s z`, `w_s = S_s w`. For real `n`, `|z·n|² = n₈² + n₇²` and `|z_i·n|² = n_i² + n₇²`. So

    Σ_s |z_s·n|² = |n|² + 7n₇² ≥ 1        (8 terms).                                      (1)

The turn `i = 7` is useless: it multiplies `z` by `−i`. These planes are the literal generators, so neither `exact_turn` nor surjectivity nor the closed group is used.

**Pointwise.** Put `a_s = |z_s·n|²`, `b_s = |w_s·n|²`; `a_s + b_s ≤ 1`. By FO sections 4 and 5, at `p = n ⊗ q`: `‖A_m^s(p)Zp(p)‖² = 16z₀² a_s^{2m−1}(4 − 2a_s − 2b_s) ≥ 32z₀² a_s^{2m−1}`. By (1) and convexity of `a ↦ a^{2m−1}`,

    (1/8) Σ_s ‖A_m^s(p)Zp(p)‖² ≥ 32 z₀² · 8^{−(2m−1)} = 4·8^{2−2m} z₀².                  (2)

**Integration.** `F(u) = 8^{−1/2}(A_m^s(u)Zp(u))_s` is polynomial on the unit sphere; let `Λ_m` be a Lipschitz constant on the unit ball. With `p` from `RankOne.rank_one`, `‖F(u)‖² ≥ ½‖F(p)‖² − 36Λ_m² V/r⁴`. On the shell `L ≤ r < 2L`, `L = 2^{j+3}`, the cut-off is 1, `V/r⁴ ≤ √2 G/L³`, and `A_m` has degree `2m`. So, with `a = 2·8^{2−2m}z₀²` and `b = 36√2 Λ_m²/L³`,

    (1/8) Σ_s ‖A_m^sΨ(x)‖² ≥ L^{4m} e^{−2G}(a − bG).

(Where `a − bG < 0` this is trivial; otherwise `r^{4m} ≥ L^{4m}`.) `Exponent.lower` gives `(1/8)Σ_s‖A_m^sΨ‖² ≥ L^{4m}(a − bN₀R₀) M_j`. **By R2 the left side is `‖A_mΨ‖²`.** `Exponent.upper` with `|c| ≤ 1` gives `‖Ψ‖² ≤ D N₀(R₀+1) M_j`. For good `j` with `L³ ≥ 72√2 Λ_m²N₀R₀/a`:

> `‖A_mΨ‖² ≥ L^{4m} · a / (2D N₀(R₀+1)) · ‖Ψ‖² > 0.` ∎ (R3)

R2 applies because `Ψ` is fixed by the planes: `Invariance.Ψ_plane`.

**The sharp constant** (not needed, a check on the size). Average over `SO(9)` instead of eight turns. The average is constant on rank-one unit points, and near them it differs by `O((G/L³)^{1/2})`. So along good shells, for fixed `m` and `τ`,

    ‖A_mΨ‖² / ∫ r^{4m}|Ψ|²  →  κ_m = 128(m+3)(2m−1)! / ((4m+7)·(9/2)(11/2)⋯(2m+5/2)),

`κ₁ = 1024/99 ≈ 10.34`, `κ₂ ≈ 1.59`. The bound (2) gives 4 and 1/16 before the factor ½. ([check](checks/sphere_average.py), C, `m ≤ 8`.)

## 5. Highest weight

Let `D_ij` be the matrix of `J_ij` on `ℂ⁹`: `D_ij u = i(u_i e_j − u_j e_i)`. The steps of section 3 at first order give, since `J_ij f = 0`,

    J_ij A(p,k,l)f = A(D_ij p,k,l)f + A(p,D_ij k,l)f + A(p,k,D_ij l)f,

where `A(z,z,w)` is the factor of `A_m` without the power, and `(zXz)^{m−1}` gives `2(m−1)` more terms `D_ij z`. By linearity this holds for complex combinations of the `J`'s. So the law depends on two eigenvector equations only:

> If `Dz = λz` and `Dw = μw + νz`, then `T A_m f = (2mλ + μ) A_m f`. The term with `ν` drops out because `Alt(a,b,b) = 0`.

| Operator `T` | `Dz` | `Dw` | Result |
|---|---|---|---|
| `J_87` | `z` | `0` | weight `2m` |
| `J_65` | `0` | `w` | weight `1` |
| `J_8k + iJ_7k`, `k ∉ {8,7}` | `0` | `−i w_k z` | 0 |
| `J_6k + iJ_5k`, `k ∉ {8,7,6,5}` | `0` | `0` | 0 |
| `J_ij`, `i,j ∉ {8,7,6,5}` | `0` | `0` | 0 |

The equations are the right ones and they are complete. With Cartan pairs `(8,7),(6,5),(4,3),(2,1)` the third row spans the root vectors of `e₁±e_b`, `e₁` (7), the fourth those of `e₂±e_b`, `e₂` for `b = 3, 4` (5), and the last contains the remaining 4 positive roots and `J_43 = J_21 = 0`. That is all 16 positive roots of `B₄`. The third row uses the alternation (or `z·z = 0`) at `k = 6, 5`: there `w` turns into a multiple of `z`. So the weight is exactly `(2m,1,0,0)` once the vector is not zero. A nonzero vector with these equations in a finite-dimensional stable space generates an irreducible module of that type (standard; A).

`OddLevel.HW` cannot be used for this vector: its last clause contains `J_65 = 0`. The new predicate is `HW2`.

## 6. Source correspondence and what is left

| Fact | Declaration | Status |
|---|---|---|
| `U` on coordinates, Majoranas, charges | `pairedPlaneCoreAction_position`, `pairedPlaneCoreAction_fermionAction`, `pairedCharge_covariance` | source |
| gamma matrices under `s`; orthogonality | `kinetic_gamma_contraction`; `realSpatialPlaneRotation_orthogonal`, `realSpinPlaneRotation_orthogonal` | source |
| `U` is an isometry of `L²` | `pairedPlaneL2Action_core` | source |
| `J` on coordinates, Majoranas, gamma | `RotationAlgebra.x_vector`, `spin_t`, `gamma_rotation`; `SliceTypeBound.rot`, `rot_eq` | Q modules |
| `J_ij f = 0` and `U f = f` for invariant `f` | `EvenReference.rot_fixed`, `plane_fixed` | Q (SEC1) |
| `rN_b`: definition, square, **gauge covariance**, polarized relation | `principalSymbol`, `principalSymbol_sq`, `GaugeData.principalSymbol_covariant`, `cliffordLinear_mixed` | upstream OAI |
| equivariant ⇒ in `invariantCore` | `Approximation.mem_invariantCore` | Q module |
| shells, rank one, norms at rank one | `Exponent.good_shell/upper/lower`, `RankOne.rank_one`, `AnchorLevels.rank_one_point` | Q (RIS1) |

FO section 3 calls the gauge covariance of `N` an open binding. **It already exists upstream**, as the table says.

New in Lean here (L): `MixedType.plane_law`, `norm_law`, `highest_weight_orbit`; `MixedTypeCore.K_apply`, `K_car`, `Φ_apply`, `gauge_law`, `Φ_equivariant`, `quarter`, `quarter_norm`, `cover` (this is (1)). In these files `Φ D m z w` is `r² A_{m+1}` in the notation above, so `A_m f = Φ (m−1) z w (r⁻²f)`. `MixedVectors.mixed_scalar` displays the literal formula.

**Missing, in the order I would do them:**

1. **`r⁻¹` on core functions that vanish near 0.** One radial smooth multiplier, applied to the trial before `Φ`. It must commute with `U`, `rot` and the gauge action. S2c needs it too, for `τN₀Φ_m`. For `Φ_m` itself one can avoid it: use `r²A_m`, of degree `2m+2`; every estimate changes only by the degree.
2. **The anchor norm in Lean** (FO sections 1 and 4). R1 and `gauge_law` reduce it to the single point `anchorRay`: if `Sn = e₈`, then `‖A^{z,w}(p)Zp(p)‖ = ‖A^{Sz,Sw}(Sp)Zp(Sp)‖`. What is needed there is the Gram identity of the 28 vectors `v_ij`, for all images of `(z,w)`. This is the only substantial part.
3. The Lipschitz bound for `F`, a finite sum of `‖K‖ ≤ 1/√2` factors and `FilterBound.filter_lipschitz`. Then `Exponent.lower` and `upper` as in section 4. `quarter_norm` and `cover` are ready for this step.
4. **The sector.** `TopWeight.top_unique` and `transfer` for `HW2`, then `OrbitSpan`, `Sector` as in SEC1. `highest_weight_orbit` supplies the reference vector's equations and finite orbit, not its nonvanishing. The reducing property and S2c were not studied.

The smallest route keeps everything that multiplies operators at general `N`. At `N = 2` the kernel tries to evaluate the dimension `2²⁴` and times out.

## 7. Points in the inherited text

None is a mathematical error.

1. FO section 5: "nine rotations, bound `9^{−(2m−1)}` for the sum". Correct. Eight quarter turns in generator planes are enough, need no lifting argument, and give `8^{−(2m−1)}` for the average.
2. FO section 5 leaves open the inverse convention. The norms do not depend on it; the covering does (section 3).
3. FO section 3, gauge covariance: not open (section 6).
4. S2b lists no superfluous and no missing equation. "Full alternating average" can be replaced by the ordered product.
5. Improper signed permutations must be excluded. FO says "proper"; the reason is `γ⁰⋯γ⁸ = −1`.

## 8. Checks

- **Lean 4.34.1, Mathlib `d13f23b7…`** (the pinned ones). 230 donor modules compiled from this checkout, then the five new ones with warnings as errors, once more from an empty directory with the committed script; `leanchecker` passes on the five; only `propext`, `Classical.choice`, `Quot.sound`. Five altered statements are rejected: inverse `S`, second weight 0, `w = e₆ − ie₅`, one sign in `Alt`, transposed `s`. [Receipt](LOCAL_RECEIPT_2026_12_28.json), [replay](tools/replay_local.py). This is local evidence, not a qualification.
- **Exact arithmetic on the literal gamma matrices** ([script](checks/mixed_type_covariance.py), [output](checks/mixed_type_covariance_2026_12_28.json)). `A_m` is represented by its 48 × 48 coefficient matrix over the Gaussian rationals, which determines it by CAR; no Fock vector. Passed: 324 gamma relations, 27 finite rotations (generator planes, other planes, products; `m ≤ 3`), all equations of section 5 for `m ≤ 3` at integer points, the normalization identity. Controls: inverse orbit, inverse spin matrix, unrotated and inversely rotated `z, w`, conjugate `z`, conjugate `w`, reversed spin term, `w` not orthogonal to `z`, unnormalized `Alt`. All detected, except three cases that symmetry hides: a quarter turn in the plane `(8,7)` multiplies `z` by a fourth root of unity, and `A_m` has degree `2m` in `z`.

**What failed on the way.** (a) My first version of the check had the wrong sign of the spin term `(i/2)(qB − Bq)`; every highest-weight equation failed, and the derivation from `{θ,θ} = 1` corrected it. The reversed sign is now a control. (b) The first version also demanded that the three hidden cases fail. (c) Three attempts to instantiate the abstract theorem directly at `SmoothCore 2` ended in kernel timeouts; stating it for general `N` solved this. (d) `EvenReference`, `Invariance` and everything above them could not be compiled here: four `diagnostics` modules exist only in the archived BU build. So the hypotheses `rot M i j f = 0` and `U f = f` are not discharged for `Ψ` inside one Lean run; their Q donors are named above.

## 9. Limits

Nothing here concerns the first-order cancellation, the spectrum on the type `(2m,1,0,0)`, the label 0, a zero-energy state, or physics.
