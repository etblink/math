# The even labels in Lean: design

Mathematics Project Lead, 2026-12-28. **A plan. Nothing here is in Lean. No gate and no contract.** It is for the [proof of the even labels](EVEN_LABELS_PROOF_2026_12_28.md) (**A**).

**Three stages. Each gives a theorem of its own, and the second needs neither labels nor group averages.**

## Stage 1. The charges act like `τN`

> For every word `W` in the `N`'s, every even `ℓ` and `τ ≥ 0`, and every `ε > 0` there is `L` with `f ≠ 0` and `‖Q_β(hWf) − τN_βhWf‖ ≤ ε‖hf‖` for all 16 charges.

| | Content | Donors |
|---|---|---|
| L1 | `N_β(x)`: exact Clifford relations, covariance, gauge invariance, `WZ` smooth and homogeneous | `ValleyCharge`, `PlaneCovariance`, `FilterCalc` |
| L2 | **the cancellation:** `(iθ^b − γ^nθ^c)_α v = 0` on the lowest level, at every rank-one point | `ValleyVector`, `AnchorLevels`, `Transport` |
| L3 | `‖B_βWZ‖ ≤ C V/r²` | `RankOne`, `PotentialCalc`, `FieldBound` |
| L4 | integration over good shells, polynomial factor | `Trial`, `Exponent`, `Estimate`, `EvenWaves` |

**To decide in L3.** The paper proof uses Taylor's theorem and compactness. `B_β` and `r¹⁶Z` are polynomials in `x`, up to powers of `r`, so an explicit bound by differences, as in `filter_lipschitz`, may be easier in Lean: write `B_β(x)WZ(x)` as `B_β(x)(WZ(x) − v) + (B_β(x) − dB_p(x−p))v`. Both terms are of size `|x − p|²`.

## Stage 2. One rotation type for each even `ℓ ≥ 2`

> For every even `ℓ ≥ 2` the spectrum of `H₀` on the rotation type `(ℓ,1,0,0)` is the set `[0, ∞)`.

With `z = e₀ + ie₁`, `w = e₂ + ie₃`, `X = xxᵀ`, `ℓ = 2m`, take the explicit core function

    Φ = Σ_j Σ_{αβ} (γ^{j}γ^{z}γ^{w})^{antisym}_{αβ} N_αN_β (zXz)^{m−1} (zX)_j f.

- It is gauge invariant and has the highest-weight equations of `(ℓ,1,0,0)`, because `f` is invariant and the rest is covariant.
- By stage 1 it is an approximate eigenvector, in the weak form that EPW1 used.
- It is not zero at rank one: the light fermion part has squared norm 16 at each pair of directions tried, all 28 ([check](checks/explicit_type_vector.py), floating point). In Lean one coefficient suffices, as in `Channel`.

So **no `sgn` of a charge, no spin group, no Haar average, no multiplets**. The sector is built as in SEC1 (`Sector`, `TopSpan`, `OrbitSpan`). With the isolation theorem and section 7 of the [note](MULTIPLET_LABELS_2026_12_28.md) this gives `σ_ℓ = [0, ∞)` for even `ℓ ≥ 2`, that step analytical.

## Stage 3. Labels, and the label 0

| | Content | Difficulty |
|---|---|---|
| L5 | `sgn(Q_β)` or `Q_βH^{−1/2}` as bounded operators; Clifford relations on `P₊` | needs a functional calculus for unbounded operators |
| L6 | `V(g)`, and a definition of "label `k`" that can be read | `U_S` as polynomials in the `Γ`'s, or the generators `H·J_ij − ⅛Σ(γ^iγ^j)_{αβ}Q_αQ_β` (up to the convention for `J`), which commute with the charges |
| L7 | Lemma 2 for one `k` | a lower bound is enough, not the exact share |

Not started, and not estimated. **The label 0 needs this stage.** It cannot be reached by one rotation type.

## Before any proof

A separate obligation with exact statements for stages 1 and 2, compared with EPW1, SEC1 and DPO1, and read by someone else. The definition of the sector `(ℓ,1,0,0)` is the point to watch: SEC1 defines its sectors with equations that force `λ₂ = 0`.

## What would not follow

The kind of spectrum, zero-energy states, SU(N) for `N > 2`, priority, physical claims.
