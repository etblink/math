# Odd `ℓ`: proof obligation

Mathematics Project Lead, 2026-12-26. **A, a plan by one author, not reviewed. D1 to D4 and D7 are proved in Lean (L), for a coordinate colour axis; D5 and D6 are not.** Units as in the [Claim A route](../claim-a-20261223/CLAIM_A_ROUTE_2026_12_23.md).

## Target

> **O1.** For odd `ℓ`, `H₀` on the gauge-invariant states of rotation type `(ℓ,0,0,0)` has purely discrete, positive spectrum.

> **O2 (consequence, A).** The multiplets `S ⊗ R` with `R = (ℓ,0,0,0)`, `ℓ` odd, have discrete spectrum. Reason: `44 ⊗ (ℓ,0,0,0)` contains `(ℓ,0,0,0)`, so O1 bounds the operator on the multiplet space, as in the [light types](../claim-a-20261223/LIGHT_TYPES_2026_12_24.md) note, section 1.

With CLA7 and EPW1 this would settle, up to the A-level identification of labels, which part of the spectrum is discrete: only `R = (ℓ,0,0,0)` with `ℓ` **even** would be left. The answer is expected from asymptotic states ([arXiv:2611.14512](https://arxiv.org/abs/2611.14512)). It would say nothing about zero-energy states, which have `ℓ = 0`. No literature search for a rigorous proof has been made yet.

## Why the old bound does not help, and what replaces it

CLA1 gives frozen energy at least `√2 r (λ₂ + λ₃ − 2)`, which is negative here. The frozen energy has levels `0, √2 r, …`. Its lowest level is `(one oscillator state) ⊗ (one state of the 32 heavy fermions) ⊗ S`, with `S = 44 + 84 + 128` from the 16 light ones. So it is enough that a state of odd type has **no component `Π v` in the lowest level.**

Slice at `x_c = r e_o`. Let `v` be a highest-weight vector, `J_{oi} v = ℓ v`, `J_{ab} v = 0` for `a, b ∉ {o, i}`.

1. **Rotations.** `Π` commutes with rotations fixing `e_o`. So `Π v` is invariant under the SO(7) fixing `e_o` and `e_i`. In `S` these invariants are three-dimensional and lie in `44`: `e_o e_o`, `e_o e_i`, `e_i e_i`, up to a trace. `84 = Λ³` and `128` have none.
2. **One combined half-turn.** Let `τ` be the rotation by `π` in the plane `(o,i)` followed by a colour half-turn that reverses colour `c`. It maps the slice to itself and commutes with `Π`. On `v`: the rotation gives `(−1)^ℓ`, the colour half-turn gives `1` because `v` is gauge invariant. So `τ v = (−1)^ℓ v`. *Correction, 2026-12-26: `τ` maps the slice to itself but moves the two coordinates `s` along `e_o`. For each `s` the half-turn about the colour axis perpendicular to `s` is needed; the lowest level does not depend on that axis ([record](SLICE_GAP_2026_12_26.md)).*
3. **On the three vectors `τ = +1`.** The rotation acts as `+1` on all three. The colour half-turn changes the sign of the light fermions, so it is one number on all of `44`; so is its action on the heavy state. The product of these numbers is `+1` (**C**, next section).
4. For odd `ℓ`, `Π v = −Π v = 0`. Rotations fixing `e_o` generate the slices of the whole type from such `v` (CLA1, step 1), so `Π = 0` on all of it, and the frozen energy is at least **`√2 r`**, the same constant as for `N = 3`.

**Consistency.** The same count for even `ℓ` leaves 1 state for `ℓ = 0` and 3 for `ℓ ≥ 2`. These are the channels `R = ℓ − 2, ℓ, ℓ + 2` from `44 ⊗ R`. For odd `ℓ` it leaves none.

## The sign, computed (C)

[Script](checks/odd_sign.py), [output](checks/odd_sign_output.txt). Nine integer gamma matrices, light fermions on 256 components, heavy ones on 65,536, integer arithmetic:

- light: exactly **three** states invariant under the SO(7), with weights `−2, 0, 2` in the plane `(o,i)`; `τ = +1` on all three. The number three is confirmed by a rank modulo a prime;
- heavy: the lowest state is an exact eigenvector of `τ` with value `+1`, for both signs of the coupling;
- control: on all of `S` the light part of `τ` takes the values `1, −1, i, −i`. So the restriction to SO(7) invariants matters.

**The plan passes the test that could have refuted it.** The matrices are a model of the ones in the repository (any two choices are equivalent up to orientation), not the same arrays.

## Found while planning: the cells of CLA2 cannot be reused

Step 2 needs the cut-off state `χ v` instead of `v`, and `χ v` is no longer gauge invariant. It is enough that `χ` is unchanged by the colour half-turn that reverses the colour direction of its cell. **The cells of `ColourPartition` are not:** `weight` divides by `total`, which depends on all directions of the net.

*Proposed replacement, **withdrawn 2026-12-26** in favour of a finite one, see D5 below.* Let `Ĝ = xᵀx/(1 + |x|²)`, `φ` a step function, and

    χ_n(x)² = φ(n·Ĝn)² / Z(Ĝ),   Z = ∫_{S²} φ(n·Ĝn)² dn + ψ(Ĝ)²,   χ_0² = ψ² / Z,

with `ψ` invariant under colour rotations and nonzero where `Ĝ` is far from rank one. `Z` is invariant, so `χ_n` is invariant under every colour rotation that maps `n` to `±n`. The localisation formula holds with an integral over `n`. For a gauge-invariant `f` the energy of `χ_n f` does not depend on `n`, so **one cell** has to be estimated.

This is not the item "gauge-invariant cut-offs for fixed-colour cells" of the do-not-repeat list: `χ_n` is invariant only under the rotations that keep the line of `n`.

## Obligations

| | Content | Donors | Risk |
|---|---|---|---|
| D1 | frozen energy `≥ √2 r (1 − Π)` on slices | `FrozenInequality`, `SliceBound` (CLA1); `Levels` (RIS1) for the heavy fermions | **done (L)** for direction 8, constant not sharp, [abstract form](ENERGY_GAP_2026_12_26.md), [original energy](SLICE_GAP_2026_12_26.md) |
| D2 | the three SO(7) invariants in `S`, by the original gamma matrices | | **done (L)**, [record](LOWEST_LEVEL_2026_12_26.md): only the weights are needed, not the count |
| D3 | `τ` on functions, and `τ v = (−1)^ℓ v` | | **done (L)**, [record](ODD_BOUND_2026_12_26.md) |
| D4 | the sign in step 3 | | **done (L)**, same record |
| D5 | cut-offs: the raw cone functions times a constant, and one extra cut-off whose energy is dropped ([assessment](reviews/ASSESSMENT_ODD_HANDOFF_2026_12_26.md)); transport to other colour axes. Replaces the sphere integral above | `ColourPartition`, `coreForm_ims`, `coreForm_nonneg`, `ClassBound` | low to medium. First missing lemma: rotation generators commute with the gauge action on all core functions |
| D6 | from the slice bound to discrete spectrum | `ValleyBound` to `ClaimA` (CLA2), CLA3, CLA4 with constant 1 for `N − 2` | low, if their interfaces take the slice bound as input |
| D7 | other directions than axis 8 | | **done (L)**, same record, by moving the function |

**Order.** D5 next, then D6.

**A simplification of D1.** The gap need not be sharp: any `c√2 r` with `c > 0` serves D6. For the fermions, commuting projections `n_j` satisfy `Σ n_j ≥ 1 − ∏(1 − n_j)`. For the 16 oscillators it is a Poincaré inequality for the Gaussian measure with any constant. The argument that turns `(X, Y)` into `(X cos θ + Y sin θ, …)` and integrates over `θ` gives one in all dimensions at once. Mathlib has the standard Gaussian (`stdGaussian`); I found no Poincaré inequality for it there. *Done this way.*

**What would have refuted the plan** and did not occur: a sign `−1`; or a fourth SO(7) invariant with `τ = −1`. **What still can:** D5 or D6 failing for a reason not seen here.
