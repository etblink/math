# Odd `ℓ`, second step: a gap above the lowest level

Mathematics Project Lead, 2026-12-26. **L**: strict local compile and `leanchecker` replay, axioms exactly `propext`, `Classical.choice`, `Quot.sound`. **Not qualified, not reviewed.** The analytic part of obligation D1 of the [plan](PROOF_OBLIGATION_ODD.md), in abstract form. **It is not yet applied to the original frozen energy, and says nothing about the spectrum.** [Receipt](lean/LOCAL_RECEIPT_2026_12_26.json).

## Statement

`E` is a real space of finite dimension `d`, `F` a Hilbert space, `n_1, …, n_k` commuting symmetric idempotents on `F` (occupation numbers), `P = ∏(1 − n_j)`, `g(x) = exp(−ω|x|²/2)`, `Z = ∫ g²`. For `f : E → F` once continuously differentiable with compact support, and `ω > 0`:

    ∫|f|² − |P ∫ g f|² / Z  ≤  Σ_j ∫|n_j f|²  +  (C/ω) ∫|∂f + ω x f|²,     C = (π²/8) 2^{d/2}.

(`FrozenGap.frozen_gap`; `|∂f + ω x f|` is the operator norm.) So if `P ∫ g f = 0`, the energy on the right controls `∫|f|²` (`no_lowest`).

| | Declaration |
|---|---|
| The oscillator part alone, a Poincaré inequality for the weight `exp(−ω|x|²)` | `GaussianGap.gap` |
| `P` commutes with every operator that, with its adjoint, commutes with `Σ n_j` | `FrozenGap.empty_comm` |
| The 16 heavy modes with the coupling `κ i Σ g_α a_α b_α`: `n_α` are such idempotents, and vectors in the range of `P` satisfy the hypothesis of [`half_turn`](LOWEST_LEVEL_2026_12_26.md) | `HeavyModes.idem`, `symm`, `comm`, `lowest` |

## Proof of the oscillator part

With `w = f/g` the left side is `½∬ g(x)²g(y)² |w(x) − w(y)|²`, divided by `Z`. Turn the pair `(x, y)` by an angle `θ` and integrate from 0 to `π/2`: `w(y) − w(x)` is the integral of `∂w` along the quarter circle. The turn preserves the volume and `g(x)²g(y)²`, so the double integral factorises. No Hermite functions and no spectral theory.

This is the standard rotation argument for Gaussian measures, not a new inequality. The sharp constant is 1 (with the norm summed over coordinates); here it is worse by a factor that depends on `d`, which does not matter for D6.

**Controls.** Without the hypothesis `P ∫ g f = 0`, or with the other sign of the coupling, the files do not compile. Both changed statements are false.

## Still open in D1 when this was written

**Both items are now done (L):** [third step](SLICE_GAP_2026_12_26.md).

- **D1b.** Identify the right side with the frozen energy of the original core on a slice. The slice has 18 coordinates; the oscillator acts on 16, the two along the frozen direction are parameters.
- **D1c.** Show that the invariance conditions pass from `f` to `P ∫ g f`. The tool is `empty_comm`; what is missing is that the rotation generators and the combined half-turn commute with the number operator.
