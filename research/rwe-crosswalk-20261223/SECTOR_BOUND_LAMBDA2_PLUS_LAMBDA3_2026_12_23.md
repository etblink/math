# Which rotation sectors confine: λ₂ + λ₃ replaces λ₂

> **Update, later on 2026-12-23.** RWE's review (`b9487fa`) found no gap in this bound. RWE's colour-cell argument lowers the
> threshold to the sharp `λ₂ + λ₃ ≥ 3` and settles the 58 types left open below, at status A and with the premises listed in the
> [assessment](../colour-cell-20261223/COLOUR_CELL_ASSESSMENT_2026_12_23.md). The text below is unchanged.

2026-12-23. Status: **A** (analytical, written by the Project Lead, no independent review), with finite checks **C**.
Not Lean, not qualified, no CI. It sharpens the sector argument of the October 5 preprint and of the
[E audit](../../contributions/bfss-kotler/BFSS_SPECTRAL_CONFINEMENT_E_GLOBAL_AVERAGING_2026_11_06.md); it inherits their setup.

## Statement

Setting of the preprint: relative SU(2) Hamiltonian `H = p²/2 + V + B` on the gauge-invariant Hilbert space, closed form `q`,
Spin(9) type `λ = (λ₁, λ₂, λ₃, λ₄)`, `N = λ₂ + λ₃`. For a unit colour vector `n` let `r_n = |x n|`, and let `E|xn|` be its average
over the sphere (`E|xn| ≥ |x|/2`).

1. **Channel condition.** On the frozen valley operator a state of type λ has fast energy at least `√2 r (N − 2)`. The zero
   channel occurs in type λ **exactly when `λ₂ + λ₃ ≤ 2`**.
2. **Global bound.** On smooth compactly supported states of type λ,

       H ≥ (3/√2)(N − 2) E|xn| − 4√2 t(x),      t(x) ≤ 1.117 · 2 E|xn|.

   For `N ≥ 8` the right side is at least `c|x|` with `c > 0`, also after a small part of the kinetic energy is set aside. The
   preprint's closure and compactness steps then apply unchanged: `H_λ` has compact resolvent and trivial kernel.
3. **Undecided.** Between the two conditions, `3 ≤ N ≤ 7`, a finer count settles five more types and leaves 58 transverse
   types `(λ₂, λ₃, λ₄)` open.

| Condition for confinement | Threshold | Source |
|---|---|---|
| on λ₂ alone, conservative constants | λ₂ > 17 | E audit, frontier decision |
| on λ₂ + λ₃ | **λ₂ + λ₃ ≥ 8** (so λ₂ ≥ 8 suffices, and so does (·, 4, 4, ·)) | here |
| necessary, from the channel | λ₂ + λ₃ ≥ 3 | here |

## Proof

**Branching.** The preprint's determinant proof of `ν₁ ≥ λ₂` gives more. Its rows have lengths 1, 2, 3, 4, and row 2 says
`ν₂ + 2 > λ₃ + 1`, so `ν₂ ≥ λ₃`. Every Spin(8) type `ν` in λ therefore has `ν₁ + ν₂ ≥ λ₂ + λ₃`.

**Weights.** Fix `n`, `u = xn`. Use the functional `w₁ + w₂` on weights of the stabiliser of `u`.
- Oscillator level `m` of the sixteen transverse coordinates: at most `m`, since each coordinate has weight `±ε_j`.
- The sixteen Majoranas of colour `n` (the 256 module): at most 2.
- The 32 others split under `B_n = B(u ⊗ n)`, whose spectrum is `√2 r_n (k − 8)` with `k` quasi-particles above the filled state. The
  filled state is Spin(8)-invariant and each quasi-particle has `|w₁ + w₂| ≤ 1`: at most `k`.

A slice of a type-λ state therefore lives only where **`m + k ≥ N − 2`**. (The D audit has the λ₂ version.) The frozen energy is
`√2 r (m + k)`, which gives 1. Equality of the two conditions with the known list of seven transverse types is a finite check
(825 types, exact), and holds in general because `ν = (λ₂, λ₃, λ₄, ·)` is always available.

**Averaging.** For each `n` let `T_n`, `V_n` be the transverse kinetic energy and `|u|²|z|²`. Then on average over the sphere
`T_n ≤ (2/3)·p²/2`, `V_n = (2/3) V` exactly, and `B(x) = 3 B_n` exactly, because `B` is linear and `n nᵀ` averages to 1/3. Put half of
`B` into the average:

    T + V + B/2  ≥  (3/2) avg_n [ T_n + V_n + B_n ],

and each bracket is at least `√2 r_n (m + 8 + k − 8) = √2 r_n (m + k) ≥ √2 r_n (N − 2)`. This is the point of taking exactly half: the
bracket is the frozen operator itself, so supersymmetric cancellation is kept and not estimated away.

**The other half of B.** With singular values `s` of `x`, `min spec B(x) = −8√2 t`, where `t` is the largest root of
`t³ = |s|² t + 2 s₁s₂s₃`. (The 48×48 one-body matrix reduces to eight 6×6 blocks `±Σ s_a σ_a ⊗ S_a` with doubly degenerate
eigenvalues; checked to 1e-15 on 200 random `x`.) Normalise `|s| = 1` and put `e = Σ_{i<j} s_i² s_j²`. Then `2s₁s₂s₃ ≤ 2e/√3`, and by
Hölder `E|xn| ≥ max(1/2, 3^(−3/2) √(15/(3 − 4e)))`. For `e ≤ 0.2`, `t ≤ 1.1` and `2E ≥ 1`. For `0.2 ≤ e ≤ 0.25`, `t ≤ 1.122` and `2E ≥ 1.005`.
For `e ≥ 0.25`, `t ≤ 2/√3` and `2E ≥ 1.054`. In every case `t/(2E) < 1.117`.

**Result.** `H ≥ √2 E|xn| [ (3/2)(N − 2) − 8·1.117 ]`, positive for `N − 2 ≥ 6`. Replacing `T` by `(1 − ε)T` changes each bracket by at
most a factor and a constant that vanish with ε, so some kinetic energy can be kept. ∎

Numerically `t ≤ 2E|xn|` on a grid, with equality at rank one and at equal singular values. That would not lower the threshold.

## Where the gain comes from

(i) λ₂ + λ₃ in place of λ₂; (ii) only 2/3 of `T` and `V` is used per direction, which the E audit gave away; (iii) half of the
Yukawa term is kept inside the direction average, where low `B` and high spin cannot occur together.

## The multiplet criterion is the same condition

For `E > 0` an eigenspace has the form `S ⊗ R`, `S = 44 + 84 + 128`. It contains the type `R + (1,1,1,0)`, for which `N = R₂ + R₃ + 2`.
So the channel condition for the whole multiplet reads `R₂ + R₃ ≤ 0`, that is `R = [ℓ]`. (That top component is used in
[arXiv:2611.17325](https://arxiv.org/abs/2611.17325).) Rotational protection of one member and "protection by multiplet" are therefore
one criterion, and supersymmetry carries it to partners of any total spin, including zero. By 2, a multiplet with `R₂ + R₃ ≥ 6`
has only discrete positive spectrum in every total spin (A, given the `S ⊗ R` form). The bound states reported numerically by
Bajaj and Lin have `R = 84` (`N = 4`) and `R = 128` (`N = 3`): they pass the necessary condition and are **not** covered by 2.

## Premises, and which are now qualified

| Premise of the sector argument | Status |
|---|---|
| infinitesimal rotation action on the Fock space, closed under brackets, covariant on Majoranas | **Q**: LB1C1, W0C2B3 (run 51220489437) |
| a gauge- and rotation-invariant fermion vector (to make high sectors nonempty) | **Q**: the seed, FIXED52-BY (run 51232966025), all planes via W0C2B3 |
| hence explicit trial states `χ(|x|) P(x)^k · seed` of type `(2k, 2k, 0, 0)`, `k ≥ 4` | A |
| core energy identity | donor `averaged_core_energy`; massless form gate of 2026-11-06 |
| group action on L², isotypic projection preserves the form core | A (preprint) |
| B₄ → D₄ branching, slice argument, Rellich step for a linear moment | A; no Lean |

## Limits

- This is a form bound, and it does not say that sectors with `3 ≤ N ≤ 7` confine. The frozen gap suggests it; a proof needs
  near-valley localisation (D audit §6).
- The preprint's own domain steps were read, not audited line by line. It is unreviewed.
- SU(2) only. With more blocks there are more relative momenta and the condition changes.
- No prior use of λ₂ + λ₃ was found in the two November 2026 papers or in two web searches. That is not a priority claim.

Checks: [`checks/sector_ingredients.py`](checks/sector_ingredients.py), [`checks/open_types.py`](checks/open_types.py) and their outputs.
