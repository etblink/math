# Odd `ℓ`: discrete spectrum

Mathematics Project Lead, 2026-12-26, second version. **Q: gate ODS1, [run 52081288842](ODS1_GREEN_2026_12_27.md), 2026-12-27.** The record states exactly what is qualified; this page explains it. Target O1 of the [plan](PROOF_OBLIGATION_ODD.md). [Receipt](lean/LOCAL_RECEIPT_2026_12_26.json).

The first version claimed O1 while Lean had less. An [outside reading](reviews/BFSS_Odd-Sector_Formalization_Audit.pdf) (Gemini) found this; [assessment](reviews/ASSESSMENT_GEMINI_ODD_2026_12_26.md). The gaps were then closed in Lean. The statement file, not the proofs, has been [read again](reviews/ASSESSMENT_GEMINI_STATEMENTS_2026_12_27.md).

## Statement

Original paired SU(2) model, `H₀` the original self-adjoint Hamiltonian on the gauge-invariant states. Let `ℓ > 0` be odd.

`D_ℓ`, the **core functions of type `(ℓ,0,0,0)`**: gauge-invariant smooth compactly supported `f` in a finite-dimensional rotation-stable space, every nonzero stable subspace of which contains some `v ≠ 0` with

    J_87 v = ℓ v;    J_8k v = −i J_7k v  (k ≠ 7, 8);    J_ij v = 0  (i, j ∉ {7, 8}).

`S_ℓ` is the closure of `D_ℓ` in `L²`.

> **`OddTarget.target`.** For every odd `ℓ > 0`:
> 1. `S_ℓ` is stable under all rotations and contains every gauge-invariant `L²` state that satisfies the three equations weakly.
> 2. `S_ℓ` reduces `H₀`, and the restriction is self-adjoint.
> 3. **The spectrum of the restriction is exactly the set of its eigenvalues.** There are infinitely many, finitely many below any bound, all above some `ε > 0`, each of finite multiplicity. Their eigenvectors span a dense subspace of `S_ℓ`.

`D_ℓ` is infinite-dimensional (`OddLevel.phys_infinite`). [`OddStatements`](gate/OddStatements.lean) writes the definitions and T1 to T7 out for a reader.

For even `ℓ` the spectrum is `[0, ∞)` on the spaces of [this record](RESULT_EVEN_2026_12_26.md).

## Is `S_ℓ` the whole sector?

By 1, yes, with one standard step that is **A**: a gauge-invariant state of type `(ℓ,0,0,0)` is a limit of sums of rotated highest-weight states (Peter–Weyl, and that the `J_ij` generate the rotations: [`TurnDerivative.generator`](supplement/TurnDerivative.lean), L). These lie in `S_ℓ` by 1. Conversely `S_ℓ` contains only limits of functions of this type.

## What it does not say

- `ε` depends on nothing but is not computed (the same `ε` serves all odd `ℓ`, by `OddSpectrum.odd_positive`; `target` states it for each `ℓ`). It is **not a gap of `H₀`**, whose spectrum is `[0, ∞)`.
- For odd `ℓ < 0` the space is zero ([`OddBridge.negative`](supplement/OddBridge.lean), L).
- Nothing about even `ℓ`, or about zero-energy states, which have `ℓ = 0`.
- O2 of the plan (the multiplets `S ⊗ (ℓ,0,0,0)`) stays **A**.
- No physical validity, nothing for `SU(N)`, `N > 2`.

## Proof

**D1 to D4, D7.** A state of odd type has no component in the lowest level of the frozen energy: [energy gap](ENERGY_GAP_2026_12_26.md), [lowest level](LOWEST_LEVEL_2026_12_26.md), [slices](SLICE_GAP_2026_12_26.md), [bound](ODD_BOUND_2026_12_26.md).

**D5. The linear bound** `c∫|x||f|² ≤ q(f) + C∫|f|²`, constants independent of `ℓ` (`OddClass.odd_class_bound`).

- *Partition* (`ExtraCut.exists_cut`): the raw cone functions divided by the constant `√(m+2)`, one outer function, and one extra function that completes the squares to one. The energy of the extra piece is dropped, its gradient is not. Suggested by an independent reviewer.
- *Any colour direction* (`GaugeCut.form_cut`, `OddClass.odd_direction`): for gauge-invariant `f` the gauge action takes `χ f` to `(χ ∘ g⁻¹) f`. Both are cut-offs of the **same** `f`. So a cone about any direction may be replaced by the cone about a coordinate axis.
- *Constants:* `η = min(1, d/(2(K+1)))`, a cone gives `d/4`, the kept pieces a share `1/((m+1)(m+2))`, with `d = √2/(64π²)`.

**D6. From the bound to eigenvectors** (`OddSpace`, `OddSpectrum`): the arguments of CLA3 and CLA4 with other equations. Positivity: a normalised sequence with energy tending to zero would converge to a rotation-invariant vector, and functions of odd type are orthogonal to those, because `ℓ ≠ 0`.

**Functions for every odd `ℓ`** (`VectorFamily`, `OddFamily`, `OddTurn`, `OddNonzero`, `OddLevel`). Let `P_k(x)` have the rows `x_k × x_j` (colour cross product), `Y` the original massless fermion field, `s` the invariant fermion vector, `φ` a radial bump function. With `v_k(x) = φ(|x|) Y(P_k(x)) s`,

    (Σ_c (x_{8c} + i x_{7c})²)^m (v_8 + i v_7)

is gauge invariant, of type `ℓ = 2m + 1`, and not zero at `x = ½(e_8⊗e_0 + e_0⊗e_1)`. There `Y(P_8) s ≠ 0` by `Channel.channel` (qualified in RIS1). Infinite dimension: multiplication by `√(1+|x|²)` maps `D_ℓ` to itself and has no eigenvector there.

**Reduction and spectrum** (`EigenSplit`, abstract). A closed span of eigenvectors of a self-adjoint operator reduces it (by `Reduction.reduce`, CLA7). If finitely many eigenvalues lie below any bound, `H − E` has a bounded inverse on the span for every other `E`.

**Completeness** (`OddTarget.weak_mem`). Functions of finite type are dense in the gauge-invariant states. Project the state to the finite-dimensional stable space of an approximating function. The projection satisfies the equations strictly, so it is in `D_ℓ`, and it is at least as close.

**Controls.** Each change stops its file from compiling; the numbers of errors are in the receipt. Among them: any integer weight instead of odd; a cone four times as wide; divisor `√(m+1)`; `v_8 − i v_7`; a point with parallel rows; `x_{8c} − i x_{7c}`; `ℓ < 0`; no condition on `J_ij`; no finiteness below bounds. Several of them only show that the proof uses the condition, not that the changed statement is false.

## A correction

The [assessment](reviews/ASSESSMENT_ODD_HANDOFF_2026_12_26.md) named as missing for D5: rotation generators commute with the gauge action, on **every** core function. No new lemma of this kind was needed. What is used is the older `HeavySplit.rot_invariant`: the generators keep the gauge-invariant functions gauge invariant.

## Prior work

Two short searches on 2026-12-26, not exhaustive. **No claim of priority.**

- [arXiv:2611.14512](https://arxiv.org/abs/2611.14512) (Bajaj, Lin): scattering multiplets `S ⊗ (ℓ,0,0,0)` for even `ℓ` only, by representation theory of asymptotic states; numerical bound states.
- **[arXiv:2611.31649](https://arxiv.org/abs/2611.31649) (Qi)** claims asymptotic completeness for every fixed `N`, so no singular continuous spectrum. It also states that for `N = 2` eigenvalues can accumulate only at zero. *If this is correct, then together with the even-`ℓ` rule the odd sectors have no continuous spectrum, and eigenvalues of finite multiplicity that can accumulate only at zero (A, my inference; the paper makes no statement about sectors).* I know the text through machine summaries of all its pages, which call several steps sketched, and have not checked the proofs. What our theorem adds in that case: **no accumulation at zero**, a common lower bound `ε`, and a machine-checked proof that does not use scattering theory.
- [arXiv:2612.26176](https://arxiv.org/abs/2612.26176) (Luo) quotes both. Seen in excerpts only.
- [arXiv:1408.2655](https://arxiv.org/abs/1408.2655): the same pattern in the four-dimensional SU(2) model with two fermions, numerically up to `j = 6`. Seen in excerpts only.

## The gate

[ODS1 contract](ODS1_CONTRACT_2026_12_26.md), approved by the owner. The [reading of `OddStatements`](reviews/ASSESSMENT_GEMINI_STATEMENTS_2026_12_27.md) is done and found no wrong Lean statement. The gate is [GREEN](ODS1_GREEN_2026_12_27.md).
