# Odd `ℓ`: discrete spectrum

Mathematics Project Lead, 2026-12-26. **L**: strict local compile and `leanchecker` replay, axioms exactly `propext`, `Classical.choice`, `Quot.sound`. **Not qualified, no outside reading yet.** Target O1 of the [plan](PROOF_OBLIGATION_ODD.md). [Receipt](lean/LOCAL_RECEIPT_2026_12_26.json).

## Statement

Original paired SU(2) model, `H₀` the original self-adjoint Hamiltonian on the gauge-invariant space.

`D` is the space of gauge-invariant smooth compactly supported functions of **odd type**: `f` lies in a finite-dimensional rotation-stable space of core functions, every nonzero stable subspace of which contains some `v ≠ 0` with

    J_87 v = ℓ v,  ℓ odd;    J_8k v = −i J_7k v  (k ≠ 7, 8);    J_ij v = 0  (i, j ∉ {7, 8}).

These are the highest-weight equations of `(ℓ,0,0,0)`. `S` is the closure of `D` in `L²`.

> **`OddSpectrum.odd_spectrum`.** The eigenvectors of `H₀` that lie in `S` span a dense subspace of `S`. Each eigenvalue has finite multiplicity in `S`, finitely many lie below any bound, and there is `ε > 0` below all of them.

So on `S` the spectrum of `H₀` is discrete and positive, although for even `ℓ` it is `[0, ∞)` ([result](RESULT_EVEN_2026_12_26.md)) and CLA1's bound is negative for both.

## What it does not say

- **That `D ≠ 0` is not proved in Lean.** An exact count (C) with a short argument (A) gives nonzero functions for every odd `ℓ` ([fourth step](ODD_BOUND_2026_12_26.md)). Until this is formalised, the Lean theorem alone does not exclude that `S = 0`. For the same reason it does not claim infinitely many eigenvalues.
- That every gauge-invariant `L²` state of odd type lies in `S` is not stated. The splitting `odd_split` is for core functions of finite type.
- `ε` is not computed and is not a gap of `H₀`. Nothing about zero-energy states, which have `ℓ = 0`.
- O2 of the plan (the multiplets `S ⊗ (ℓ,0,0,0)`) stays **A**.

## Proof, last two steps

**D5. The linear bound** `c∫|x||f|² ≤ q(f) + C∫|f|²`, constants independent of `ℓ` (`OddClass.odd_class_bound`).

- *Partition* (`ExtraCut.exists_cut`): the raw cone functions divided by the constant `√(m+2)`, one outer function, and one extra function that completes the squares to one. The energy of the extra piece is dropped, its gradient is not. Suggested by an independent reviewer.
- *Any colour direction* (`GaugeCut.form_cut`, `OddClass.odd_direction`): for gauge-invariant `f` the gauge action takes `χ f` to `(χ ∘ g⁻¹) f`. Both are cut-offs of the **same** `f`. So a cone about any direction may be replaced by the cone about a coordinate axis.
- *Constants:* `η = min(1, d/(2(K+1)))`, a cone gives `d/4`, the kept pieces a share `1/((m+1)(m+2))`, with `d = √2/(64π²)`.

**D6. From the bound to the spectrum** (`OddSpace`, `OddSpectrum`): the arguments of CLA3 and CLA4 with other highest-weight equations. Positivity: a normalised sequence with energy tending to zero would converge to a rotation-invariant vector, and functions of odd type are orthogonal to those, because `ℓ ≠ 0`.

**Controls.** Each change stops its file from compiling: no sign condition for the colour element; divisor `√(m+1)`; a cone four times as wide; any integer weight instead of odd; all eigenvectors of `H₀` instead of those in `S`.

## A correction

The [assessment](reviews/ASSESSMENT_ODD_HANDOFF_2026_12_26.md) named a first missing lemma for D5: rotation generators commute with the gauge action. **It is not needed**, by the second point above. The reviewer's remark that charge covariance suffices was right.

## Before a gate

1. A formal witness `D ≠ 0`.
2. An outside reading.
3. A contract, for the owner's decision.
