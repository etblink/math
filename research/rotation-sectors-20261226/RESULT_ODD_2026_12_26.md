# Odd `ℓ`: discrete spectrum

Mathematics Project Lead, 2026-12-26. **L**: strict local compile and `leanchecker` replay, axioms exactly `propext`, `Classical.choice`, `Quot.sound`. **Not qualified.** [Outside reading](reviews/BFSS_Odd-Sector_Formalization_Audit.pdf) (Gemini, 2026-12-26). A step towards target O1 of the [plan](PROOF_OBLIGATION_ODD.md), weaker than O1: it concerns all odd `ℓ` together, and the closure of core functions. [Receipt](lean/LOCAL_RECEIPT_2026_12_26.json).

## Statement

Original paired SU(2) model, `H₀` the original self-adjoint Hamiltonian on the gauge-invariant space.

`D` is the space of gauge-invariant smooth compactly supported functions of **odd type**: `f` lies in a finite-dimensional rotation-stable space of core functions, every nonzero stable subspace of which contains some `v ≠ 0` with

    J_87 v = ℓ v,  ℓ odd;    J_8k v = −i J_7k v  (k ≠ 7, 8);    J_ij v = 0  (i, j ∉ {7, 8}).

These are the highest-weight equations of `(ℓ,0,0,0)`. `S` is the closure of `D` in `L²`.

> **`OddNonzero.odd_levels`.** The eigenvectors of `H₀` that lie in `S` span a dense subspace of `S`. Each eigenvalue has finite multiplicity in `S`, there are infinitely many, finitely many lie below any bound, and the smallest one is positive.

`OddSpectrum.odd_spectrum` is the same without "infinitely many" and "smallest"; it does not use that `D ≠ 0`.

> **`OddNonzero.odd_ne_bot`, `odd_infinite`.** `D` is not zero, and it is infinite-dimensional.

So on `S` the spectrum of `H₀` is discrete and positive, although for even `ℓ` it is `[0, ∞)` ([result](RESULT_EVEN_2026_12_26.md)) and CLA1's bound is negative for both.

## What it does not say

- **Lean exhibits functions with `ℓ = 1` only.** So "infinitely many eigenvalues" is a statement about all odd `ℓ` together, not about each `ℓ`. That functions exist for every odd `ℓ` is an exact count (C) with a short argument (A) ([fourth step](ODD_BOUND_2026_12_26.md)).
- That every gauge-invariant `L²` state of odd type lies in `S` is not stated. The splitting `odd_split` is for core functions of finite type.
- `ε` is not computed and is not a gap of `H₀`. Nothing about zero-energy states, which have `ℓ = 0`.
- O2 of the plan (the multiplets `S ⊗ (ℓ,0,0,0)`) stays **A**.

## Proof, last two steps

**D5. The linear bound** `c∫|x||f|² ≤ q(f) + C∫|f|²`, constants independent of `ℓ` (`OddClass.odd_class_bound`).

- *Partition* (`ExtraCut.exists_cut`): the raw cone functions divided by the constant `√(m+2)`, one outer function, and one extra function that completes the squares to one. The energy of the extra piece is dropped, its gradient is not. Suggested by an independent reviewer.
- *Any colour direction* (`GaugeCut.form_cut`, `OddClass.odd_direction`): for gauge-invariant `f` the gauge action takes `χ f` to `(χ ∘ g⁻¹) f`. Both are cut-offs of the **same** `f`. So a cone about any direction may be replaced by the cone about a coordinate axis.
- *Constants:* `η = min(1, d/(2(K+1)))`, a cone gives `d/4`, the kept pieces a share `1/((m+1)(m+2))`, with `d = √2/(64π²)`.

**D6. From the bound to the spectrum** (`OddSpace`, `OddSpectrum`): the arguments of CLA3 and CLA4 with other highest-weight equations. Positivity: a normalised sequence with energy tending to zero would converge to a rotation-invariant vector, and functions of odd type are orthogonal to those, because `ℓ ≠ 0`.

## The witness

`VectorFamily`, `OddFamily`, `OddTurn`, `OddNonzero`. Let `P_k(x)` be the point whose rows are the colour cross products `x_k × x_j`, `Y` the original massless fermion field (linear in its argument), `s` the invariant fermion vector, `φ` a radial bump function, and

    v_k(x) = φ(|x|) Y(P_k(x)) s,      v = v_8 + i v_7.

- `v_k` is gauge invariant: the colour rotations have determinant one, so they commute with the cross product, and `Y`, `s` are covariant (qualified earlier).
- The nine `v_k` rotate like the coordinates `x_k` (`OddTurn.v_isVec`, by differentiating the rotation of finite angle). Hence `J_87 v = v` and the other equations hold with `ℓ = 1`, and `v` lies in a space of dimension at most nine.
- At `x = ½(e_8⊗e_0 + e_0⊗e_1)` the point `P_7` is zero and `P_8 = ¼ e_0⊗e_2` has rank one, where `Y` does not annihilate `s` (`Channel.channel`, qualified in RIS1).
- Infinite dimension: multiplication by `√(1+|x|²)` maps `D` to itself, and a smooth function cannot be an eigenvector of it unless it is zero.

This is a simpler candidate than the one in the handoff (section 28), which needed a new fact about the fermion colour generators.

**Controls.** Each change stops its file from compiling: no sign condition for the colour element; divisor `√(m+1)`; a cone four times as wide; any integer weight instead of odd; all eigenvectors of `H₀` instead of those in `S`; `v_8 − i v_7`; a plus sign in the cross product; the wrong axis excluded in the rotation formula; a point with parallel rows; a constant weight in place of `√(1+|x|²)`.

## A correction

The [assessment](reviews/ASSESSMENT_ODD_HANDOFF_2026_12_26.md) named a first missing lemma for D5: rotation generators commute with the gauge action. **It is not needed**, by the second point above. The reviewer's remark that charge covariance suffices was right.

## Why "discrete spectrum on `S`" is a fair summary (A)

Lean speaks of eigenvectors of `H₀` lying in `S`. `S` is the closed span of these, by the theorem. The closed span of eigenvectors of a self-adjoint operator reduces it, and the restriction has exactly these eigenvalues, with finite multiplicity and no finite limit point.

## Prior work

A short search on 2026-12-26, not exhaustive, found no proof for the nine-matrix model.

- [arXiv:2611.14512](https://arxiv.org/abs/2611.14512) finds scattering multiplets for even `ℓ` only, by representation theory of asymptotic states, with numerical bound states. So the result is **expected**; what may be new is the proof.
- [arXiv:1408.2655](https://arxiv.org/abs/1408.2655) reports the same pattern for the four-dimensional SU(2) model with two fermions: continuous for even `j`, discrete for odd `j`, checked numerically up to `j = 6`. Seen as a search excerpt.
- [arXiv:2612.26176](https://arxiv.org/abs/2612.26176) mentions a scattering theorem and the sum over even `ℓ`. Seen as a search excerpt only; two attempts to open it failed. **To be read before any claim of novelty.**

## Before a gate

1. An outside reading. [Prompt](reviews/PROMPT_ODD_OUTSIDE_READING.md).
2. A contract, for the owner's decision.
