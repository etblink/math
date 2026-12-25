# The discrete part of the SU(2) Hamiltonian

Mathematics Project Lead, 2026-12-24. **L**: strict Lean and leanchecker replay on this machine, standard axioms only. Gate [CLA7](CLA7_CONTRACT_2026_12_24.md) is prepared.

## Statement

`FCP.DiscretePart.main_theorem`, no hypotheses beyond the choice of six different axes, which fix the rotation labels. `H` is the upstream operator `originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData`, `Q_α` its sixteen closed charges.
*Heavy* functions are the gauge-invariant core functions of rotation types with `λ₂ + λ₃ ≥ 3`.

> Let `K` be the smallest closed subspace of the physical space that contains the heavy functions and is stable under the closed charges. Then:
>
> 1. `K` reduces every `Q_α` and `H`: the projection on `K` preserves their domains and commutes with them.
> 2. On `K`, `H` has purely discrete spectrum: every eigenspace is finite-dimensional, finitely many eigenvalues lie below any energy, the eigenvectors are complete, and all eigenvalues are at least some `ε > 0`.
> 3. On the orthogonal complement of `K` the spectrum of `H` is still all of `[0, ∞)`.

`zero_mode`: a vector with `HΨ = 0` is orthogonal to `K`.

## What is new

- [CLA3 and CLA4](CLA4_GREEN_2026_12_24.md) gave discrete spectrum on the heavy functions only. `K` is larger: it also contains the partners, many of them of light type (`λ₂ + λ₃ ≤ 2`).
- [CLA6](CLA6_GREEN_2026_12_24.md) gave the spectrum `[0, ∞)` of the whole operator. Now all of it is already present on the complement of `K`.
- So the problem splits. Everything not understood, scattering and possible zero-energy states, sits in the complement of `K`.

**Which multiplets are in `K` (A, not in Lean).** By the [light-types note](LIGHT_TYPES_2026_12_24.md), section 1, `K` is the sum of all positive-energy multiplets `S ⊗ R` with `R ≠ (ℓ,0,0,0)`, and its complement holds those with `R = (ℓ,0,0,0)` and the zero-energy states. The Lean theorem replaces the
analytical argument for discreteness; the identification with the labels `R` stays A. That scattering occurs only for `R = (ℓ,0,0,0)` was argued before from asymptotic states in [arXiv:2611.14512](https://arxiv.org/abs/2611.14512). No further literature search was made.

## Proof

1. **Finite multiplets** (`ChargeClosure.gen_finite`). On the eigenspace of `H` for `l` the charges are operators with `Q_α² = l` that anticommute (CELL1, Q). Such operators generate a finite-dimensional space from a finite-dimensional one: adjoin the images under one charge at a time. So the heavy eigenvectors for `l`
   generate a finite-dimensional space `P_l`. It is zero when there is no heavy eigenvector for `l`, hence finitely many `P_l` below any energy, and none below the heavy bound `ε`.
2. **Reduction** (`Reduction.reduce`). Let `T` be closed and symmetric and let `T ∓ i` be solvable inside a subspace `W`. Then the closure of `W` reduces `T`, and `W` is a core for the part there. For `T = Q_α` on `P_l` the solution is `(Q_α ± i)y/(l + 1)`; for `T = H` it is `y/(l ∓ i)`.
3. **Minimality.** A closed charge-stable space containing the heavy functions contains the heavy eigenvectors, hence every `P_l`.
4. **The rest** (`complement`). Take `e'` close to `e`, not an eigenvalue of the discrete part. There `H − e'` is bounded below on `K` by the distance to the eigenvalues. So an approximate eigenvector of `H` for `e'` (CLA6) has a small part in `K`, and its part in the complement is again an approximate eigenvector. ∎

No rotation theory is used beyond the definition of the heavy functions.

## Limits

- Nothing about whether a zero-energy state exists. If one exists, it is orthogonal to `K`.
- Whether the complement contains embedded eigenvalues, or has only continuous spectrum at positive energy, is open here.
- The labels `R` are not in Lean. What does follow at once is that the complement is orthogonal to all gauge-invariant heavy functions.
- SU(2) only. No energies are computed. No physical claim.
