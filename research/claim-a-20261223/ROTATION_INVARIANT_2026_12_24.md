# Rotation-invariant bound states of the SU(2) Hamiltonian

Mathematics Project Lead, 2026-12-24. **L**: strict local Lean and `leanchecker` replay, standard axioms only. Not qualified; [gate contract](CLA5_CONTRACT_2026_12_24.md).

## Statement

`FCP.NativeSinglets.main_theorem`, no hypotheses. `H` is the upstream operator `originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData`.

> There are `Ψ_j ∈ dom H`, orthonormal in `L²`, and real `E_j > 0` with `E_j → ∞`, `H Ψ_j = E_j Ψ_j`, and every `Ψ_j` is fixed by the rotation average (`pairedRotationHaarProjection`), that is, by all simultaneous rotations of the nine matrices and the fermions.

This is [CLA4](CLA4_GREEN_2026_12_24.md) with one more property. CLA4 gives eigenvectors of heavy type (`λ₂ + λ₃ ≥ 3`); these are of the lightest type.

**Prior work.** [arXiv:2611.14512](https://arxiv.org/abs/2611.14512) argues for such states starting from the ground state and its tail. Our [light-types note](LIGHT_TYPES_2026_12_24.md), section 3, had an analytical argument without a ground state. New here: a shorter proof, checked in Lean.

## Proof

Write `Q_α` for the sixteen charges.

1. **Five charges make an invariant function heavy** (`FiveCharges`, `SingletWitness`). Put
   `D₀ = Q₁₀ − iQ₁₁`, `D₁ = Q₆ + iQ₇`, `D₂ = Q₀ + iQ₁`, `D₃ = Q₄ + iQ₅`, `D₄ = Q₂ − iQ₃`. They are weight vectors of the spinor representation for the planes (0,7), (1,3), (2,5), (4,6). If `ψ` is invariant under rotations, `D₀D₁D₂D₃D₄ψ` satisfies
   the highest-weight equations with first weight 3/2 and `N = 3`. So it is a gauge-invariant heavy function, or zero (`five_physical`).
2. **Not zero** (`ChargeSymbol`, `SingletShells`). Let `G` be multiplication by `|x|²`. If the product killed `Gᵏφ` for every `k`, so would the product of the commutators `[D_m, G]`, which is multiplication by a matrix. At the point `x = r e₍₈,₀₎` that matrix is a nonzero multiple of the product of the five fermion operators
   `θ₁₀ − iθ₁₁, …` of one colour. So it is enough that this product does not kill the value of `φ` at one point (`exists_power`).
3. **The value.** Let `s` be the invariant vector of the fermion space, the seed of Track 1. Each of the five operators creates or annihilates one of the 24 modes, so one coordinate of the product is a nonzero multiple of one coordinate of `s`. That coordinate is `−39` before normalisation (`SeedWitness`). No sum is evaluated.
4. **Shells.** Take `φ_n = χ_n s`, `χ_n` radial and supported in `16ⁿ ≤ |x|² ≤ 8·16ⁿ`. By 1–3 there are nonzero heavy functions `w_n = D₀D₁D₂D₃D₄ψ_n` on disjoint shells, each `ψ_n` rotation invariant.
5. **Infinitely many energies** (`SingletBoundStates`). Suppose that above some `L` no eigenvalue has a rotation-invariant eigenvector. For a heavy eigenvector `u` with eigenvalue `l > L`, `⟨w_n, u⟩ = ⟨ψ_n, u'⟩` where `u'` is again an eigenvector for `l` (`Partners`). Since `ψ_n` is invariant, `u'` can be
   replaced by its rotation average, which is zero. So every `w_n` is orthogonal to all heavy eigenvectors above `L`. Heavy eigenvectors are complete with finitely many below `L` (CLA3), so all `w_n` lie in one finite-dimensional space. They are linearly independent, a contradiction. ∎

| Module | Main roots |
|---|---|
| [`FiveCharges`](lean/FiveCharges.lean) | `gamma_entry`, `five_eqs` |
| [`ChargeSymbol`](lean/ChargeSymbol.lean) | `commutators`, `exists_symbol` |
| [`SingletWitness`](lean/SingletWitness.lean) | `five_physical` |
| [`SingletShells`](lean/SingletShells.lean) | `exists_power`, `exists_shell` |
| [`SingletBoundStates`](lean/SingletBoundStates.lean) | `exists_invariant`, `main_theorem` (for any `Suitable` vector) |
| [`SeedWitness`](lean/SeedWitness.lean) | `seed_five`, `planes_of_star`, `suitable_of` |
| [`NativeSinglets`](lean/NativeSinglets.lean) | `seed_suitable`, `main_theorem` |

**What it rests on.** Every CLA4 module, `Partners` (L), CELL1 and CSQF2 (Q), and two facts about the seed: it is killed by the eight star-plane generators (run 48645709860) and fixed by the gauge group (run 49907672429). The invariance of the seed comes from large generated certificates, already qualified. O5 is not used.

## Limits

- **Nothing about zero energy.** No ground state, uniqueness or gap. The energies are positive because partners of heavy eigenvectors are; the smallest one is not computed.
- The theorem does not say that these eigenvalues lie in the continuous spectrum, or that all rotation-invariant spectrum at positive energy is discrete.
- SU(2) only. No physical claim.
