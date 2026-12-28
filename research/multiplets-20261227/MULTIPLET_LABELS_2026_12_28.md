# Which multiplets make up `K⁺`: a complete argument

Mathematics Project Lead, 2026-12-28. **A**: analytical, one author, not in Lean, not read by anyone else. It replaces the short proof in the [result](RESULT_2026_12_27.md), which Grok [rightly found insufficient](reviews/REVIEW_GROK_MULTIPLETS_2026_12_28.md): it treated states of positive energy as if they were sums of eigenvectors, and it left identifications unstated.

`P₀`: gauge-invariant states. `H`: the relative SU(2) Hamiltonian on `P₀`. `Q_α`, `α = 1…16`: its closed charges. `U(g)`, `g ∈ Spin(9)`: the rotations. `T_ℓ = (ℓ,0,0,0)`: symmetric traceless tensors. `S = 44 + 84 + 128` with 44 = `T₂`, 84 = `Λ³ℝ⁹ = (1,1,1,0)`. *Heavy* types: `λ₂ + λ₃ ≥ 3`. `K⁺`: the smallest closed subspace of `P₀` that contains the heavy core functions and those of odd type `T_n`, and is stable under the charges.

The rotation labels are read from three different planes `(o,i), (a,b), (a',b')`, so the **six axes must be different**. The Lean theorems of CLA7 and `ExtendedPart` assume less (`o, a, b, a', b'` different and `i ≠ o`). They remain true then, but the words "types with `λ₂ + λ₃ ≥ 3`" need all six.

## Inputs

| | Fact | Status |
|---|---|---|
| I1 | `Q_α` is self-adjoint and `Q_α² = H` for every `α` | Q (CSQF2) |
| I2 | `Q_αQ_β u = −Q_βQ_α u` for `α ≠ β` whenever both sides are defined | Q (CELL1, `closed_anticommute`) |
| I3 | On core functions `U(g)Q_α U(g)⁻¹ = Σ_β s(g)_{βα} Q_β`, `s` the 16-dimensional spin representation, for rotations in the planes `(i, 8)` | L/Q (`PlaneCovariance.charge_covariance`); these rotations generate the group |
| I4 | Every zero-energy state is rotation invariant and orthogonal to `K⁺` | ZMI1 (Q), `zero_mode` (L) |
| I5 | `K⁺` reduces every `Q_α` and `H` | `ExtendedPart.main_theorem` (L) |
| I6 | The invariant states have spectrum `[0, ∞)`; on `K⁺` finitely many eigenvalues lie below any bound, and eigenvectors are complete | RIS1 (Q), `ExtendedPart` (L) |

I3 passes to the closed charges: core functions are dense in the common domain for the graph norm, and `U(g)` is unitary.

## 1. Positive energy is `S ⊗ 𝓜`

Let `P₊ = (ker H)^⊥`. By I1 the spectral projections of `H` are functions of each `Q_α`, so they commute with every `Q_α`. On the range `X` of the projection for `[a, b]`, `0 < a < b`, all `Q_α` are bounded and map `X` to itself. So I2 applies to every vector of `X`, and `Γ_α = Q_α H^{−1/2}` satisfies `Γ_αΓ_β + Γ_βΓ_α = 2δ_αβ` on `X`. The union of these `X` is dense in `P₊` and `Γ_α² = 1`, so the `Γ_α` are bounded, self-adjoint and satisfy the relations on `P₊`. No eigenvectors are used.

The complex Clifford algebra on 16 generators is `M₂₅₆(ℂ)`. A representation of it by bounded operators on a Hilbert space is a multiple of the 256-dimensional one, so

    P₊ = S ⊗ 𝓜,   Γ_α = γ_α ⊗ 1.

- `H` commutes with all `Γ_α`, so `H = 1 ⊗ h` with `h` self-adjoint on `𝓜`.
- Let `U_S` be the representation of `Spin(9)` on the 256-dimensional space with `U_S(g)γ_αU_S(g)⁻¹ = Σ s(g)_{βα}γ_β`. It exists because `Spin(9)` is simply connected, and it is `44 + 84 + 128`. By I3, `(U_S(g)⁻¹ ⊗ 1)U(g)` commutes with all `Γ_α`, so it is `1 ⊗ V(g)`, and `V` is a continuous unitary representation on `𝓜` that commutes with `h`.
- By the Peter–Weyl theorem `𝓜 = ⊕_R R ⊗ 𝓜_R` and `h = ⊕_R 1 ⊗ h_R`.

So `P₊ = ⊕_R S ⊗ R ⊗ 𝓜_R` with `H = 1 ⊗ 1 ⊗ h_R`. **This is the meaning of the label `R`.** Some `𝓜_R` may be zero.

## 2. The generators are whole rotation types

For a type `λ` let `P₀[λ]` be its isotypic subspace.

**Claim.** The closure of the heavy core functions is `⊕ P₀[λ]` over heavy `λ`. The closure of the core functions of odd type is `⊕ P₀[T_n]` over odd `n`.

*Contained.* Such a function lies in a finite-dimensional rotation-stable space `W`. Each irreducible part of `W` contains `v ≠ 0` killed by the raising operators of the first plane. These `v` form the irreducible `Spin(7)` representation with highest weight `(λ₂, λ₃, λ₄)` on the other seven axes, where the largest eigenvalue of `J_ab + J_a'b'` is `λ₂ + λ₃`. So `N ≥ 3` forces `λ₂ + λ₃ ≥ 3`. In the odd case `J_ij v = 0` on the seven axes forces `λ = T_ℓ`, `ℓ` odd.

*All of it.* The projection on `P₀[λ]` is an average of `U(g)` over the compact group with a character. It maps gauge-invariant core functions to gauge-invariant core functions, and its image of one function lies in a finite-dimensional space of type `λ`. There the highest-weight vectors satisfy the equations, with `N = λ₂ + λ₃` in the heavy case. Core functions are dense, so the images are dense in `P₀[λ]`. ∎

For odd `n` this agrees with SEC1 (S3), which is in Lean.

## 3. Tensor products, for every `ℓ`

**(a)** `T_k ⊂ S ⊗ T_ℓ` only if `k ∈ {ℓ−2, ℓ, ℓ+2}`. The types that occur, each once, are

| `ℓ` | `T_k` in `S ⊗ T_ℓ` |
|---|---|
| 0 | `T₂` |
| 1 | `T₁, T₃` |
| ≥ 2 | `T_{ℓ−2}, T_ℓ, T_{ℓ+2}` |

*Proof.*
- **128.** The element `−1` of `Spin(9)` acts as `−1` on 128 and as `+1` on every `T_k`.
- **84.** An equivariant map `T_k ⊗ T_ℓ → Λ³` is determined by its values on the traceless parts of `x^k ⊗ y^ℓ`. That is an equivariant polynomial map `F(x, y) ∈ Λ³ℝ⁹`. For independent `x, y` the value is fixed by the group SO(7) of the other seven axes. But `Λ³(ℝ² ⊕ ℝ⁷) = Λ²ℝ²⊗ℝ⁷ + ℝ²⊗Λ²ℝ⁷ + Λ³ℝ⁷` has no vector fixed by SO(7). So `F = 0`.
- **44.** An invariant trilinear form on `T₂, T_ℓ, T_k` is an invariant polynomial of three vectors `x, y, z`. Three vectors in nine dimensions have no invariant determinant, so it is a polynomial in inner products, and traces drop out. What is left is a multiple of `(x·y)^p (x·z)^q (y·z)^r` with `p + q = 2`, `p + r = ℓ`, `q + r = k`. So `k − ℓ = q − p ∈ {−2, 0, 2}`, one form for each solution with `p, q, r ≥ 0`. The form is not zero: take three complex isotropic vectors with nonzero mutual products. The solutions are those in the table. ∎

**(b)** So `T_k ⊂ S ⊗ T_ℓ` implies `k ≡ ℓ` mod 2, and `T_{ℓ+2}` always occurs.

**(c)** `S ⊗ R` contains a heavy type exactly when `R` is not a `T_ℓ`. If `ρ₂ ≥ ½` then `ρ₂ + ρ₃ ≥ 1` (for half-integer weights both are at least ½), and 84 ⊗ `R` contains `ρ + (1,1,1,0)`, with `λ₂ + λ₃ = ρ₂ + ρ₃ + 2 ≥ 3`. If `R = T_ℓ`, every type in the product is `ℓe₁ + μ` with `μ` a weight of `S`, and `|μ₂| + |μ₃| ≤ 2`.

The [exact computation](checks/representation_checks.py) for `ℓ ≤ 8` agrees with (a). It is a check, not part of the proof.

## 4. The theorem

> **`K⁺ = ⊕ S ⊗ R ⊗ 𝓜_R` over all `R` except `R = T_ℓ` with `ℓ` even.**

*Proof.* Call the right side `Y`, and call `λ` *listed* if it is heavy or `T_n` with `n` odd.

`K⁺ ⊂ Y`. `Y` is closed. It is stable under the charges, because these act as `γ_α ⊗ h^{1/2}`. It contains the generators: by I4 the listed types occur only in `P₊`, and by 3(b), 3(c) and `ℓ`-parity `S ⊗ T_ℓ`, `ℓ` even, contains no listed type. So all listed isotypic subspaces are in `Y`, and section 2 applies.

`Y ⊂ K⁺`. Let `R` not be `T_ℓ` with `ℓ` even. By 3(b) and 3(c) some listed `λ` occurs in `S ⊗ R`. By section 2, `K⁺` contains `s ⊗ m` for some `s ≠ 0` in `S ⊗ R` and **every** `m ∈ 𝓜_R`. `K⁺ ⊂ P₊` by I4. By I5 it reduces every `Q_α` and `H`, so it is stable under `Γ_α`. It is stable under rotations, because its generators are and the rotations permute the charges linearly. So it is stable under all `γ`-products and under `1 ⊗ V(g)`, that is, under `End(S) ⊗ End(R)`. This algebra is irreducible on `S ⊗ R`, so `S ⊗ R ⊗ m ⊂ K⁺`. ∎

## 5. The multiplets with `R = (2,0,0,0)`

> **The spectrum of `h_R` for `R = T₂` is `[0, ∞)`, as a set.** In particular `𝓜_{T₂} ≠ 0`.

*Proof.* `S ⊗ R` contains an invariant vector exactly when `R` is 44, 84 or 128, and then one up to a factor, because the three are self-dual and different. So the invariant states are `(ker H)^inv ⊕ 𝓜₄₄ ⊕ 𝓜₈₄ ⊕ 𝓜₁₂₈`, and `H` acts as `0, h₄₄, h₈₄, h₁₂₈`. By section 4 the last two belong to `K⁺`, so their spectra lie in the set `D` of eigenvalues on `K⁺`, which has finitely many elements below any bound. The spectrum of the sum is `[0, ∞)` by RIS1 and is the union of the spectra. So the spectrum of `h₄₄` contains `(0, ∞) ∖ D`. It is closed, and `(0, ∞) ∖ D` is dense in `[0, ∞)`. ∎

That `D` is locally finite is needed. It would not be enough that `H` has a complete set of eigenvectors there, since eigenvalues can be dense.

## Limits

- Sections 1 to 5 are not in Lean. A gate on `K⁺` would not qualify them.
- "Spectrum" is a set. Nothing here says that it is absolutely continuous, or that there are no eigenvalues in it. `0` in the spectrum of `h₄₄` is not a zero-energy state.
- Which `𝓜_R` are nonzero is not decided here, apart from `T₂`. So whether `K⁺` is larger than the space of CLA7, that is, whether some `𝓜_{T_ℓ}` with `ℓ` odd is nonzero, stays open.
- The even labels other than 2 are not treated.
