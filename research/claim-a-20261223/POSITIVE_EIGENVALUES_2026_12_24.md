# Positive eigenvalues of the original Hamiltonian, in Lean

Mathematics Project Lead, 2026-12-24. **Status L**: strict local Lean and `leanchecker` replay, standard axioms only, not qualified in CI. Gate [CLA4](CLA4_CONTRACT_2026_12_24.md) is prepared. [Receipt](lean/LOCAL_RECEIPT_EIGENVALUES_2026_12_24.json).

## Statement

`H` is `originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData`: the self-adjoint operator of the closed form `(1/16) Σ ‖Q_α ψ‖²` on the gauge-invariant space.

**`main_theorem`** ([PositiveEigenvalues](lean/PositiveEigenvalues.lean)). There are an orthonormal sequence `Ψ_j` in the domain of `H` and `E_j > 0` with `E_j → ∞` and `H Ψ_j = E_j Ψ_j`.

**`physical_spectrum`** ([PhysicalSpectrum](lean/PhysicalSpectrum.lean)). Let `D` be the gauge-invariant core functions built from rotation types with `N ≥ 3`, and `S` the closure of `D` in `L²`. `D` is infinite dimensional. The eigenvectors
of `H` in `S` span a dense subspace of `S`; the eigenvalues there are infinitely many and positive, one is smallest, each has finite multiplicity in `S`, and finitely many lie below any bound.

## Whose theorem this is

**The theorem is not new.** `main_theorem` is Theorem 1 of the manuscript [Positive eigenvalues of the relative SU(2) BFSS Hamiltonian](../../preprints/Positive-eigenvalues-of-the-relative-SU-2-BFSS-Hamiltonian-October-5-2026/README.md)
(family 270, October 5, 2026). Bajaj and Lin ([arXiv:2611.14512](https://arxiv.org/abs/2611.14512)) cite it, compute such states numerically and argue for infinitely many in the rotation-singlet sector too. Our own
[November 23 manuscript](../foundations/README.md) derived the confinement estimate conditionally.

What is added here is a machine-checked proof for the operator defined in the Lean source, by a different route:

| | Manuscript | Here |
|---|---|---|
| Sectors | one irreducible type, `λ₂` large | all types with `N = λ₂ + λ₃ ≥ 3` together |
| Constants | depend on a bound `M` for the fermions | one set for all these types |
| Confinement | branching to `Spin(8)`, oscillator levels | two squares, a trace, generated subspaces (CLA1, CLA2) |
| From the sector to `H` | isotypic projection | finite-type functions are dense; orthogonal splitting |

The match between the manuscript's operator and the Lean definition was read by us, not proved. The Lean source fixes one set of gamma matrices and one Fock space; the manuscript allows any irreducible Clifford module.

## Proof, after the heavy sector

1. **Density** ([KernelSmoothing](lean/KernelSmoothing.lean), [FiniteCore](lean/FiniteCore.lean), [Approximation](lean/Approximation.lean)). Smooth a core function `φ` with the kernel `(1 − |x−y|²/R²)ⁿ` and cut off radially. The kernel is a finite sum
   `Σ a_i(x) b_i(y)` with polynomial `a_i`, so the result lies in a finite-dimensional rotation-stable space. It is gauge invariant if `φ` is. It converges to `φ` in `L²` and in every charge. No Haar average and no Peter–Weyl theorem.
2. **Splitting** ([HeavySplit](lean/HeavySplit.lean)). A gauge-invariant function of finite type is `f + g`, `f` heavy and gauge invariant, `g` orthogonal to every heavy function. Reason: a map commuting with rotations sends highest-weight vectors
   to highest-weight vectors and is injective off its kernel. `H` preserves the heavy functions, so `g` is orthogonal for the form as well.
3. **Back to `H`** ([OriginalEigenvectors](lean/OriginalEigenvectors.lean)). By 1 and 2 an eigenvector of the form closed from `D` satisfies the equation against the whole gauge-invariant core. The upstream weak-form theorem then gives `H u = l u`.
4. **`D` is large** ([PhysicalNonzero](lean/PhysicalNonzero.lean)). Start from the Fock vacuum times a radial bump. Multiply by `(Z·Z)(Y·Y) − (Z·Y)²`, `Z = x_o + i x_i`, `Y = x_a + i x_b`, products over colour. This is gauge invariant and raises `N` by two.

## Limits

- **Not a gap and not a ground state.** Nothing is said about states orthogonal to `S`, that is types with `N ≤ 2`, the rotation-invariant sector included. The smallest eigenvalue on `S` is not the smallest energy of `H`.
- No eigenvalue is computed. `N = λ₂ + λ₃` is classical and not formalised. That these eigenvalues lie inside continuous spectrum is not proved here.
- Only SU(2). No physical claim.
- It rests on [CLA2](CLA2_GREEN_2026_12_24.md) and [CLA3](CLA3_GREEN_2026_12_24.md), both **Q**.

**Consistency (A).** Two separated particles carry `λ₂ + λ₃ ≤ 2`: the 256 states are 44, 84 and 128, and combining them with orbital motion does not raise `λ₂ + λ₃` above 2. So the threshold 3 is where scattering states stop.
**Wanted:** an independent reading of `main_theorem` and `physical_spectrum`.
