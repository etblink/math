# The direct Hamiltonian residual for the mixed-type vectors

2026-12-29. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/multiplets-claude-residual-20261229`, baseline `a598910fd2b841b5e078490b0f53a2e24de68c16`. Subject: the section "S2a integrated; direct Hamiltonian alternative" of [MIXED_TYPE_INTEGRATION_2026_12_29](../multiplets-20261227/MIXED_TYPE_INTEGRATION_2026_12_29.md).

Evidence labels: **L** local strict Lean 4.34.1 (not a gate, not qualified), **A** analytical. Nothing here is **Q**, and no status is changed anywhere. I had no first-order formalization in progress, so none was set aside.

## 1. Result (L)

`H₀` is the original paired SU(2) Hamiltonian on physical states, `Φ M m zv wv` the literal multiplier (`m` is the physical index minus one), `Ψ k L` the invariant trial of RIS1.

**`MixedResidual.mixed_witness`.** For every `m`, every `E ≥ 0`, every `ε > 0` and every `L₀` there is a trial `f`, gauge invariant and fixed by the rotation average, and a vector `u` in the domain of `H₀` with

> `u = Φ M m zv wv f ≠ 0`, `Φ M m zv wv f = 0` on `‖x‖ ≤ L₀`, `‖H₀ u − E u‖ ≤ ε ‖u‖`.

**`MixedResidual.residual_core`** is the rate. For every `m` and `k` there are `C ≥ 0` and `L₁` such that on every good shell `L = 2^(j+3) ≥ L₁`, with `u = Φ M m zv wv (Ψ k L)` and any charge `Q_α`,

> `‖Q_α² u − (k²/2) u‖² ≤ (C/L) ‖u‖²`.

So your estimate holds with the stated rate `L^(−1/2)`, and S1 is not needed for it.

**What is not claimed.** That `u` lies in the isotypic sector of type `(2m',1,0,0)` is not in these statements. They give no spectrum of a sector, nothing about label 0, and no zero-energy state.

## 2. Examination of the derivation

**It is sound.** The four terms, their powers of the radius, and the use of the same good shell for both bounds are right. I made three simplifications.

1. **Commutator: an inequality, without the Clifford Gram identity.** CAR gives (`field_bracket`)

   `[Y, K_s] = 2iμ Σ_{i,j,t,b,α} γ^j_st γ^i_αt (Σ_{a,A} ε_abA x_ia x_jA) θ_αb`, `μ = 1/√2`.

   The bracket is a component of `x_i × x_j`. By Lagrange's identity its square is at most `2V(x)`. Counting terms gives `‖[Y, K_s] v‖ ≤ 248832 √V ‖v‖` (`bracket_norm`). The constant is very crude; your exact value `2√V` is not proved here and is not needed. The bound also shows that the commutator vanishes at rank one.
2. **Derivatives of the multiplier by homogeneity.** A smooth operator family with `A(tx) = t^d A(x)` satisfies `‖A‖ ≤ C r^d`, `‖∂A‖ ≤ C r^(d−1)`, `‖∂²A‖ ≤ C r^(d−2)`, by compactness of the sphere (`Homogeneous.Hom.bounds`). No polynomial coefficient is examined.
3. **The product rule for general operator families** (`H_product`):

   `(H − κ)(Aφ) = A(H − κ)φ − Σ_p (∂_pA)(∂_pφ) − ½ Σ_p (∂_p²A) φ + [f, A]φ`.

   It holds at every point, so the outer boundary of the support is reached by continuity.

The bound on the support is `e^(−G)(1+G)² · C (4L)^d/√L` with `d = 2m+4` (`residual_bound`). `Exponent.upper` integrates it, and `ShellLower.lower_trial` on the same shell supplies the denominator.

The constant `C` depends on `m` and on the frequency `k`; only the lower bound is uniform in `k`.

## 3. Files

| File | Content |
|---|---|
| `Homogeneous` | bounds for smooth homogeneous families; imports Mathlib only |
| `ShellResidual` | product rule; value and gradient of the trial; pointwise and integrated residual, for any field with the package `Trial.Data` |
| `FieldCommutator` | CAR commutator, cross-product bound, the family `Σ p_ab K_a K_b`; any space |
| `MixedFamily` | `Φx` written as such a family; the generic theorem; the identities for the original data |
| `MixedResidual` | `residual_core`, `witness_core`, `mixed_witness` for the original Hamiltonian |

Used as they stand: `Trial.H_bound`, `Exponent.upper`, `good_shell`, `ShellLower.lower_trial` and `S2a`, `FilterCalc.filtered_calc`, `PointEstimate.sum_u₁`, `FieldBound.field_K`, `FieldPowers.K_apply`, `principalSymbol_basis_apply`, `InvariantSpectrum.square_value` and `core_point`. The Gram, covariance and good-shell results are not proved again. The S1 notes are untouched.

## 4. Checks

- **Replay (L):** [receipt](LOCAL_RECEIPT_2026_12_29.json). The five files compile with warnings as errors; the 15 printed declarations use only `propext`, `Classical.choice`, `Quot.sound`; `leanchecker` returns 0 on all five. The 804 donors were reused in that run: 772 from the clean replay of the anchor assignment, 32 compiled today.
- **Altered statements (L):** eight are rejected, none by a timeout: a wrong degree of the derivative, the opposite sign of the gradient term, `1` for `½` in the second-derivative term, `L²` for `L` in the integrated bound, half the commutator, a quarter of the cross-product bound, degree `2m+3` for the coefficients, and half of `C/L`. This shows that these proofs do not give the altered statements; it does not refute them.
- **Archive:** as before, the binding needs the BU closure (artifact 17327040900, listed as expiring on 2027-03-19). `Homogeneous` needs nothing beyond Mathlib.

I did not rerun your coefficient check `mixed_hamiltonian_commutator.py`; the Lean identity is independent of it.

## 5. What failed on the way

1. **Operators at `N = 2`.** Stating the field and the symbol on `Fermion 2` as elements of an operator algebra made Lean compare two routes to the same algebra structure and time out. In the final version the hypotheses are identities between vectors (`MixedFamily.Values`), and all operator statements stay in a general space.
2. **Large finite sums.** Bounding the double sum over `(a,b)` in place timed out; it is a separate lemma for arbitrary finite families (`double_bound`).
3. **Reordering seven sums** by repeated exchange was not workable; the exchange is one explicit bijection (`reorder`, after the donor of the same name).

## 6. What remains

- **Isotypic identification (A), next.** To place `u` in the closed sector of type `(2m',1,0,0)`, combine HW2 and the finite rotation law `plane_law` with the compact-group projection, and show that this sector reduces `H₀`. `mixed_witness` gives `u`, `f` and the invariance of `f` in the form that step needs.
- **Weak convergence to zero (A).** The supports leave every ball, which is in the statement; the weak limit itself is not formalized.
- **The two-charge consumer** is not needed for this route, since `u` is in the domain of `H₀` directly.
