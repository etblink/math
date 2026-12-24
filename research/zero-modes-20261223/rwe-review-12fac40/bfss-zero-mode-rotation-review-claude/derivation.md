# Zero modes are rotation invariant: reconstruction and a proof without regularity

Reviewer's derivation, 2026-12-23. **Analytical**, not Lean, not qualified. Finite identities marked † are checked exactly by
[core_algebra.py](core_algebra.py) ([output](receipts/core_algebra_output.txt)). The theorem is known. What is recorded here is a route
that needs less.

## Conventions

Those of the Lean source (`AlgebraData.charge`, blob `9882359c`): `{θ,θ} = 1`, real symmetric `γ^k`, `p = −i∂`, and

    Q_α = p_k^A (γ^k θ^A)_α + ½ f_ABC x_k^B x_l^C (γ^{kl} θ^A)_α,      q(f) = (1/16) Σ_α ‖Q_α f‖².

For `i ≠ j`:

    J = J_ij = x_i·p_j − x_j·p_i − (i/4) θγ^{ij}θ
    Λ_α = x_m^A (M^m θ^A)_α,   M^m = (1/16)(δ_mi γ^j − δ_mj γ^i) + (1/56) γ^{ijm}      (γ^{ijm} = 0 on a repeated index)

`𝒟` is the space of all smooth compactly supported functions. **No gauge condition is imposed on it.**

## 1. Four identities on 𝒟

1. `J = Σ_α {Q_α, Λ_α}` †
2. `[J, Q_α] = Σ_β c_αβ Q_β` and `[J, Λ_α] = Σ_β c_αβ Λ_β`, with the same `c = (i/2)γ^{ij}`, which is antisymmetric †
3. `Σ_α Λ_α² = (|x_i|² + |x_j|²)/32 + Σ_{k≠i,j} |x_k|²/392 ≤ |x|²/32` †
4. for real smooth `h`: `[Q_α, h] = −i ∂_k^A h (γ^kθ^A)_α`, and `Σ_α [Q_α,h]*[Q_α,h] = 8|∇h|²`

**Why 1 holds for any gamma matrices.** Three terms arise.
- Orbital: `x_m·p_k tr(γ^k M^m)`. With `tr γ^kγ^l = 16δ` and `tr(γ^k γ^{ijm}) = 0` this is `x_i·p_j − x_j·p_i`.
- Spin: `−i θ (Σ_k γ^k M^k) θ`. The first part of `M` gives `γ^{ij}/8`. The second gives `7/56 = 1/8`, one unit for each of the seven
  remaining directions. The total is `γ^{ij}/4`.
- Cubic: proportional to `tr(γ^{kl} M^m)`. A product of one, three or five distinct gammas is traceless: some gamma outside the product
  anticommutes with it. So the term vanishes for **any** structure constants, hence for every SU(N).

This uses only the Clifford relations in `AlgebraData`. It does not depend on a choice of matrices.

**Sign binding to the qualified rotations.** The Lean action is `(A_t f)(X) = exp(tK) f(O_t X)`. There `O_t` has velocity `X_i` in direction 8 and
`−X_8` in direction i. `K = ¼ θγ^{i8}θ`, because `sourceSpinPlaneGenerator = ½γ^{i8}` and the normalised Majoranas are `√2 θ`. So the
generator of `A_t` is exactly `iJ_{i8}`, orbital and spin parts with the same relative sign as in `J`. With the opposite sign, identity 1 fails †.

## 2. An estimate on 𝒟

**Proposition.** Let `χ` be real, radial, smooth, `0 ≤ χ ≤ 1`, supported in `|x| ≤ 2R`. For every `f ∈ 𝒟`

    ‖χ J f‖ ≤ sup(|x||∇χ|) · ‖f‖_{L²(supp ∇χ)} + 2√2 · R · q(f)^{1/2}.

*Proof.* `J`, `Q_α`, `Λ_α` are symmetric on `𝒟`, and `J` commutes with `χ`. Put `u = χ² J f ∈ 𝒟`. By 1,

    ‖χJf‖² = ⟨u, Jf⟩ = Σ ⟨Q_α u, Λ_α f⟩ + Σ ⟨Λ_α u, Q_α f⟩.

In the first sum `Q_α u = [Q_α, χ²]Jf + χ² Q_α J f` and `Q_α J f = J Q_α f − Σ_β c_αβ Q_β f`. Move `J` across, using `[J, Λ_α]` from 2. The two
terms that contain `c` cancel, because `c` is antisymmetric and occurs once with each order of indices. What remains is

    ‖χJf‖² = Σ ⟨[Q_α, χ²]Jf, Λ_α f⟩ + 2 Re Σ ⟨Q_α f, Λ_α χ² J f⟩.

By 3, 4 and Cauchy–Schwarz the first sum is at most `∫ 4√2 χ|∇χ| |Jf| · |x||f|/(4√2)`. The second is at most
`2 · (Σ‖Q_αf‖²)^{1/2} · (2R/(4√2)) ‖χJf‖`, and `Σ‖Q_αf‖² = 16 q(f)`. Divide by `‖χJf‖`. ∎

The remaining operator identity, with a polynomial in place of `χ²`, is also checked for one colour †.

## 3. The theorem

**Theorem.** Let `ψ ∈ L²`, and let `f_n ∈ 𝒟` satisfy `f_n → ψ` and `Q_α f_n → 0` in `L²` for all sixteen α. Then `U(g)ψ = ψ` for every `g ∈ Spin(9)`.

*Proof.* Take `φ ∈ 𝒟` and `R` so large that `χ_R = 1` on `supp φ`. Use `|x||∇χ_R| ≤ κ` with `κ` independent of `R`. Then

    |⟨Jφ, ψ⟩| = lim_n |⟨φ, χ_R J f_n⟩| ≤ ‖φ‖ lim_n ( κ‖f_n‖_{|x|≥R} + 2√2 R q(f_n)^{1/2} ) = κ ‖φ‖ ‖ψ‖_{|x|≥R}.

First `n → ∞` at fixed `R`, then `R → ∞`: `⟨Jφ, ψ⟩ = 0`. Let `A_t` be the rotation group in the plane. It maps `𝒟` to itself and
`d/dt A_tφ = iJA_tφ` in `L²` (smooth, supports in a common ball). So `t ↦ ⟨A_tφ, ψ⟩` has derivative zero, and `A_tψ = ψ`. The planes
`(i,9)`, `i ≤ 8`, suffice: `[J_{i9}, J_{j9}]` is a multiple of `J_ij`, so these one-parameter groups generate the connected group Spin(9). ∎

**Hypothesis for physical zero modes.** The Lean Hamiltonian is `H = (1/16) T†T`, with `T` the closed joint column of the sixteen charges. If
`Hψ = 0` then `‖Tψ‖² = 16⟨ψ, Hψ⟩ = 0`, so `(ψ, 0)` lies in the closure of the joint core graph. This is precisely the existence of the `f_n`,
simultaneously for all α.

**What is not used:** pointwise regularity of `ψ`; any decay beyond `L²`; `Jψ ∈ L²`; finite dimension of the kernel; `Λψ` in any
operator domain; self-adjointness of `J`; gauge invariance; anticommutation of different charges. RWEX1 and CELL1 are not needed.

**What is essential:** `L²`. With one colour the potential vanishes, and a constant spinor is smooth, satisfies `Q_αψ = 0`, and has
`J_ijψ ≠ 0`. It is not normalizable. An argument that never used the vanishing tail would prove a false statement.

## 4. Positivity in a rotation sector, with explicit dependence

Suppose, as in Claim A of the colour-cell argument, that `q(f) ≥ c∫|x||f|² − C‖f‖²` on a form core of type-λ states inside `𝒟`, `λ ≠ 0`, `c > 0`.

- **Qualitative.** The resolvent of `H_λ` is compact, so on a nonzero sector the lowest eigenvalue exists. It is ≥ 0. If it were 0, its
  eigenvector would be Spin(9) invariant and of nontrivial type. So it is positive.
- **Direct.** Let `‖f‖ = 1` and `q(f) = E ≤ 1`. Then `‖f‖²_{|x|≥R} ≤ τ_R := (1+C)/(cR)`. Sum the estimate over the 36 planes, with
  `Σ_{i<j}‖J_ij χf‖² = c₂(λ)‖χf‖²` and `c₂(λ) = Σ_i λ_i(λ_i + 9 − 2i) > 0`:

      (c₂(λ)(1 − τ_R))^{1/2} ≤ 6κ τ_R^{1/2} + 12√2 · R · E^{1/2}.

  For `R` large the `τ_R` terms are small, so `E` has a positive lower bound depending on `λ, c, C`. This does not use Rellich.

Both depend on Claim A, which is analytical. `c` and `C` may vary with λ, so nothing uniform in λ follows, and no numerical value is proposed.
