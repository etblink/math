# Every even label has spectrum `[0, ∞)`: analytical proof

Mathematics Project Lead, 2026-12-28. **A**: one author, not in Lean, not read by anyone else. It carries out the [obligation](PROOF_OBLIGATION_EVEN_LABELS_2026_12_28.md). Notation of the [multiplet note](MULTIPLET_LABELS_2026_12_28.md) (cited as ML): `P₊ = ⊕_R S ⊗ R ⊗ 𝓜_R`, `T_k = (k,0,0,0)`, `σ_k` the spectrum of `H` on the multiplets with `R = T_k`.

> **Theorem.** `σ_k = [0, ∞)`, as a set, for every even `k ≥ 0`, **including `k = 0`**.

## Inputs

| | Fact | Status |
|---|---|---|
| J1 | `f = φ(r) e^{−G} Z`, `φ = e^{ikr}χ(r/L)`, `G = V/(√2 r)`, `Z = p(Y/r)s`: gauge and rotation invariant core functions, supported in `L/2 ≤ r ≤ 4L`. For suitable `L → ∞`, `∫(1+G)⁴e^{−2G}` over the support is at most `C‖f‖²` | Q (RIS1); this form in [PROOF](../invariant-spectrum-20261225/PROOF.md), sections 1, 5 |
| J2 | At rank one, `p = n ⊗ q`: `Z(p) ≠ 0` lies on the lowest level of `Y(p)`, and `‖Z(p)‖ = z₀` is the same everywhere | Q (RIS1) |
| J3 | Every `x` with `r = 1` has a rank-one unit point within `6√V(x)` | Q (RIS1) |
| J4 | `h(x) = (Σ_A (x_{0A} + i x_{1A})²)^{ℓ/2}`, `ℓ` even: gauge invariant, highest weight of type `T_ℓ`; `‖hf‖² ≥ cL^{2ℓ}‖f‖²` | Q (EPW1) |
| J5 | `Q_β` self-adjoint, `Q_β² = H`; anticommutation; covariance; the factorization of `P₊` | ML, inputs and section 1 |

On core functions `Q_β = −i Σ (γ^iθ^A)_β ∂_{iA} + pot_β`, `pot_β = (1/√2) Σ ε_{ABC} x_i^B x_j^C (½[γ^i,γ^j]θ^A)_β`, `{θ^A_α, θ^B_β} = δδ`.

## 1. An exact Clifford algebra of matrix functions

For `x ≠ 0` let `N_β(x) = Σ x_i^A (γ^iθ^A)_β / r`. Since `[Q_β, r²/2] = −i r N_β`, the `N_β` are gauge invariant and rotate like the `Q_β`. And, **at every `x`**,

    {N_α, N_β} = Σ (γ^iγ^j)_{αβ} x_i·x_j / r² = δ_αβ,

because `x_i·x_j` is symmetric. So `√2 N_β` satisfies the same relations as `Γ_β = Q_βH^{−1/2}`, with no error.

## 2. The charges act on `f` like `kN`

> **Lemma 1.** Let `W` be a product of `m` of the `N`'s. With `C` not depending on `L`: `‖Q_β(Wf) − kN_βWf‖ ≤ (C/L)‖f‖` for the `L` of J1.

*Proof.* Differentiate `Wf = φe^{−G}WZ`. The derivative of `e^{ikr}` gives `kN_βWf` exactly. What is left is `e^{−G}` times

    −i e^{ikr}(χ'/L) N_βWZ  −  iφ Σ(γ^iθ^A)_β ∂_{iA}(WZ)  +  φ B_β WZ,     B_β = i Σ(γ^iθ^A)_β ∂_{iA}G + pot_β.

The first two are at most `C/L`: `WZ` is smooth and homogeneous of degree 0. For the third put `F = B_βWZ`, homogeneous of degree 2.

**Claim:** `‖F(x)‖ ≤ C V(x)/r²`, `= √2 C G/r`. By homogeneity take `r = 1`, and `p` as in J3. It is enough that `F(p) = 0` and `dF_p = 0`; then `‖F(x)‖ ≤ C|x − p|² ≤ 36 C V`.
- `B_β(p) = 0`: `G ≥ 0` has a minimum at `p`, and `pot_β(p)` contains only `n_in_j(q × q)`. So `F(p) = 0` and `dF_p(y) = dB_p(y)v` with `v = W(p)Z(p)`.
- Along the cone of rank-one points `B_β` vanishes, so `dB_p(y) = 0` for tangent `y`. The other directions are `y = m ⊗ b`, `m ⟂ n`, `b ⟂ q`. Take `q` the first and `b` the second colour, `c = q × b` the third. Then `dG` at `p + ty` is `√2 t y`, and

      dB_p(y) = √2 [ i(γ^mθ²) + γ^nγ^mθ³ ]_β = √2 [ γ^m ( iθ² − γ^nθ³ ) ]_β .

- `Y(p) = √2 i Σ_α θ²_α(γ^nθ³)_α` is a sum of 16 commuting terms `±1/√2`. On the lowest level each is `−1/√2`, that is `iθ²_α(γ^nθ³)_α v = −½v`. Multiply by `θ²_α`: `iθ²_αv = (γ^nθ³)_αv`. So `(iθ² − γ^nθ³)_α` kills `Z(p)`. It anticommutes with `N(p) = γ^nθ^q`, which contains only the first colour. So it kills `v`. ∎ (claim)

So the pointwise error is at most `C(1+G)e^{−G}/L` on the support of `f`, and J1 gives the lemma. ∎

**With the polynomial.** Put `u = hf/‖hf‖`. The extra term `−iΣ(γ^iθ^A)_β(∂_{iA}h)Wf` is at most `CL^{ℓ−1}‖f‖`. The other terms are multiplied by `|h| ≤ CL^ℓ`. By J4

    ‖Q_β(Wu) − kN_βWu‖ ≤ C/L.                                                   (1)

## 3. From `N` to the true Clifford algebra, and the energy

Let `κ = k/√2`, so `κ² = E = k²/2`. For `a = Wu` and `b = √2N_βa`, (1) and `N_β² = ½` give `Q_βa = κb + O(1/L)` and `Q_βb = κa + O(1/L)`. So `‖(Q_β ∓ κ)(a ± b)‖ ≤ C/L`.

- `|sgn t − 1| ≤ (2/κ)|t − κ|`, and the same for `−κ`. So `sgn(Q_β)a = b + O(1/L)`. The operators `sgn(Q_β)` are bounded, so by induction on the length

      sgn(Q_{β₁})⋯sgn(Q_{β_m})u = 2^{m/2}N_{β₁}⋯N_{β_m}u + O(1/L).               (2)

- With `W = 1`: for `δ > 0` the part of `u` with `|H − E| > δ` has norm at most `C_δ/L`. So the part in `ker H` goes to 0 too.

## 4. The labels

By ML, `V(g) = U(g)U_S(g)⁻¹` on `P₊`, where `U_S(g) = P_g(Γ)` is a polynomial in the `Γ`'s with coefficients bounded in `g`. Define `V'(g) = U(g)P_g(√2N)⁻¹` on all gauge-invariant states. By section 1 this is also a continuous unitary representation. By (2), `V(g)u₊ − V'(g)u → 0` uniformly in `g`, `u₊` the part of `u` in `P₊`. Let `Π_k`, `Π'_k` be the projections on the type `T_k` for `V` and `V'` (averages over the group with a character). Then `Π_ku₊ − Π'_ku → 0`.

> **Lemma 2.** As `L → ∞`, `‖Π'_ku‖² → w_{ℓ,k}`, the share of the harmonics of degree `k` in the functions `(n_an_b − δ_ab/9)(n₀ + in₁)^ℓ` on the sphere `S⁸`.

*Proof.* `f` is rotation invariant and `U(g)`, `P_g(√2N)` give `V'` in either order. So

    ⟨hf, V'(g)hf⟩ = ∫ h̄(x) h(g⁻¹x) ⟨f(x), P_g(√2N(x))⁻¹f(x)⟩ dx.

*At a rank-one point `p = n ⊗ q`.* The group `Spin(8)_n` that fixes `n` fixes `p`, so it fixes `Z(p)`. It acts on the fermions of the colours 2, 3 through the lowest level of `Y(p)`, which is one line; `Spin(8)` has no characters, so it acts there trivially. So it acts on `Z(p)` through the first colour only. For `g ∈ Spin(8)_n` this action is `P_g(√2N(p))`, because `N(p) = γ^nθ^q` and `γ^n` commutes with `γ^iγ^j`, `i, j ⟂ n`. So `Z(p)` is a `Spin(8)_n`-fixed vector for the algebra of the `N(p)`. In `S = 44 + 84 + 128` there is exactly one such line: 44 = 1 + 8 + 35, 84 = 28 + 56, 128 = 8 + 8 + 56 + 56. It is spanned by `t(n) = nn − 1/9` in 44. So

    ⟨Z(p), P_g(√2N(p))⁻¹Z(p)⟩ = z₀² (9/8) ((n·gn)² − 1/9) = z₀² (9/8) t(n)·t(g⁻¹n).

*Near rank one.* Both `h/r^ℓ` and `⟨Z, P_g(√2N)⁻¹Z⟩` are homogeneous of degree 0 and smooth, uniformly in `g`. Their values at `x` and at the nearest rank-one point differ by at most `C√V/r² = C(√2G)^{1/2}r^{−3/2}`. With J1 this contributes a part that goes to 0. The direction `n(x)` is defined up to sign almost everywhere, and `h` and `t` are even. `r` and `G` are rotation invariant, so `n(x)` is uniformly distributed on `S⁸`, independently of them. Therefore, uniformly in `g`,

    ⟨u, V'(g)u⟩ → ∫ h̄(n)h(g⁻¹n) t(n)·t(g⁻¹n) dn / ∫ |h|²|t|² dn.

The right side is the matrix element of `g` on the function `h·t` in `L²(S⁸) ⊗ ℝ⁴⁴`, the group acting on the argument only. Averaging with the character of `T_k` gives the claim. ∎

**The shares** ([exact](checks/expected_shares.py)). Multiplication by a coordinate raises the degree `l` with weight `(l+7)/(2l+7)` and lowers it with weight `l/(2l+7)`. So

    w_{ℓ,ℓ} = 7ℓ(ℓ+7) / (4(2ℓ+5)(2ℓ+9)),    w_{2,0} = 1/44.

## 5. End of the proof

Let `k` be even and `E > 0`. Take `ℓ = k` if `k ≥ 2`, and `ℓ = 2` if `k = 0`. By section 4, `‖Π_ku₊‖² → w > 0`. `Π_k` commutes with `H`, so by section 3 the part of `Π_ku₊` with `|H − E| > δ` goes to 0. So `H` on the label `T_k` has spectrum in `[E − δ, E + δ]`, for every `δ > 0`. Spectra are closed, so `(0, ∞) ⊂ σ_k`, and then `[0, ∞) ⊂ σ_k`. And `H ≥ 0`. ∎

## 6. Consequences

1. With DPO1 and ML section 4, all labels are settled: **the spectrum of `H` on the multiplets with label `R` is `[0, ∞)` for `R = T_k`, `k` even; for all other `R` together it is discrete and positive.**
2. **Rotation types.** The type `λ` has spectrum `[0, ∞)` if `λ` occurs in `S ⊗ T_k` for some even `k`; otherwise it is purely discrete and positive. In particular `(ℓ,1,0,0)` has spectrum `[0, ∞)` for every even `ℓ ≥ 2`, the question left open in ML section 7.
3. Obligations E1b and E1c are not needed: only first commutators with one charge occur.

## 7. Weak points, for a reader

- Section 2, the claim: that `dF_p` vanishes in **all** 27 directions. This is the only place where the coefficients of the Hamiltonian matter. A sign error there would destroy the proof. [Numerical test](experiments/README.md) on the real seed.
- Section 4: that `P_g(√2N(p))` agrees with the action on the first colour for `g ∈ Spin(8)_n`, and the uniform distribution of `n(x)`.
- J1 is used with the weight `(1+G)²` and with `√G`. RIS1 has `(1+G)⁴`.

## Limits

Spectra are sets. Nothing here gives absolute continuity, multiplicity, absence of eigenvalues in `[0, ∞)`, a zero-energy state or its absence, SU(N) for `N > 2`, or a physical statement. That scattering states carry the even labels is known in the physics literature ([light types](../claim-a-20261223/LIGHT_TYPES_2026_12_24.md)); no priority is claimed.
