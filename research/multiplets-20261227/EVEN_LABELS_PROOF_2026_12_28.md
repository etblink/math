# Every even label has spectrum `[0, ∞)`: analytical proof

Mathematics Project Lead, 2026-12-28. **A**: analytical, not in Lean. Second version, after an [outside reading](reviews/ASSESSMENT_EVEN_LABELS_2026_12_28.md) that found the theorem sound, two local errors and several steps too short. It carries out the [obligation](PROOF_OBLIGATION_EVEN_LABELS_2026_12_28.md). Notation of the [multiplet note](MULTIPLET_LABELS_2026_12_28.md) (cited as ML): `P₊ = ⊕_R S ⊗ R ⊗ 𝓜_R`, `T_k = (k,0,0,0)`, `σ_k` the spectrum of `H` on the multiplets with `R = T_k`. `τ = √(2E) > 0` is the radial momentum (RIS1 calls it `k`); `k` is only a label.

> **Theorem.** `σ_k = [0, ∞)`, as a set, for every even `k ≥ 0`, **including `k = 0`**.

## Inputs

| | Fact | Status |
|---|---|---|
| J1 | `f = φ(r) e^{−G} Z`, `φ = e^{iτr}χ(r/L)`, `G = V/(√2 r)`, `Z = p(Y/r)s`: gauge and rotation invariant core functions, supported in `L/2 ≤ r ≤ 4L`. For suitable `L → ∞`, `∫(1+G)⁴e^{−2G}` over the whole annulus `L/2 ≤ r ≤ 4L` is at most `C‖f‖²` | the lemmas are in modules of RIS1 (Q); this form **A**, in [PROOF](../invariant-spectrum-20261225/PROOF.md), sections 1, 5 |
| J2 | At rank one, `p = n ⊗ q`: `Z(p) ≠ 0` lies on the lowest level of `Y(p)`, and `‖Z(p)‖ = z₀` is the same everywhere | Q (RIS1) |
| J3 | Every `x` with `r = 1` has a rank-one unit point within `6√V(x)` | Q (RIS1) |
| J4 | `h(x) = (Σ_A (x_{0A} + i x_{1A})²)^{ℓ/2}`, `ℓ` even: gauge invariant; `‖hf‖² ≥ cL^{2ℓ}‖f‖²`. At rank one `h = r^ℓ(n₀ + in₁)^ℓ` | Q (EPW1). That `h` is a highest-weight vector of type `T_ℓ` is **A** and not used |
| J5 | `Q_β` self-adjoint, `Q_β² = H`; anticommutation; covariance; the factorization of `P₊` | ML, inputs and section 1 |

On core functions `Q_β = −i Σ (γ^iθ^A)_β ∂_{iA} + pot_β`, `pot_β = (1/√2) Σ ε_{ABC} x_i^B x_j^C (½[γ^i,γ^j]θ^A)_β`, `{θ^A_α, θ^B_β} = δδ`.

## 1. An exact Clifford algebra of matrix functions

For `x ≠ 0` let `N_β(x) = Σ x_i^A (γ^iθ^A)_β / r`. Since `[Q_β, r²/2] = −i r N_β`, the `N_β` are gauge invariant and rotate like the `Q_β`. And, **at every `x`**,

    {N_α, N_β} = Σ (γ^iγ^j)_{αβ} x_i·x_j / r² = δ_αβ,

because `x_i·x_j` is symmetric. So `√2 N_β` satisfies the same relations as `Γ_β = Q_βH^{−1/2}`, with no error.

## 2. The charges act on `f` like `τN`

> **Lemma 1.** Let `W` be a product of `m` of the `N`'s. With `C` not depending on `L`: `‖Q_β(Wf) − τN_βWf‖ ≤ (C/L)‖f‖` for the `L` of J1.

*Proof.* Differentiate `Wf = φe^{−G}WZ`. The derivative of `e^{iτr}` gives `τN_βWf` exactly. What is left is `e^{−G}` times

    −i e^{iτr}(χ'/L) N_βWZ  −  iφ Σ(γ^iθ^A)_β ∂_{iA}(WZ)  +  φ B_β WZ,     B_β = i Σ(γ^iθ^A)_β ∂_{iA}G + pot_β.

The first two are at most `C/L`: `WZ` is smooth and homogeneous of degree 0. For the third put `F = B_βWZ`, homogeneous of degree 2.

**Claim:** `‖F(x)‖ ≤ C V(x)/r²`, `= √2 C G/r`. By homogeneity take `r = 1`, and `p` as in J3. It is enough that `F(p) = 0` and `dF_p = 0`; then `‖F(x)‖ ≤ C|x − p|² ≤ 36 C V`, with `C` from the second derivatives of `F` near the compact set of unit rank-one points; away from that set `V` is bounded below.
- `B_β(p) = 0`: `G ≥ 0` has a minimum at `p`, and `pot_β(p)` contains only `n_in_j(q × q)`. So `F(p) = 0` and `dF_p(y) = dB_p(y)v` with `v = W(p)Z(p)`.
- Along the cone of rank-one points `B_β` vanishes, so `dB_p(y) = 0` for tangent `y`. The other directions are `y = m ⊗ b`, `m ⟂ n`, `b ⟂ q`. Take `q` the first and `b` the second colour, `c = q × b` the third. `V` is the sum of the squared minors, so its second derivative at `p` is twice the projection on these 16 directions, and `∇G(p + ty) = √2 t y + O(t²)`. In `pot` the two places for `y` add. So

      dB_p(y) = √2 [ i(γ^mθ²) + γ^nγ^mθ³ ]_β = √2 [ γ^m ( iθ² − γ^nθ³ ) ]_β .

- `Y(p) = √2 i Σ_α θ²_α(γ^nθ³)_α` is a sum of 16 commuting terms `±1/√2`. On the lowest level each is `−1/√2`, that is `iθ²_α(γ^nθ³)_α v = −½v`. Multiply by `θ²_α`: `iθ²_αv = (γ^nθ³)_αv`. So `(iθ² − γ^nθ³)_α` kills `Z(p)`. It anticommutes with `N(p) = γ^nθ^q`, which contains only the first colour. So it kills `v`. ∎ (claim)

So the pointwise error is at most `C(1+G)e^{−G}/L` on the support of `f`, and J1 gives the lemma. ∎

**With the polynomial.** Put `u = hf/‖hf‖`. The extra term `−iΣ(γ^iθ^A)_β(∂_{iA}h)Wf` is at most `CL^{ℓ−1}‖f‖`. The other terms are multiplied by `|h| ≤ CL^ℓ`. By J4

    ‖Q_β(Wu) − τN_βWu‖ ≤ C/L.                                                   (1)

`C` depends on `ℓ`, `τ`, `χ` and `W`, not on `L`. Only finitely many `W` are needed.

## 3. From `N` to the true Clifford algebra, and the energy

Let `κ = τ/√2 = √E`. For `a = Wu` and `b = √2N_βa`, (1) and `N_β² = ½` give `Q_βa = κb + O(1/L)` and `Q_βb = κa + O(1/L)`. So `‖(Q_β ∓ κ)(a ± b)‖ ≤ C/L`.

- `|sgn t − 1| ≤ (2/κ)|t − κ|`, and the same for `−κ`. So `sgn(Q_β)a = b + O(1/L)`. The operators `sgn(Q_β)` are bounded, so by induction on the length

      sgn(Q_{β₁})⋯sgn(Q_{β_m})u = 2^{m/2}N_{β₁}⋯N_{β_m}u + O(1/L).               (2)

- With `W = 1`: for `δ > 0` where `|t² − E| > δ`, both `|t − κ|` and `|t + κ|` are at least `d = √(E+δ) − √E`. Apply this to `Q_β` on `a + b` and on `a − b`, and add: the part of `u` with `|H − E| > δ` has norm at most `C/(Ld)`. With `δ < E`: the part in `ker H` goes to 0 too. `H` is never applied to `u`.

## 4. The labels

By ML, `V(g) = U(g)U_S(g)⁻¹` on `P₊`, where `U_S(g) = P_g(Γ)` is a polynomial in the `Γ`'s with coefficients bounded in `g`. Define `V'(g) = U(g)P_g(√2N)⁻¹` on all gauge-invariant states. It is a continuous unitary representation: `C(g) = P_g(√2N)` is one, `U(g)C(h)U(g)⁻¹ = C(ghg⁻¹)` by covariance, so `V'(g)` commutes with every `C(h)` and `V'(g)V'(h) = V'(gh)`. By (2), `V(g)u₊ − V'(g)u → 0` uniformly in `g`, `u₊` the part of `u` in `P₊`. Let `Π_k`, `Π'_k` be the projections on the type `T_k` for `V` and `V'` (averages over the group with a character). Then `Π_ku₊ − Π'_ku → 0`.

> **Lemma 2.** As `L → ∞`, `‖Π'_ku‖² → w_{ℓ,k}`, the share of the harmonics of degree `k` in the functions `(n_an_b − δ_ab/9)(n₀ + in₁)^ℓ` on the sphere `S⁸`.

*Proof.* `f` is rotation invariant and `U(g)`, `P_g(√2N)` give `V'` in either order. So

    ⟨hf, V'(g)hf⟩ = ∫ h̄(x) h(g⁻¹x) ⟨f(x), P_g(√2N(x))⁻¹f(x)⟩ dx.

*At a rank-one point `p = n ⊗ q`.* The group `Spin(8)_n` that fixes `n` fixes `p`, so it fixes `Z(p)`. The lowest level `𝓛` of `Y(p)` has dimension `2^{24−16} = 256`. The 16 operators `N_β(p) = (γ^nθ^q)_β` map it to itself, so they act there as the irreducible module `S`. For `g ∈ Spin(8)_n` both the rotation of the fermions and `P_g(√2N(p))` map `𝓛` to itself and transform the `N(p)` in the same way. By Schur's lemma they differ by a number `c(g)`, a continuous character of `Spin(8)`, so `c = 1`. So `Z(p)` is a `Spin(8)_n`-fixed vector for the algebra of the `N(p)`. In `S = 44 + 84 + 128` there is exactly one such line: 44 = 1 + 8 + 35, 84 = 28 + 56, 128 = 8 + 8 + 56 + 56. It is spanned by `t(n) = nn − 1/9` in 44. So

    ⟨Z(p), P_g(√2N(p))⁻¹Z(p)⟩ = z₀² (9/8) ((n·gn)² − 1/9) = z₀² (9/8) t(n)·t(g⁻¹n).

*Near rank one.* Both `h/r^ℓ` and `⟨Z, P_g(√2N)⁻¹Z⟩` are homogeneous of degree 0 and smooth, uniformly in `g`. Their values at `x` and at the nearest rank-one point differ by at most `C√V/r² = C(√2G)^{1/2}r^{−3/2}`. With J1 this contributes a part that goes to 0. Let `[n(x)]` be the line of the largest singular value of `x`, unique almost everywhere. It moves with `x` under rotations, and `r`, `G` do not change. So for a weight `A(r, G)` and an **even** function `B` on the sphere, `∫A(r,G)B(n(x))dx = ∫A(r,G)dx · ∫B dn`, by averaging over the group. (The line is uniformly distributed; a choice of sign need not be.) The function of `n` below is even, since `h` and `t` are. Therefore, uniformly in `g`,

    ⟨u, V'(g)u⟩ → ∫ h̄(n)h(g⁻¹n) t(n)·t(g⁻¹n) dn / ∫ |h|²|t|² dn.

The right side is the matrix element of `g` on the function `h·t` in `L²(S⁸) ⊗ ℝ⁴⁴`, the group acting on the argument only. Averaging with the character of `T_k` gives the claim. ∎

**The shares.** Let `F = ht` and `D = −Δ − ℓ(ℓ+7)` on the sphere. `t` is a harmonic of degree 2, so `DF = 18F − 2dt(∇h)`. From `|t|² = 8/9`, `t·dt(X) = 0`, `|dt(X)|² = 2|X|²`:

    ⟨F, DF⟩/‖F‖² = 18,    ‖DF‖²/‖F‖² = 324 + 9ℓ(ℓ+7).

On harmonics of degree `ℓ−2, ℓ, ℓ+2` the values of `D` are `−4ℓ−10, 0, 4ℓ+18`. Three linear equations give

    w_{ℓ,ℓ−2} = 9ℓ(ℓ−1) / (8(2ℓ+5)(2ℓ+7)),
    w_{ℓ,ℓ}   = 7ℓ(ℓ+7) / (4(2ℓ+5)(2ℓ+9)),
    w_{ℓ,ℓ+2} = 9(ℓ+7)(ℓ+8) / (8(2ℓ+7)(2ℓ+9)).

In particular `w_{2,0} = 1/44`: one part in the dimension of 44. This derivation is the reader's; my [other one](checks/expected_shares.py) gives the same.

## 5. End of the proof

Let `k` be even and `E > 0`. Take `ℓ = k` if `k ≥ 2`, and `ℓ = 2` if `k = 0`. By section 4, `‖Π_ku₊‖² → w > 0`. `Π_k` commutes with `H`, so by section 3 the part of `Π_ku₊` with `|H − E| > δ` goes to 0. So `H` on the label `T_k` has spectrum in `[E − δ, E + δ]`, for every `δ > 0`. Spectra are closed, so `(0, ∞) ⊂ σ_k`, and then `[0, ∞) ⊂ σ_k`. And `H ≥ 0`. ∎

## 6. Consequences

1. With DPO1 and ML section 4, all labels are settled: **the spectrum of `H` on the multiplets with label `R` is `[0, ∞)` for `R = T_k`, `k` even; for all other `R` together it is discrete and positive.**
2. **Rotation types that occur.** The type `λ` has spectrum `[0, ∞)` if `λ` occurs in `S ⊗ T_k` for some even `k`; otherwise it is purely discrete and positive. (Zero-energy states are invariant, and the invariant type is of the first kind.) In particular `(ℓ,1,0,0)` has spectrum `[0, ∞)` for every even `ℓ ≥ 2`, the question left open in ML section 7.
3. Obligations E1b and E1c are not needed: only first commutators with one charge occur.

## 7. How the steps were checked

- The cancellation in section 2, where one wrong sign would destroy the proof: by the reader, in integers, for all 27 directions and 16 charges at the 27 coordinate points, with a control ([script](checks/even_labels_independent_checks.py), run again here); by me at random rank-one points, and on the real trial function ([experiment](experiments/README.md)).
- Sections 3 and 4: by the reader, by hand.
- The added passages of this version have been read by nobody but me. They follow the reader's text.

## Limits

Spectra are sets. Nothing here gives absolute continuity, multiplicity, absence of eigenvalues in `[0, ∞)`, a zero-energy state or its absence, SU(N) for `N > 2`, or a physical statement. That scattering states carry the even labels is known in the physics literature ([light types](../claim-a-20261223/LIGHT_TYPES_2026_12_24.md)); no priority is claimed.
