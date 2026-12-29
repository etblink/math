# The spectrum on rotation-invariant states: analytical proof

Mathematics Project Lead, 2026-12-25. **A**, one author. The whole argument is now also in Lean (**L**); the differences are listed in the [result](RESULT_2026_12_25.md). The Lean theorems are qualified ([RIS1](RIS1_GREEN_2026_12_26.md)); this text and its constants are not.

> **Claim.** For every `E ≥ 0` and `ε > 0` there is `Ψ ∈ dom H`, gauge invariant and rotation invariant, with `‖Ψ‖ = 1` and `‖HΨ − EΨ‖ < ε`.

CLA5, CLA6 and CLA7 are not used in the argument and are not changed by it.

## 1. Notation

`x ∈ ℝ^{9×3}`, rows `x_i ∈ ℝ³` (colour), `r = |x|`, `M = xᵀx`. `V(x) = Σ_{i<j} |x_i × x_j|²`. On gauge-invariant core functions

    H f = −½ Δf + V f + Y(x) f,    Y(x) = (i/√2) Σ ε_{ACD} x_j^D γ^j_{αβ} θ^A_α θ^C_β   (**L**, `square_apply`, `field_apply`),

linear in `x`, self-adjoint. `s` is the unit vector on the seed line: invariant under gauge transformations and rotations (Q).

**Trial functions.** With `T(x) = Y(x)/r`, `e_j = (−8 + j)√2` and

    p(t) = ∏_{j=1}^{16} (t − e_j)/(e_0 − e_j),    G = V/(√2 r),    Z(x) = p(T(x)) s,
    f(x) = e^{ikr} χ(r/L) e^{−G(x)} Z(x),    k = √(2E).

`χ` is smooth, `0 ≤ χ ≤ 1`, supported in `[½, 4]`, equal to 1 on `[1, 3]`, `|χ'| ≤ c₁`, `|χ''| ≤ c₂`.

`f` is smooth with compact support away from 0. Every ingredient is built from `r`, `V`, `Y` and `s`. So `f` is gauge invariant and rotation invariant. **No direction in space or colour is chosen**, and there is no averaging.

## 2. Fermions

**Rank one.** Let `x = n ⊗ q`, `|n| = |q| = 1`. By covariance take `n` the axis 8 and `q` the first colour. There `Y` is a sum of 16 commuting operators `±√2 i θ¹_α θ²_α`, each with square `½`. So its levels are among `e_0, …, e_16` (**L**, `levels`), and `(Y − e_0) p(Y) = 0` (**L**, `filter_lowest`).

**The channel.** `z₀² := ‖p(Y(n⊗q)) s‖² = 4/1287`, the same for all `n, q` by covariance. Exact finite computation (**C**, [script](experiments/seed_valley_overlap.py)); only `z₀ ≠ 0` is needed. For that one coefficient suffices: with all light modes empty it is a sum of 256 terms, equal to 896 before normalisation (**L**, `tree_value`). The sum is a linear functional `ell` with `ell(Y v) = e_0 ell(v)` for every `v`, so `ell(p(Y)s) = 896/√8072064 ≠ 0` (**L**, `Channel.channel`).

**Near rank one, in space and colour together.** For every `x ≠ 0` there are unit `n`, `q` with

    | x/r − n⊗q | ≤ 6 √V / r²            (L, `rank_one`)

`q` is the direction of the largest row. Let `a = 8√6`; then `‖Y(x)‖ ≤ a r`, because the singular values of `x` sum to at most `√3 r` and `Y` has norm `8√2` at unit rank one. Put

    b_j = (a + |e_j|)/(j√2),  B₀ = ∏ b_j,  S = Σ_j 1/(j√2 b_j)
    B_L = 6 a B₀ S,   B_P = 6 a (a + 8√2) B₀ (S + 1/(a + 8√2)),
    B₁ = √26 a B₀ S,  B₂ = B₀ ( S (2√27 + 30) a + 26 S² a² ).

Then for all `x ≠ 0`:

    ‖Z‖ ≤ B₀                                 ‖Z(x)‖ ≥ z₀ − B_L √V/r²
    (Σ_e ‖∂_e Z‖²)^{1/2} ≤ B₁/r              Σ_e ‖∂_e² Z‖ ≤ B₂/r²
    ‖(T − e_0) Z‖ ≤ B_P √V/r²

The second and last follow from the product rule for differences (**L** in the form `filter_lipschitz`, `filter_defect`, with cruder constants). For the derivatives: `∂_e T = Y(e − x x_e/r²)/r`, so `Σ_e ‖∂_e T‖² ≤ 26 a²/r²`, and `Σ_e ‖∂_e² T‖ ≤ (2√27 + 30) a/r²`.
Numerically `B₀ ≈ 4.5·10⁶`, `B₁ ≈ 2.9·10⁸`, `B₂ ≈ 2.1·10¹⁰`, `B_L ≈ 3.4·10⁸`, `B_P ≈ 1.1·10¹⁰`. They are far from sharp.

## 3. Scalars

    x·∇V = 4V,   ΔV = 32 r²,   |∇V|² = 4 r² V + 12 det M,   0 ≤ det M ≤ V²/(3r²),   3V ≤ r⁴.

Hence `∂_r G = 3G/r`, `ΔG = 16√2 r − 32 G/r²`, `|∇G|² = 2V + 6 det M/r² − (7/2) V²/r⁴ ≤ 2V`, and, with `V²/r⁴ = 2G²/r²`,

    ρ := V − ½|∇G|²,   |ρ| ≤ (7/2) G²/r².

## 4. The pointwise estimate

Write `φ(r) = e^{ikr} χ(r/L)`. Differentiating `φ e^{−G} Z`:

    (H − ½k²) f = e^{−G} { [ −½(φ'' + k²φ) − 13 φ'/r + 3 φ' G/r − 16 φ G/r² + φ ρ ] Z
                           + φ ∇G·∇Z − φ' ∂_r Z − ½ φ ΔZ + φ r (T − e_0) Z }.

The term `½ΔG = 8√2 r` has been cancelled against `e_0 r = −8√2 r`: zero-point energy of the oscillators against the lowest fermion level. `Z` is homogeneous of degree 0, so `∂_r Z = 0`.
On the support `L/2 ≤ r ≤ 4L`. With `√V = (√2 r G)^{1/2}` and `|∇G| ≤ (2√2 r G)^{1/2}`, for `L ≥ 1`:

    ‖(H − ½k²) f(x)‖ ≤ K L^{−1/2} (1 + G)² e^{−G},   zero off the support,
    K = B₀ ( ½c₂ + k c₁ + 32 c₁ + 32 k + 78 ) + 2^{5/4} B₁ + 2 B₂ + 2^{3/4} B_P.

This is where the space and colour dependence enter together: `r‖(T − e_0)Z‖ ≤ B_P √V/r = B_P 2^{1/4} (G/r)^{1/2}`, and `‖∇G·∇Z‖ ≤ 2^{3/4} B₁ (G/r)^{1/2}`.

## 5. Norms

Let `a_j = ∫_{2^j ≤ r < 2^{j+1}} e^{−2G}`. `G` is homogeneous of degree 3.

1. *Moments* (**L**, `moment_le`). `(1+G)⁴ e^{−2G} ≤ 16 e^{−G}`, and `x ↦ 2x` gives `∫_{shell j+1} (1+G)⁴ e^{−2G} ≤ 16·2²⁷ a_j`.
2. *Lower bound* (**L** in the form `mass_lower`). On the ball of radius `2^{−j}` about `(3/2) 2^j e⊗q` the function `G` is bounded by a constant. (Corrected 2026-12-28: the centre had `2^{j+1}`, which lies in the next shell. The Lean text has the right pairing, `ball_shell`.) So `a_j ≥ c 2^{−27j}`.
3. *Good shells* (**L**, `good_index`). A sequence with `a_j ≥ c 2^{−27j}` satisfies `a_{j−2} + a_{j−1} ≤ 2⁵⁶ a_j` for arbitrarily large `j`: otherwise it would decay faster.

Take `L = 2^j` with `j` good, `C₀ = 2⁵⁶ + 1`. The support of `f` lies in the shells `j−1, j, j+1`, so

    ‖(H − ½k²) f‖² ≤ (K²/L)·16·2²⁷ (a_{j−2} + a_{j−1} + a_j) ≤ 2³¹ C₀ (K²/L) a_j.

On shell `j`, `χ = 1` and `‖Z‖² ≥ ½z₀² − B_L² V/r⁴`, with `V/r⁴ = √2 G/r³ ≤ √2 G/L³`. Therefore

    ‖f‖² ≥ ( ½z₀² − 2³² C₀ B_L² / L³ ) a_j ≥ ¼ z₀² a_j   for large L.

So `‖(H − E)f‖ ≤ C L^{−1/2} ‖f‖` along good `L → ∞`, with `C² = 2³³ C₀ K²/z₀²`. ∎

## 6. What this does and does not establish about "one scattering channel"

- **Established by the argument (once complete):** the channel exists. `z₀ ≠ 0` is the exact statement that the invariant fermion vector has a component on the lowest heavy level.
- **Supported by computation only:** at a rank-one point the space of invariant light-fermion states is one-dimensional. This suggests there is no second channel. The claim above neither needs nor proves that.
- **Not addressed:** multiplicity of the continuous spectrum, wave operators, absolute continuity, eigenvalues in the continuum.

Nothing here decides whether zero is an eigenvalue.
