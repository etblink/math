# Every normalizable zero mode is Spin(9) invariant

2026-12-23. Status: **A** (Project Lead, no independent review), with the finite algebra checked exactly (**C**). Not Lean, not qualified.
The statement is that of Sethi and Stern's invariance theorem for these models, cited in the October 5 preprint. The short proof
below was derived here; I did not compare it with theirs, and claim no novelty.

**Statement.** Let `ψ` be square integrable, gauge invariant, with `H ψ = 0`. Then `J_ij ψ = 0` for all rotation generators. So `H_λ` has trivial
kernel for **every** nontrivial type λ, in particular whenever `λ₂ + λ₃ ≥ 3`. No decay of `ψ` is assumed.

**Identity.** With `{θ, θ} = 1`, `Q_α = p_k^a (γ^k θ^a)_α + (x x θ)`, `J_ij = x_i·p_j − x_j·p_i − (i/4) θγ^{ij}θ` and

    Λ_α = (1/16) [x_i^a (γ^j θ^a)_α − x_j^a (γ^i θ^a)_α] + (1/56) Σ_{k≠i,j} x_k^a (γ^{ijk} θ^a)_α

one has `J_ij = Σ_α {Q_α, Λ_α}`. Everything is linear in θ, so this is three matrix facts: the orbital trace, `Σ_k γ^k M^k = ¼γ^{ij}`, and
vanishing of the trace against `γ^{kl}`. All hold in integer arithmetic for the 72 ordered pairs
([script](checks/zero_mode_identity.py), [output](checks/zero_mode_identity_output.txt)).

**Proof.** `H = Q̄_α²` (Q), so `Q_α ψ = 0` for all α, and `ψ` is smooth by elliptic regularity. Since `[J, Q_α]` is a combination of the `Q_β`, also
`Q_α Jψ = 0`. Let `χ_R` be a radial cut-off, 1 for `|x| ≤ R`, 0 for `|x| ≥ 2R`, `|∇χ_R| ≤ C/R`. Then

    ‖χ_R Jψ‖² = Σ_α ⟨χ_R² Jψ, Q_α Λ_α ψ⟩ = Σ_α ⟨[Q_α, χ_R²] Jψ, Λ_α ψ⟩ ≤ (C/R) ‖χ_R Jψ‖ · C·2R ‖ψ‖_{R ≤ |x| ≤ 2R}.

So `‖χ_R Jψ‖ ≤ C′ ‖ψ‖` on the shell, which tends to 0. ∎

The point is that `Λ` grows only linearly, which the cut-off gradient exactly compensates.

**Use.** It supplies what the colour-cell bound cannot, because that bound has an additive constant. Together, for `λ₂ + λ₃ ≥ 3`: compact
resolvent and trivial kernel, hence a strictly positive lowest eigenvalue. No value or uniform gap follows.

**To qualify it:** the core identity is finite Clifford algebra plus the qualified covariance and is a good Lean target. The regularity step
needs either new Lean or a weak formulation.
