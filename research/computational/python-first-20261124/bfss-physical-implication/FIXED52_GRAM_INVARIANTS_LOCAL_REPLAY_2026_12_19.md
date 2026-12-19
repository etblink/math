# FIXED52 — Gram invariants in the power-sum basis (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**. It is not CI-qualified.

[`BFSSFixed52GramInvariants`](local-exact/BFSSFixed52GramInvariants.lean) converts the frozen reconstruction's invariants s = tr G, u = e₂(G) and v = det G into the power-sum basis of the [verified moment table](FIXED52_W2_MOMENT_TABLE_LOCAL_REPLAY_2026_12_19.md). It proves four theorems.

- **`two_e2` and `six_det`.** For any 3 × 3 matrix over a commutative ring, 2e₂ = p₁² − p₂ and 6 det = p₁³ − 3p₁p₂ + 2p₃.
- **`suv_expand`.** sP^i uP^l vP^n = Σ c · p₁^a p₂^b p₃^d over the computable list `suvPW i l n`, for all exponents.
- **`mom_suv`.** For every moment functional of `block K⁻¹`, F((Gᵖ)_ae · s^i u^l v^n) = Σ c · MomF F p a b d, taken entrywise.

The four roots depend only on `propext`, `Classical.choice` and `Quot.sound`. Strict elaboration and `leanchecker` replay passed. [Receipt](fixed52_gram_invariants_receipt_2026_12_19.json) · [logs](fixed52_gram_invariants_logs_2026_12_19/).

The [chain check](FIXED52_O9_ORIENTATION_CHAIN_CHECK_2026_12_19.md) used the same conversion. With this module, the closed form of each audit request is a Lean theorem: combine `mom_suv` with `table_moments` and `kind_integral`.
