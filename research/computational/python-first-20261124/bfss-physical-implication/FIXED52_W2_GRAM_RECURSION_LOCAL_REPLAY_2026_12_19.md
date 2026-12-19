# FIXED52 W2 step 5 — general-covariance Gram recursion (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**, not CI-qualified. This puts into Lean the recursion that the [Wishart compression check](FIXED52_WISHART_COMPRESSION_EXPLORATION_2026_12_19.md) validated in exact arithmetic.

[`BFSSFixed52GramRecursion`](local-exact/BFSSFixed52GramRecursion.lean) (blob `80d349df49476ae4d8f93c3834188447671ef962`) works with the Gram entries `gram p q = Σᵣ X(r,p) X(r,q)` and a substitution `gsub f` for polynomials `f` in the nine ordered Gram variables. It proves the following.

- `pderiv_aeval`: the chain rule for any polynomial substitution.
- `pderiv_gram`: the derivative of one Gram entry with respect to one coordinate.
- `shift_identity`: `Σᵣ X(r,c) ∂_(r,b) (gsub f) = Σ_v gsub(∂_v f) · gramShift b c v`.
- `gram_recursion`: for **every** `F` with `IsMomentFunctional (block K⁻¹) F`,

  `F(gsub(G_ac · f)) = (9/2)(K⁻¹)_ac F(gsub f) + ½ Σ_b (K⁻¹)_ab F(Σ_v gsub(∂_v f) · gramShift b c v)`,

  where `gramShift b c (p,q) = [p=b] G_cq + [q=b] G_cp`.

With row covariance S = K⁻¹/2 this is the general-S recursion of the Python check. It is polynomial in the entries of K⁻¹: there is no diagonalization and no square root.

Five roots, all on `propext`, `Classical.choice` and `Quot.sound`. Strict elaboration and `leanchecker` replay passed. [Receipt](fixed52_gram_recursion_receipt_2026_12_19.json) · [logs](fixed52_gram_recursion_logs_2026_12_19/).

**What this leaves for W2.**

1. A computable evaluator on Gram polynomials with coefficients in ℚ[K⁻¹ entries], shown to define an `IsMomentFunctional`. Its correctness then follows from `IsMomentFunctional.unique`.
2. Its kernel evaluation on the needed requests, which a bounded exact check found to be small.
3. Orientation integration (O9).

Obligations O1–O4, O6 and O8–O10 in the [ledger](FIXED52_SOURCE_TO_INTEGRAL_OBLIGATION_LEDGER_2026_12_19.md) are unchanged.
