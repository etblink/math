# FIXED52 W2 step 6 — matrix Stein–Haff identity (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**, not CI-qualified. This proves, for every moment functional, the identity that the [invariant exploration](FIXED52_HAFF_INVARIANT_RECURSION_EXPLORATION_2026_12_19.md) checked against the determinant MGF.

[`BFSSFixed52HaffIdentity`](local-exact/BFSSFixed52HaffIdentity.lean) (blob `610802a2…`) works with:

- `Gm`, the Gram matrix with polynomial entries;
- the polarization derivation `polar c b = Σᵣ x_(r,c) ∂/∂x_(r,b)`, built as a Mathlib `Derivation`;
- the power sums `psum m = tr Gmᵐ`;
- matrices `Tm` with T₀ = 0 and T_{k+1} = T_k Gm + Gm^{k+1} + psum(k+1)·I.

It proves:

- `polar_psum`: `polar c b (psum (m+1)) = 2(m+1) (Gm^{m+1})_cb`. The proof uses the cyclicity of the trace, not a derivative of the determinant.
- `sum_polar_pow`: `Σ_c polar c b ((Gmᵏ)_ce) = (Tm k)_be`.
- `haff`: for **every** `F` with `IsMomentFunctional (block K⁻¹) F` and **every** polynomial P,

  `F((Gm^{k+1})_ae P) = ½ Σ_b (K⁻¹)_ab [9 F((Gmᵏ)_be P) + F((Tm k)_be P) + Σ_c F((Gmᵏ)_ce · polar c b P)]`.

For P a product of power sums, the Leibniz rule and `polar_psum` turn the last term into moments of Gm^{k+m}. That is the invariant recursion verified in exact arithmetic: no coordinate-level table and no square root. Three roots, all on `propext`, `Classical.choice` and `Quot.sound`. Strict elaboration and `leanchecker` replay passed. [Receipt](fixed52_haff_identity_receipt_2026_12_19.json) · [logs](fixed52_haff_identity_logs_2026_12_19/).

**Remaining for O8:**

1. Cayley–Hamilton for `Gm` and for K⁻¹, in power-sum form.
2. A computable evaluator: triples over ℚ[e₁, e₂, e₃], built level by level in Gram weight, with a correctness theorem proved by induction from `haff`.
3. The 155 requests the trial uses, as values of that evaluator.

O9 (orientation) and the other obligations in the [ledger](FIXED52_SOURCE_TO_INTEGRAL_OBLIGATION_LEDGER_2026_12_19.md) are unchanged.
