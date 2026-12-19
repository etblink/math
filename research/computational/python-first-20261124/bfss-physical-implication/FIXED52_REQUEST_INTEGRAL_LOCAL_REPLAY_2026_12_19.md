# FIXED52 — Gaussian–orientation request integrals in closed form (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**. It is not CI-qualified.

[`BFSSFixed52RequestIntegral`](local-exact/BFSSFixed52RequestIntegral.lean) proves `request_integral`. Its inputs are:

- rational widths 0 < b ≤ a, c;
- a Gram power p;
- invariant exponents (i, l, n);
- a contraction kind κ: the (0,0) entry for p = 0, the trace, uᵀMu, vᵀMv, or (u·v)vᵀMu.

It states:

> ∫_{z ∈ S²×S²} κ[ (∫_x (G(x)ᵖ)_ae · s^i u^l v^n · exp(−xᵀ K(z) x) dx)_{a,e} ] d(law × law)(z) = `gaussianCommonScale b` · `reqVal a b c p (i,l,n) κ`.

Here K(z) = `pairMatrix a b c z`, and s, u, v are the trace, e₂ and determinant of the Gram matrix G(x). `reqVal` is computable from four ingredients: the [kernel-checked moment table](FIXED52_W2_MOMENT_TABLE_LOCAL_REPLAY_2026_12_19.md), [`suvPW`](FIXED52_GRAM_INVARIANTS_LOCAL_REPLAY_2026_12_19.md), [`kindRF`](FIXED52_O9_ORIENTATION_BRIDGE_LOCAL_REPLAY_2026_12_19.md) and `rfValue`. The hypotheses are decidable: all table lookups succeed, the scalar kind is used only where the triple is scalar, and every orientation term has r ≤ 3 + L.

The proof chains `exists_moment`, `gaussian_polynomial_integral`, `mom_suv`, `table_moments`, `evalTr_trLin` and `kind_integral`. No square root, diagonalization or trusted table enters. The three roots depend only on `propext`, `Classical.choice` and `Quot.sound`. Strict elaboration and `leanchecker` replay passed. [Receipt](fixed52_request_integral_receipt_2026_12_19.json) · [logs](fixed52_request_integral_logs_2026_12_19/).

**Feasibility for the assembly** (scratch probes, recorded in the receipt, not evidence):

- The audit's 1,220 `moment()` calls expand to **1,724** distinct (widths, p, (i,l,n), kind) requests. Under compiled evaluation, all 1,724 `reqVal`s equal the Python chain values.
- `decide +kernel` checked a 100-request chunk in about 33 s, including imports. The full set should take about 6 minutes, split across chunk modules.

**Next.**

1. A generated, kernel-decided request-value module.
2. The section-pair assembly over the 4,111 frozen rows, following the audit's `calc`: mass, H, aux, the factors ±½ and ±⅛, and the s-shift.
3. The rational margin 25M − 66(A + H/16) > 0 for these assembled double integrals, as a theorem.

What then remains is O1–O5: identifying the assembled integrals with BT's `literalMass`, `literalH` and `literalA`.
