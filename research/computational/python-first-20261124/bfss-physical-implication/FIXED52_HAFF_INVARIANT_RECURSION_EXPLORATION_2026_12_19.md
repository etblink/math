# FIXED52 W2 — invariant-level Stein–Haff recursion (exact exploration)

December 19, 2026 Pacific. Project Lead record. Evidence type: **exact computation**, a bounded Python exploration. This is not Lean. It refines the [Wishart compression check](FIXED52_WISHART_COMPRESSION_EXPLORATION_2026_12_19.md) as the owner asked (refinement 3): compress before generating certificates.

**Question.** What is the smallest moment object the trial actually consumes?

**Answer.** The [pinned audit](local-exact/audit_mgf_integral.py) needs only E[φ(s,u,v) Gᵖ] for p = 0, 1, 2. Here s, u, v are the trace, second invariant and determinant of the Gram matrix G. Each such moment is an equivariant matrix function of A = K⁻¹. So it has the form α I + β A + γ A², where α, β, γ are polynomials in e₁, e₂, e₃ of A, with rational coefficients. A coordinate-level table is unnecessary.

**Recursion.** Write M_k(φ) = E[φ Gᵏ], with p_m = tr Gᵐ. Specializing the Lean `gram_recursion` to invariant φ gives the Wishart Stein–Haff identity:

```text
M_{k+1}(φ) = ½ A [ (9+k) M_k(φ) + Σ_{j<k} M_{k−1−j}(p_{j+1} φ)
                   + 2 ( M_k(φ_s + s φ_u + u φ_v) − M_{k+1}(φ_u + s φ_v) + M_{k+2}(φ_v) ) ]
```

Inside expectations, Cayley–Hamilton gives G³ = sG² − uG + vI, and for A, A³ = e₁A² − e₂A + e₃I. Scalars come from traces, using s = tr G, u = (s² − tr G²)/2 and vI = G³ − sG² + uG, with G³ taken from the identity above. Every right-hand side has strictly lower Gram weight, where weight(s, u, v) = (1, 2, 3).

**Result** ([script](local-exact/explore_haff_invariant_recursion.py), [receipt](fixed52_haff_invariant_receipt_2026_12_19.json)):

- **Agreement.** All 203 requests of weight ≤ 11 agree exactly with the audit's independent determinant-MGF `covmoment`. That is 0 mismatches, for 1,884 rational coefficients in total.
- **Requests the trial uses.** The script replays the whole audit, reading the reconstruction from the committed November 28 archive, and records which requests the trial uses: **155** (73 with p = 0, 51 with p = 1, 31 with p = 2). All lie inside the 203.
- **Negative controls fail as they should.** With 8 rows instead of 9, 202 of 203 requests mismatch. Dropping the trace terms Σ p_{j+1} gives 180 mismatches, because some E[vφ] are no longer multiples of I.

**Corrected assumption.** I first assumed the audit's 155 moments were all requests up to weight 11. They are the 155 of those 203 that the trial uses.

**Consequence for Lean.** The consequential theorem is this matrix identity for every moment functional. It follows from `gram_recursion` by the chain rule through (s, u, v). The derivatives are ∇s = I, ∇u = sI − G and ∇det = adj G = G² − sG + uI. A verified evaluator then needs only triples over ℚ[e₁, e₂, e₃] (about 1,900 coefficients, not thousands of coordinate certificates), and its correctness follows by induction on Gram weight.
