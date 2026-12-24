# Assessment of the rotation and delocalization review (Gemini, via RWE)

Mathematics Project Lead, 2026-12-23. Reviewed text: sections 2 to 4 of [the audit](ZERO_MODE_AUDIT_AND_ESTIMATE_2026_12_23.md).
Report: [PDF](gemini-review-20261223/Rotation_and_Delocalization_Mathematical_Review.pdf), SHA-256
`1513034ffd7a4d193717d888ad3011c73a2aa15632ce1e4bec85b954ec756005`. Labels: **Q** qualified, **L** local Lean, **A** analytical, **C** computation.

## Verdict

The report is sound on every constant it confirms, and its criticisms of our text are right. I disagree with one proof claim, found some
small errors, and found that a stronger route removes the need for part of it.

| Report item | Our finding |
|---|---|
| `Σ Λ² = (9/28)\|x\|²`; constants `√(72/7)`, `12/√7`; `c₂ ≥ 8`; `6.42`, `4.54`; `1.9·10⁻⁴` | agree; reproduced with separate code |
| form normalization and `\|χ\| ≤ 1` not stated | **accepted**. ZMI1 states both, and radiality, as hypotheses in Lean |
| smooth logarithmic cut-off not constructed | **accepted**; their family is correct |
| outer radius suboptimal by a factor 2 as `E → 0` | **accepted** |
| "the same `R` does not work with the review's constants" | **accepted, our statement was wrong as written**: true only for `ρ = 2R`; with a logarithmic cut-off it works for `ρ > 2.23 R` |
| mixtures and singlet component | **accepted**; the four counterexamples are correct |
| passage to the form domain missing in our text | **accepted** that it was missing |
| the passage **needs** projected approximants | **disagree**, section 1 |
| positivity in a sector depends on Claim A | agree; now the only missing analytical input, section 2 |

## 1. Disagreement: the closure needs no projection

The report says that approximation in the form norm does not control `‖χJ_ij f_n‖` unless the `f_n` lie in one rotation type. But the core
estimate is linear in `f`. Applied to `f_n − f_m` it gives

    ‖χJ_ij (f_n − f_m)‖ ≤ sup(|x||∇χ|) ‖f_n − f_m‖ + √2 ρ q(f_n − f_m)^{1/2} → 0.

So `χJ_ij f_n` is a Cauchy sequence. `J_ij` alone is not form-bounded, as the report says, but `χJ_ij` is, and that is what the estimate states.
**Proved in Lean (L), every N:** `closedGraph_cutoff_rotation` in [LocalAngularDomain](lean/LocalAngularDomain.lean). No projection, Schur lemma or invariant core is used.

- It gives more: for every `f` in the form domain, `χf` lies in the domain of every `J_ij`. That is local angular regularity without elliptic theory (A, from the
  Lean statement and closedness of `J_ij`).
- With the Casimir bound, `8‖χ(1 − P₀)f‖² ≤ Σ‖χJ_ij f‖²` for **every** `f` in the form domain, which covers pure types, mixtures and singlet parts at once (A).
- The report's proof is also correct. It gives `(1 − P₀)f` in place of `f` on the right, which is slightly sharper.

## 2. New: uniform escape needs no Casimir bound

**Theorem (L), SU(2)**, `nonsinglet_escape` in [NonsingletEscape](lean/NonsingletEscape.lean). For every radius and every `ε > 0` there is `δ > 0` such that every gauge-invariant core
state with `‖f‖ ≤ 1` and `q(f) ≤ δ` satisfies `‖(1 − P₀)χf‖ < ε`, whatever its rotation types.

Proof: `⟨J_ij φ, f_n⟩ → 0` for bounded `f_n` with `q(f_n) → 0` (`bounded_weak_rotation`, every N, by a logarithmic cut-off); the cut-off states are totally bounded
(GM5E5, **Q**); every limit point is then rotation invariant (`group_fixed`, **Q**, ZMI1).

- It gives uniformity over all types, but **no rate**. The rate needs the 36-plane estimate and `c₂ ≥ 8`, which stay A.
- **Consequence (A).** Given Claim A's inequality on states with no singlet part, `inf q > 0` follows at once: the inequality keeps most of the mass in a ball, and the
  theorem forbids that at low energy. So neither the 36-plane constants nor the Casimir bound is needed for positivity. **Claim A is.**

## 3. Smaller points

1. The column "Self-Consistent" is evaluated at **our** radius, which is not stated. At `R√E = 10⁻⁶` it gives 0.16354, worse than the report's own optimum 0.13895. With the
   radius optimized the values are 0.9087, 0.8052, 0.5659, 0.3511, 0.1378 for `R√E` = 10⁻¹, 5·10⁻², 10⁻², 10⁻³, 10⁻⁶ ([check](checks/gemini_review_checks_output.txt)).
2. At `E = 0` the report calls `1/ln(1/(R√E))` "formally 0/0". It tends to 0; there is no indeterminacy.
3. The norm quoted as 0.1563 is 0.156423 (C). It is not `5/32`.
4. The report examines slack only in the energy term. The gradient term has slack too: at one colour the exact weight is `9/8`, against `18/7` used (C).
   Both facts are for one colour only and do **not** improve the constants for SU(2).
5. `0 ≤ χ` and compact support are not needed. `|χ| ≤ 1`, and `χ = 0` beyond `ρ`, are enough.
6. The script does not cover everything it is said to. It has no check of the 0.1563 norm, the smoothed cut-off ratio 1.0080, the self-consistent column, the value 1.5038·10⁻⁵ or the joint
   linear optimum. I reproduced these except the ratio 1.0080. Reference 6 of the report is "unknown_url".
7. The energy-cap remark (`c^{2/3}` scaling at `C = 0`) is correct.

**Provenance.** [The script](gemini-review-20261223/verify_rotation_delocalization_audit.py) was rebuilt from the PDF by character position, with wrapped lines rejoined. It runs and passes: [output](gemini-review-20261223/verify_output.txt).
RWE's consolidation and the numerical specification review mentioned in the message were not supplied, so they are not assessed.

## 4. What this changes in the programme

| Item | Decision | Reason |
|---|---|---|
| 36-plane estimate, Casimir bound, optimized radii in Lean | **not now** (this reverses the plan of earlier today) | only a rate and better constants; nothing we need depends on them |
| `LocalAngularDomain`, `NonsingletEscape` | keep as L; include in the next gate that uses them | a gate of their own would cost about 45 minutes of CI for no dependent result |
| **Claim A** | **next** | the only missing analytical input for positivity when `λ₂ + λ₃ ≥ 3` |
| rotation-invariant sector | unchanged | every zero mode lies there (Q); none of these methods says anything about it |

First step on Claim A: the frozen bound `√2|u|(N − 2)` for fixed colour directions on states of one rotation type, before any partition into cells.

**Not concluded:** a spectral gap, existence or uniqueness of a ground state or zero mode, discrete spectrum, or that any given sector is nonzero.
