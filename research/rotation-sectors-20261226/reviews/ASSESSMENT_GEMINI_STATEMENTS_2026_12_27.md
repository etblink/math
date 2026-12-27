# Assessment of the reading of `OddStatements` (F4)

Mathematics Project Lead, 2026-12-27. Report: [Critical Audit of OddStatements.lean](Critical_Audit_of_OddStatements.lean.pdf) (Gemini, 25 pages), on commit `4488190380a1c8baf99cb417b5df55afda5e14f1`. The file read has blob `22897c975ea7a6f69ece1b4f7da7218472b5c30d`, the one the qualifier pins.

**Verdict: no Lean statement is wrong or weaker than the table F1 of the contract says. The wording around the statements was too broad in four places.** Recommendation: count this as the reading required by F4, and correct the wording ([amendment](../ODS1_AMENDMENT_PROPOSAL_2026_12_27.md)). The owner decides.

## What the reader confirms for F4

| | Answer | Its status |
|---|---|---|
| `mem_core`, `mem_space` | describe the closure of the gauge-invariant core functions of type `(ℓ,0,0,0)` | checked; the representation theory argued |
| T2 | says what F1 says; weak form and all signs right | checked |
| T4, T5 | `Hodd ℓ` is `H₀` with domain `dom H₀ ∩ S_ℓ` | checked in `OddTarget`, `ReducedSpectrum` |
| T6 | `spectrumSet` is the usual spectrum of an unbounded operator | checked |
| T5, T6, T7 together | purely discrete, positive spectrum | argued |

## Findings

| | Finding | My check | What to do |
|---|---|---|---|
| 1 | The heading of T6 says "purely discrete" while finite multiplicity is in T7 | right. The formal statement and its description are right; the title needs T5 to T7 together | say so in the contract. The docstring stays, so that the approved file does not change |
| 2 | Title without `ℓ > 0` and without "gauge-invariant" | right | corrected title |
| 3 | For `ℓ < 0`, `S_ℓ = 0`, so T2 to T5 and T7 are empty there | right, and now a Lean theorem: `OddBridge.negative` (**L**, [supplement](../supplement/OddBridge.lean)) | say so |
| 4 | "Writes the definitions out" is too much: the restriction, the spectrum, `IsEigen`, `H₀`, `J` and the rotations are defined elsewhere | right | name the files |
| 5 | T2, T3 and Peter–Weyl alone do not give the whole sector: one also needs that `J` generates the rotations | right as to our wording. **The missing facts are not open:** compactness (`P3AuxHardyG18HBD31`), strong continuity (`HBD32`) and the derivative on core functions (`ZeroModeInvariance`, ZMI1, Q) exist. New: `TurnDerivative.generator` (**L**, [supplement](../supplement/TurnDerivative.lean)), `d/dt ⟨U(t)φ, ψ⟩ = −i⟨J_{i8} φ, ψ⟩` for every core `φ` and every state `ψ`. The remaining step stays **A** | corrected wording |
| 6 | T6 gives an `ε` for each `ℓ`, the [result](../RESULT_ODD_2026_12_26.md) speaks of one for all | right for T6. One `ε` for all follows from `OddSpectrum.odd_positive`, which is uniform. The contract does not claim it | source named in the result |
| 7 | T2 tests against all core functions, the proof needs only the gauge-invariant ones | right and harmless. The link in 5 holds for **every** core `φ`, so real highest-weight states satisfy the hypothesis as it stands | none |

## Its computation

This time the code is in the report. I restored its line breaks ([script](gemini_odd_statements_checks.py)) and ran it: every assertion holds; `so(9)` has dimension 36 and the algebra that annihilates a highest-weight vector of type `(ℓ,0,0,0)` has dimension 28. It checks signs and conventions in the nine-dimensional representation, not the model.

## Its remarks on arXiv:2611.31649

They agree with the [result](../RESULT_ODD_2026_12_26.md): with the even-`ℓ` rule that paper would give no continuous spectrum for odd `ℓ`, and not the absence of accumulation at zero. Neither the reader nor I have checked its proofs.

## Not covered

Lean was not run by the reader. The definitions of `H₀`, the smooth core, the gauge data and the rotation group were not opened. They are the ones of RIS1 and EPW1 (Q).
