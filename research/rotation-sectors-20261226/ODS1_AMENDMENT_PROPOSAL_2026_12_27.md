# ODS1: proposed amendment of the wording

Mathematics Project Lead, 2026-12-27. **Approved by the owner on 2026-12-27, W1 to W6, and carried out in the [contract](ODS1_CONTRACT_2026_12_26.md).** The text below is the proposal as approved. Reason: the [reading of `OddStatements`](reviews/ASSESSMENT_GEMINI_STATEMENTS_2026_12_27.md). **No Lean file, blob, module list, control or test changes**, so the [rehearsal](ods1_local_receipt.json) stays valid.

| | Now | Proposed |
|---|---|---|
| **W1** title | "For odd `ℓ` the relative SU(2) BFSS Hamiltonian has purely discrete, positive spectrum on the closed span `S_ℓ` of the core functions of type `(ℓ,0,0,0)`." | "For every odd `ℓ > 0` the relative SU(2) BFSS Hamiltonian has purely discrete, positive spectrum on the closed span `S_ℓ` of the gauge-invariant core functions of type `(ℓ,0,0,0)`." Same in the headers of qualifier and workflow |
| **W2** F1 | "All statements are for every odd `ℓ`; T1 and T6 need `ℓ > 0`." | added: "For `ℓ < 0`, `S_ℓ = 0`, and T2 to T5 and T7 are empty." |
| **W3** F1 | | added: "'Purely discrete, positive' is T5, T6 and T7 together. The heading of T6 in the file is short for this; T6 alone does not give finite multiplicity." |
| **W4** F1 | "`OddStatements` writes the definitions and T1 to T7 out." | "`OddStatements` writes out `D_ℓ`, `S_ℓ` and T1 to T7. The restriction and its spectrum are defined in `OddTarget` and `ReducedSpectrum`, eigenvectors in `PhysicalSpectrum`, `H₀`, `J` and the rotations upstream, as in RIS1 and EPW1." |
| **W5** F1 and limits | "`S_ℓ` is the whole sector by T2, T3 and Peter–Weyl (A)" | "That `S_ℓ` is the whole sector is **A**: T2, T3, Peter–Weyl, and that `J` generates the rotations (`TurnDerivative.generator`, L, not in the gate)." |
| **W6** F4 | reading required before dispatch | recorded as done: Gemini, 2026-12-27, blob `22897c97…`, with the limits stated in the assessment |

The two supplements are not added to the gate: they would change the tested files and need another reading, and no qualified statement depends on them.

After approval: the contract is edited as above, the preflight is run again, and the owner gets the exact commit for manual dispatch.
