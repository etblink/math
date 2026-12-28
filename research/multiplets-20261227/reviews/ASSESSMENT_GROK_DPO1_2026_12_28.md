# Assessment: Grok's reading of D1 to D9 and of the multiplet labels

Mathematics Project Lead, 2026-12-28. [Request](REQUEST_GROK_DPO1_2026_12_28.md), [extract of the answer](REVIEW_GROK_DPO1_2026_12_28.md). Read at commit `5907540012344954563487e20aa47ee8f444d798`. Grok did not run Lean.

**D1 to D9: no false statement, and they state the title. No Lean file was changed. The analytical note: sound, but not complete as written. The missing steps are now in it.**

## Part 1, the Lean statements

| Question | Grok | Assessment |
|---|---|---|
| 1. D1 to D9 against the title | correct; five things the statements do not carry by themselves | **Right.** The rotation labels are read from equations (A, as in SEC1); D7 and D8 speak of eigenvalues, and SEC1 S7c makes them the spectrum; the `2/3` is D8 with a cube root. All three are now written under F1. That `K⁺` is closed and smallest is in its definition and `mem_generated`. That the operators are those of the model is upstream, as in every gate. |
| 1. "D7 to D9 have no hypotheses" | D9 has `Odd n` | **Right**, corrected in F1. |
| 2. Is the operator fixed? | yes, `P` is unique and `hc` changes nothing | Agreed. He suggests a lemma for uniqueness. Not added: it would change a file that has just been read, and nothing depends on it. |
| 3. `inside`, `outside` | correct, no hidden hypothesis | Agreed. |
| 4. Functions and six axes | correct | Agreed. |
| 5. D7, D8, D9 | correct | Agreed. |

## Part 2, the note

| Point | Assessment and action |
|---|---|
| `Γ_α² = 1` on a dense space does not make `Γ_α` bounded | **Right.** Now `Γ_α = sgn(Q_α)`. |
| Covariance of the closed charges needs one sequence for all charges | **Right.** Written out. |
| **Rotations must commute with `H` before the charges are normalized**; his main point | **Right that the note did not say it.** No new proof is needed: it is `PartialWaves.actP_commutes`, for every rotation, in a module that EPW1 qualified and replayed. Now input I7. Grok could not open that file at the path he tried (`partial-waves-20261226/lean/`). |
| Lift to `Spin(16)`; proof of `44 + 84 + 128` | **Right.** Written out. I checked the decomposition by exact computation: each once, dimension 256. |
| Hilbert sums, domains, minimality under rotations, `h₄₄ ≥ 0` | **Right.** Added. |
| Sections 2 and 3 | correct in his reading; the facts he wanted named are named |
| He did not check that the rotation group in Lean is the expected `Spin(9)` action | A paragraph after the inputs says what it is. |

## His new consequence

For even `n ≥ 2` the spectra of the labels `T_{n−2}, T_n, T_{n+2}` together fill `[0, ∞)`, so infinitely many even labels occur. **I checked it and it is right**; section 6 of the note, credited to him. One remark: for `n = 2` and `n = 4` it follows already from the label `T₂`, so the first new case is `n = 6`. It does not single out a label.

## Limits

- Section 6 and the added steps have been read by nobody but me since they were written. They follow his text closely.
- Grok treats ZMI1, RIS1, the original operators and the rotations as inputs. So do we; they are qualified.
- This meets F4 of the [DPO1 proposal](../CONTRACT_PROPOSAL_DPO1_2026_12_28.md). It does not make the note part of the gate.
