<!-- EXTRACT, made by the Project Lead, of Grok's answer to REQUEST_GROK_DPO1_2026_12_28.md. The owner passed the answer on as message text on 2026-12-28; the full text is in that conversation and can replace this file if he attaches it. A reading, not evidence. Assessment: ASSESSMENT_GROK_DPO1_2026_12_28.md -->

# Grok's review of DPO1 and of the multiplet labels: extract

Commit reviewed: `5907540012344954563487e20aa47ee8f444d798`. **Lean was not run.** Condensed; not his wording, except where quoted.

| Question | Verdict | Principal issue he names |
|---|---|---|
| 1. D1–D9 against F1 | correct | the usual meaning of the heavy labels remains analytical |
| 2. Part and spectrum | correct | the projection is unique; the spectrum is the usual one |
| 3. `inside`, `outside` | correct | all hypotheses present; the resolvent step works |
| 4. Generators, six axes | correct | six axes suffice; the highest-weight identification is not formalized |
| 5. Uniformity, not empty | correct | constants precede `n`; D9 gives infinitely many levels in every odd sector |
| 6. Clifford and rotation action | "correct with additions" | norm-one extension, graph covariance, rotation invariance of `H`, branching rule |
| 7. Whole rotation types | correct | averaging over the group and finite orbit spans give both inclusions |
| 8. Tensor products | correct | all `ℓ`, half-integer weights included |
| 9. Theorem and spectrum for `T₂` | correct conditionally | holds once section 1 is completed |

**Changes he recommends before qualification.** None to D1–D9. (1) F1: say that the heavy labels are an analytical consequence of `heavy_iff` with six axes. (2) Norm-one argument, or `Γ_α` as the sign of the charge. (3) Covariance on the graph domain, and rotations commuting with `H`. For the latter he gives a proof: the closed form `(1/16) Σ‖Q_αu‖²` is invariant, and a closed nonnegative form determines its operator. (4) The lift to `Spin(16)` and the branching rule `44 + 84 + 128`. For the latter he gives the proof by weights now in the note. (5) Hilbert sums, minimality with domains, and nonnegativity in the last step.

Also: D9 does have a hypothesis, `Odd n`; D7 and D8 are about eigenvalues; D8 is a cubic inequality, not a fractional power; lemmas for the uniqueness of `P` would be convenient.

**New consequence he derives.** For even `n ≥ 2` the spectra for the labels `T_{n−2}, T_n, T_{n+2}` together are `[0, ∞)`; so infinitely many even labels occur. By D9 infinitely many of the other labels occur too. Neither shows that an odd one-row label occurs.

**His conclusion.** No false statement in D1–D9; no counterexample to the theorem on labels. He would not yet call the analytical text complete as written; with the additions, and given the earlier inputs, he considers it mathematically sound. A qualification of DPO1 would not qualify the theorem on labels.

**Files he opened.** The ten requested: `PartStatements`, `PartSpectrum`, the DPO1 proposal, `MULTIPLET_LABELS`, the assessment of his first reading, `ReducedSpectrum`, `ChargeClosure`, `ClosedMultiplet`, `EigenSplit`, `Sector`. Parts of `ExtendedPart`, `AngularGrowth`, `HeavySpace`, `SpectrumIff`, `SectorStatements`, `PlaneCovariance`, `ModuleAction`, `OddSpace`, `OddClass`, and the SEC1 contract. Not retrieved: `OddLevel`, `PartialWaves`, `FullRotations`. Not audited: the original closed charges, the full construction of the rotations, ZMI1, RIS1, receipts, axioms, controls, the tensor computation.
