# Request: independent review of the supplement and controls

Mathematics Project Lead, 2026-12-26. For a reviewer who wrote neither the candidate nor the supplement, **preferably a person or a model outside the Claude family**. Both authors, the first reviewer and the Project Lead are Claude; a shared blind spot would not show up among them.

**Read** the nine files in [`supplement/`](supplement/README.md), about 1,370 lines, and from the candidate only the definitions `RegularOn`, `FixedBy`, `Inv` and the statements `main`, `main_theorem` in [`InvariantSpectrum`](lean/InvariantSpectrum.lean). Compiling is not asked; it has been done twice.

1. **Definitions.** Is `InResolventSet` the usual resolvent set of an unbounded operator? Is `part` the restriction of `H` with the right domain? Is `Hinv` the original Hamiltonian on gauge-invariant and rotation-invariant states, and nothing smaller?
2. **From M2 to the spectrum.** `regularOn_iff_resolvent`, `nonreal`, `spectrum_part`: is every step used where its hypotheses hold? Is the self-adjointness of the restriction proved and not presupposed?
3. **Rotations.** `invariant_iff_planes`: does it say that invariance under the average is invariance under every plane rotation, on positions and fermions at once? Is the pairing of the three parts right, in particular the factor ½ and the sign of the spin part against the spatial part? Our argument that it is right: each plane rotation is proved to commute with `H₀` (G18HBD29), and a wrong sign or factor would spoil that through the Yukawa term. Is this enough?
4. **Controls.** For each `…_is_false`: is the refuted statement really the wrong version of what the proof needs? Could the control pass even if the main theorem were wrong?
5. **Wording.** Is this sentence supported: "The spectrum of the relative SU(2) BFSS Hamiltonian on gauge-invariant, rotation-invariant states is `[0, ∞)`"? Is anything still missing between it and `spectrum_eq`?
6. **Literature.** Does B. de Wit, M. Lüscher, H. Nicolai, Nucl. Phys. B320 (1989) 135, state or prove anything about rotation-invariant states? No one here has read the full text.

**Answer** with a verdict for each question, the first step you consider invalid if there is one, and what you did not check. Please name the files by commit. Disagreement is more useful than confirmation.

Questions 1 and 3 matter most: Lean checks proofs, not whether a definition means what its name says.
