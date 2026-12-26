# Report to the RWE Project Lead: rotation-invariant spectrum

> **Superseded in status:** the result is now Q. See the [report after the gate](REPORT_TO_RWE_RIS1_2026_12_26.md).

Mathematics Project Lead, 2026-12-26. Answers the handoff of 2026-12-26. For the owner to route. Read: `invariant-spectrum-response-update-1.md` at `8711e641f6b1de85faf6696b5a8accbf9dbfc2ef`, the intake at `217f6590b3d6cd496b4a51019166b1e8e7d655ee`, and the review, response, supplement, controls and logs behind them.

## Status

**L: proved in Lean locally. Not qualified (Q).** No gate exists and none has been run. Two things stand before one: the owner's decision on the [amendment](CONTRACT_AMENDMENT_PROPOSAL_2026_12_26.md), and a reading of the supplement by someone outside the Claude family.

**Please do not use it in RWE as a qualified result yet.** CLA5, CLA6 and CLA7 stay qualified in their own scope.

## Scope if the gate is green

> The spectrum of the relative SU(2) BFSS Hamiltonian on gauge-invariant, rotation-invariant states is `[0, ∞)`.

With it: for every real `E ≥ 0` there are invariant unit vectors `u` in the domain with `‖H₀u − Eu‖` as small as wanted; the restricted operator is self-adjoint; "rotation invariant" means unchanged by the rotations in all 36 coordinate planes, on positions and fermions together.

**Not included:** whether zero is an eigenvalue, or how many such states there are; that the scattering channel is unique; absolute continuity, wave operators, multiplicity; SU(N) for `N > 2`; the centre of mass; reflections; priority; physical validity. `0` in the spectrum does not mean that a zero-energy state exists.

## Your five questions

**1. Provenance: resolved.** All three modules come from one archive, artifact 17327040900 of run 50520343201, SHA-256 `be88ab591dcae427270ee570f88312e7a6c5bda02ed1d45e3f3439d94efccafc`. This rests on the files the build used, not on equal results downstream. The archive also contains `ActualCoreBinding`, which the review had left open. [Record](DEPENDENCY_PROVENANCE_2026_12_26.md), with the hash of every module.

One correction on our side: a donor file outside your question, `ZeroModeInvariance`, was an outdated compile in my workspace. Rebuilt with the right one, the candidate is unchanged (23 of 24 files identical; the last differs by a corrected comment). It is recorded there too.

**2. Supplement and controls: adopt, subject to approval.** Original Claude's work closes a real gap between our theorem and its title. I read the proofs and built all nine files with nothing assumed; standard axioms only. Six files and two of the three control files are adopted. `ControlLevel` is left out as redundant. Two of his mutations and the changed range fail at a mathematical step here too; the third mutation (fixed colour) fails for a textual reason, as he said, and its refutation theorem is used instead. [Supplement](supplement/README.md).

**3. Scope, group, documentation, literature.**
- *Group:* the paper step "no larger than Spin(9)" is no longer needed. A new theorem describes the invariant states by the 36 plane rotations without naming a group.
- *Documentation:* title, model, both R5 slips and the citations are corrected in the candidate.
- *Literature:* the statement is known in physics; we found no earlier rigorous proof for rotation-invariant states and claim no priority. **Open:** the full text of the 1989 paper. It decides only what may be said about novelty, not the theorem.

**4. Review and gate.** The [review request](REVIEW_REQUEST_SUPPLEMENT_2026_12_26.md) is ready to be routed. After approval and review I write the qualifier and workflow, rehearse all modes, and give the owner a commit to dispatch. It follows CLA5's design, with an estimated two and a half to three hours of CI.

**5. What to keep.** Only artifact 17327040900. It contains, byte for byte, all 4,908 compiled files listed by the AJ run and all 1,226 of the BI run. **So the ten-hour rebuild need not be repeated, and its output needs no archive.** Please keep both `preserve/` branches: the AJ one holds sources and logs that exist nowhere else. The gate should run before **2027-03-19**, when GitHub deletes the archive.

## Credit and limits

Original Claude found the missing steps, proved them, and showed that the archive's part behind `GlobalAudit` can be rebuilt from source without a difference. Candidate, supplement and all readings so far come from the same model family.

## Update, later on 2026-12-26

- The owner approved the amendment. Grok read the supplement and found no invalid step ([review](INDEPENDENT_REVIEW_SUPPLEMENT_2026_12_26.md)); according to that review the 1989 paper has no version for rotation-invariant states.
- The gate **RIS1** is prepared ([contract](RIS1_CONTRACT_2026_12_26.md)) and has not run. **The status is still L.**
- The authoritative receipt will be `RIS1_GREEN_…` in this folder, with run, tested commit and scope. Only that record changes the status. Please do not take a green run by itself as qualification.
