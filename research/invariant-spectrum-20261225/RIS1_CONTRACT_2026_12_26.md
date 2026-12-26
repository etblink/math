# RIS1 candidate contract (2026-12-26)

**The spectrum of the relative SU(2) BFSS Hamiltonian on gauge-invariant, rotation-invariant states is `[0, ∞)`.**

**Status: prepared, not dispatched, not qualified.** The result stays **L** until a run of the workflow below is GREEN and its receipt has been assessed. One job. Sentinel `BFSS_RIS1_STRICT_PASS`, 109 `MODULE … PASS` lines, 3 `CONTROL … REJECTED as expected` lines.

This is the [acceptance contract](PROOF_OBLIGATION.md) with the [amendment](CONTRACT_AMENDMENT_PROPOSAL_2026_12_26.md) A1 to A6, which the owner approved on 2026-12-26 at commit `653f7eb8e795fe08c4b4e345472c643dc9740288`.

## Statements

`H₀` is the upstream operator `originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData` on the gauge-invariant states, as in CLA4 to CLA7. "Invariant" means fixed by `pairedRotationHaarProjection`. No statement has a hypothesis beyond the ranges shown.

| | Statement | Declaration |
|---|---|---|
| M1 | For real `E ≥ 0` and `ε > 0` there is an invariant `u ∈ dom H₀` with `‖u‖ = 1` and `‖H₀u − Eu‖ < ε` | `InvariantSpectrum.main` |
| M2 | For real `E`: `H₀ − E` is bounded below on the invariant part of its domain and maps it onto the invariant states, if and only if `E < 0` | `InvariantSpectrum.main_theorem` |
| M3 | The spectrum of `H₀` restricted to the invariant states, as a set of complex numbers, is `{z : Im z = 0, Re z ≥ 0}` | `WholeSpectrum.spectrum_eq` |
| M4 | That restriction is self-adjoint | `FullRotations.Hinv_selfAdjoint` |
| M5 | A state is invariant if and only if it is unchanged by the rotation in each of the 36 coordinate planes, by every angle, on positions and fermions together | `ThirtySixPlanes.invariant_iff_planes` |

[`ContractStatements`](gate/ContractStatements.lean) writes M1 to M5 out without the project's own names for "regular", "invariant" and "spectrum", and is compiled in the gate. It adds no mathematics. It is a check on item 2 of the contract, not a further claim.

## What is built

| Part | Modules | Pinned by |
|---|---|---|
| Modules of ZMR1, ZMI1, CELL1 and CLA1 to CLA7, unchanged | 75, from source | the blob that each GREEN gate used |
| Candidate | 24, from source | blob; equal to the approved commit |
| [Supplement](supplement/README.md) | 9, from source | blob; equal to the approved commit |
| `ContractStatements` | 1, from source | blob |
| Upstream and project donors in `lean/` | built from source by `lake` | tested commit; the 26 imported directly also by blob |
| Fixed52 modules | **restored, not rebuilt** | archive digest, the hash of each of its 6,182 files, and the SHA-256 of the seven modules used |

The archive is artifact 17327040900 of run 50520343201 (GREEN), SHA-256 `be88ab591dcae427270ee570f88312e7a6c5bda02ed1d45e3f3439d94efccafc`, restored with BW's `restore` mode unchanged, as in CLA5. **Facts about the seed vector and the Fixed52 field that come from it are inherited from earlier GREEN gates and not replayed here.** [Provenance](DEPENDENCY_PROVENANCE_2026_12_26.md). It expires on 2027-03-19.

Every module compiled here is replayed with stock `leanchecker`. Every reported root may use only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `native_decide`, `axiom` or unsafe construct.

## Controls

Three files are changed in one place. Each must fail with exactly one error, and the message must show the mismatch:

| Control | Change | Expected |
|---|---|---|
| `range` | `E ≤ 0` for `E < 0` in M2 | type mismatch between the two ranges |
| `level` | lowest level `15/√2` for `16/√2` | `ring` leaves `−ell(v)/√2` |
| `zero_point` | `15 μ r` for `16 μ r` in the scalar identity | `ring` leaves an unbalanced `μ r` |

Five theorems refute wrong statements for the original objects: `wrong_range_is_false`, `wrong_level_is_false`, `wrong_coefficient_is_false`, `wrong_level_in_identity_is_false`, `fixed_colour_is_false`. The gate requires them among its roots.

## What GREEN would not give

- whether zero is an eigenvalue, or how many zero-energy states there are; `0` in the spectrum does not mean that such a state exists;
- uniqueness of the scattering channel; multiplicity; absolute continuity; wave operators;
- SU(N) for `N > 2`; the centre-of-mass motion and its fermions; reflections;
- an identification of the rotation group;
- priority, or physical validity. The statement is known in physics; see [Literature](RESULT_2026_12_25.md).

CLA5, CLA6 and CLA7 stay independent results. M2 uses CLA6 for `E < 0`; M1 does not.

## Independent reading (contract item 3)

- Candidate: read by the RWE project's reviewer, who did not write it. Accepted with repairs, which are done.
- Supplement: read by [Grok](INDEPENDENT_REVIEW_SUPPLEMENT_2026_12_26.md), outside the Claude family, at the approved commit `653f7eb8`. No invalid step found. Nothing was compiled for that review, and the G18HBD33 facts were taken as given; both are covered by this gate, which builds that module from source.

## Local evidence (L)

[Rehearsal receipt](ris1_local_receipt.json): the exact [qualifier](qualify_ris1.py), all five modes. Workflow: [`bfss-ris1-invariant-spectrum-strict.yml`](../../.github/workflows/bfss-ris1-invariant-spectrum-strict.yml), dispatch-only, main-only. 

- 109 modules compiled and replayed, 354 axiom reports, standard axioms only; three controls rejected. 80 minutes on two cores.
- 108 compiled files equal the earlier receipts byte for byte; the other is the new `ContractStatements`.
- The qualifier was given seven wrong inputs and refused each: a changed blob, another approved commit, an unlisted upstream import, an unlisted archive import, a missing root, a wrong order, and a "control" that changes only a comment.
- Not covered locally: the source build from scratch. `lake` reused an existing build of the same sources. CI does it, as in CLA5.
