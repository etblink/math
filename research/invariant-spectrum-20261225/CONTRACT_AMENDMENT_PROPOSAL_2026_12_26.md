# Proposed amendment to the acceptance contract

Mathematics Project Lead, 2026-12-26. **Approved by the owner on 2026-12-26, A1 to A6, at commit `653f7eb8e795fe08c4b4e345472c643dc9740288`.** Implemented in the [RIS1 contract](RIS1_CONTRACT_2026_12_26.md). The text below is the proposal as approved.

## Why change it

The present contract qualifies M1 and M2. Both are true to their wording, but the sentence people will quote is "the spectrum on rotation-invariant states is `[0, ∞)`". Two standard steps lie between M2 and that sentence. The [supplement](supplement/README.md) proves both in Lean. Without it a green run would qualify the theorems and not the sentence.

## Changes

**A1. Add three statements.** M1 and M2 stay as they are.

> **M3, `WholeSpectrum.spectrum_eq`.** The spectrum of `H₀` restricted to the rotation-invariant physical states, as a set of complex numbers, is `{z : Im z = 0, Re z ≥ 0}`.
>
> **M4, `FullRotations.Hinv_selfAdjoint`.** That restriction is self-adjoint.
>
> **M5, `ThirtySixPlanes.invariant_iff_planes`.** A vector is unchanged by the rotation average exactly when it is unchanged by the rotation in each of the 36 coordinate planes, by every angle, acting on positions and fermions together.

**A2. The size of the group is not an obligation.** M5 describes the invariant states without naming a group. The step that stays on paper, that the generated group is Spin(9) and nothing larger, is then used by no statement. The contract says "rotation invariant" in the sense of M5 and does not claim to identify the group.

**A3. Controls.** Contract item 5 asks for three controls that fail at a mathematical step, and names three. Replace the list by:

| | Kind | Control |
|---|---|---|
| 1 | edited file must fail | `E ≤ 0` for `E < 0` in M2 (planned in the contract) |
| 2 | edited file must fail | lowest level `15/√2` for `16/√2` in `Channel`; the residue `−ell(v)/√2` is left over. Replaces "a filter that keeps another level" |
| 3 | edited file must fail | `15 μ r` for `16 μ r` in the scalar identity of `PhaseCalc`; an unbalanced term `μ r` is left over. This is the planned zero-point control |
| 4 | theorem | `wrong_range_is_false`, `wrong_level_is_false`, `wrong_coefficient_is_false`, `wrong_level_in_identity_is_false`, `fixed_colour_is_false`: the wrong statements are refuted for the original objects |

The theorems are the stronger evidence: they show that the wrong statement is false, not only that one proof of it breaks.

**A4. Inputs pinned by hash.** The gate restores the archive of run 50520343201 (artifact 17327040900, SHA-256 `be88ab591dcae427270ee570f88312e7a6c5bda02ed1d45e3f3439d94efccafc`), as CLA5 did, and in addition checks by SHA-256 the six modules imported from it ([list](DEPENDENCY_PROVENANCE_2026_12_26.md)). Everything else is compiled from source at the tested commit.

**A5. Independent reading (contract item 3).** Required: each file is read by someone who did not write it. Wanted, and to be recorded if missing: one reader outside the Claude family. State of this item: [review request](REVIEW_REQUEST_SUPPLEMENT_2026_12_26.md).

**A6. Scope, in the title of the contract and of the receipt.** "The spectrum of the relative SU(2) BFSS Hamiltonian on gauge-invariant, rotation-invariant states is `[0, ∞)`."

What green would **not** give, in addition to the present list: the centre-of-mass motion and its fermions; reflections; an identification of the rotation group; any claim of priority.

## Not proposed

- `ControlLevel` of the supplement stays out. It copies about 100 lines of `Channel` to avoid modules that are now available; `wrong_level_is_false` in `WholeSpectrum` says the same about the original field.
- The changed proof for a fixed colour direction is not used as a control. It breaks at an unfolding step, not at a mathematical one. The theorem `fixed_colour_is_false` replaces it.
- No rebuild of the 4,897 generated modules in the gate.
