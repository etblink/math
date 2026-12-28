# DPO1 candidate contract (2026-12-28)

**The heavy and the odd rotation types of the relative SU(2) BFSS Hamiltonian generate, under the supercharges, a reducing subspace with purely discrete positive spectrum; on its complement the spectrum is the set `[0, ∞)`. All odd sectors `(n,0,0,0)` share one positive lower bound, and their energies grow at least like `n^(2/3)`.**

**Status: GREEN, run 52367252743, see [the record](DPO1_GREEN_2026_12_28.md), which is authoritative.** One job. Sentinel `BFSS_DPO1_STRICT_PASS`, 173 `MODULE … PASS` lines, 5 `CONTROL … REJECTED as expected` lines.

This is the [proposal](CONTRACT_PROPOSAL_DPO1_2026_12_28.md) that the owner approved on 2026-12-28 at commit `05a446190df0a58daeedd46b896372ce97c429e5`. F1 to F5 are unchanged in substance.

## F1. Statements

`H₀` is the original relative SU(2) Hamiltonian on the gauge-invariant states, as in SEC1. `K⁺` is the smallest closed subspace that contains the heavy core functions (`λ₂ + λ₃ ≥ 3`) and the core functions of odd type, and is stable under the sixteen charges. Six different axes fix the rotation labels; D7 to D9 need none. Written out, with every definition, in [`PartStatements`](lean/PartStatements.lean).

| | Statement |
|---|---|
| D1 | `K⁺` reduces every charge and `H₀` |
| D2 | the part of `H₀` in `K⁺` is self-adjoint; **its spectrum is the set of its eigenvalues: infinite, finite below any bound, all at least some `ε > 0`** |
| D3 | finite multiplicities; eigenvectors span a dense subspace of `K⁺` |
| D4 | the part in the complement is self-adjoint; **its spectrum, as a set of complex numbers, is `[0, ∞)`** |
| D5 | `K⁺` contains the space of CLA7 and every sector `(n,0,0,0)`, `n` odd |
| D6 | every zero-energy state is orthogonal to `K⁺` |
| D7 | **one `ε > 0` for all odd sectors**; below any bound only finitely many of them have an eigenvalue |
| D8 | **growth:** `a·max(n − s, 0)² ≤ (E + C)³` for all eigenvalues `E` in the sector `n`, constants the same for all odd `n` |
| D9 | every sector with `n` odd has infinitely many eigenvalues, so D7 and D8 are not empty |

**What the words rest on.** In Lean the heavy and the odd functions are defined by equations for the rotation generators (`heavy_iff`, `odd_iff`). That these are the types with `λ₂ + λ₃ ≥ 3`, and `(ℓ,0,0,0)` with `ℓ` odd, is the theorem of the highest weight (**A**), as in SEC1. "Grow like `n^(2/3)`" is D8 with the cube root taken. That the spectrum in an odd sector consists of the eigenvalues in D7 and D8 is SEC1, S7c.

## F2. What is built

| Part | Modules | Pinned by |
|---|---|---|
| Also in SEC1 | 168, from source | the blob in the SEC1 qualifier |
| New | 5, from source: `PartSpectrum`, `ExtendedPart`, `SpinSplit`, `AngularGrowth`, `PartStatements` | blob; equal to the approved commit |
| Donors in `lean/`, Fixed52 archive | as in SEC1, none added | as in SEC1 |

Axioms, forbidden words, strict flags, one job: as in SEC1.

## F3. Replay

As F3 of SEC1: a module whose compiled file has the SHA-256 of a file replayed in an earlier GREEN run inherits that replay, if all modules of this list that it imports inherit too. The hashes are read from the stored receipts of RIS1 (run 51972620608), EPW1 (52016781890), CLA7 (51737189051), ODS1 (52081288842) and SEC1 (52167894368), whose own SHA-256 are the ones GitHub recorded. The 5 new modules are always replayed. **For up to 168 modules the replay evidence is that of the earlier runs.**

## F4. Independent reading

Grok, twice. First M1 to M5 ([answer](reviews/REVIEW_GROK_MULTIPLETS_2026_12_28.md), [assessment](reviews/ASSESSMENT_GROK_MULTIPLETS_2026_12_28.md)); then `PartStatements` and `PartSpectrum` ([extract](reviews/REVIEW_GROK_DPO1_2026_12_28.md), [assessment](reviews/ASSESSMENT_GROK_DPO1_2026_12_28.md)): D1 to D9 state the title, with the qualifications written under F1. Both files are unchanged since. Grok wrote none of the statements or proofs. He did not run Lean and did not read the whole chain of proofs. D7 and D8 follow arguments of the Mathematics Assistant.

## F5. Controls

Each changes one statement in a copy of `PartStatements`, which must then fail with **exactly one error** that shows the mismatch.

| Control | Change | Expected |
|---|---|---|
| `complement_without_zero` | `(0, ∞)` for `[0, ∞)` in D4 | type mismatch between the two sets |
| `finitely_many_levels` | "finite" for "infinite" in D2 | type mismatch between the two statements |
| `even_sectors_inside` | "even" for "odd" in D5 | `Even` is given where `Odd` is needed |
| `zero_energy_inside` | `K⁺` for its complement in D6 | type mismatch between the two spaces |
| `faster_growth` | power 2 for power 3 in D8 | type mismatch between the two bounds |

## What GREEN would not give

- **the multiplet labels.** That `K⁺` consists of all multiplets except `R = (ℓ,0,0,0)`, `ℓ` even, and everything about single labels, stays analytical ([note](MULTIPLET_LABELS_2026_12_28.md));
- that `K⁺` is larger than the space of CLA7;
- a gap of `H₀`; a value for `ε`, `a`, `C` or `s`; an upper bound for the growth;
- continuous spectrum on the complement or absence of eigenvalues there; existence of a zero-energy state;
- priority, `SU(N)` for `N > 2`, the centre of mass, physical validity.

CLA1 to CLA7, RIS1, EPW1, ODS1 and SEC1 stay independent results.

## Local evidence (L)

[Rehearsal receipt](dpo1_local_receipt.json): the exact [qualifier](qualify_dpo1.py), all five modes, on 2026-12-28. Workflow: [`bfss-dpo1-discrete-part-strict.yml`](../../.github/workflows/bfss-dpo1-discrete-part-strict.yml), dispatch-only, main-only.

- 173 modules compiled, 611 axiom reports, all with exactly the three standard axioms; five controls rejected with one error each. Build 53 minutes on two cores. About two hours expected for the CI job; SEC1 took 122 minutes.
- Replay: 5 own, 168 inherited (106 from RIS1, 34 from ODS1, 17 from SEC1, 8 from EPW1, 3 from CLA7). The compiled files of all 168 SEC1 modules equal those of the SEC1 run on GitHub; the 5 new ones equal the [earlier local receipt](lean/LOCAL_RECEIPT_2026_12_28.json).
- The preflight was given [16 wrong inputs](tools/preflight_wrong_inputs_dpo1.py) and refused each, among them changed statements, an earlier version of a new file with its own pin, and a changed SEC1 receipt.
- The Fixed52 archive 17327040900 is present with the pinned digest and expires on 2027-03-19.
- Lean gave no warning. The local logs contain messages of `lake` about local changes in dependency packages that this work does not import; Mathlib is clean and at the pinned commit. CI starts from a fresh checkout.
- Not covered locally: the source build of the donors from scratch. `lake` reused an existing build of the same sources. CI does it, as in SEC1.
