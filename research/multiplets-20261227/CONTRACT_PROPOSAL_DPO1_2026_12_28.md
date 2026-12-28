# Proposed contract DPO1

Mathematics Project Lead, 2026-12-28. **Approved by the owner on 2026-12-28 at commit `05a446190df0a58daeedd46b896372ce97c429e5`; the [contract](DPO1_CONTRACT_2026_12_28.md) is authoritative.** It follows the [SEC1 contract](../rotation-sectors-20261226/SEC1_CONTRACT_2026_12_27.md); only what differs is explained.

## F1. Statements

Written out in [`PartStatements`](lean/PartStatements.lean), with every definition. `K⁺` is the smallest closed subspace of the gauge-invariant states that contains the heavy core functions (`λ₂ + λ₃ ≥ 3`) and the core functions of odd type, and is stable under the sixteen charges. Six different axes fix the rotation labels. D7 to D9 need no axes; D9 is for every odd `n`.

| | Statement |
|---|---|
| D1 | `K⁺` reduces every charge and `H₀` |
| D2 | the part of `H₀` in `K⁺` is self-adjoint; **its spectrum is the set of its eigenvalues: infinite, finite below any bound, all at least some `ε > 0`** |
| D3 | finite multiplicities; eigenvectors span a dense subspace of `K⁺` |
| D4 | the part in the complement is self-adjoint; **its spectrum, as a set, is `[0, ∞)`** |
| D5 | `K⁺` contains the space of CLA7 and every sector `(n,0,0,0)`, `n` odd |
| D6 | every zero-energy state is orthogonal to `K⁺` |
| D7 | **one `ε > 0` for all odd sectors**; below any bound only finitely many of them have an eigenvalue |
| D8 | **growth:** `a·max(n − s, 0)² ≤ (E + C)³` for all eigenvalues `E` in the sector `n`, constants the same for all odd `n` |
| D9 | every odd sector has infinitely many eigenvalues, so D7 and D8 are not empty |

**What the words rest on.** In Lean the heavy and the odd functions are defined by equations for the rotation generators (`heavy_iff`, `odd_iff`). That these are the functions of types with `λ₂ + λ₃ ≥ 3`, and of type `(ℓ,0,0,0)` with `ℓ` odd, is the theorem of the highest weight (**A**), as in SEC1. "Grow like `n^(2/3)`" is D8 with the cube root taken. That the spectrum in an odd sector consists of the eigenvalues in D7 and D8 is SEC1, S7c.

**Title:** "The heavy and the odd rotation types of the relative SU(2) BFSS Hamiltonian generate, under the supercharges, a reducing subspace with purely discrete positive spectrum; on its complement the spectrum is the set `[0, ∞)`. All odd sectors `(n,0,0,0)` share one positive lower bound, and their energies grow at least like `n^(2/3)`."

## F2. What is built

173 modules, one job: the 168 of SEC1, pinned by the blobs in the SEC1 qualifier, and 5 new ones: `SpinSplit`, `ExtendedPart`, `AngularGrowth`, `PartSpectrum`, `PartStatements`. No new donors in `lean/`. Axioms, forbidden words, strict flags: as in SEC1.

## F3. Replay

As in SEC1, with the stored SEC1 receipt (run 52167894368) as a further source. The 5 new modules are always replayed.

## F4. Independent reading

- Done: Grok, on M1 to M5 ([answer](reviews/REVIEW_GROK_MULTIPLETS_2026_12_28.md), [assessment](reviews/ASSESSMENT_GROK_MULTIPLETS_2026_12_28.md)). No false statement.
- Done: Grok, on `PartStatements` and `PartSpectrum` ([extract](reviews/REVIEW_GROK_DPO1_2026_12_28.md), [assessment](reviews/ASSESSMENT_GROK_DPO1_2026_12_28.md)). D1 to D9 state the title, with the qualifications now written under F1. No Lean file has changed since. He did not run Lean.
- If `PartStatements` or `PartSpectrum` changes before dispatch, the changed statements are read again.

## F5. Controls

Each changes one statement in a copy of `PartStatements`, which must fail with exactly one error at the mismatch. All were tried locally ([receipt](lean/LOCAL_RECEIPT_2026_12_28.json)).

| Control | Change |
|---|---|
| `complement_without_zero` | `(0, ∞)` for `[0, ∞)` in D4 |
| `finitely_many_levels` | "finite" for "infinite" in D2 |
| `even_sectors_inside` | "even" for "odd" in D5 |
| `zero_energy_inside` | `K⁺` for its complement in D6 |
| `faster_growth` | power 2 for power 3 in D8 |

## What GREEN would not give

- **the multiplet labels.** That `K⁺` consists of all multiplets except `R = (ℓ,0,0,0)`, `ℓ` even, stays analytical ([note](MULTIPLET_LABELS_2026_12_28.md)), and so does everything there about single labels;
- that `K⁺` is larger than the space of CLA7;
- a gap of `H₀`, a value for `ε`, `a`, `C` or `s`, an upper bound for the growth;
- continuous spectrum or absence of eigenvalues on the complement; existence of a zero-energy state;
- priority, `SU(N)` for `N > 2`, physical validity.

CLA7, ODS1 and SEC1 stay independent results.

## Cost

SEC1 took 122 minutes for 168 modules with 17 replays. This run has 5 more modules and 12 fewer replays: about two hours.

## Decision needed

Approve F1 to F5, or change them. After approval: qualifier, workflow, full local rehearsal, then the exact commit for manual dispatch.
