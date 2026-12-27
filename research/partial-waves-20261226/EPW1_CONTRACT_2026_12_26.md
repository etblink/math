# EPW1 candidate contract (2026-12-26)

**The spectrum of the relative SU(2) BFSS Hamiltonian on each of the spaces `W_m` is `[0, ∞)`.**

**Status: passed, see the [GREEN record](EPW1_GREEN_2026_12_26.md).** The text below is as tested, except this line and the note in E5. One job. Sentinel `BFSS_EPW1_STRICT_PASS`, 115 `MODULE … PASS` lines, 3 `CONTROL … REJECTED as expected` lines.

This is the [proposal](CONTRACT_PROPOSAL_2026_12_26.md) that the owner approved on 2026-12-26 at commit `5aff7fa786e4cbd1cde184cde16d96de09ac8a0b`. E1 to E6 are unchanged in substance.

## E1. Statements

`H₀` is the original relative SU(2) Hamiltonian on the gauge-invariant states, as in RIS1. `h_m(x) = (Σ_A (x_{0A} + i x_{1A})²)^m`. `W_m` is the space of gauge-invariant states `v` with: whenever `Σ_j c_j h_m(g_j x) = 0` for all `x`, then `Σ_j c_j g_j v = 0`. All statements are for every `m ≥ 0` and have no further hypothesis.

| | Statement | Declaration |
|---|---|---|
| S1 | `W_m` reduces `H₀` | `EvenWaves.proj_commutes` |
| S2 | the restriction is self-adjoint | `EvenWaves.Hwave_selfAdjoint` |
| S3 | **its spectrum, as a set of complex numbers, is `[0, ∞)`** | `EvenWaves.spectrum_eq` |
| S4 | for `E ≥ 0`, `ε > 0` there is a unit vector `u ∈ dom H₀ ∩ W_m` with `‖H₀u − Eu‖ < ε` | `EvenWaves.near` |
| S5 | `W_m ⟂ W_n` for `m ≠ n` | `EvenWaves.orthogonal` |
| S6 | `W_0` is the space of rotation-invariant states | `EvenWaves.zero_wave` |
| S7 | `W_m` is mapped into itself by all rotations if and only if `m = 0` | `WeightSlice.stable_iff` |

[`WaveStatements`](gate/WaveStatements.lean) writes S1 to S7 and the definition of `W_m` out, as `ContractStatements` did for RIS1. It is compiled in the gate and adds no mathematics.

**Title of contract and receipt:** "The spectrum of the relative SU(2) BFSS Hamiltonian on each of the spaces `W_m` is `[0, ∞)`." The words "partial wave" and "sector" are not used for `W_m`.

## E2. What is built

| Part | Modules | Pinned by |
|---|---|---|
| Modules of RIS1 | 106, from source | the blob in the RIS1 gate |
| Candidate | 7, from source | blob; equal to `d471c803` |
| `WeightSlice`, `WaveStatements` | 2, from source | blob; equal to the approved commit |
| Donors in `lean/`, Fixed52 archive | as in RIS1, unchanged | as in RIS1 |

Axioms, forbidden words, strict flags: as in RIS1.

## E3. Reuse of RIS1

| | Finding (checked 2026-12-26) | Use |
|---|---|---|
| Sources | none of the 109 RIS1 files has changed, and nothing in `lean/`; all needed older modules are among them (3 are not needed) | same pins |
| New imports | none outside the pins of RIS1 | no new donor, no new archive module |
| Fixed52 archive 17327040900 | present, digest `be88ab59…` as pinned, expires **2027-03-19** | same `restore` mode. No rebuild |
| Qualifier and workflow | one job, five modes, 107 minutes | same structure with new lists |
| Compiled files of RIS1 | **not kept.** The receipt holds logs and hashes only | must be compiled again |
| `leanchecker` replay of RIS1 | recorded with the SHA-256 of each compiled file | see E4 |

## E4. One change in method: no second replay of identical files

RIS1 replayed each compiled file in CI and recorded its SHA-256. If the new gate compiles one of the 106 modules and gets **the same SHA-256**, that file has been replayed already, and the gate records "replay inherited from run 51972620608". Otherwise the gate replays the file itself. The 9 new modules are always replayed.

Three conditions make this safe, and the qualifier checks them:

- the hashes are read from the stored [RIS1 receipt](../invariant-spectrum-20261225/RIS1_GREEN_2026_12_26.md), whose own SHA-256 `7f601d26…` is the one GitHub recorded for the artifact; it must contain the replay log of each module;
- a file inherits only if all modules of this list that it imports inherit too;
- `lean/` is the same Git tree as in the commit RIS1 tested, so the donors, Lean and Mathlib are the same.

Replay was 46% of the time per module in a local sample of nine, so this saves an estimated 25 to 30 of 107 minutes. The compiled files are reproducible: the CI hashes of RIS1 equalled those of the local rehearsal for all 109 modules. **So for up to 106 modules the replay evidence is that of RIS1, not of this run.**

## E5. Independent reading

- Done: [Grok](REVIEW_GROK_2026_12_26.md), on statements, argument and `Reducing`. [Disposition](REVIEW_DISPOSITION_2026_12_26.md).
- **Required before dispatch:** someone who did not write them reads `gate/WaveStatements.lean` and `supplement/WeightSlice.lean` (about 210 lines together) and answers: does `mem_space` say what E1 says, and do S1 to S7 say what the table says? [Request](REVIEW_REQUEST_DEFINITIONS_2026_12_26.md). *Changed with the owner's approval on 2026-12-26: the [reading](REVIEW_DEFINITIONS_GROK_2026_12_26.md) at `c769ed10`, made after run 52016781890, counts.*

## E6. Controls

Each file is changed in one place and must fail with exactly one error that shows the mismatch. All three were tried locally and do so. Each changed statement is false.

| Control | Change | Expected |
|---|---|---|
| `zero_excluded` | `0 < Re z` for `0 ≤ Re z` in S3 | type mismatch between the two sets |
| `gradient` | `R²` for `R` in the bound of `∇h_m` | `R = 1` is left over |
| `stable` | `m = 1` for `m = 0` in S7 | the proof of S7 no longer applies |

Tried and not proposed, because they give two errors: rank 2 for rank 3 in `rank_three`; `h_m` for its conjugate in `exists_flip`.

## What GREEN would not give

- **anything about the full rotation sector of type `(2m,0,0,0)`**, or that `W_m` is its highest-weight part; S7 says that `W_m` is not the sector for `m ≥ 1`;
- anything about odd `ℓ`, or about the multiplet label `R`;
- uniqueness or number of channels, absolute continuity, absence of eigenvalues in `[0, ∞)`, wave operators;
- anything about a zero-energy state; `0` in the spectrum does not mean that such a state exists;
- `SU(N)` for `N > 2`, the centre of mass, priority, physical validity.

RIS1 and CLA5 to CLA7 stay independent results.

## Local evidence (L)

[Rehearsal receipt](epw1_local_receipt.json): the exact [qualifier](qualify_epw1.py), all five modes. Workflow: [`bfss-epw1-wave-spaces-strict.yml`](../../.github/workflows/bfss-epw1-wave-spaces-strict.yml), dispatch-only, main-only.

- 115 modules compiled, 383 axiom reports, standard axioms only; three controls rejected. Build 49 minutes on two cores.
- Replay: 9 own, 106 inherited. All 106 compiled files equal those of RIS1 in CI. The 9 new files equal the earlier receipts.
- E4 with a wrong hash given for one module: that module and the two that import it, directly or through the other, were replayed; the unrelated one was not.
- The qualifier was given eight wrong inputs and refused each: a changed candidate file, a changed RIS1 file, a changed RIS1 receipt, an approved commit without the files, another commit for `lean/`, a new module not marked as new, a missing root, an unlisted archive import.
- Not covered locally: the source build from scratch. `lake` reused an existing build of the same sources. CI does it, as in RIS1.
