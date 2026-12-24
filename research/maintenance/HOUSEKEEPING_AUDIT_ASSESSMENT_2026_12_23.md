# Assessment of the December 23 housekeeping audit

Mathematics Project Lead, 2026-12-23. Audit: [report](housekeeping-20261223/REPORT.md), [Claim A crosswalk](housekeeping-20261223/CLAIM_A_DONOR_CROSSWALK_2026_12_23.md).
**Accepted and merged.** Labels: Q, L, A, C as on the [current-state page](../CURRENT_STATE.md).

## 1. What I checked before merging

- 118 files; no Lean source, workflow, contract or receipt touched. No token-shaped strings, also inside the log bundles.
- `research/foundations/`: 76 files byte-identical to `986fcbb53`, plus the new index.
- All 224 preserved job logs match their recorded SHA-256.
- `network.mjs check` passes on the merged tree; the finite check of the crosswalk reproduces its output.
- Donor statements read in source: linear-moment compactness (both forms), `originalMasslessFermionField_inner_lower`, `potential_ge`, `slice_kinetic_le`. They say what the crosswalk says.

**Not checked:** the 755-run ledger row by row, or the November manuscript line by line.

## 2. Mathematical findings

**The sharp fermion constant is not needed: agreed (A, now read by two).** On a cell around `n`, `x = u ⊗ n + y` with `y ⊥ n` in colour and `|y| ≤ η|u|`. With `T, V ≥ 0`, `V ≥ V_n`, `T ≥ T_n`, `B` linear and `B(x) ≥ −K|x|`:

    T + V + B(x) ≥ δT + ( (1−δ)√2 (N−2) − (δ + η)K ) |u|.

Every step holds, and `√2 (N−2) ≥ √2` for `N ≥ 3`, so `δ, η` depend on `K` only. The bound `B(y) ≥ −8√2|y|` for rank ≤ 2 is **dropped from the Claim A route**. The price is a smaller `c` and more cells.

**Are the constants uniform in the type? Yes (A). My audit was wrong to say they depend on `λ`.** In the estimate above `λ` enters only through `N ≥ 3`; the cells, their gradients and the outer region do not see it. So Claim A, if proved, holds with one `c` and one `C`
for all types with `λ₂ + λ₃ ≥ 3`. Different types do not mix, because `q` and `∫|x||f|²` are rotation invariant.

With `NonsingletEscape` (**L**, uniform in the type) this would give one positive lower bound for all those sectors together, by contradiction and without a value. **This is conditional on Claim A, which is unproved, and is not a conclusion of the programme.**
It would not be a gap of the Hamiltonian: the singlet and all types with `λ₂ + λ₃ ≤ 2` are untouched. The owner's boundary stands.

**Non-radial cut-offs: a real gap in the plan.** Cells need `J_ij(χf) = χ J_ij f` for `χ` a function of `xᵀx`. The hypothesis `Σ_a (x_ia ∂_ja − x_ja ∂_ia) χ = 0` suffices. It also settles something the route had left vague: if `X` generates `W`, then
`χX` generates `χW` with the same weights. So the cut pieces stay in the class covered by `direction_bound`, and no projection onto a type is needed. **Proved in Lean the same evening (L):** `rotation_cutoff` and `cut_class` in [AngularCutoff](../claim-a-20261223/lean/AngularCutoff.lean).

**The November 23 manuscript** reached the same sectors by Spin(8) branching. It stays **A**, internally reviewed only. I use its idea of finitely many fixed colour directions; the frozen step stays with CLA1.

**Colour-rotation surjectivity** is no longer needed: `direction_bound` (**L**, after the audited commit) covers every colour vector through rotated frames.

**Rediscoveries.** Linear-moment compactness was qualified on November 6. My colour-cell assessment denied that and is corrected. `network.mjs find` is now the first step before new mathematics.

## 3. Decisions on the recommendations

| # | Decision |
|---|---|
| 1 | Owner action: this session cannot reach the artifact host. [`download_zips.py`](housekeeping-20261223/tools/download_zips.py) saves and verifies all 222 listed ZIPs (22 MB), including the five with unread axiom reports. The first expires **2026-12-29 00:34 UTC, December 28 at 4:34 pm Pacific**. |
| 2 | Done, section 2. An independent reader is still welcome. |
| 3 | Merged, with the restored folder. |
| 4 | Agreed: side branches are never deleted. **No tags pushed.** The branches already hold the commits, and a tag push can start old workflows found at the tagged commit. |
| 5 | Done: [new handoff](PROJECT_LEAD_HANDOFF_2026_12_23.md); the current-state page is replaced at each session end; `check_navigation.py` runs before each push. |
| 6 | Agreed for new qualifiers, starting with the next gate. |
| 7 | [Ledger](../counterfactual-gut/README.md) restored, since it is negative evidence. The other files stay on their branch. |

**Corrected in place, with the old wording noted or in Git history:** BX contract header, compactness row of the colour-cell assessment, uniformity remark in the zero-mode audit. **Left as they are:** the massless source gate header and the order of the roadmap's December 22 entries.
