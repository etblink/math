# Claim A: donors and an earlier parallel route

Housekeeping audit, 2026-12-23, against `f0c341a26`. Written for the Mathematics Project Lead. It changes no contract, source or status in
[claim-a-20261223](../../claim-a-20261223/CLAIM_A_ROUTE_2026_12_23.md). Labels: **Q** qualified, **L** local Lean, **A** analytical, **C** exact finite check.
Everything marked "A, here" is mine, unreviewed, and should be challenged before use. CLA1 (run 51503355189) is not assessed here.

## 1. The same estimate was derived on November 23 and never reached `main`

[Manuscript 019](../../foundations/PHASE_III_ORDINARY_SECTOR_CONFINEMENT_MANUSCRIPT_019_2026_11_23.md), with receipts
[006](../../foundations/PHASE_III_PARTNER_CONFINEMENT_006_RECEIPT_2026_11_23.md) and [007](../../foundations/PHASE_III_CONFINEMENT_AUDIT_007_RECEIPT_2026_11_23.md) and internal
review [018](../../foundations/PHASE_III_ORDINARY_SECTOR_ADVERSARIAL_REVIEW_018_2026_11_23.md), lived only on branch `research/evidence-led-unification-20261123`
(tip `986fcbb53`). The [November 23 review](../../methodology/BFSS_EVIDENCE_LED_UNIFICATION_BRANCH_REVIEW_2026_11_23.md) covered it up to `6ac64a413`, before 010 to 020 existed.
No December record cites any of it. The files are now restored byte for byte in `research/foundations/`.

**Its sectors are Claim A's sectors.** It proves (A, conditional on its interfaces I1 to I4) linear-moment coercivity for "vacuum-excluded" types:

- integral `λ`: excluded unless `λ₂ ≤ 1`, or `λ₂ = 2` and `λ₃ = 0`;
- half-integral `λ`: excluded unless `λ₂ ≤ 3/2` and `λ₃ = λ₄ = 1/2`.

Since `λ₂ ≥ λ₃`, both lines say exactly `λ₂ + λ₃ ≥ 3` (A, here; no difference on 4,200 weights, with a failing control, [C](checks/claim_a_crosswalk.py)).

| | Colour-cell argument + CLA1 route | November 23 manuscript |
|---|---|---|
| Frozen bound | highest-weight restriction, no branching (L) | Spin(8) branching, exclusion of the joint vacuum (A) |
| Longitudinal colours | part of `B(y)`, linear loss `8√2\|y\|` | diagonalised exactly, loss only through `R/r` |
| Largest cell half-angle at `λ₂ + λ₃ = 3` | 7.1° | 14.1° (`r ≥ 32ρ/33`) |
| Cells | finite partition in `xᵀx` | finite net of **fixed** colour directions, explicit |
| Constant `c` | 0.148 at `N = 3` | `8√2/33 ≈ 0.343` for every type |
| `C` | not computed | not computed, claimed independent of type |

The frozen step of the current route is better: it needs no branching theorem. The covering step of the manuscript is more explicit and may save design work.

## 2. Row by row, against the route note's open table

| Open row | Existing donor | Status |
|---|---|---|
| Other frozen colour vectors | `originalAdjointSO3Hom_surjective`: every colour rotation is the adjoint action of an SU(2) element (run 43782546758). No proof module imports it. With upstream `deformedFermionField_covariant` it moves any unit colour vector to a basis colour. | Q |
| Other directions of `u` | paired rotation action and group, G18HBD29 to 33 (already in the note) | Q |
| `V ≥ V_n` | `RotationalEnergyBound.potential_ge` for every unit `n`, bound to the original potential by `source_potential` (RWEX1, 51435670941). The note does not cite it. | Q |
| `T ≥ T_n` | upstream `BFSSSliceAnalytic.slice_kinetic_le` | upstream Lean, checked by reading only |
| form identity on cut-off states that are not gauge invariant | `massless_coreForm_energy` on the full core (42325087575), upstream `coreForm_ims` for any finite partition | Q; upstream |
| compactness afterwards | `core_linear_moment_totallyBounded` (42318037096), `weightedClosure_sqrt_radial_totallyBounded` (42320696105), GM5E5 (45128649701) | Q |

**A gap to plan for.** `CoreEstimate.rotation_realCutoff` commutes `J_ij` with a cut-off only under `Radial χ`, meaning `∇χ ∥ x`. Cells depend on `xᵀx` and are not radial.
The same proof should work from the weaker hypothesis `Σ_a (x_ia ∂_ja − x_ja ∂_ia) χ = 0` (A, here).
GM5E7 cannot serve as the cell IMS, because its partition must be gauge invariant.

## 3. A sharp constant that may not be needed (A, here)

The note lists `B(y) ≥ −8√2|y|` for rank ≤ 2. For Claim A with *some* `c > 0`, any growth constant is enough, and one is already qualified:
`originalMasslessFermionField_inner_lower` gives `B(x) ≥ −K|x|` with an explicit, unsharp `K` (P2-C2, run 43174015946).

In a cell around the unit colour vector `n`, write `x = u ⊗ n + y` and suppose `|y| ≤ η|u|`. Keep a fraction `δ` of `T` and `V` aside. For `N = λ₂ + λ₃ ≥ 3`, since `B` is linear,

    T + V + B(x)  ≥  δT + (1−δ)[T_n + V_n + B(u⊗n)] + δB(u⊗n) + B(y)
                  ≥  δT + ( (1−δ)√2 (N−2) − δK − ηK ) |u|.

Choose `δ` and `η` small, depending on `K` only. The bracket is then at least `|u|/√2`. A finite set of unit vectors `n` gives cells with any `η > 0`. Off the cells, on the unit sphere,
`V` is positive and continuous on a compact set, so `V ≥ e₀|x|⁴` there, and `K|x|` is absorbed. What is lost is the size of `c` and the number of cells, not the statement.

An explicit net, if one is wanted: normalised nonzero integer vectors in `[−m, m]³` come within `sin²θ ≤ 3/(4m²)` of every direction. `m = 7` just meets the sharp cell size
`|y| < |u|/8`; `m = 8` leaves room ([C](checks/claim_a_crosswalk_output.txt)).

## 4. A question for the Project Lead: is the sector bound uniform in the type?

The [zero-mode audit](../../zero-modes-20261223/ZERO_MODE_AUDIT_AND_ESTIMATE_2026_12_23.md), section 5, says `c` and `C` depend on `λ`. In section 3 above the constants
depend on `K`, the net and the cut-offs, and on `λ` only through `N ≥ 3`. The manuscript also claims one constant for all its types. If that holds, then with `NonsingletEscape` (L), which is already uniform in the type,
the contradiction argument for one sector would run for all sectors with `λ₂ + λ₃ ≥ 3` together and give one positive lower bound for all of them.

This is conditional on Claim A and unreviewed. It would not be a gap of the full Hamiltonian: the singlet and the sectors with `λ₂ + λ₃ ≤ 2` are untouched. The owner's
boundary (no uniform gap, existence or uniqueness conclusion) stands, and this note draws no such conclusion.

## 5. Premises of the manuscript that later gates have supplied

| Premise in manuscript 019 | Since then |
|---|---|
| `K` is a Lie homomorphism; "the native gate W0C2B2 is still blocked" | W0C2B3 (51220489437), **Q** for one skew argument |
| one-dimensional joint invariant line in the Fock space | FIXED52-BY (51232966025), **Q** under eight star planes and colour generators 1, 2 |
| compact rotation action on states and the closed graph | G18HBD27 to 33, **Q** for the paired compact group; Spin(9) weights are not named |
| section 8: self-adjoint charges, common square | NAG2 (46059907504), CSQ-F2 (46094976004), **Q** |
| section 8: anticommutators on the closed domain | CELL1 (51461241168), **Q** on `Dom H` |

Still analytical there: the branching rule, the frozen vacuum, the global estimate, and the factorisation `S ⊗ M`. Its section 7 also gives an explicit nonzero state of type `(2,2,2,0)`, which answers
the "is the sector empty?" caveat for one type with `λ₂ + λ₃ = 4` (A).

## 6. Limits

I read the statements and hypotheses named here. I did not compile any combination of them, and I did not re-derive the manuscript's estimate line by line. The manuscript had only internal review. Prior art for its ingredients is
listed in its section 10; no priority is claimed.
