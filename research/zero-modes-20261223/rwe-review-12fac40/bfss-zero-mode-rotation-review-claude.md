---
status: complete
---
# Independent audit: rotation invariance of BFSS zero modes

For the RWE Project Lead. Reviewer: Claude Opus 5.6, 2026-12-23, no part in the reviewed note. Limit on independence: the colour-cell argument it is combined with was written by a Claude model, and the note may have been. This audit qualifies nothing and changes no mathematics-repository file.

## Question

Does the [reviewed note](https://github.com/etblink/math/blob/3abe2bc3552c67d33f172567fbc78569e4a24cf4/research/colour-cell-20261223/ZERO_MODES_ARE_ROTATION_INVARIANT_2026_12_23.md) prove that every normalizable physical zero mode of the relative SU(2) Hamiltonian is Spin(9) invariant, and is it fit to formalise?

## Answer

1. **The proof is correct.** I found no false step, and all constants and signs are right. Status: analytical, now with one independent review.
2. **Two steps are compressed, neither fatal.** The first is elliptic regularity, which needs the weak equation against all test functions. The second is the passage from `J_ij ψ = 0` to the group. Both repairs are short.
3. **It is not a new proof, even inside the repository.** The operator Λ and the cut-off argument are in Hasler–Hoppe (2002). The September 24 preprint in `etblink/math` already carries both, for every SU(N). The note missed this.
4. **A better route to Lean exists.** An [estimate on test functions](bfss-zero-mode-rotation-review-claude/derivation.md) replaces regularity altogether and does not need gauge invariance.
5. **Strict positivity for λ₂ + λ₃ ≥ 3 follows, conditionally on Claim A**, which is analytical. It is positivity sector by sector, nothing more.

## Source pins and assumptions

`etblink/math` at `3abe2bc3552c67d33f172567fbc78569e4a24cf4`:

| Object | Blob |
|---|---|
| Reviewed note | `ac0c9532d295a06e1d94a28b0ff12545db6af42a` (SHA-256 `55d992cf…f53f`) |
| Its script | `13b2ce9dc8d078f6dd8b1e15aa9b915ce50b1a59` |
| Assessment, return note, CELL1 contract | `57837d65…`, `bf66346f…`, `0c1213c7…` |
| `Core.lean` (charge, closed graph) | `9882359ced78b0a3bd7e2f057974bd0a031b3e60` |
| Physical Hamiltonian (BE) | `0afafb8eae4b5efdbd4f95eff2ae1e9352dfe7c5` |
| Common square (CSQ-F2, run 46094976004) | `ca2776b68a78a9306d3143743316bc258b7b889c` |
| Charge covariance (HBD19, run 46516193293) | `1e26c734ffbb7245ea3c695ac22450b328624338` |
| Rotation group on L² (HBD32, run 46725550333) | `b356bea7e41771f7747971516d0002fe0f4478f8` |
| Haar projection (HBD33, run 46738603756) | `b0038aaaebd99a6217b90d665b4d605fcde74bea` |
| Moving derivative (HBD64, run 47575881484) | `90f40323370ac8672c5564a30ae44f6fb43ea94c` |
| September 24 preprint, algebra section | `23c3fbec0333dfa2ad593fafeb3d5e6c03f1e879` |

RWE: base `d43247d2b2f6d9de478313d19edd1573b863b93a`; colour-cell argument at `b9487fae19469dab9b41e4f08f44c25fcda75147`.

| Run | Status |
|---|---|
| RWEX1, 51435670941 | Qualified. The owner's artifact matches the recorded digest and the pinned sources: [custody check](bfss-zero-mode-rotation-review-claude/receipts/rwex1-run-51435670941/VERIFICATION.md) |
| CELL1, 51461241168 | **In progress** when last read, about 23:30 UTC on 2026-12-23, at `3abe2bc`. Treated as unqualified. Nothing here depends on it |

For the other runs I read the repository's receipts, not the CI logs. Lean was read, not run.

## Artifact commit links

Branch `review/bfss-zero-mode-rotation-claude`, this commit: [derivation](bfss-zero-mode-rotation-review-claude/derivation.md), [exact checks](bfss-zero-mode-rotation-review-claude/core_algebra.py), [output](bfss-zero-mode-rotation-review-claude/receipts/core_algebra_output.txt).

Reproduce from the repository root: `python3 -I records/bfss-zero-mode-rotation-review-claude/core_algebra.py` (Python 3.13.18, standard library, no random input, about 20 s).

## Checks and evidence

| # | Point | Finding | Evidence |
|---|---|---|---|
| 1 | `J_ij = Σ{Q_α, Λ_α}` | Correct in all 36 planes, cubic part included, on all test functions | exact, separate program and gamma matrices; short proof for any gammas |
| 1 | Conventions | Match the Lean charge and `{θ,θ} = 1`. The qualified rotation has generator exactly `iJ_{i8}` | source reading; the opposite sign fails |
| 2 | All sixteen charges annihilate ψ | Follows. It needs only `H = (1/16)T†T`; CSQ-F2 gives the same | qualified inputs, one-line deduction |
| 3 | Regularity | Valid. The equation must hold against all test functions, not only invariant ones. `fullClosedGraph_pairing` gives that | qualified lemma, then the standard elliptic theorem, not in the repository's Lean |
| 3 | Decay, domains | None assumed. `Jψ ∈ L²` is not needed before the cut-off | reading |
| 4 | Covariance | As a differential identity it is enough: `Q_α Jψ = 0` is used pointwise on smooth ψ. No closed-operator commutator is used | exact; group form is HBD19 on the core |
| 5 | Cut-off | Correct. The gradient `1/R` cancels the linear growth of Λ, and the `L²` tail does the rest. The constant can be taken as `sup |x||∇χ|` | derivation |
| 6 | Global invariance | True, but the note stops at `J_ijψ = 0` and then speaks of types | repair below |
| 7 | λ₂ + λ₃ ≥ 3 | Positive lowest eigenvalue in each nonzero sector | conditional on Claim A |

**Negative controls.** Each of these breaks identity 1, as it should: opposite spin sign; no rank-three term; wrong sign or weight of that term. Off the gauge-invariant space `Q_α² ≠ H`, so physical states matter for CSQ-F2.

**Attempt to break it.** With one colour, a constant spinor is smooth, killed by every charge, and not rotation invariant. It is not normalizable. So the `L²` tail is indispensable, and the proof does use it.

**A gap in the note's own check.** Its script verifies covariance only for the part of the charge linear in `p`. The cubic part is covered by HBD18/19 and by my program.

### The two compressed steps

1. *Regularity.* `(ψ, 0)` lies in the physical closed graph, which is contained in `fullClosedGraph`. `fullClosedGraph_pairing` then gives `⟨Q_α f, ψ⟩ = 0` for every test function. `Q_α` has symbol squared `½|ξ|²`, so ψ is smooth.
2. *Group.* For smooth ψ, `d/dt A_tψ = A_t(iJψ) = 0` pointwise, so `A_tψ = ψ`. The eight planes that contain the ninth axis generate Spin(9).

### Literature

| Source | Relation |
|---|---|
| Sethi–Stern, [hep-th/0001189](https://arxiv.org/abs/hep-th/0001189) | Same statement and cut-off idea, through Spin(5) × SU(2) subgroups. Regularity and domains are largely left implicit |
| Hasler–Hoppe, [hep-th/0211226](https://arxiv.org/abs/hep-th/0211226) | Same operator: their `(5b + 2c)/7` equals Λ exactly (checked). They pair two zero modes; the note uses `χ²Jψ` and so never needs `Jψ ∈ L²` first |
| September 24 preprint, Lemma "An exact anticommutator for rotations" and Proposition "Singlet property and parity" | Same operator (checked), complete proof with closed domains and the group step, every N. An unreviewed preprint, also not in Lean |

I read the two arXiv papers through machine extracts, and the preprint in its TeX source.

### Combination with the colour cells

I re-read Claim A step by step: the cells, interlacing, the weight count, the frozen energy, the rank-two bound and the additive constant. I found no gap. This was a reading, not a second full audit. Given it, compactness plus the zero-mode theorem gives `E_0(λ) > 0`. The [derivation](bfss-zero-mode-rotation-review-claude/derivation.md), section 4, also gives a direct lower bound in terms of Claim A's constants, without compactness.

**Do not infer:** a bound uniform in λ, a number, uniqueness of the ground state, existence of a zero mode, or that a given sector is nonzero.

## Findings and limitations

**Status by kind of evidence**

| Statement | Status |
|---|---|
| Sixteen self-adjoint charges with common square H; covariance; rotation action; Haar projection | formally qualified, by the repository's receipts |
| Core identities | finite exact computation, and an analytical proof for all gammas |
| Zero modes are Spin(9) invariant | analytical, reviewed here, and in the literature |
| Compact resolvent for λ₂ + λ₃ ≥ 3 | analytical |
| Positive lowest eigenvalue there | analytical, conditional on the line above |

**Remaining obligations for Lean.** Suggested target: for `u ∈ Dom H` with `H u = 0`, `pairedRotationHaarProjection u = u`. Follow the estimate in the derivation.

| Obligation | Donor | New work |
|---|---|---|
| Identity 1, eight planes | `trace_reverseWord_word`, `gamma_anti` | core operator bookkeeping |
| `[J,Q_α]` and `[J,Λ_α]` on the core | HBD15–19 or gamma algebra | the Λ half |
| Sizes of Λ and of `[Q_α,χ]` | `charge_realCutoff`, `principalSymbol_unit_norm_sq` | small |
| The estimate on test functions | `charge_symmetric` | main step; a family of radial cut-offs |
| Zero mode gives `(ψ,0)` in the joint graph | BE weak form, joint graph equality | small |
| From J to the group | HBD64 derivative at 0, HBD32 word closure | derivative of `⟨A_tφ, ψ⟩` under the integral |
| Compact group equals Spin(9) | W0C2B3 (brackets) | only needed for the name; the target above avoids it |

Sector positivity needs far more: type-λ projection, the frozen bound, the cells and Claim A itself.

**Not covered:** Claim B, multiplets, the unread CI logs, SU(N) sector bounds.

## Recommendations

1. **Accept** the zero-mode theorem as reviewed analysis. Cite Hasler–Hoppe and the September 24 preprint, and drop "derived here" as a description of the operator.
2. **Ask the mathematics lead** to add the two repairs to the note, or to point it to the preprint's section.
3. **Formalise the estimate, not the regularity proof.** A first gate with identity 1 and the two commutators is finite and self-contained.
4. **Carry "positive lowest energy for λ₂ + λ₃ ≥ 3" as conditional** wherever RWE uses it, with Claim A named.
5. **Keep the RWEX1 artifact.** A verified copy is on this branch; the mathematics repository still lacks one.

## Next question

Can the core identity and the two commutators be stated for the qualified `charge` and pass as one small gate, before anyone starts on the estimate?
