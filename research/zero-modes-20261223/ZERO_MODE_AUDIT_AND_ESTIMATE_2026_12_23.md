# Zero modes and rotations: provenance, the new estimate, and a direct sector bound

Mathematics Project Lead, 2026-12-23. Source: RWE review at `etblink/relational-world-engine` `12fac40f7bf5a65b1a7839e0310df41f4af766ce`, copied
byte for byte in [rwe-review-12fac40](rwe-review-12fac40/bfss-zero-mode-rotation-review-claude.md) (its ZIP is kept with the
[RWEX1 evidence](../rwe-crosswalk-20261223/RWEX1_GREEN_2026_12_23.md)). Labels: **Q** qualified, **L** local Lean, **A** analytical, **C** computation.

> **Update, 2026-12-23, night.** ZMR1 is GREEN (**Q**, [record](ZMR1_GREEN_2026_12_23.md)). Steps 1 and 2 of section 6 are done locally (**L**): the
> estimate, the limit and the theorem `H u = 0 ⟹ P_rot u = u` are proved in Lean for the original operator, gate [ZMI1](ZMI1_CONTRACT_2026_12_23.md) prepared.
> Sections 3 and 4 stay **A** and are under review by RWE.

> **Corrections after review, 2026-12-23, night** ([assessment](GEMINI_ROTATION_REVIEW_ASSESSMENT_2026_12_23.md)). The original text below is unchanged. ZMI1 is GREEN (**Q**, [record](ZMI1_GREEN_2026_12_23.md)).
> 1. **Conventions, sections 2 to 4:** `q(f) = (1/16) Σ_α ‖Q_α f‖²`; `χ` is smooth, radial, `|χ| ≤ 1`, and zero for `|x| > ρ`.
> 2. **Section 3, energy term:** uses `Σ_{i<j} (Λ^{ij}_α)² = (9/448)|x|²` for each fixed `α`.
> 3. **Section 3, cut-off:** `ln(ρ/|x|)/ln(ρ/R)` must be smoothed; the limit is taken in the final inequality. The radius `(R/√E)^{1/2}` is not optimal: the optimal one halves the leading constant as `E → 0`.
> 4. **Section 3, scope:** stated for one type. For a general `f` in the form domain the bound holds, with 8 for `c₂`, for `(1 − P₀)f` only. The passage from the core to the form domain was missing; it is now proved (`closedGraph_cutoff_rotation`, L).
> 5. **Section 4, cut-off:** `1.9·10⁻⁴` uses a logarithmic cut-off on `[R, 2R]`; the exact value is `((7 − 3/ln 2)/192)² = 1.9366·10⁻⁴`.
> 6. **Section 4, error:** "The same `R` does not work with the review's constants" is true only for `ρ = 2R`. With a logarithmic cut-off and `ρ > 2.23 R` it works.

## Summary

| Item | Finding | Status |
|---|---|---|
| Provenance | the review is right: operator and theorem are prior art, also in our own September 24 preprint | corrected |
| Estimate, section 2 | correct, constants included. One stated reason is incomplete | A; its algebra L |
| Closed-graph limit, section 3 | correct | A |
| Sector bound, section 4 | correct. It replaces compactness for **positivity**, not for discreteness | A, conditional on Claim A |
| Sharper constants, and a new consequence for all sectors | below | A, unreviewed |

## 1. Provenance

- **Operator:** Hasler and Hoppe, hep-th/0211226, Lemma 2(c).
- **Theorem:** Sethi and Stern, hep-th/0001189; Hasler and Hoppe, Theorem 1(a).
- **Our repository:** September 24 preprint, `sections/02-algebra.tex`, Lemma "An exact anticommutator for rotations" and Proposition "Singlet
  property and parity", for every SU(N), citing both. That preprint also names Hitchin's `L²` cohomology argument as a source of the cut-off principle.

My note derived the operator again without searching our own preprints. "Derived here" is withdrawn. Two things in it differ from the
preprint's proof: it pairs `ψ` with `χ²Jψ` instead of with a second zero mode, and it needs no smooth vectors of the rotation action.
RWE's estimate improves on both, because it needs no regularity either.

A form I did not find in these sources, and which makes the covariance immediate: with `G = γ^iγ^j` and `X = Σ γ^m x_m`,

    Λ = (9/224) X G θ − (5/224) G X θ.

Every matrix here commutes with `J − (i/2)G`, so `Λ` rotates as a spinor without further computation. The Lean proof uses this.

## 2. The estimate: what I challenged

For `f` in the full smooth core and a radial cut-off supported in `|x| ≤ 2R`:

    ‖χJf‖ ≤ sup(|x||∇χ|) ‖f‖_{supp ∇χ} + 2√2 R q(f)^{1/2}.

- **Algebra.** `J = Σ{Q, Λ}` and both commutators are now proved in Lean for the original charges (L, gate ZMR1).
- **Cancellation.** Correct, but the review's reason is incomplete. It says the terms cancel because `c` is antisymmetric. The first factor
  of the inner product is conjugated, so what is needed is `c_βα = conj(c_αβ)`: `c` must be **Hermitian**. It is, because `c = (i/2)G` with `G` real and
  antisymmetric. For a real antisymmetric `c` the two terms would add. Proved in Lean (`cutoff_identity`, L).
- **Constants.** `Σ_α [Q_α,h]*[Q_α,h] = 8|∇h|²` and `Σ_α Λ_α² ≤ |x|²/32` hold exactly ([check](checks/estimate_algebra.py)). They give the factors 1 and `2√2` as stated.
- **Limit.** Taking `n → ∞` at fixed `R` and then `R → ∞` is legitimate: `φ` has compact support, so `⟨φ, Jf_n⟩ = ⟨φ, χ_R Jf_n⟩`, and only `f_n → ψ` and `q(f_n) → 0` are
  used. The approximants exist because `(ψ, 0)` is in the closed joint graph, for all sixteen charges at once.
- **Group step.** The core is preserved and `A_tφ` is differentiable in `L²`, so weak vanishing of `J` gives invariance under each plane rotation,
  and the eight planes generate the group.
- **Not needed:** RWEX1, CELL1, gauge invariance, regularity, `Jψ ∈ L²`. **Needed:** square integrability, used through the tail.

## 3. All planes at once

Applying Cauchy-Schwarz over the 36 planes together, with the exact weight `Σ_{i<j} Σ_α (Λ^{ij}_α)² = (9/28)|x|²`, gives for a cut-off supported in `|x| ≤ ρ`

    (Σ_{i<j} ‖χJ_ij f‖²)^{1/2} ≤ √(72/7) · sup(|x||∇χ|) ‖f‖_{supp ∇χ} + (12/√7) · ρ · q(f)^{1/2}.

The review's plane-by-plane sum has 6 in place of `√(72/7) ≈ 3.21`, and `12√2 R ≈ 16.97 R` in place of `9.07 R` at `ρ = 2R`.

**Consequence for every nontrivial type, without Claim A.** The left side is `c₂(λ)^{1/2}‖χf‖`, and `c₂(λ) ≥ 8` for all `λ ≠ 0`. A logarithmic cut-off from `R` to `ρ` has
`sup(|x||∇χ|)` as close as desired to `1/ln(ρ/R)`. With `ρ = (R/√E)^{1/2}`, for `‖f‖ = 1`, `q(f) = E`, `R√E < 1`:

    ‖f‖_{|x| ≤ R} ≤ c₂(λ)^{-1/2} [ 6.42 / ln(1/(R√E)) + 4.54 (R√E)^{1/2} ].

So in any rotating sector, low energy forces the state out of every fixed ball, at a rate that does not depend on λ. This includes the
scattering sectors, where energies do go to 0. It is a statement about where such states live, **not** a spectral gap. The rate is only logarithmic.

## 4. Direct positivity in a sector

Assume Claim A's inequality `q(f) ≥ c∫|x||f|² − C‖f‖²` on a form core of type `λ ≠ 0`, with `c > 0`, `C ≥ 0`. The review's argument is correct: the tail beyond `R` is at most
`(1+C)/(cR)` once `E ≤ 1`, so the estimate bounds `E` below. With the constants of section 3, `R = 8(1+C)/c` and `c₂ ≥ 8`:

    inf spec H_λ ≥ min( 1, 1.9·10⁻⁴ (c/(1+C))² ) > 0.

([arithmetic](checks/sector_bound_constants.py)) The same `R` does not work with the review's constants; a larger one does.

| | Compactness route | Direct route |
|---|---|---|
| positive bottom of the spectrum | yes | yes, explicit in `c`, `C` |
| lowest eigenvalue exists, discrete spectrum | yes | **no** |
| needs Rellich or CELL1's compactness | yes | no |
| needs Claim A's inequality, type-λ projection, form core | yes | yes |

So the compactness dependency can be dropped for positivity, but Claim A, which is analytical, cannot. **This is not a uniform gap:** `c` and `C`
depend on λ [corrected 2026-12-23: they need not, see the [assessment of the housekeeping audit](../maintenance/HOUSEKEEPING_AUDIT_ASSESSMENT_2026_12_23.md), section 2; the boundary stands], their values have not been computed, and the displayed number is not an energy prediction.

## 5. Status and boundaries

- Rotation invariance of zero modes: **A**, reviewed, and known in the literature. Not qualified.
- Positivity for `λ₂ + λ₃ ≥ 3`: **A**, conditional on Claim A.
- Sections 3 and 4, new constants and the consequence for all sectors: **A**, unreviewed.
- **Not concluded:** a uniform spectral gap, existence of a zero mode or ground state, uniqueness, or that a given sector is nonzero.

## 6. Next, if ZMR1 is GREEN

1. **Estimate on the core** (moderate). Donors: `cutoff_identity`, `charge_realCutoff`, `principalSymbol_unit_norm_sq`; new: the size of `Λ`, one family of cut-offs.
2. **Theorem in Lean:** `H u = 0` implies `pairedRotationHaarProjection u = u`. Donors: HBD31 to HBD33, HBD64, CSQ-F2. New: derivative of `⟨A_tφ, ψ⟩`.
3. Sector positivity waits for the type-λ projection and Claim A.

Step 2 would be the first qualified statement about all physical zero modes, and it does not depend on the colour cells.
