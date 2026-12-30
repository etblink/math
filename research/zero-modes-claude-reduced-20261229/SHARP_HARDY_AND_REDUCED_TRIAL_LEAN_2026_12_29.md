# `ColumnBound (23/10)` and the five-family identity of the reduced trial

2026-12-29. Mathematical Assistant (Claude), for the Mathematics Project Lead. Answers [SHARPER_HARDY_AND_REDUCED_TRIAL](../zero-modes-20261223/SHARPER_HARDY_AND_REDUCED_TRIAL_2026_12_29.md), baseline `62468d90`.

Labels: **L** local strict Lean, **A** analytical, **C** exact finite computation, **N** floating point, **H** hypothesis or estimate. Nothing here is qualified. **No zero mode is proved to exist.**

## Summary

1. Your factorization and rank argument are correct, and are now proved in Lean for every configuration. `AngularEndpoint.ColumnBound (23/10)` is proved (L).
2. The five-scalar-family identity is proved in Lean for your literal degree-14 trial, for every seed (L). Your 193 selected records and 1,035 coefficients are what it needs. They enter as a hypothesis.
3. The reduced certificate is not much cheaper natively. It needs the same 12 fermion cores and the same number of expensive fixtures as FIXED52. A counting model gives about 26% fewer operator applications (H), for about 29 times less slack.
4. With `23/10`, the original 52-row trial has relative slack 0.139. I recommend against starting contractions for either trial yet; see the last section.

## 1. The factorization and the rank argument (L)

| Statement | Name |
|---|---|
| `4P₂ = v₁v₁ᵀ + v₂v₂ᵀ` form of your factorization, on all 81 index pairs, decided by the kernel | `RankSplit.factor_int` |
| `Σ_r (Σ_a e_a C(x)_{ar})² = (25T + 16s)\|e\|² + 36 Σ_m ℓ_m(x,e)²` for all `x ∈ ℝ⁹`, `e ∈ ℝ⁸` | `RankSplit.factor` |
| for three colours, two orthonormal vectors on which all six functionals vanish | `RankSplit.exists_pair` |
| the partition of the charge index into ranks 6, 2, 6, 2 | `RankPartition.Q_sq`, `Q_sum` |
| transverse square sums 486, 50, 438, 2 and axis-8 sums 0, 32, 96, 128, over `112²` | `Y_split` |
| the cap `< 103/100`, from the first ninth-axis moment only | `SharpHardy.cap2_lt`, `mean_aff` |
| **`ColumnBound (23/10)`** | **`SharpHardy.column_bound`** |
| `23 literalA < 10 literalMass` gives a nonzero kernel vector (inequality open) | `SharpFixed52.kernel_of_literal_margin` |

**Examination.** I found no error. One simplification: on the eight labels of the middle group each colour contributes two linear functionals, so three colours give six conditions on `ℝ⁸`, and a common kernel of dimension two exists by dimension count alone. No positive semidefinite matrix, image rank or choice of eigenvectors is needed. The partition depends on `X`, which is allowed because it is used pointwise, before any integration.

## 2. The five-family identity (L)

| Statement | Name |
|---|---|
| parity splitting of the weighted charge energy, abstract Clifford data | `ParitySplit.charge_parity` |
| `Re⟨p, B_e p⟩ = 0`, so `t` vanishes pointwise for a scalar profile | `ScalarBlock.rp_Bt_self` |
| `ν` is exchanged for mass with the profile factor `s F ΔF + 2F X·∇F` | `ScalarBlock.div_e`, `block` |
| radial powers: `s^{k+h} τ + (4kh + 2k d_j + 2h d_i) s^{k+h−1} M`, and `β` unchanged | `RadialGram.gT_rad`, `gB_rad` |
| **the identity for the literal native charge, any `AlgebraData N`** | **`NativeFive.native_five_family`** |
| **energy and mass of the literal degree-14 trial, 11 sections, any seed** | **`ReducedTrial.reduced_energy`, `reduced_mass`** |
| 41 rows, 58 terms, 193 records, 1,035 coefficients; every pair used is on your list | `ReducedSource.scope_*` |
| conditional on the 193 source identities: energy `= N·Aloc`, mass `= N·Mloc`; ratio form | `reduced_energy_frozen`, `reduced_mass_frozen`, `reduced_ratio` |

**Remarks.**
- *Dilation.* Your trials use a common dilation `x ↦ x/σ`. It is absorbed exactly: the widths are divided by `σ²`, and the coefficient of `s^k P_l` is multiplied by `σ^{14−2k−deg l}` (an overall constant `σ^{14}` is irrelevant). No dilation operator is needed.
- *`t` needs one common profile only within each parity.* Across parities it cancels by `X ↦ −X`.
- *Signs and factors.* `Source` states the factors explicitly (`2N` for `β` and for the two-sided `y`, `v`), as in `native_charge_A`.

**Independent check (N).** `checks/quadrature_check.py` evaluates the Lean integrands as written, on the frozen records, by direct quadrature over singular values and the colour sphere. It uses none of your matrices and no Gaussian moment formula.

| Trial | your ratio | difference |
|---|---:|---:|
| degree 14 | 0.4326728314790 | −2.5·10⁻¹¹ |
| degree 16 | 0.4313572774633 | −8.4·10⁻¹⁰ |

**Still open for the reduced trial**
1. `Source`: the 193 polynomial identities for the literal seed.
2. `23 Aloc < 10 Mloc` in Lean. Your exact evaluation is C.
3. The normalized trial as a Haar-fixed vector of the charge domain, with the weighted graph identity. The archived proofs are for the 52-row trial by name. The trial is a Schwartz function here, and the lemmas `closed_graph_iff_hilbert_pairing` and `native_component_weak_output` are generic, so I expect no new mathematics.

Only the degree-14 trial is bound. The degree-16 trial needs new data and `Source` pairs, not new proofs.

## 3. Native cost against FIXED52

`checks/cost_scope.py`, from the frozen files (C), unless marked.

| | FIXED52 | reduced, degree 14 |
|---|---:|---:|
| fermion cores (`S` powers 1–6, `Φ` and `H₃` powers 2, 4, 5) | 12 | **the same 12** |
| highest section degree | 8 | 8 |
| expensive fixtures: mass, `y`, `v`, `τ`, `β` | 4, 4, 6, 3, 4 | 4, 4, 6, 3, 4 |
| expensive fixtures: `ν`, `t` | 4, 6 | none |
| vector-sector chains (27 derivatives of each core) | needed | needed, for `τ` and `β` |
| operator applications, counting model (H) | 7,476 | 5,532 |
| relative slack with `23/10` | 0.1387 | 0.0049 |

- **Dropping five sections saves no contraction.** Sections are scalar combinations of cores, and the 41 rows still use all of them. The number of retained records or coefficients does not measure cost.
- **Dropping `t` and `ν` saves about a quarter in the model.** `ν` uses the derivative vectors that `τ` and `β` need anyway. `t` has its own operator applications.
- **Absolute scale (H).** The measured pilot is about 1,500 s of kernel time for one mass entry at one fixture, modulo one prime (L). The earlier extrapolation of 10²–10³ kernel-hours for all families therefore also describes the reduced certificate, up to that quarter.
- **Precision is not the bottleneck.** The smaller slack costs about five more bits.
- **The reduced trial adds work:** the domain and graph binding above, and a new scalar moment table of higher degree.

**Can radial powers replace high-degree cores? No, within this family (N).** `checks/degree_scan.py` uses your matrix builder at your widths and optimizes all coefficients.

| sections of degree at most | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|
| lowest ratio, total degree 16 | 4.524 | 1.379 | 0.840 | 0.4308 |

The threshold is 0.4348. This is a diagnostic at fixed widths and fixed section polynomials, not a bound on other trials.

## 4. Failed approaches, preserved

- `simpa` with the literal rank vectors looped, and once made Lean panic. Explicit `exact … .trans` steps replace it.
- At `N = 2` the unifier unfolded the `2²⁴` fermion dimension when the charge expression was written out. The energy is therefore a named quantity at symbolic `N`.
- Importing the archived growth lemmas pulled in 33 request-value modules (about 40 s each) and a 10 GB moment table. The seven growth lemmas are copied, with their source named.

## Evidence

`LOCAL_RECEIPT_2026_12_29.json` records the strict compile, `leanchecker`, the axioms (`propext`, `Classical.choice`, `Quot.sound`) and 18 rejected altered statements. The replay reused compiled donors, so it is not a clean build. The source closure is complete for `SharpHardy` (524 modules outside Mathlib) and `ReducedSource` (88). `SharpFixed52` depends on two archived modules without source in the checkout, through the qualified literal-trial chain; nothing else here uses it.

## Not claimed

No qualification. No zero mode. No source identity evaluated. No Lean proof of either ratio inequality. No measurement of the reduced certificate: the cost comparison rests on counts, an operator-count model and the earlier pilots.

## Recommendation

1. **Use the original trial as the target for now**, with `kernel_of_literal_margin` and `23 literalA < 10 literalMass`. It has 29 times the slack, and its domain, invariance and graph identity are already archived. Keep the five-family identity as a tool: it applies to any trial with one profile per parity.
2. **Do not start the expensive contractions for either trial.** The obstruction is the degree-8 cores with 27 derivatives, and neither certificate avoids it.
3. **Next assignment, if you agree:** the records that need no expensive fixture. These are 71 of the 193, and the cheap fixtures have cyclic dimension at most 25, against 151 at `(1,2,3)`. Proving a first group of them for the literal seed would test the whole chain from the Lean seed to a source identity at small cost, and it serves both trials.
