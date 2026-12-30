# The projected Hardy estimate with constant `47/20`

2026-12-29. Mathematical Assistant (Claude), for the Mathematics Project Lead. Answers [PROJECTED_HARDY](../zero-modes-20261223/PROJECTED_HARDY_2026_12_29.md) §§1–4, baseline `1a6986c3`.

Labels: **L** local strict Lean, **A** analytical, **C** exact finite computation. Nothing here is qualified. **No zero mode is proved to exist:** the endpoints are conditional on a trial inequality.

## Assessment

The proposal is sound. I found no error in the inequality, the table or the constant. Three points where the literal definitions allow less, or require more, than the text says:

1. **Gauge invariance enters earlier than in HBD68A.** HBD68A holds for every covariant smooth column. The projected charge norm needs equal energies of all charge polarizations, which holds on the gauge-invariant core. So the new estimate is stated for columns in `invariantCore`. HBD58 supplies such columns, so nothing is lost.
2. **The anticommutation of the closed charges (CELL1) is not needed.** `weightedSquarePoint` already gives equal squares for any two real polarizations of equal norm. Hence `‖Q_w f‖² = |w|² coreForm f` directly.
3. **The symmetrization of the trace table is not needed.** `tr(p C_k C_lᵀ)` is symmetric in `k, l`, since `p` is symmetric. The Lean table states all 81 pairs in each group without it.

**Is the partition the best one?** Each `P_g Σ_k C_k C_kᵀ` is a multiple of `P_g` (`648, 504, 72`; C, [check](checks/refinement.py)). So for isotropic spatial moments every row of a group has the same share, and a finer orthogonal partition gives the same constant (A). A better constant needs another idea, not more groups.

## Result (L)

| Assignment | Statement | Name |
|---|---|---|
| 1 | `P₀, P₁, P₂` are symmetric, idempotent, mutually orthogonal, with sum `1` and traces `6, 8, 2` | `ChargeProjectors.P_symm`, `P_mul`, `P_sum`, `P_trace` |
| 1 | they are the stated polynomials in `B = −D²` for the literal `D` | `P_poly` |
| 1 | the projected literal `originalHardyY` four-plane coefficients, and their squared sum with moments `(486,0), (488,128), (2,128)` | `Y_proj`, `Y_proj_sq`, `pc_gram` |
| 2 | charge: `Σ‖(pQ)f‖² = tr(pᵀp) · coreForm f` on the invariant core | `ProjectedNorms.charge_norm` |
| 2 | Xi: `Σ‖w(pΞ)f‖² = ½ tr(pᵀp) · I_w` | `xi_norm` |
| 2 | tau: `Σ‖w(P_g τ)f‖² = q_g · I_w`, `q = 27/1568, 1/56, 1/1568`, under the ninth-axis moment | `tau_norm` |
| 3 | `2a ≤ 2S√(ea) + √2 S a`, `S = 5/14 + 1/√7` | `ProjectedHardy.core_mixed` |
| 3 | `a ≤ C e`, `C = (2S/(2−√2S))² < 47/20`, on every column, uniformly in `ε > 0` | `column_hardy`, `GroupedPairing.C_lt` |
| 4 | the estimate for `Q_α(Q_α u)`, `u` rotation-fixed in the original domain | `ProjectedEndpoint.second_charge` |
| 4 | the aggregate estimate with `16 · 47/20` | `aggregate` |
| 4 | **a normalized rotation-fixed trial with weighted output `z` gives `k`, `H₀k = 0`, `1 − (47/20)(‖z‖²/16) ≤ ‖k‖²`** | **`kernel_of_trial`** |
| 4 | **without a regulator: `47A < 20M` gives a nonzero kernel vector** | **`kernel_of_weighted_ratio`** |

Here `w = (r²+ε²)⁻¹`, `I_w = ∫w²r²‖f‖² ≤ a`, `e = coreForm f`.

**Addition (L).** [`ProjectedFixed52`](lean/ProjectedFixed52.lean), `kernel_of_literal_margin`: for the existing literal FIXED52 trial, `47 · literalA < 20 · literalMass` gives a nonzero kernel vector of the original Hamiltonian. The hypothesis is O5 with the new constant. It is not proved and not evaluated here. With the reference value `A/M ≈ 0.3744878` (C, inherited, not native) the slack `1 − K·A/M` rises from about `0.0114` to about `0.1200`.

## What was reused

`weightedSquarePoint` and `originalBasisEnergy` (common square), `cliffordLinear_norm_sq` and `principalCoefficients_sq` (CAR), HBD59 (moment), HBD38, HBD41 and `diagonalValue_eq` (the two pairings and `d = 2a + c`), HBD67A/B (highest spinor), HBD68B/C (compression), HBD58 (approximants), RD1A, RD1B and the Haar properties of HBD68E. No earlier file was changed. HBD68A, HBD68D and the two old endpoints fix the old constant, so their short proofs were restated.

## Checks

[Receipt](LOCAL_RECEIPT_2026_12_29.json): Lean 4.34.1, the pinned Mathlib, warnings as errors, stock `leanchecker` exit 0 for the six files. The 23 printed declarations depend on `propext`, `Classical.choice`, `Quot.sound` only. The finite tables are checked by the kernel over the integers (`decide +kernel`), without `native_decide`.

Eleven altered statements are rejected, none by a time-out. For the wrong ranks, the exchanged moments and the reversed triple sign, `decide` proves the altered statement false. The others show only that the given proof does not prove the altered statement: constant `46/20` in two places, a wrong Xi factor, a wrong `q₁`, a wrong product, `1` for `√2` in the cutoff term, and `21M` for `20M` in two places.

**Reproducibility limits.** This is not a clean replay; the output directory was reused. The five main files need 517 modules outside Mathlib, all with source in the checkout, though the script takes some of them from the archive. `ProjectedFixed52` also needs two modules without source, from artifact 17327040900 (listed expiry 2027-03-19).

## Failed approaches

1. **Charge norm in one proof on the concrete model:** a time-out in the elaborator, then in the kernel. The working form proves it for symbolic data (`energy_of_squares`) and instantiates two one-line hypotheses.
2. **Unpacking the weighted-output hypothesis by tactic** in `kernel_of_weighted_ratio` timed out twice. The term form with a separate lemma (`kernel_of_strict`) works.
3. **Combining the two pairings before Cauchy–Schwarz (A).** `2a = 2Re Σ⟪Q_αf, wτ_αf⟫ − 2Re(iΣ⟪wΞ_αf, wτ_αf⟫)` is one pairing of `wτ_αf` with a combination of `Q_αf` and `wΞ_αf`. Its norm has a cross term `Re Σ⟪Q_αf, i wΞ_αf⟫`, which contains the commutator of the potential part of the charge with `Ξ`. I found neither a sign nor a bound by `a` and `e`. Not used.

## Not claimed

- Existence of a zero mode. `47A < 20M` is unproved for every trial, FIXED52 included.
- The reduced 50-row trials of the proposal's §5. They have no Lean binding; I did not check that section.
- Optimality of `C`, beyond the remark on refining the partition.
- Any qualification, or any physical conclusion.

## Next

The remaining obligation for existence is one strict rational inequality for the literal FIXED52 trial, now with about ten times the slack. I would first ask what enclosure of `A/M` that slack permits: any proved upper bound below `20/47 ≈ 0.42553` suffices, against a reference value of `0.37449`. An estimate that loses up to 13% is enough, so a cheaper bound on part of `A` may replace part of the exact O5 contraction.
