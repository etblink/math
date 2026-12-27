# Assessment of the independent reuse investigation, odd `ℓ`

Mathematics Project Lead, 2026-12-26. Subject: [handoff](odd_ell_handoff.md) and [checks](odd_ell_checks.py), forwarded by the owner. **Their suggestions were treated as proposals and tested in Lean or on paper.** Result of the D3/D7 work: [record](../ODD_BOUND_2026_12_26.md) (**L**).

| Suggestion | Verdict | Evidence |
|---|---|---|
| D3, colour phase by pairwise vacuum cancellation, then irreducibility | **Correct, adopted.** The central contribution of the handoff | L: `HalfTurnPhase.phase`, `GaugeHalfTurn.gauge_half` |
| D3, plane order (8,7), factor 4096 | **Correct** | L: `OddAverage.pairs_sum`, `half_power`, `turned` |
| D3, binding through `FullRotations.all_planes` and `K_quad` | **Correct but not needed.** The generator on core functions is already explicit in `CoreEstimate.rotation_apply` | L: `CoreGenerator.gen_eq` |
| D3, exponentials on the generated module for the averages | **Not needed.** The `π` turn is an ordinary differential equation at each point; the five planes and the stability of the kernel need one integration by parts | L: `half_flow`, `skew_average` |
| D3, extension by `generated_eq` | **Correct, adopted** | L: `odd_module` |
| D7, transport only the inequality, do not rebuild the projection in other directions | **Correct, adopted** | L: `all_directions` |
| D7, field covariance through HBD4 and the gamma matrices | **Correct in principle, replaced.** Charge covariance (HBD19) and Laplacian covariance leave `V + B` covariant; `V` has degree 4 and `B` degree 1, so each is. No theta conjugation | L: `field_covariance` |
| D7, module stability | **A donor was missing in the handoff:** `ZeroModeInvariance.action_deriv` (ZMI1) already differentiates the original action. The finite-dimensional exponential is useful here, not in D3 | L: `AllDirections.kept` |
| D5, finite partition with one extra cut-off | **Correct on paper; better than my sphere integral, which is withdrawn** | A, next section |
| D6, `d = √2/(64π²)`, `Kη ≤ d/2` | **Correct** | constant: L, `d₀_value`; the rest A |

> **Correction, later on 2026-12-26.** Remark 1 and "First missing lemma" below are **my error**. For a gauge-invariant `f` the gauge action moves only the cut-off, so charge covariance is enough, as the handoff said. D5 and D6 are now proved in Lean: [result](../RESULT_ODD_2026_12_26.md).

**No wrong mathematical claim was found.** Two statements need a remark:

1. *"`core_action_commutes` supplies charge intertwining"* (D5, colour transport). True, but **not enough.** What must be moved is a module of highest-weight functions, so the **rotation generators** must commute with the gauge action, on functions that are not gauge invariant. Rotations are not expressed by charges alone: `rotation_eq_charge_anticommutators` contains the multipliers `Λ`.
2. The files marked as matching the qualifier pins and the upstream tree were **not rechecked** here.

## D5, checked by hand

`p_i` are the raw functions, `m` cones and one outer cell, `χ_i = p_i/√(m+2)`, `χ_* = √(1 − Σχ_i²)`.

- `raw` takes values in `[0,1]` for all arguments, `Σ p_i ≥ 1`, so `Σ p_i² ≥ 1/(m+1)`; and `Σ p_i² ≤ m+1`, so `χ_*² ≥ 1/(m+2)`. The square root is smooth on the whole parameter space and `gradient_bounded` applies.
- **The defect found on 2026-12-26 came from dividing by `total`.** A constant divisor removes it: `p_j` depends on `x` only through `|x|` and `|x·n_j|`, so it is invariant under every colour rotation that maps `n_j` to `±n_j`.
- `coreForm_ims` needs the full partition, `coreForm_nonneg` holds for every core function. So `q(χ_* f)` can be dropped and its gradient stays in the error. The retained cells carry at least `1/((m+1)(m+2))` of `∫|x||f|²`.
- `outer_bound` needs no symmetry and applies unchanged.

With `η = min(1, d/(2(K+1)))` a cone gives `(d − Kη)·½ ≥ d/4` of the moment, `K` the growth constant of the field. Expected result, **not proved in Lean**: `c∫|x||f|² ≤ q(f) + C∫|f|²` with `c = d/(4(m+1)(m+2))`.

**First missing lemma.** For `g` in SU(2) and `f` any core function: `g (J_{ij} f) = J_{ij} (g f)`. Route: the plane actions commute with the gauge action at every point (`pairedOrbitalGauge_commutes` in HBD23, `pairedPlaneFiber_gauge_commutes` in HBD25); differentiate with `action_deriv_zero` for the planes `(i,8)`; brackets for the others, as in `HeavySplit.stable_of_planes`. With it, `odd_bound` for `e_c` gives the cone at every `n_j`.

## The checks

Run unchanged: all pass. They support the pairwise phase on one spin pair, the plane order, the counterexample for a fixed colour axis, and the elementary bounds of the partition. The phase and the action on slices are now proved for the original operators. The cover bounds remain a finite check plus the argument above.

## Failed or abandoned here

- Binding statements directly at the concrete algebra and `Fermion 2`: exhausts memory again and again, even for terms that look equal. What works: state for every `N`, or for an algebra as a variable, and insert the concrete one last.
- A constant (x-independent) witness of odd type: does not exist for `ℓ ≤ 7` ([count](../checks/odd_exists_output.txt)).
