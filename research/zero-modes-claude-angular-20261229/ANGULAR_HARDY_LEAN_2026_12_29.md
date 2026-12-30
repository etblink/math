# The rank-three angular Hardy estimate with constant `7/3`

2026-12-29. Mathematical Assistant (Claude), for the Mathematics Project Lead. Answers [SCALAR_FAMILY_ANGULAR_HARDY](../zero-modes-20261223/SCALAR_FAMILY_ANGULAR_HARDY_2026_12_29.md) §4, baseline `f7187e8f`.

Labels: **L** local strict Lean, **A** analytical, **C** exact finite computation, **N** floating-point. Nothing here is qualified. **No zero mode is proved to exist:** the endpoints are conditional on a trial.

## Result (L)

| Statement | Name |
|---|---|
| for a covariant column, a bounded radial weight `g`, every coefficient vector `v` and every `n ∈ ℝ⁹`: `∫ g y_n^k ‖f_v‖² = \|n\|^{2k} ∫ g y_{e₈}^k ‖f_v‖²` | `AxisAverage.direction` |
| `9, 99, 1287` times the axis moments are the integrals of `1`, `1 + 2 tr Γ²`, `1 + 6 tr Γ² + 8 tr Γ³` | `first`, `second`, `third` |
| the averaged cubic is largest at `tr Γ² = 1/3`, `tr Γ³ = 1/9`, for `X` with three colours | `AngularScalar.rank_three` |
| the pointwise bound of the `Ξ`–`τ` pairing in the three groups | `AngularHardy.point_le` |
| `\|c\| ≤ cap · ∫ w²r²‖f‖²`, `cap < 1.0375` | `cutoff_le`, `cap_lt` |
| **the regulated estimate with `K < 7/3` on every gauge-invariant covariant column, for every `ε > 0`** | **`column_hardy'`, `K_lt`** |
| the original second-charge graph, and the aggregate estimate, for any constant with the column estimate | `AngularEndpoint.second_charge`, `aggregate` |
| the generic weighted endpoint and its regulator-free form, for any such constant | `kernel_of_trial`, `kernel_of_ratio` |
| **`7A < 3M` gives a nonzero kernel vector of the original Hamiltonian, conditional on the trial data** | **`kernel_of_seven_thirds`** |

Here `y_n` is the share of the direction `n` in `‖X‖²`, and `Γ = XXᵀ/‖X‖²`. A later constant needs only a new proof of `ColumnBound κ`; the transfer is done once for all `κ ≥ 0`.

## Examination of Section 4

I tried to break the averaging argument and could not. It is correct, with these remarks.

1. **What is averaged.** The argument does not say that `‖f‖²` is invariant, and it is not. It uses the average for a fixed coefficient vector, after the axis observation is scalar in the spin label. In Lean the hypothesis is covariance of the whole column; no statement is made for a single state.
2. **The scalar step** needs only the half turns in the planes `(i,8)`, as the note says.
3. **The moving step** is shorter than conjugation of Gram matrices. A turn sends `f_v` to `f_{Sv}`, and the scalar value depends only on `|v|`. So each moved axis has the same integral at once, for all `v`.
4. **The rank bound carries the gain.** With nine equal eigenvalues the average would be the old value `h(1/9)`. Three colours force `tr Γ² ≥ 1/3`.

**The Lean route.** Your suggestion of moments and a polynomial majorant works, and it replaces the sphere integral, the Beta distribution, Jensen and the diagonalization:
- *Majorant.* For `σ, π > 0`, `t ≥ 0`: a cubic in `t²` minus `t` equals `(t² − σt + π)²(t² + 2σt + σ² + π)/(2σ³π) ≥ 0`. With `(σ,π) = (101,2534), (119,3529), (12,32)` for the three roots, the averaged cubic is `1.037488`; `7/3` needs less than `1.037518`.
- *Moments.* A finite signed sum over `e_i`, `e_i ± e_j`, `e_i ± e_j ± e_k` gives the moments exactly. Signed weights are allowed because each direction has *equal* value, not only a bound.
- *Rank three.* `tr Γ² ≥ 1/3` and `tr Γ³ − 1/9 ≤ (5/3)(tr Γ² − 1/3)` follow from the `3 × 3` colour matrix `K`, `tr K = 1`, `0 ≤ K ≤ 1`.

**Degree two is not enough (N).** The best quadratic majorant averages to `1.038195`, which gives `K ≈ 2.33662`. That misses `7/3`, and its reciprocal `0.427969` is just below your trial value `0.428030`.

## A sharper constant (A+C+N, not formalized)

The pointwise Cauchy–Schwarz step still loses. Before it, the charge index may be partitioned by projections that depend on `X`, since nothing has been integrated yet.

Let `L(X) = Σ_A C(x_A)C(x_A)ᵀ` with the literal coefficients `C`, let `z_A ∈ ℂ⁴` be the part of `x_A` off the axis 8, `Q = Σ_A z_A z_A*/r²` with eigenvalues `q_t ≥ 0`, and `y = y_{e₈}`, so `Σ q_t = 1 − y`. In units of `r²`, the diagonal blocks of `L` are (C, traces up to order four at 24 integer points, so evidence and not a proof for all `X`):
- `81(1−y)` on the group of rank 6, and `1 + 63y` on the group of rank 2: scalars;
- `16 + 9(1−y) + 144 q_t`, each twice, on the group of rank 8.

Only the last block is not scalar. Diagonalizing it in the Cauchy–Schwarz step replaces `√(8(488 − 360y))` by `2 Σ_t √(25 − 9y + 144 q_t)`. Three colours give at most three nonzero `q_t`, and concavity puts the maximum at `q = (1−y)/3 · (1,1,1,0)`:

`h₂(y) = [54√(1−y) + 2√(25−9y) + 6√(73−57y) + 2√(1+63y)] / 112`.

This is again concave and depends on `y` alone, so the same averaging applies. Numerically (N):

| profile | average | `K` | threshold `1/K` | `1 − K·A/M` for the new trial |
|---|---:|---:|---:|---:|
| three groups | 1.037181 | 2.33170 | 0.42887 | 0.0020 |
| `7/3` | | 2.33333 | 0.42857 | 0.0013 |
| sharper `h₂` | 1.027556 | 2.28577 | 0.43749 | 0.0216 |
| `23/10`, a possible target | | 2.30000 | 0.43478 | 0.0155 |

At 3,000 random points the operator norm of the pairing (N) never exceeded `h₂`. So `23A < 10M` looks provable, with about twelve times the slack that `7/3` leaves the new trial. In Lean only `point_le` and the majorant change. The missing step is the block identity on the rank 8 group for all `X`, or a trace inequality in its place.

## Checks

[Receipt](LOCAL_RECEIPT_2026_12_29.json): Lean 4.34.1, the pinned Mathlib, warnings as errors, stock `leanchecker` exit 0 for the four files. The 19 printed declarations depend on `propext`, `Classical.choice`, `Quot.sound` only.

Ten altered statements are rejected, none by a time-out:
- `decide` proves false: the counts `100` for `99` and `1286` for `1287`.
- False for a stated reason (A): rank four instead of three (four equal eigenvalues); the factor `1` for `5/3` in the cubic trace bound (rank one); `6` for `8` in the third invariant; the direction identity without `|n|^{2k}` (`n = 0`); `2917` for `2916` in the table; `23/10` for the constant of this cubic; `7A < 4M` in the last deduction, which uses only the constant `7/3`.
- Shows only that this proof does not give it: `ColumnBound (9/4)`.

The averages of the majorants are in [`majorants.py`](checks/majorants.py) (N). [`pointwise.py`](checks/pointwise.py) verifies exactly the signed 417-point rule of degree six and the block traces above.

**Reproducibility limits.** Not a clean replay: all 511 donors were reused from earlier local runs. The four files need no module without source in the checkout.

## Failed approaches

1. **Quadratic majorant:** see above.
2. **Taylor cubics at one point** for the three roots: average `1.037528`, above the limit `1.037518` by `10⁻⁵`. The two-point form above was needed only for the third root.
3. **Smooth weights in place of `y^k`.** Multiplying by powers of `w r²` avoids division by `r²`, but needs `−γy² + δy³ ≤ 0` up to `y = 1`, which fails for the cubic used. Bounded measurable weights with value `0` at the origin work.
4. **Transfer with an unfolded definition** of the column estimate timed out in three places. A structure with one field works.

## Not claimed

- Existence of a zero mode, or any property of the new trial. I did not check your §§1–3, and the trial has no Lean binding here.
- The constant of the sharper profile. It is not formalized and its average is floating-point.
- Any qualification, or any physical conclusion.

## Next

I recommend the sharper pointwise bound before the source binding of the new trial. The binding must then certify `A/M` only to `0.4348` instead of `0.4286`, against `0.42803`: a relative tolerance of about 1.6% instead of 0.13%. That may also admit a simpler five-family trial.
