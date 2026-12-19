# FIXED52 O9 step 1 — inverse paired precision matrix as rational functions of t (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**. It is not CI-qualified.

[`BFSSFixed52PairInverse`](local-exact/BFSSFixed52PairInverse.lean) (source blob recorded in the [receipt](fixed52_pair_inverse_receipt_2026_12_19.json)) works with:

- unit vectors u and v, with t = u·v;
- K = γI − h uuᵀ − k vvᵀ;
- Δ = (γ−h)(γ−k) − hk t².

It proves:

| Root | Statement |
|---|---|
| `pm_det`, `pm_trace`, `pm_e2` | det K = γΔ, tr K = 3γ − h − k, e₂ K = γ(2γ − h − k) + Δ |
| `inv_trace`, `inv_e2`, `inv_det` | For any invertible real 3 × 3 matrix A: tr A⁻¹ = e₂ A / det A, e₂ A⁻¹ = tr A / det A, det A⁻¹ = (det A)⁻¹ |
| `inv_u`, `inv_v` | K⁻¹u = Δ⁻¹((γ−k)u + kt v) and K⁻¹v = Δ⁻¹((γ−h)v + ht u) |
| `uu1`, `vv1`, `uv1` | uᵀK⁻¹u = (γ−k + kt²)/Δ, vᵀK⁻¹v = (γ−h + ht²)/Δ, uᵀK⁻¹v = γt/Δ |
| `uu2`, `vv2`, `uv2` | uᵀK⁻²u = ((γ−k)² + k(2γ−k)t²)/Δ², vᵀK⁻²v likewise with h, vᵀK⁻²u = ((γ² − hk)t + hk t³)/Δ² |
| `axis_unit`, `axis_dot` | For the sphere axes: the vectors are unit and `dot n m = n·m`. `pairMatrix_eq` (by `rfl`) identifies the paired precision matrix with K. |

There are 15 roots, all on `propext`, `Classical.choice` and `Quot.sound`. Strict elaboration and `leanchecker` replay passed. [Logs](fixed52_pair_inverse_logs_2026_12_19/).

Before proving them, I checked the identities numerically on 200 random cases (largest residual 7.5 × 10⁻¹³). That check is only a sanity test, not evidence.

**Role.** These are exactly the formulas in the audit's `orientation` function, now proved. Together with the [verified moment table](FIXED52_W2_MOMENT_TABLE_LOCAL_REPLAY_2026_12_19.md), every matrix moment at K(z)⁻¹, contracted with I, n or m, becomes a polynomial in t divided by powers of γ and Δ. The factor det K^{−9/2} = (γΔ)^{−9/2} is exactly the integrand family that `sphere_rational_replay` integrates to `rationalOrientation`.

**Next (O9 step 2).** A kernel-checked sum, Σ coefficient × `rationalOrientation`, for each width pair, plus integrability and linearity of the z-integral.
