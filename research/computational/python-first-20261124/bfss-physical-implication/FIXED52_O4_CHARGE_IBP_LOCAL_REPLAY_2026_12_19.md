# FIXED52 O4 (unit weight): charge integration-by-parts identity, local Lean replay

Date: 2026-12-19 (Pacific). Evidence label: **L** (local strict elaboration and `leanchecker` replay). Not CI-qualified. The module imports Mathlib only.

## Result

Module: [`local-exact/BFSSFixed52ChargeIBP.lean`](local-exact/BFSSFixed52ChargeIBP.lean) (blob `2313e73862510660aa6e81849b8b04dc15551f78`).

**Setting.** `E = EuclideanSpace ℝ ι` (any finite `ι`) and `V` is a complex Hilbert space. The trial `ψ : 𝓢(E, V)` is a Schwartz function. The `T α d : V →L[ℂ] V` are constant operators, and the `B α : E → (V →L[ℂ] V)` are operator fields of temperate growth. Set

  `Q α ψ = (−i/√2) Σ_d T α d ∂_d ψ + B α ψ`.

**Hypotheses.** These are the Clifford relations of the [final analytical audit](local-exact/FINAL_ANALYTICAL_AUDIT.md) §3, with `A_de = Σ_α (T α d)† T α e`:

| | Relation |
|---|---|
| `hT` | `A_de + A_ed = 32 δ_de` |
| `hBB` | `Σ_α (B α x)† B α x = 16 u(x)` |
| `hskew` | `Σ_α (B α x)† T α d = −Σ_α (T α d)† B α x` |
| `hdiv` | `Σ_d Σ_α (T α d)† ∂_d B α x = 16 i Z(x)` |

**`charge_ibp`.**

  `(1/16) Σ_α ∫ ‖Q α ψ‖² = ∫ (½ Σ_d ‖∂_d ψ‖² + u ‖ψ‖² + Re⟪ψ, (Z/√2) ψ⟫)`.

This is the audit's `H` integrand: gradient, potential `u` and Yukawa `Y = Z/√2`. The proof has three parts:

* `kinetic`: two integrations by parts and the symmetry of second derivatives give `Σ_{d,e} ∫⟪∂_d ψ, A_de ∂_e ψ⟫ = 16 Σ_d ∫‖∂_d ψ‖²`. The antisymmetric part of `A` drops ("the Hessian cancels").
* `potential`: a pointwise identity from `hBB`.
* `cross`: the mixed term `J = Σ ∫⟪T ∂ψ, Bψ⟫` satisfies `J − J̄ = −16 i ∫⟪ψ, Zψ⟫`. It uses one integration by parts together with `hskew` and `hdiv`, which makes it a divergence.

Integrability of `u‖ψ‖²` and `⟪ψ, Zψ⟫` is derived inside the proof. No growth assumption on `u` or `Z` is needed. Root axioms are only `propext`, `Classical.choice` and `Quot.sound`.

## What this does and does not establish

* **Established (L):** the analytic content of O4 for weight 1, abstractly, for any data satisfying the four relations. The audit's derivation of this formula was **A** before; it is now a Lean theorem modulo those relations.
* **Not established:**
  * The native binding (O3). The native `ordinaryChargeField` must be shown to be `Q` with `T_{α,(i,A)} = Σ_b γ^i_{αb} t_b^A` and the native potential operator as `B`.
  * The four relations for the native data. The abstract Clifford audit `872b58b7` is **C**. `hT` follows from `{t_b^A, t_c^B} = 2δδ` and `tr(γ^iᵀγ^j) = 16 δ^{ij}`.
  * That the native trial is a Schwartz function. The audit (§2) argues this analytically. Native regularity results (BN) give weaker statements.
  * The weighted version (`W = r² + δ²`) for `literalA`, with its correction terms.
  * The H-family expansion (O2 for H) into the frozen `y`, `τ`, `ν`, `βA` and mass-shift records.

## Replay

`research/maintenance/tools/local_lean_strict.sh research/computational/python-first-20261124/bfss-physical-implication/local-exact OUT BFSSFixed52ChargeIBP`: Lean exit 0, `leanchecker` exit 0, 33 s, olean SHA-256 `b5bdf581bc818eaf9cac9fafe78462ea041642ad45efca009c11b26260853dfb`. Receipt: [fixed52_charge_ibp_receipt_2026_12_19.json](fixed52_charge_ibp_receipt_2026_12_19.json). Logs: [fixed52_charge_ibp_logs_2026_12_19](fixed52_charge_ibp_logs_2026_12_19/).
