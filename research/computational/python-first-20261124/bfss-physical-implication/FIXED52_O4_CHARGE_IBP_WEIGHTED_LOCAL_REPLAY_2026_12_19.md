# FIXED52 O4 (weighted): charge integration by parts with a weight, local Lean replay

Date: 2026-12-19 (Pacific). Evidence label: **L** (local strict elaboration and `leanchecker` replay). Not CI-qualified.

## Result

Module: [`local-exact/BFSSFixed52ChargeIBPWeighted.lean`](local-exact/BFSSFixed52ChargeIBPWeighted.lean) (blob `114a5711217167f2e9b16e98fd58007909fa66c7`). It imports the [unit-weight module](FIXED52_O4_CHARGE_IBP_LOCAL_REPLAY_2026_12_19.md).

The setting and the four Clifford relations are the same as for `charge_ibp`. In addition there is a real weight `W` of temperate growth; for example `W x = ‖x‖²` (Mathlib `hasTemperateGrowth_norm_sq`), the weight of `literalA` after BT's split. Write `A_de = Σ_α (T α d)† T α e` and `G_d = Σ_α (T α d)† B α ψ`. Then `charge_ibp_weighted` states:

```
(1/16) Σ_α ∫ W ‖Q α ψ‖²
  = ∫ W (½ Σ_d ‖∂_d ψ‖² + u ‖ψ‖² + Re⟪ψ, (Z/√2) ψ⟫)
    + ½ Σ_d ∫ ∂_d W · Re⟪ψ, ∂_d ψ⟫
    − (1/32) Σ_{d,e} ∫ ∂_d W · Re⟪ψ, A_de ∂_e ψ⟫
    − (1/(16√2)) Σ_d ∫ ∂_d W · Re(i ⟪ψ, G_d⟫)
```

**Agreement with the audit (§3).** The relation `A_dd = 16` follows from `hT`. So the `d = e` part of the second correction equals the first correction and cancels it. What remains are exactly the audit's corrections:

* `−(1/32) Σ_{d≠e} ∂_d W Re⟨ψ, A_de ∂_e ψ⟩`;
* `−Re[i/(16√2) Σ_d ∂_d W ⟨ψ, C_d ψ⟩]`, with `C_d ψ = G_d`.

For `W = 1` the result reduces to `charge_ibp`.

**Ingredients.**

* `wibp`: weighted integration by parts, `∫ W⟪∂_d ψ, g⟫ = −∫ ∂_d W ⟪ψ, g⟫ − ∫ W⟪ψ, ∂_d g⟫`.
* `kinetic_w`: the weighted kinetic identity. It uses Hessian symmetry (`hess`).
* `cross_w`: the weighted mixed term. It satisfies `J − J̄ = −Σ_d ∫ ∂_d W ⟪ψ, G_d⟫ − 16 i ∫ W ⟪ψ, Zψ⟫`.

The weight acts through the temperate operator field `W(x)·1`, so the Schwartz machinery of the unit-weight module applies unchanged. Root axioms are only `propext`, `Classical.choice` and `Quot.sound`.

## Status of O4

The analytic content of O4, for weight 1 and for weight `‖x‖²`, is now **L** for abstract data satisfying the four relations. Still open:

* the native binding of the charge (O3);
* the four relations for the native data;
* Schwartz regularity of the native trial;
* the expansion of these integrands into the frozen H and aux records.

The frozen aux records use the audit's conventions: `β = −½ Re⟨B2 P, ∂P⟩`, `t`, and `v = Re⟨P, CV P⟩/√2`. Matching them to `A_de` and `G_d` for `W = s` is part of that expansion.

## Replay

`research/maintenance/tools/local_lean_strict.sh research/computational/python-first-20261124/bfss-physical-implication/local-exact OUT BFSSFixed52ChargeIBP BFSSFixed52ChargeIBPWeighted`: Lean exit 0, `leanchecker` exit 0, 30 s, olean SHA-256 `49c72fd0255e4c772a890747d5f4762dca4ea7e99c8e96eb812fbcf177916ebb`. Receipt: [fixed52_charge_ibp_weighted_receipt_2026_12_19.json](fixed52_charge_ibp_weighted_receipt_2026_12_19.json). Logs: [fixed52_charge_ibp_weighted_logs_2026_12_19](fixed52_charge_ibp_weighted_logs_2026_12_19/).
