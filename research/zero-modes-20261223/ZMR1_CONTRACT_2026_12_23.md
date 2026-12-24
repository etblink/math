# ZMR1 candidate contract (2026-12-23)

**Status: GREEN**, run 51471375077 ([record](ZMR1_GREEN_2026_12_23.md)). Prepared after CELL1 was GREEN and assessed ([record](../colour-cell-20261223/CELL1_GREEN_2026_12_23.md)).
One job; no artifacts consumed. Sentinel `BFSS_ZMR1_STRICT_PASS`, four `MODULE … PASS` lines.

Notation: `Q_α` is the original `AlgebraData.charge α` on `SmoothCore N`; `J_ij = x_i·p_j − x_j·p_i − (i/4) θγ^iγ^jθ`; `Λ_α = Σ_m x_m (M^m θ)_α` with
`M^m = (1/16)(δ_mi γ^j − δ_mj γ^i) + (1/56) γ^{ijm}`. All statements hold for **every N, every algebra datum and every `i ≠ j`**, with no gauge condition.

| Module | Root | Statement |
|---|---|---|
| `CoreRotation` | `rotation_eq_charge_anticommutators` | `J_ij f = Σ_α (Q_α Λ_α f + Λ_α Q_α f)` |
| | `rotation_charge_commutator` | `J_ij Q_α f = Q_α J_ij f + (i/2) Σ_β (γ^iγ^j)_{αβ} Q_β f`, quadratic potential term included |
| | `rotation_multiplier_commutator` | the same for `Λ_α`, with the same coefficients |
| | `charge_eq`, `core_relations` | binding of the original charge, positions, momenta and Majoranas |
| `RotationAlgebra` | three roots | the same identities in any complex algebra with the canonical relations and arbitrary structure constants |
| `RotationMultiplier` | six roots | the published form of `M^m`, and the trace and contraction facts |
| `CutoffIdentity` | `cutoff_identity` | for symmetric operators with these relations and a commuting squared cut-off `X`: `⟨XJf, Jf⟩ = Σ⟨[Q_α, X]Jf, Λ_α f⟩ + 2 Re Σ⟨Q_α f, Λ_α XJf⟩` |

`CutoffIdentity` goes slightly beyond the gate RWE proposed. It is abstract, takes seconds, and settles the cancellation on which the
estimate rests.

**Reused:** `GammaWords` (upstream), the core calculus L6G4A (canonical commutators) and L6G3 (anticommutators on the core).

**Limits.** Core algebra only. No norm bound, closed operator, zero mode, group action, invariance, sector, spectrum or existence statement.

**Local evidence (L).** All modes passed with the exact [qualifier](qualify_zmr1.py), donors built from source, stock `leanchecker` replay,
standard axioms only: [receipt](zmr1_local_receipt.json). Workflow:
[`bfss-zmr1-core-rotation-strict.yml`](../../.github/workflows/bfss-zmr1-core-rotation-strict.yml), dispatch-only, main-only.
