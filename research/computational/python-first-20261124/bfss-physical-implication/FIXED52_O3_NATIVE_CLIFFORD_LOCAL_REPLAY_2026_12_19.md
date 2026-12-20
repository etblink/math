# FIXED52 O3: the native charge satisfies the integration-by-parts identities, local Lean replay

Date: 2026-12-19 (Pacific). Evidence label: **L** (local strict elaboration and `leanchecker` replay). Not CI-qualified. The module imports the native `OAI` library (Core, MOL-L2G0 potential operator) and the local O4 modules.

## Result

Module: [`local-exact/BFSSFixed52NativeClifford.lean`](local-exact/BFSSFixed52NativeClifford.lean) (blob `05ce13179020906088cfbe968f5d45ce0b40a202`).

The module covers **every** `M : AlgebraData N`. For a spin `a` and a coordinate `d = (i, A)` put `Tn a (i,A) = √2 Σ_b γ^i_{ab} θ_b^A`, and let `B a x = potentialOperator M a x` be the literal native potential.

| Theorem | Content | Native axioms used |
|---|---|---|
| `kinetic_eq` | The native kinetic term `Σ_{i,A,b} (−i γ^i_{ab}) θ_b^A D_{(i,A)}` equals `(−i/√2) Σ_d Tn a d D_d` | – |
| `hT_native` | `A_de + A_ed = 32 δ_de` | `theta_selfAdjoint`, `theta_CAR`, `gamma_symmetric`, `gamma_clifford` |
| `hskew_native` | `Σ_α B_α† Tn_{α,d} = −Σ_α Tn_{α,d}† B_α` | as above; also `trace_gamma3`, which says `tr(γ^i γ^j γ^k) = 0` (a fourth gamma anticommutes with the product; 9 > 3) |
| `hBB_native` | `Σ_α B_α† B_α = 16 un` | CAR |
| `hdiv_native` | `Σ_d Σ_α Tn† ∂_d B_α = 16 i Zn` | definition of `Zn` |
| `B_growth` | the potential field has temperate growth | – |
| **`native_charge_ibp`** | for every Schwartz `ψ`: `(1/16) Σ_α ∫ ‖Σ (−iγ)θ ∂ψ + potentialOperator ψ‖² = ∫ ½\|∇ψ\|² + un\|ψ\|² + Re⟨ψ, (Zn/√2)ψ⟩` | – |
| **`native_charge_ibp_weighted`** | the same with any temperate real weight, including both correction terms | – |

Here `un` is an explicit scalar polynomial and `Zn` an explicit operator field, both defined from the native potential operator. Root axioms are only `propext`, `Classical.choice` and `Quot.sound`.

## Lean notes

* In this Mathlib, operator-level `smul` lemmas (`zero_smul`, `smul_zero`, `Finset.sum_smul`) do not fire on `Fermion N →L[ℂ] Fermion N`. The instance path `ContinuousLinearMap.instSMul` is not unfolded at reducible transparency. The workaround is to compute on vectors (`ContinuousLinearMap.ext`), where the lemmas work.
* `Matrix` application (`M.gamma i a b`) is not type-correct at implicit transparency, which blocks `rw`. Plain functions `gam`, `g2` fix this.
* The final instantiations need `maxHeartbeats 2000000`. Unifying the `Fermion N` instances is expensive.

## What remains between this and the literal integrals

1. `ordinaryChargeField M a ψ x` (BT) is by definition `kineticField + potentialField`, with the same coefficients. The identification is an unfolding, but it needs the BT closure, so CI.
2. For `pairedAlgebraData`: `un = invariantU ∘ trialCoordinates` and `Zn = coreZ (originalTrialK)`. These are what the frozen `u`-shift and `y` records use. They depend on the su(2) structure constants (`f = √2 ε`) and are the next native identities to prove.
3. Schwartz regularity of the native trial.
4. The H and aux family expansions (O2) with the O5 hypotheses for `y, τ, ν, β, v, t`.

## Replay

`research/maintenance/tools/local_lean_strict.sh research/computational/python-first-20261124/bfss-physical-implication/local-exact OUT BFSSFixed52ChargeIBP BFSSFixed52ChargeIBPWeighted BFSSFixed52NativeClifford`: Lean exit 0, `leanchecker` exit 0, 73 s, olean SHA-256 `112d19faab92b36dea88a9f708078efbafbc61e50b53c02a0ecdbdf0ef346d21`. Native imports come from the repository's lake build at the pinned toolchain. Receipt: [fixed52_native_clifford_receipt_2026_12_19.json](fixed52_native_clifford_receipt_2026_12_19.json). Logs: [fixed52_native_clifford_logs_2026_12_19](fixed52_native_clifford_logs_2026_12_19/).
