# FIXED52 O3: the native potential `u` is the trial invariant `u`, local Lean replay

Date: 2026-12-19 (Pacific). Evidence label: **L** (local strict elaboration and `leanchecker` replay). Not CI-qualified.

## Result

Module: [`local-exact/BFSSFixed52NativePotential.lean`](local-exact/BFSSFixed52NativePotential.lean) (blob `d90c0820d62c406400270459be865ef6d6aa0ab6`). It imports the [native Clifford module](FIXED52_O3_NATIVE_CLIFFORD_LOCAL_REPLAY_2026_12_19.md), IBI-G1B (`pairedColor_structureConstant`: `f_ABC = √2 ε_ABC` for `pairedAlgebraData`) and `BFSSFixed52PolynomialCores` (`invariantU`).

| Theorem | Statement | Scope |
|---|---|---|
| `trace_gamma4` | `tr(γ^i γ^j γ^k γ^l) = 16 (δ_ij δ_kl − δ_ik δ_jl + δ_il δ_jk)`, from Clifford and cyclicity | any `AlgebraData N` |
| `g2_g2` | `Σ_{a,b} (γ_{ij})_{ab} (γ_{kl})_{ab} = 16 (δ_ik δ_jl − δ_il δ_jk)` | any `AlgebraData N` |
| `un_grouped`, `un_general` | `un = (1/8) Σ_A (Σ_{ij} S_A(i,j)² − Σ_{ij} S_A(i,j) S_A(j,i))`, where `S_A(i,j) = Σ_{BC} f_ABC x_{iB} x_{jC}` | any `AlgebraData N` |
| **`un_paired`** | `un pairedAlgebraData x = invariantU (trialCoordinates x)` | paired SU(2) data |

The proof of `un_paired` uses `f = √2 ε`, antisymmetry of the cross product and the Lagrange identity `Σ_A (X_i × X_j)_A² = \|X_i\|²\|X_j\|² − (X_i·X_j)²`. Summing over `i, j` gives `½((tr G)² − tr G²) = e₂(G)`. Root axioms are only `propext`, `Classical.choice` and `Quot.sound`.

A floating-point check ran before the proof: with the native signed-permutation gamma table and `f = √2 ε`, `un / e₂(G) = 1.0000000000000002` at a random configuration.

## Meaning

Combined with `native_charge_ibp`, the potential term of the H identity for the literal paired charge is `∫ invariantU · ‖ψ‖²`. This is exactly the `u`-shifted mass record that the frozen H assembly uses (`calcRows rec_mass … (0,1,0) … common`).

Still open on the H/aux side:

* `Zn = coreZ (originalTrialK)` for the paired data. Hand derivation: `Σ_{k≠j} γ^k γ^k γ^j = 8 γ^j`, then the ε and anticommutation algebra gives `Zn = Σ x_{jC} K_{C j}`. It requires differentiating `potentialOperator`.
* the `ordinaryChargeField` and `literalMass`/`literalH`/`literalA` unfoldings (CI);
* Schwartz regularity of the trial;
* the H and aux family expansions with the O5 hypotheses.

## Replay

`research/maintenance/tools/local_lean_strict.sh research/computational/python-first-20261124/bfss-physical-implication/local-exact OUT … BFSSFixed52NativeClifford BFSSFixed52NativePotential`: Lean exit 0, `leanchecker` exit 0, 36 s, olean SHA-256 `1292aea8a81b0edfe0bebb3ab4d2c87cf6311544f76d8650902dd819e2099d0f`. Receipt: [fixed52_native_potential_receipt_2026_12_19.json](fixed52_native_potential_receipt_2026_12_19.json). Logs: [fixed52_native_potential_logs_2026_12_19](fixed52_native_potential_logs_2026_12_19/).

## Addendum: exact check of `Zn = coreZ (originalTrialK)` (C)

[`local-exact/o5_mass_native_check/zn_check.py`](local-exact/o5_mass_native_check/zn_check.py) (blob `6866a480…`) computes `4·Σ_{(k,D)} Σ_α Tn_{α,(k,D)} ∂_{(k,D)} B_α v` exactly, with sparse native-convention Fock operators, on the seed `v` at a random integer configuration. It compares the result with `4·16 i Σ_{j,C} x_{jC} K_{C,j} v`, where `K` is the native `originalTrialK` (`t = √2 θ`). The derivative of the potential is taken analytically and the gamma table is the native signed permutation. The two vectors are **exactly equal**: 390,720 nonzero components each ([output](local-exact/o5_mass_native_check/zn_check_output.txt)). This supports `Zn = coreZ (originalTrialK)` for the paired data. The Lean proof is still to do.
