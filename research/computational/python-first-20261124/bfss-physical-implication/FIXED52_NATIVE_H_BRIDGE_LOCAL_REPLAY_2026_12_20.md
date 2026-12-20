# FIXED52 native H bridge (local Lean replay) and the native τ/ν jet check

Date: 2026-12-20 (Pacific). Evidence labels: **L** for the Lean module (local strict elaboration and `leanchecker` replay), **C** for the jet check. Not CI-qualified.

## Lean result (L)

[`BFSSFixed52NativeHBridge`](local-exact/BFSSFixed52NativeHBridge.lean) (blob `4d87f4871028dde2c2ede3e0e1c8d8beb3790f7b`) proves:

* `family_diff`, `core_diff`, `row_diff`: the native family operators `familyOperator K f p`, for any normed algebra, are differentiable. So are the cores `originalTrialCore M v f p` (any `AlgebraData 2`, any seed) and the native row polynomials. The proofs open the private tensor and operator definitions of `BFSSFixed52PolynomialCores` (`open private … in`) and use `fun_prop` with local hypotheses.
* **`native_H_bridge`**: take `pairedAlgebraData`, any seed `v`, and `ψ = originalGaussianTrial pairedAlgebraData v`. Assume O5 mass, y, τ and ν for the native paired cores, with one common `N` and the native Yukawa `Yn`. Then

  `∫ (½ Σ_d ‖∂_d ψ‖² + un ‖ψ‖² + Re ⟪ψ, (1/√2) Zn ψ⟫_ℂ) = N · HLoc`.

  The left side is literally the right side of `native_charge_ibp`.

The proof instantiates the abstract [`H_bridge`](FIXED52_KINETIC_AND_H_BRIDGE_LOCAL_REPLAY_2026_12_20.md) with `row_diff`. It then rewrites `un` (`native_u`, `un_paired`), `Zn` (`Zn_paired`) and the real inner product (`re_inner_Yn`). Root axioms are only `propext`, `Classical.choice` and `Quot.sound`. Strict replay took 38 s, with Lean exit 0 and `leanchecker` exit 0. Receipt: [fixed52_native_h_bridge_receipt_2026_12_19.json](fixed52_native_h_bridge_receipt_2026_12_19.json).

Still needed to reach `literalH`: `native_charge_ibp` takes `ψ` as a Schwartz function. The remaining step is Schwartz regularity of `originalGaussianTrial`, which is smooth with Gaussian decay. With it, `(1/16) Σ_α ∫ ‖Q_α ψ‖² = N · HLoc`.

## Native τ/ν jet check (C)

[`o5_tau_native_check.py`](local-exact/o5_mass_native_check/o5_tau_native_check.py) computes exact first-order jets at a diagonal fixture. Along a direction `e`, every operator is replaced by its jet: `Z → (Z, Z' + K_e)`, the color entries `E_dc`, the Φ numerator and the H3 tensor. The tensor's derivative comes from exact cubic interpolation and is integral. This gives `∂_e V_ρ` for all 52 rows.

From the jets the script forms:

* `τ(l,r) = Σ_e Σ c c' Re⟨∂_e V_ρ, ∂_e V_ρ'⟩`, compared with the frozen τ record;
* `sym ν(l,r)`, compared entrywise with the frozen ν record.

At (0,0,1) the stabilizer SO(8) × SO(2) reduces the 27 directions to four classes, with weights 1, 2, 8 and 16. Two extra directions check the class equalities for every pair.

Result at (0,0,1) (s = 1, u = v = 0), from [`out_tau_001.json`](local-exact/o5_mass_native_check/out_tau_001.json) and [`log_tau_001.txt`](local-exact/o5_mass_native_check/log_tau_001.txt) (script blob `ed085842…`; two processes over 3 + 3 directions, about 23 min each, then `combine`):

| Check | Result |
|---|---|
| τ, native vs frozen | **256/256** ordered pairs equal, ratio 1; 128 frozen-nonzero |
| sym ν, native vs frozen, all 9 entries | **256/256** |
| class equalities (2,1) = (2,0) and (1,2) = (0,2) for τ and ν, all pairs | true |

So O5 τ and O5 ν, as stated in the Lean hypotheses, hold natively with `N = 1` at this fixture, the same `N` as mass and y. This point tests only the `u⁰v⁰` coefficients, because u = v = 0 there. It fixes the normalization and the derivative conventions. A fixture with u, v ≠ 0 needs 12 directions with the full Z. It should be done in C.

## Meaning

Under O5 (four families, one `N`), the potential, kinetic and full H identity for the literal paired trial now hold in Lean. The ν records pass the Euler-trace test on all monomials, and τ and ν pass the native check at (0,0,1). Mass and y were checked natively at three fixtures. Remaining for the H target: Schwartz regularity, which carries `native_charge_ibp` over to `literalH`. Remaining for A: the weighted aux list (`t`, `β`, `v`, with the `B2`/`CV` operators of the audit). Remaining for qualification: one integrated CI gate.
