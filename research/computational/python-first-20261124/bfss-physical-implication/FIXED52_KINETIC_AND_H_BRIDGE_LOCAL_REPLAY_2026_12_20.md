# FIXED52 kinetic bridge and full H bridge, local Lean replay, plus the ν Euler-trace check

Date: 2026-12-20 (Pacific). Evidence labels: **L** for the seven Lean modules (local strict elaboration and `leanchecker` replay), **C** for the ν trace check (exact computation on the frozen records). Not CI-qualified.

## Result

Under option B, the full H identity now holds in Lean for the 52-row Gaussian trial:

`H_bridge`: `∫ (½ Σ_d ‖∂_d ψ‖² + u ‖ψ‖² + ⟪ψ, Y ψ⟫_ℝ) = N · HLoc`.

It holds for any `s`, `u`, cores with differentiable row polynomials and any real-linear pointwise `Y`. The premises are differentiability and four O5 identities with one common `N`:

| Family | Hypothesis |
|---|---|
| mass | `rowPair l r = N · massPoly l r` (as in the [mass bridge](FIXED52_MASS_BRIDGE_LOCAL_REPLAY_2026_12_19.md)) |
| y | `rowPairY l r = N · famPoly yPair l r` (as in the [potential bridge](FIXED52_POTENTIAL_BRIDGE_LOCAL_REPLAY_2026_12_19.md)) |
| τ | `tauR l r = Σ_d Σ c c' ⟨∂_d V_ρ, ∂_d V_ρ'⟩ = N · Σ_{rec_tau rows (l,r)} c sⁱuˡvⁿ` |
| ν | the symmetric part of `ν(l,r)_{jk} = Σᵢ x_{ik} Σ c c' ⟨V_ρ, ∂_{(i,j)} V_ρ'⟩` (derivative on the right section) equals `N · Σ_{rec_nu rows (l,r)} c sⁱuˡvⁿ (Gᵖ)_{jk}` |

Only the symmetric part of ν enters, because the kinds `trace`, `uu` and `vv` contract with symmetric matrices (`conM_symm`).

## Modules

All modules are in [`local-exact/`](local-exact/). Each line gives the module, its blob, and what it proves.

1. `BFSSFixed52ProfileGradient` (`3605a89a…`): the derivative of the local averaged profile, `∂_{(i,j)} averaged a b = −∫ eₙ (a x_{ij} − (a−b) nⱼ Σₖ nₖ x_{ik})`. This replays, on the local chain, the derivative that the CI-qualified BM gate proved natively. That gate's module lies in the BL closure and cannot be imported locally.
2. `BFSSFixed52KindIntegral` (`32f5da89…`): `kind_term` and `kind_Jint`. Every request key, of any kind and Gram power, is an iterated integral over `x` and then the orientation. This generalizes `term_integral`, which covered only the scalar kind at Gram power 0.
3. `BFSSFixed52GradientKernels` (`c57d024e…`): products of profiles and their gradients as orientation integrals:
   - `grad_grad` gives the kind `BA` at Gram power 1, via `BA_algebra`: `Σ Lₙ L_m = ac tr G − (a−b)c nᵀGn − a(c−b) mᵀGm + (a−b)(c−b)(n·m) mᵀGn`.
   - `grad_val` and `val_grad` give the kinds `A` and `B`.
   - `conM_symm`: those kinds see only the symmetric part of the contracted matrix.
4. `BFSSFixed52KindFamily` (`405d85d1…`): `rows_integral`. For any rows, tag, factor and Gram increment, the row-level sum against the key integrands has integral `assembled` of the H list. `rowsContribs_H` unfolds the audit's `rowsContribs`.
5. `BFSSFixed52KineticExpand` (`0b0c19bc…`): `trial_fderiv_apply` computes `∂ψ` by the product rule over the 52 rows. `kinetic_expand` writes `½ Σ_d ‖∂_dψ‖²` as `Σ_{(l,r)} ½ (T₁ + T₂ + T₃ + T₄)`, with the profile-gradient, the two cross and the core-gradient terms.
6. `BFSSFixed52KineticBridge` (`ccfa6b78…`): `BA_piece`, `nuA_piece`, `nuB_piece` and `tau_piece` match each term with the audit's `½ BA` mass, `−½ ν (A)`, `−½ ν (B, swapped pair)` and `½ τ` contributions. **`kinetic_bridge`** gives `∫ ½ Σ‖∂ψ‖² = N · kinLoc` and the integrability of the integrand.
7. `BFSSFixed52HBridge` (`3e8c079f…`): `potential_integrable` and **`H_bridge`**, which uses `HLoc_split`.

Root axioms are only `propext`, `Classical.choice` and `Quot.sound` throughout. No `sorry` and no `native_decide`. One kernel decision is new: `scalar_rows_p0` (mass and τ rows carry Gram power 0).

## ν Euler-trace check (C)

O5 ν cannot be checked natively as cheaply as mass or y: it needs core derivatives in 27 directions. Euler's identity gives an exact consistency test instead, and it needs no native computation. Rows in section `r` are homogeneous of degree `deg r`, so

`tr ν(l,r) = Σ_{i,j} x_{ij} ⟨V_l, ∂_{ij} V_r⟩ = deg(r) · rowPair(l,r)`.

So O5 ν and O5 mass together require `Σ_{ν rows} c sⁱuˡvⁿ tr(Gᵖ) = deg(r) · massPoly(l,r)` as polynomials, with `tr G⁰ = 3`, `tr G = s` and `tr G² = s² − 2u`.

[`nu_trace_check.py`](local-exact/o5_mass_native_check/nu_trace_check.py) (blob `8a95d4c2…`) runs on the frozen reconstruction (SHA-256 `9274e72d…`). [Output](local-exact/o5_mass_native_check/nu_trace_out.json):

* derivative on the **right** section (the convention of the O5 ν hypothesis above): **256/256** pairs exact;
* derivative on the left section: 160/256, failing on 96 of the 224 pairs whose two degrees differ.

So the frozen ν records are consistent with the mass records, with the stated orientation and with the same `N`. This tests the trace only, not the `nᵀνn` part.

## What is still unchecked

* **O5 τ has no native check.** Neither the native cores nor an identity like Euler's has been compared with it. Its only evidence is the archived literal replay, which produced the 13-fit reconstruction. The cheapest exact route would be degree-`e` polynomial interpolation of `t ↦ core(x + t e_d)` at a diagonal fixture. With the SO(6) symmetry of the transverse directions this needs 12 directions, but it is too heavy in Python. It should be done in C.
* For the native paired trial: differentiability of the native row polynomials (they are polynomial, so this is routine), Schwartz regularity (needed to apply `native_charge_ibp`), and then the corollary `(1/16) Σ_α ∫ ‖Q_α ψ‖² = N · HLoc`.
* The aux list (`t`, `β`, `v` and the `s`-shifted common terms) for the weighted identity.
* An integrated CI gate.

## Replay

`research/maintenance/tools/local_lean_strict.sh research/computational/python-first-20261124/bfss-physical-implication/local-exact OUT M` for each module, in the order above. Lean exit 0 and `leanchecker` exit 0 for all seven; each takes 29–42 s. Receipts: `fixed52_kinetic_<module>_receipt_2026_12_19.json`. Logs: [fixed52_kinetic_bridge_logs_2026_12_19](fixed52_kinetic_bridge_logs_2026_12_19/). The receipt script keeps the 2026_12_19 file-name date.

This is a statement about integrals of the trial. It does not imply physical validity.
