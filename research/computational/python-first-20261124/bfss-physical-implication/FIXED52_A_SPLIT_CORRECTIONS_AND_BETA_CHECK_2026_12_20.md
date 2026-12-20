# FIXED52 A part: split, s-weighted common bridge, correction bridge, and native β check (2026-12-20)

Evidence labels: **L** = local strict Lean replay and leanchecker (not CI-qualified); **C** = exact computation; **H** = option-B hypothesis; **U** = unproved.

## What is proved (L)

All modules below replayed strictly (`research/maintenance/tools/local_lean_strict.sh`). Their root axioms are only `propext`, `Classical.choice` and `Quot.sound`. Receipts are in `fixed52_aux_*_receipt_2026_12_20.json`, with logs in `fixed52_aux_split_logs_2026_12_20/`.

| Module | Result |
|---|---|
| `BFSSFixed52ASplit` | `cAux_eq` (kernel `decide`) and `auxLoc_split`: `auxLoc = commonS + corrLoc`. `commonS` holds the H contributions with the `s` exponent raised by one. `corrLoc` holds the t (`1/8`, kind B), β (`−1/8`) and v (`−1/8`) lists. |
| `BFSSFixed52ACommon` | `commonS_bridge`: `∫ s·(½Σ‖∂ψ‖² + u‖ψ‖² + ⟨ψ,Yψ⟩) = N · commonS`. Its hypotheses are the H hypotheses (O5 mass, y, τ, ν) and nothing new, because `SI_aux` turns every aux key into an H key times `s`. |
| `BFSSFixed52CorrExpand` | `corr_expand`: `Σ_d ⟨ψ, B_d ∂_d ψ⟩` expanded into ordered section pairs (`tR`, `betaR`) for any real-linear family. This is pure algebra. |
| `BFSSFixed52ACorr` | `corr_bridge`: `∫ (−(1/16)Σ_d⟨ψ,B_d∂_dψ⟩ − (1/(8√2))⟨ψ,CVψ⟩) = N · corrLoc`, under O5 t, O5 β and O5 v (see below). `corr_rows_p0` (kernel) shows the β and v rows have Gram power 0. |
| `BFSSFixed52WeightAlgebra` | Generic identities on an arbitrary complex inner-product space: `re_inner_corr_t`, `re_inner_corr_v` and `weight_corr_sum`, the scalar regrouping of the three weighted-IBP corrections. |
| `BFSSFixed52ChargeIBPWeightS` | `charge_ibp_s`: for the abstract data of `charge_ibp_weighted` and `W = ‖x‖²` (`∂_d W = 2x_d`), the three corrections merge into one integral `∫ corrS`, with `corrS = −(1/16)Σ_e Re⟨ψ, B_e∂_eψ⟩ − (1/(8√2))Re⟨ψ, iΣ_d x_d G_d⟩` and `B_e = Σ_d x_d A_de − 16x_e`. Integrability comes from `dwint`. |
| `BFSSFixed52NativeAOps` | The native operators `Btn x e = Σ_d x_d A_de − 16x_e` and `CVn x = iΣ_d x_d Σ_α T_αd† B_α(x)` for `pairedAlgebraData`, with `inner_Btn` and `inner_CVn`. |

The O5 hypotheses, each with the same `N` as the H hypotheses:
- **O5 t**: the symmetric part of `nuOf x (tR l r)` equals `2N · rowsMat(t rows l r)`.
- **O5 β**: `betaR l r = 2N · rowsScal(β rows l r)`.
- **O5 v**: `rowPairY CV l r = √2 N · rowsScal(v rows l r)`.

These match the frozen conventions of FINAL_ANALYTICAL_AUDIT §3: β = ½Σ_e Re⟨P_l, B2_e ∂_e P_r⟩, t_ab = ½Σ_i x_ia Re⟨P_l, B2_(i,b) P_r⟩ and v = Re⟨P,CV P⟩/√2.

## Native-form bridges (L)

`BFSSFixed52NativeABridge` (receipt `fixed52_aux_nativeabridge_receipt_2026_12_20.json`) proves two bridges for `originalGaussianTrial pairedAlgebraData v`:
- `native_commonS_bridge`: `∫ s·(native H integrand) = N·commonS`;
- `native_corr_bridge`: `∫ (−(1/16)Σ⟨ψ,Btn ∂ψ⟩ − (1/(8√2))⟨ψ,CVn ψ⟩) = N·corrLoc`.

`o5_vt_native_check.py` is now streaming and splittable (`part I M` / `combine`).

## Open on the A side (U)

`native_charge_A` would prove `(1/16)Σ_α ∫‖x‖²‖Q_αψ‖² = N · auxLoc` for the literal native trial. It would combine `charge_ibp_s` (with `kinetic_eq`), `commonS_bridge`, `corr_bridge` and `auxLoc_split`. The draft is not committed. In local elaboration, two pointwise identifications between the generically instantiated native terms and the bridge statements either timed out (`whnf`, 4M heartbeats) or hit maximum recursion depth:
- the u term passes with `maxRecDepth 100000`;
- the Yukawa term `re_inner_Yn` times out.

The likely cause is a definitional check that unfolds structure on the 2²⁴-dimensional fermion space. The next attempt should mirror the forms that already work in `native_H_bridge` and `native_charge_H`: an `originalGaussianTrial` statement, then `rw [hψ, add_right_inj]` and `simp only [dpart_apply, trialSchwartz_coe, trialSchwartz_apply]; rfl`. It should not introduce new instance paths. This is negative operational knowledge, not a mathematical obstruction.

## Native checks (C)

`local-exact/o5_mass_native_check/`. These use native conventions: the Majorana toggle `t = √2θ`, `Tn_{α,(k,D)} = Σ_b γ^k_{αb} t^D_b`, and the core normalization of the mass harness. All checks below are at the diagonal fixture (0,0,1).

- **β** (`o5_beta_native_check.py`, blob `dd3c5b30`, dual jets taken from the τ script): `Σ_e Σcc' Re⟨V, B2_e ∂_e V'⟩` equals exactly 2 × frozen β on **256/256** pairs. **128** of those pairs are nonzero. The ratio set is {2}, there are 0 parity violations, and the direction-class symmetry checks pass. This matches the Lean O5 β with **N = 1**. Outputs: `out_beta_001.json`, `log_beta_001.txt`.
- **v, t** (`o5_vt_native_check.py`, blob `2ed4a103`): 256/256 pairs, but the test is weak. CV vanishes at rank-1 x (`v_nonzero = 0`), and the t diagonal is zero. Outputs: `out_vt_001.json`, `log_vt_001.txt`. The informative fixtures (2,3,4) and (1,3,5) are still open. Each needs about 4 hours, most of it in the B2 stage, and they were OOM-killed three times while Lean was elaborating at the same time (see below).

## Operational note (negative knowledge)

The session's memory cgroup kills processes at about 12.8 GB combined. Lean elaboration of any module that imports the native OAI stack has a baseline of about 6.7 GB, and native proofs can reach 9 GB or more. The v/t harness at (1,3,5) or (2,3,4) uses about 2.5 GB per process. Do not run either of them alongside a native Lean compile. `/home/claude/lx/chkw.sh` (local tooling, not in the repo) kills `lean` when lean RSS plus python RSS exceeds 11.8 GB. Do generic algebra in light modules (about 2.5–3.4 GB), never on the fermion space directly.
