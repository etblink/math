# FIXED52 native charge A and the conditional literal margin (local replay, 2026-12-20)

Evidence labels: **L** = local strict Lean elaboration plus leanchecker kernel replay (not CI-qualified); **C** = exact computation at finite fixtures; **H** = option-B hypothesis (O5); **U** = unproved.

## Results (L)

Every module below replayed strictly, and its root axioms are only `propext`, `Classical.choice` and `Quot.sound`. Receipts are `fixed52_aux_{nativeaops,nativeabridge,nativeaassembly,nativeliteralmargin}_receipt_2026_12_20.json`. Logs are in `fixed52_aux_split_logs_2026_12_20/`.

| Module | Statement |
|---|---|
| `BFSSFixed52NativeAOps` | Holds for symbolic `N` and every `AlgebraData N`. `native_charge_ibp_s` is the literal native weighted charge identity at `‖x‖²`: `(1/16)Σ_α∫‖x‖²‖Q_αψ‖² = ∫‖x‖²·H(ψ) + ∫corrS`. `corrS_eq` rewrites `corrS` through the operators `BtG` and `CVG`. The `pairedAlgebraData` instances are `Btn`, `CVn`, `Gop` (abbreviations). |
| `BFSSFixed52NativeABridge` | `native_commonS_bridge` and `native_corr_bridge`, both in `originalGaussianTrial` form. |
| `BFSSFixed52NativeAAssembly` | Separately compiled pieces `common_int`, `corr_term_v`, `corr_term_e`, `sum_alias` and `corr_int`, then **`native_charge_A`**: `(1/16)Σ_α∫‖x‖²‖Q_αψ‖² = N·auxLoc` for `ψ = trialSchwartz pairedAlgebraData v`, under O5 mass, y, τ, ν, t, β, v with one common `N`. |
| `BFSSFixed52NativeLiteralMargin` | `litMass`, `litH`, `litA` are BT's definition bodies with `ordinaryChargeField = kineticField + potentialField` unfolded. `litMass_eq`, `litH_eq` and `litA_eq` give `N·massLoc`, `N·HLoc` and `N·auxLoc`. `massLoc_pos` holds. **`literal_margin`**: the seven O5 identities with one common `N`, plus `0 < litMass v`, give `66(litA + litH/16) < 25·litMass`. |

## The boundary normalization

- **N.** The margin needs one common positive `N` across the mass, H and A hypotheses, and nothing more. `N` cancels, and `0 < N` follows from `0 < litMass` and `massLoc_pos`. `N = 1` is the value found at the native fixtures (**C**). It is not assumed and not needed.
- **1/16.** BT's `literalH` and `literalA` each carry `(1/16)·Σ_α`, as `native_charge_H` and `native_charge_A` do. The `/16` in the margin `66(A + H/16) < 25M` is `ε² = (1/4)²` from `fixed52_quarter_energy_iff`. It is not a second charge normalization. The local margin `trial_local_margin` (**Q**, BV run 50566577644) has the same form.
- **Seed and positivity.** BT fixes `v = originalFixed52Seed` and proves `literalMass_pos`, both in its own CI environment.

## What remains for the integrated gate

BT's `BFSSFixed52WeightedIntegral` imports `diagnostics/Fixed52ExchangeChunks/WeightedTrial`. That module exists only at archived CI checkpoints, not in the working tree, so the last link cannot be built locally. The gate must check that at `v = originalFixed52Seed`:
- `literalMass = litMass`, `literalH = litH` and `literalA = litA`. These are definitional unfoldings of `ordinaryChargeField`, `kineticField` and `potentialField`.
- `literalMass_pos` discharges `hpos`.

The seven O5 identities stay explicit option-B hypotheses (**H**). They are universal polynomial identities on all 256 ordered section pairs. Agreement at finite fixtures is evidence for them, not proof.

## Negative knowledge: elaboration on the fixed carrier

On `N = 2` the fermion space is `EuclideanSpace ℂ (Fin (2^(8·colorDim 2)))`. Two kinds of statement elaborate there with different instance paths:
- statements obtained by instantiating a generic lemma (for example `charge_ibp_s` with `[NormedAddCommGroup V]`) use paths such as `NormedAddCommGroup.toNorm (PiLp.normedAddCommGroup …)` and `UniformSpace.toTopologicalSpace`;
- handwritten statements use the shortcuts `PiLp.instNorm` and `PiLp.topologicalSpace`.

Explicit-term diffs (`pp.explicit`) located these paths. Matching them at default transparency triggered whnf on the concrete carrier. The failures observed were:

| Pattern | Outcome |
|---|---|
| `exact`/`rw` of `charge_ibp_s` (N = 2) against a handwritten statement | Maximum recursion depth. Raising it gave `whnf` timeouts at 2M–4M heartbeats, or more than 11.8 GB. |
| A single `rw` chain for the whole assembly, with the pointwise goals left as `sorry` | More than 11.8 GB (killed). |
| `exact (corr_bridge …).2` across `Boson 2` and `GaussianVolume.Boson` | The volume measures are unified. Maximum recursion, then a timeout. |
| `congr 1` or plain `rfl` across the `eval` index aliases | Recursion. `with_reducible_and_instances rfl` closes it. |
| `rfl` on `ogt X` against `trial X` inside inner products | Recursion. The function-level `rw [hψ : ogt = trial]` closes it, as in `native_H_bridge`. |
| `simp only [dpart_apply, …]; rfl` for the correction integrand | Recursion. Routing through the replayed `trial_dpart` closes it. |
| Heartbeats set to 0 for `native_common_A` | 10.7 GB after 13 minutes, so I stopped it. |

The working rules:
1. Do every generic-to-native identification at symbolic `N`, where the carrier stays opaque. `native_charge_ibp_s` and `corrS_eq` compile at baseline memory there (about 6.8 GB, 31 s).
2. Specialize to `N = 2` only between handwritten forms.
3. Cross between integration domains only through `rw [← bridge]; integral_congr_ae`.
4. Name each pointwise step as its own lemma.

One limit is still raised. The maximum heartbeats inside `native_charge_ibp_s` is 2M, inherited from the pattern of `native_charge_ibp_weighted`. No recursion-depth increase survives in the committed proofs.
