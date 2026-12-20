# FIXED52 potential bridge: the `u` and `y` part of the H identity, local Lean replay, plus O5 y native check

Date: 2026-12-19 (Pacific). Evidence labels: **L** for the two Lean modules (local strict elaboration and `leanchecker` replay), **C** for the O5 y check (exact computation at finitely many points). Not CI-qualified.

## Question

`native_charge_ibp` ([O3](FIXED52_O3_NATIVE_CLIFFORD_LOCAL_REPLAY_2026_12_19.md)) writes the literal native charge energy as

`∫ (½ Σ_d ‖∂_d ψ‖² + un ‖ψ‖² + Re ⟪ψ, (1/√2) Zn ψ⟫)`.

[`un_paired`](FIXED52_O3_NATIVE_POTENTIAL_U_LOCAL_REPLAY_2026_12_19.md) and [`Zn_paired`](FIXED52_O3_NATIVE_YUKAWA_ZN_LOCAL_REPLAY_2026_12_19.md) identify `un` and `Zn` with the frozen trial objects. This record answers the next question: does the potential part (the last two terms) for the native trial equal its share of the frozen H assembly, and with which premises?

The frozen H assembly (`pairContribs`, rows `rec_mass … (0,1,0)` and `rec_y`) has two potential contributions: the mass record with `u ↦ u+1`, and the `y` record.

## Lean result (L)

**`BFSSFixed52PotentialBridge`** (blob `a62cffada8063fedd51e3322a2c33c7dddaedb4d`) imports the [mass bridge](FIXED52_MASS_BRIDGE_LOCAL_REPLAY_2026_12_19.md). It works for arbitrary `s`, `u`, cores and any real-linear pointwise `Y`.

| Theorem | Statement |
|---|---|
| `family_bridge` | For any per-pair contribution list `fam` whose keys carry the pair's widths, Gram power 0 and the scalar kind (`keysOKf fam`, kernel-decided), a pointwise identity `G l r = N · famPoly fam l r` on all 256 ordered section pairs gives integrability and `∫ Σ prof_l prof_r G l r = N · assembled (pairs.flatMap fam)`. This is the mass bridge's integration half, made reusable. |
| `pair_expand` | `⟪ψ, Y ψ⟫_ℝ = Σ_{(l,r)} prof_l prof_r rowPairY Y l r` for any real-linear `Y`. |
| `uPair_eq` (kernel) | The audit's `u`-shifted mass contributions are exactly the mass keys with the `u` exponent raised by one. So the `u` term needs **no new hypothesis**: it follows from O5 mass. |
| **`potential_bridge`** | O5 mass and O5 y with one common `N` imply `∫ (u ‖ψ‖² + ⟪ψ, Y ψ⟫_ℝ) = N · potLoc`, where `u = eval uP` (the audit's `e₂`) and `potLoc` assembles the `u`-shifted mass and `y` contributions of the H list. |

**`BFSSFixed52NativePotentialBridge`** (blob `a53bf482b3d021439177c3d92e664d3cd79bc0b0`) imports the bridge and the native Yukawa module.

| Theorem | Statement |
|---|---|
| **`native_potential_bridge`** | For `pairedAlgebraData` and any seed `v`, with `ψ = originalGaussianTrial pairedAlgebraData v`: if O5 mass holds for the native cores, and O5 y holds for them with `Yn x = (1/√2) coreZ (originalTrialK) (trialCoordinates x)`, then `∫ (un ‖ψ‖² + Re ⟪ψ, (1/√2) Zn ψ⟫_ℂ) = N · potLoc`. The left side is exactly the potential part of `native_charge_ibp`. |

The only premises are the two O5 identities. Root axioms are only `propext`, `Classical.choice` and `Quot.sound`. No `sorry` and no `native_decide`.

Lean lesson: on `Fermion 2 = EuclideanSpace ℂ _`, the real inner product comes from `PiLp`, not from `rclikeToReal`. `real_inner_eq_re_inner` does not apply. `real_inner_euclidean` proves the needed identity coordinatewise. Also state `Zn_paired` with the same constant as the goal (`pairedAlgebraData`, not the `abbrev MP`), or unification unfolds `originalTrialK`.

## O5 y native check (C)

[`o5_mass_native_check/o5_y_native_check.py`](local-exact/o5_mass_native_check/o5_y_native_check.py) (blob `89d9b39b…`) copies the mass check's core construction unchanged. For all 256 ordered section pairs it computes `rowPairY(l,r) = Σ c c' sᵏuˡ Re⟨P_ρ, Y P_ρ'⟩` with the native `Y = Z/√2`, and compares the result with the frozen `y` polynomial.

On normalization: `ops.theta` toggles a Majorana `t = √2 θ` with `t² = 1`, so `ops.K` is the native `originalTrialK`. A first run of the script assumed a factor 2, reading `ops.K` as `θθ`. It reported the ratio 2 at every pair. That reading was wrong, and the factor is kept only as a negative control.

| Fixture `(d₀,d₁,d₂)` | (s, u, v) | Pairs equal | Ratio native/frozen | Controls (row-1 sign flip; factor 2) | Seconds |
|---|---|---|---|---|---|
| (0,0,1) | (1, 0, 0) | 256/256 | 1 | 240; 128 | 420 |
| **(2,3,4)** (not a canonical fixture) | (29, 244, 576) | 256/256 | 1 | 240; 128 | 1,982 |
| **(1,3,5)** (not a canonical fixture) | (35, 259, 225) | 256/256 | 1 | 240; 128 | 1,987 |

At every fixture all 256 pairs are equal, with the same `N = 1` as for mass. The 128 frozen-nonzero pairs match, and the other 128 vanish on both sides. Outputs and logs: `out_y_*.json` and `log_y_*.txt` beside the script. The Yukawa Gram matrix is symmetric, as expected for a Hermitian `Z`, and opposite-parity entries vanish.

## Meaning and limits

* Under O5 mass and O5 y with the same `N`, the potential part of the native H identity is `N · potLoc`. The O5 y check gives the same `N = 1` as the mass check at the points tested.
* The checks cover diagonal configurations only. Extending them to all `X` needs gauge covariance and polynomial identification. That extension is **A**, as for mass.
* Still open for H: the kinetic part `½ Σ ‖∂ψ‖²`, which needs the mass `½ BA` (Gram power +1), `τ` and `ν` contributions. It requires the profile derivative (`gaussianProfile_hasFDerivAt` exists locally), the product rule on the trial, and the orientation kinds `trace/uu/vv/uvt` in `Jint`.
* Also open: the `ordinaryChargeField`/`literal*` unfoldings (CI) and Schwartz regularity of the trial.

## Replay

`research/maintenance/tools/local_lean_strict.sh research/computational/python-first-20261124/bfss-physical-implication/local-exact OUT BFSSFixed52PotentialBridge` (48 s, olean SHA-256 `e672de6c…`), then `… BFSSFixed52NativePotentialBridge` (29 s, olean SHA-256 `b5f05da4…`). Lean exit 0 and `leanchecker` exit 0 for both. Receipts: [module](fixed52_potential_bridge_module_receipt_2026_12_19.json), [native](fixed52_native_potential_bridge_receipt_2026_12_19.json). Logs: [fixed52_potential_bridge_logs_2026_12_19](fixed52_potential_bridge_logs_2026_12_19/).

Run the y check with `python3 -I $PWD/o5_y_native_check.py ARCHIVE_ROOT BFSSFixed52LiteralFirstJet.lean d0 d1 d2 OUT` (Python 3.13.18). The script path must be absolute so that `ops.py` is found.

## Addendum: H split (L)

[`BFSSFixed52HSplit`](local-exact/BFSSFixed52HSplit.lean) (blob `84a9054e18d3fcbdd94439df0b6701aa1628768f`) proves `HLoc_split : HLoc = potLoc + kinLoc`. `kinLoc` assembles the mass `½ BA` contributions (Gram power +1), the `½ τ` contributions and the two `−½ ν` contributions (kinds `A` and `B`, the latter from the swapped pair). The key step `cH_eq` is decided by the kernel from `pairContribs`; it needs `maxRecDepth 100000`. Strict replay: 202 s, Lean and `leanchecker` exit 0, olean SHA-256 `03c6b0cc…`. Receipt: [fixed52_h_split_receipt_2026_12_19.json](fixed52_h_split_receipt_2026_12_19.json).

So, under O5 mass and O5 y, the H target reduces to one remaining equation: the kinetic part `∫ ½ Σ ‖∂ψ‖² = N · kinLoc`.
