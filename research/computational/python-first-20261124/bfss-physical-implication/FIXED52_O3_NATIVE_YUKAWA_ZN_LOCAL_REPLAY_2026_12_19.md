# FIXED52 O3: the native Yukawa term `Zn` is the trial core `coreZ (originalTrialK)`, local Lean replay

Date: 2026-12-19 (Pacific). Evidence label: **L** (local strict elaboration and `leanchecker` replay). Not CI-qualified.

## Result

Module: [`local-exact/BFSSFixed52NativeYukawa.lean`](local-exact/BFSSFixed52NativeYukawa.lean) (blob `91fa25ab335ba5aa3ee293dc64407d3259407c8a`). It imports the [native potential module](FIXED52_O3_NATIVE_POTENTIAL_U_LOCAL_REPLAY_2026_12_19.md). Through that module it uses the native Clifford relations, IBI-G1B (`pairedColor_structureConstant`) and `BFSSFixed52PolynomialCores` (`coreZ`, `originalTrialK`, `trialCoordinates`).

| Theorem | Statement | Scope |
|---|---|---|
| `dB_coord` | `fderiv potentialOperator_a x (e_{(k,D)}) w = Σ_{j,A,C,b} f_{ADC} (γ_{kj})_{ab} x_{jC} θ_b^A w` | any `AlgebraData N` |
| `gamma_g2` | `Σ_α γ^k_{αc} (γ_{kj})_{αb} = [k ≠ j] γ^j_{cb}`; uses `γ^k γ_{kj} = γ^j` for `k ≠ j` and `0` for `k = j` | any `AlgebraData N` |
| `div_formula` | `Σ_d Σ_α T_α^d (∂_d B_α) w = Σ_{j,C,D,A,c,b} 8√2 f_{ADC} x_{jC} γ^j_{cb} θ_c^D θ_b^A w` | any `AlgebraData N` |
| `anti_pair`, `color_pair` | for different colors, `Σ γ^j θ^D θ^A = −Σ γ^j θ^A θ^D` (CAR, `γ` symmetric); `Σ_{D,A} ε_{ADC} Σ γ^j θ_c^D θ_b^A w = −2 Σ γ^j θ_c^{C+1} θ_b^{C+2} w` | paired SU(2) data |
| **`Zn_paired`** | `Zn pairedAlgebraData x = coreZ (originalTrialK pairedAlgebraData) (trialCoordinates x)` (operator equality) | paired SU(2) data |

The proof first computes `(16 i)⁻¹ · 16 · (−2) = 2i`. It then uses `originalTrialK_{C,j} w = 2i Σ γ^j θ^{C+1} θ^{C+2} w`, because `t = √2 θ`. Root axioms are only `propext`, `Classical.choice` and `Quot.sound`. No `sorry` and no `native_decide`.

Before the proof, the exact sparse computation [`zn_check.py`](local-exact/o5_mass_native_check/zn_check.py) (commit `05613f5f`) found the same identity on the seed: 390,720 = 390,720 equal nonzero components (**C**). The Lean theorem now covers every configuration `x` and every vector.

## Meaning

The O3 relations ([`native_charge_ibp`, `native_charge_ibp_weighted`](FIXED52_O3_NATIVE_CLIFFORD_LOCAL_REPLAY_2026_12_19.md)) hold for the literal native charge with explicit `un` and `Zn`. Both are now identified with the frozen trial objects for the paired data:

* `un = invariantU ∘ trialCoordinates` (`un_paired`);
* `Zn = coreZ (originalTrialK) ∘ trialCoordinates` (`Zn_paired`).

So the H identity for the literal paired charge reads, in Lean, with the frozen `u` and the frozen `K` core. This closes the "native coordinate correspondence" part of O3 for both the potential and the Yukawa term.

This is a statement about operators on the native Fock carrier. It says nothing about physical validity.

Still open (unchanged in kind):

* the `ordinaryChargeField` and `literalMass`/`literalH`/`literalA` unfoldings, which need the BT closure (CI);
* Schwartz regularity of the native trial;
* the H and aux family expansions with the O5 hypotheses (mass-bridge pattern).

## Replay

`research/maintenance/tools/local_lean_strict.sh research/computational/python-first-20261124/bfss-physical-implication/local-exact OUT BFSSFixed52NativeYukawa`, with the earlier native modules already in `OUT`. Lean exit 0, `leanchecker` exit 0, 149 s, olean SHA-256 `ec5008448e6611774739eaeb79d8025f84ebabdb8bdcbf062048cfae8648d7b0`. Receipt: [fixed52_native_yukawa_receipt_2026_12_19.json](fixed52_native_yukawa_receipt_2026_12_19.json). Logs: [fixed52_native_yukawa_logs_2026_12_19](fixed52_native_yukawa_logs_2026_12_19/).

Lean lessons:

* Dot notation does not work through a `local notation`. Use an `abbrev MP : AlgebraData 2 := …` instead.
* `ColorIndex 2` arithmetic (`C + 1`) needs `NeZero`. State the lemma for `C : TrialColor` (`Fin 3`) and rely on defeq.
* `((r • P) * (r • Q)) w` does not simplify by `mul_apply_eq_comp`. A two-line helper using `show (r • P) ((r • Q) w) = _` works.
* For `Σ_k [k ≠ j] g = 8 g`, use `Finset.sum_ite` with `Finset.filter_ne'`.
