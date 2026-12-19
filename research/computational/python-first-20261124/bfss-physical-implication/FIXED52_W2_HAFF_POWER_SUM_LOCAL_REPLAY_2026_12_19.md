# FIXED52 W2 step 7 — power-sum Stein–Haff relations and Cayley–Hamilton (local Lean replay)

December 19, 2026 Pacific. Project Lead record. The evidence is of two kinds:

- **Local Lean replay** of the module. It is not CI-qualified.
- **Exact computation** checking that the proved relations, taken literally, reproduce the audit.

## Lean

[`BFSSFixed52HaffPowerSum`](local-exact/BFSSFixed52HaffPowerSum.lean) (blob `9b67ab6e…`) restates the [Stein–Haff identity](FIXED52_W2_HAFF_IDENTITY_LOCAL_REPLAY_2026_12_19.md) as closed relations among the matrix moments `MomF F k i j l = (F((Gmᵏ)_ae · p₁ⁱ p₂ʲ p₃ˡ)))_(a,e)`, where p_m = tr Gᵐ. They hold for every moment functional F of `block K⁻¹`.

| Root | Statement |
|---|---|
| `haff_pw` | M(k+1, w) = ½ K⁻¹ [9 M(k, w) + T_k + 2i M(k+1, w−i) + 4j M(k+2, w−j) + 6l M(k+3, w−l)], entrywise |
| `tm0`, `tm1`, `tm2` | T₀ = 0; T₁ = M(1, w) + M(0, w+i); T₂ = 2M(2, w) + M(1, w+i) + M(0, w+j) |
| `mom_zero` | M(0, w) = E[pw w]·I |
| `scalar_s`, `scalar_p2`, `scalar_p3` | E[p_m · pw] = tr M(m, w) for m = 1, 2, 3 |
| `ch_psum` | Cayley–Hamilton for any 3 × 3 matrix over a commutative ring: 6M³ = 6p₁M² − 3(p₁² − p₂)M + (p₁³ − 3p₁p₂ + 2p₃)I |
| `mom_ch` | The same Cayley–Hamilton identity inside the moments, written without subtraction |
| `ch_elem`, `trace_sq` | For a real 3 × 3 matrix: A³ = e₁A² − e₂A + det A·I and tr A² = e₁² − 2e₂ |

There are 12 roots, all on `propext`, `Classical.choice` and `Quot.sound`. Strict elaboration and `leanchecker` replay passed. [Receipt](fixed52_haff_power_sum_receipt_2026_12_19.json) · [logs](fixed52_haff_power_sum_logs_2026_12_19/).

## The relations determine the moments (exact check)

[`explore_haff_power_sum_relations.py`](local-exact/explore_haff_power_sum_relations.py) implements exactly these relations. M(3, ·) always comes from `haff_pw`, and M(m ≥ 4, ·) from `mom_ch`. The script converts the results to the audit's (s, u, v) basis. They match all 203 audit requests of weight ≤ 11 exactly. Two negative controls are caught: 8 rows instead of 9 gives 202 mismatches, and changing the p₃ coefficient in `mom_ch` from 2 to 1 gives 111. [Check receipt](fixed52_haff_power_sum_relations_check_2026_12_19.json).

The full power-sum table for k ≤ 3 has 244 keys and 4,624 coefficients over ℚ[e₁, e₂, e₃].

## Next

A computable certificate checker over ℚ[e₁, e₂, e₃] that verifies a Python-generated table against these relations. A soundness theorem, by induction on Gram weight, then gives F-moment = table value for every moment functional. That completes O8 for the trial's 155 requests.
