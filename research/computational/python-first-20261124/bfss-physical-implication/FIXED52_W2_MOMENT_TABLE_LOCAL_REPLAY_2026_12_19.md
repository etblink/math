# FIXED52 W2 step 8 — verified moment table (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**, including a kernel decision. It is not CI-qualified.

## What is proved

[`BFSSFixed52MomentChecker`](local-exact/BFSSFixed52MomentChecker.lean) (blob `a78c092c…`) defines a **computable** certificate checker. Its coefficients are sorted lists over ℚ[e₁, e₂, e₃]. Its relations are exactly those of [step 7](FIXED52_W2_HAFF_POWER_SUM_LOCAL_REPLAY_2026_12_19.md): `haff_pw`, T₀–T₂, the trace relations, and Cayley–Hamilton for k ≥ 4. Its theorem `checkAll_sound` states:

> if `checkAll tbl = true`, then for **every** moment functional F of `block K⁻¹` and every entry ((k, i, j, l), (α, β, γ)), `F((Gmᵏ)_ae · p₁ⁱ p₂ʲ p₃ˡ) = (α I + β K⁻¹ + γ K⁻²)_ae`, with α, β, γ evaluated at (tr K⁻¹, e₂ K⁻¹, det K⁻¹).

The proof is by induction on the rank 2·(Gram weight) + [k = 0]. Soundness does not depend on the merge fuel or on the ordering.

[`BFSSFixed52MomentTable`](local-exact/BFSSFixed52MomentTable.lean) (blob `62e6c252…`) is produced by [`gen_fixed52_moment_table.py`](local-exact/gen_fixed52_moment_table.py); two runs are byte-identical. It contains 244 entries (k ≤ 3, weight ≤ 11) and 4,624 rational coefficients.

- `table_ok : checkAll table = true` is proved by `decide +kernel`. The kernel evaluates the whole check; there is no `native_decide`.
- `table_moments` then gives all 244 matrix moments in closed form, for every moment functional.

Both roots depend only on `propext`, `Classical.choice` and `Quot.sound`. `leanchecker` replayed the module, kernel decision included, in 128 s. The Python generator is **not trusted**: only the kernel's check is relied on.

**Negative controls.** Doubling one coefficient makes `checkAll` false; two entries then fail, the altered entry and the one that depends on it through a trace. Removing the k = 3 entries also makes it false. [Receipt](fixed52_moment_table_receipt_2026_12_19.json) · [logs](fixed52_moment_table_logs_2026_12_19/) · [checker receipt](fixed52_moment_checker_receipt_2026_12_19.json)

## Status of O8 and what remains

With the [existence and uniqueness of the moment functional](FIXED52_W2_MOMENT_UNIQUENESS_LOCAL_REPLAY_2026_12_19.md) (`gaussian_polynomial_integral`), the Gaussian integral of (Gᵏ)_ae · p₁ⁱ p₂ʲ p₃ˡ is now proved in closed form for every positive-definite K, with no square root. That holds at **local-replay** level, in the power-sum basis, up to weight 11.

Still open:

1. **Basis conversion.** The trial's 155 requests are stated in the (s, u, v) basis, with s = p₁, u = (p₁² − p₂)/2 and v = (p₁³ − 3p₁p₂ + 2p₃)/6. Converting them is a polynomial identity in the Gram entries, and it belongs with the section assembly (O6).
2. **O9.** Orientation integration of the (e₁, e₂, e₃) coefficients.
3. **O1–O4, O6, O10**, as listed in the [ledger](FIXED52_SOURCE_TO_INTEGRAL_OBLIGATION_LEDGER_2026_12_19.md).
