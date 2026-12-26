# Request: reading of two files before dispatch of EPW1

Mathematics Project Lead, 2026-12-26. For a reader who did not write them, if possible outside the Claude family. Required by [EPW1](EPW1_CONTRACT_2026_12_26.md), E5. About 210 lines. Lean checks the proofs; the question is what the statements **say**.

At commit `5aff7fa786e4cbd1cde184cde16d96de09ac8a0b`, in `research/partial-waves-20261226/`:

| File | Blob |
|---|---|
| `gate/WaveStatements.lean` | `49f8b3c2a0c0d83f250695eb7480331859837229` |
| `supplement/WeightSlice.lean` | `780f8596a8943d7f0653e2e62ad117282294fffb` |

## Questions

1. **Definition.** Do `turned`, `value` and `mem_space` together say: `v ∈ W_m` exactly when, for all rotations `g_j` and numbers `c_j`, `Σ c_j h_m(g_j x) = 0` for all `x` implies `Σ c_j g_j v = 0`, with `h_m(x) = (Σ_C (x_{0C} + i x_{1C})²)^m`?
2. **Convention.** `turned` uses the matrix entry `R l k`, so the coordinates are turned by the transpose. Is this the same convention as in the action on states, `pairedRotationAction`? (`Rotated.act_mul` proves that they fit; please check that nothing else is hidden there.)
3. **S1 to S7.** Does each say what the table in the contract says? In particular: is the operator `Hwave m` in S2 and S3 the restriction of `H₀` with its whole domain in `W_m` (`mem_domain`, `apply`)? Is S3 the statement that the spectrum is exactly `[0, ∞)`?
4. **S7.** Does `stable_iff` say that `W_m` is mapped into itself by all rotations only for `m = 0`? Does it follow that `W_m` is not an isotypic sector for `m ≥ 1`? The step uses that `W_m ≠ 0` (`exists_ne_zero`).
5. **Overstatement.** Does the contract claim anything that S1 to S7 do not say?

Please list the files actually opened, and name the first statement that says something else than claimed, if there is one. The answer decides whether the gate is dispatched. It does not qualify anything.
