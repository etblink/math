# FIXED52 O8 + O9 — the full moment-and-orientation chain through Lean-proved formulas (exact check)

December 19, 2026 Pacific. Project Lead record. Evidence type: **exact computation**. This is not a Lean result.

**Question.** Do the formulas now proved in Lean, taken literally, reproduce every integrated moment that the pinned audit uses to assemble the trial's margin?

**Method.** [`explore_o9_orientation_chain.py`](local-exact/explore_o9_orientation_chain.py) replays the [pinned audit](local-exact/audit_mgf_integral.py), reading the reconstruction from the committed November 28 archive. It records every call `moment(w1, w2, e, p, kind)` together with the value the audit computed. It then recomputes each value using only the following:

1. **The power-sum moment table.** These are the same values that `table_ok` checks in the kernel ([step 8](FIXED52_W2_MOMENT_TABLE_LOCAL_REPLAY_2026_12_19.md)). They are converted to the audit's (s, u, v) basis by s = p₁, u = (p₁² − p₂)/2 and v = (p₁³ − 3p₁p₂ + 2p₃)/6.
2. **The inverse invariants and contractions** of [O9 step 1](FIXED52_O9_PAIR_INVERSE_LOCAL_REPLAY_2026_12_19.md): `inv_trace`, `inv_e2`, `inv_det` with `pm_*`, and `uu1/uu2/vv1/vv2/uv1/uv2`.
3. **The integrand family** t^{2r}/(Δ^{4+L}√Δ)/γ^q of `sphere_rational_replay`, and the Lean definition of `rationalOrientation`, replicated term for term.

**Result** ([receipt](fixed52_o9_orientation_chain_check_2026_12_19.json)):

- All **1,220** audit calls (A 360, B 368, BA 200, scalar 292) match exactly, across all four width pairs: 0 mismatches.
- **Negative control:** perturbing the coefficient of t² in uᵀK⁻¹u gives 476 mismatches.

**Consequence.** The O9 Lean statement is fixed, and no new mathematics is needed. For each width pair and each table entry contracted by kind, the z-integral of the moment times det K(z)^{−9/2} equals `gaussianCommonScale b` × Σ coefficient · `rationalOrientation`. Every factor is already proved: `table_moments`, `gaussian_polynomial_integral`/`weighted_moment_reduction`, the step 1 formulas, `pair_integral` and `sphere_rational_replay`.

What remains is Lean engineering:

- a computable orientation evaluator, with its sum decided by the kernel;
- integrability and linearity of the finite sum under `law.prod law`;
- the (s, u, v) ↔ power-sum identity for the Gram matrix, in particular det G = (p₁³ − 3p₁p₂ + 2p₃)/6.
