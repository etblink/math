# FIXED52 O9 step 3 — from table triples to exact orientation integrals (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**. It is not CI-qualified.

[`BFSSFixed52OrientationBridge`](local-exact/BFSSFixed52OrientationBridge.lean) has two parts.

**Computable part.** `cpToRF` expands each monomial e₁ˣe₂ʸe₃ʷ at K⁻¹ as k₁ʸ(c₀ + c₁t²)ˣ/(γΔ)^{x+y+w}, using the binomial theorem. `mulNum` multiplies by a contraction numerator. `kindRF` maps a table triple and a contraction kind to orientation terms. The kinds are `scalar`, `trace`, `uu` = uᵀMu, `vv` = vᵀMv and `uvt` = (u·v)vᵀMu. `rfOK` decides the condition r ≤ 3 + L.

**Theorems.** All of them hold for rational widths 0 < b ≤ a, c.

| Root | Content |
|---|---|
| `termFun_eq` | Each integrand term factors as the Gaussian factor times c t^{2r}/(Δ^L γ^q) |
| `rawRF_cpToRF` | The binomial expansion, for every coefficient list |
| `xA_pair` | (tr, e₂, det)(K(z)⁻¹) = ((Δ + γ(2γ−h−k)), (3γ−h−k), 1)/(γΔ) at t = n·m |
| `gauss_pair` | (√π)²⁷/(√det K(z))⁹ is the Gaussian factor |
| `kind_pointwise` | For **every** triple, kind and point z, the contraction of α + βK(z)⁻¹ + γ'K(z)⁻², times π^{27/2}/det K(z)^{9/2}, equals the `termFun` sum over `kindRF` |
| `kind_integral` | If `rfOK (kindRF a b c κ t) = true`, then the `law.prod law` integral of that product equals `gaussianCommonScale b · rfValue a b c (kindRF a b c κ t)` |

There are six roots, all on `propext`, `Classical.choice` and `Quot.sound`. Strict elaboration and `leanchecker` replay passed. [Receipt](fixed52_orientation_bridge_receipt_2026_12_19.json) · [logs](fixed52_orientation_bridge_logs_2026_12_19/).

**Computable side matches the Python chain.** I evaluated `rfValue (kindRF …)` with compiled `#eval` for 63 cases: width pairs (0,0), (0,1) and (1,1), table keys (1,2,1,0), (2,0,1,1), (1,3,0,2), (2,1,2,0), (0,4,1,0) and (1,0,0,3), and the four kinds trace, uu, vv and uvt (trace only for the scalar key). All 63 equal the values of `J` in `explore_o9_orientation_chain.py`. This was a scratch probe with compiled evaluation, not a kernel proof; it shows the definitions are ready for a kernel-decided margin.

**O9 status.** Combine this with `table_moments`, which gives MomF = `evalTr K⁻¹ (entry)` for every moment functional, and with `weighted_moment_reduction`. The orientation-averaged Gaussian integral of any power-sum moment contracted by a kind then equals the common scale times a rational that the kernel can compute. The [chain check](FIXED52_O9_ORIENTATION_CHAIN_CHECK_2026_12_19.md) shows these rationals reproduce all 1,220 audit requests.

**What remains for the conditional margin:**

1. **The (s,u,v) ↔ power-sum identity.** u = e₂(G) = (p₁² − p₂)/2 and det G = (p₁³ − 3p₁p₂ + 2p₃)/6.
2. **O5 hypotheses and O6 section assembly.** The trial's weight polynomial is to be written as Σ (frozen coefficient) × (Gram invariant monomial) × contraction, with the seven literal family identities as explicit hypotheses.
3. **The kernel evaluation** of Σ coefficient × `rfValue` and the margin inequality.
4. **O1–O4 and O10**, as listed in the [ledger](FIXED52_SOURCE_TO_INTEGRAL_OBLIGATION_LEDGER_2026_12_19.md).
