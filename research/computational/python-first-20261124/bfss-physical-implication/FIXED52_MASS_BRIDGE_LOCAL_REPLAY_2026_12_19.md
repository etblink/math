# FIXED52 mass bridge (O2 for the mass, O5 mass as hypothesis): local Lean replay

Date: 2026-12-19 (Pacific). Evidence label: **L** (local strict elaboration and `leanchecker` replay). Not CI-qualified. Option B (owner decision): the literal family identities stay explicit hypotheses.

## Result

Module [`local-exact/BFSSFixed52MassBridge.lean`](local-exact/BFSSFixed52MassBridge.lean) (blob `160dbd5175d21496a2da05c144c9121a8092fd3a`), on top of the O1 profile binding and the BV-qualified trial contributions.

For **any** real functions `s u` on `Boson 2` and **any** cores `core : Family → ℕ → Boson 2 → Fermion 2`, write `ψ = trial s u core gaussianProfile`. That is the native 52-row trial (`BFSSFixed52LiteralFirstJet.trial`) with the native profile. Group the native rows by section `secOf ρ = (ρ.width, ρ.degree)`. Then define:

* `rowPair l r x = Σ_{ρ∈l} Σ_{ρ'∈r} c_ρ c_ρ' ⟪rowPolynomial ρ x, rowPolynomial ρ' x⟫_ℝ`. The real inner product is `Re⟪·,·⟫_ℂ`.
* `massPoly l r x = Σ_{(co,k) ∈ massPair l r} co · (sⁱ uˡ vⁿ)(x)`. This is the frozen `mass` record of the pair, through the audit rule's mass contributions. Here `s, u, v` are the local Gram polynomials `sP, uP, vP`.

| Theorem | Statement |
|---|---|
| `norm_sq_expand` (O2, mass part) | `‖ψ x‖² = Σ_{(l,r)} F_l(x) F_r(x) · rowPair l r x` over the 256 ordered section pairs, with `F_l = gaussianProfile (wd l.1)` |
| `mass_term` | For every pair and every frozen mass key: `x ↦ F_l F_r · (sⁱuˡvⁿ)(x)` is integrable, and its integral is `Jint k`. The proof uses `profile_product`, the local chain's integrability (`weighted_integrable`) and Fubini (`weighted_swap`) |
| `mass_bridge` | **Hypothesis O5 mass:** `rowPair l r = N · massPoly l r` pointwise for all 16 × 16 ordered pairs, one common real `N`. **Conclusion:** `∫ ‖ψ‖² = N · massLoc` |
| `native_s`, `native_u` | `sP(x) = invariantS (trialCoordinates x)` and `uP(x) = invariantU (trialCoordinates x)`. The hypothesis's `s, u` are therefore the native invariants, and only `v = det G` is local |
| `gaussian_mass_bridge` | `mass_bridge` for `originalGaussianTrial M v`, any `M` and seed `v`. `literalMass` is the instance `M = pairedAlgebraData`, `v = originalFixed52Seed` (by definition; the unfolding needs the BT closure, so it is left to the next CI integration) |

The kernel decides the following facts (`decide +kernel`):

* the native rows lie in the 16 audit sections, which are duplicate-free;
* native and audit widths agree;
* every section has `0 < b ≤ a` with the common `b = 29/20`;
* every mass key carries its pair's widths, Gram power 0 and the scalar kind;
* `cMass` is the concatenation of the per-pair mass lists in assembly order.

Root axioms: only `propext`, `Classical.choice`, `Quot.sound`.

## What is and is not established

* Established (**L**): the trial expansion and section regrouping, the Gaussian integrals of every mass term, the Fubini step, and the identification with the BV-qualified `massLoc`. These hold for arbitrary cores. **O5 mass is the only premise.**
* Not established: O5 mass itself. The engine [`fixed52_section_mass_engine_2026_11_28.mjs`](fixed52_section_mass_engine_2026_11_28.mjs) checks its own integer core vectors, scaled per core by `2^(4−⌊deg/2⌋)` and divided by `330²·256·8072064·(1+(d mod 2))`, against the frozen cross table. Opposite-parity pairs vanish exactly. The native cores carry explicit `1/√2` factors: one per `Z` application, in `Φ`, `1/(2√2·330)` in `H3`, and `√2` in each `θ` of `originalTrialK`. The engine's parity divisor is consistent with one common `N`. But that the native `originalTrialCore` equals the engine vectors up to these factors has **not** been checked. This is the first open question for O5 mass.
* Not established: the H and aux bridges. They need the charge action (O3) and the weighted integration by parts (O4) as well as O5 for the other six families.

## Replay

`research/maintenance/tools/local_lean_strict.sh research/computational/python-first-20261124/bfss-physical-implication/local-exact OUT BFSSFixed52MassBridge`, with the earlier local-exact oleans in `OUT`. Lean exit 0, `leanchecker` exit 0, 81 s, olean SHA-256 `81099b30031b20631abdb539bd503b798e4da6e99c499b9b5f4a3f951c7c84f7`. Receipt: [fixed52_mass_bridge_receipt_2026_12_19.json](fixed52_mass_bridge_receipt_2026_12_19.json); logs: [fixed52_mass_bridge_logs_2026_12_19](fixed52_mass_bridge_logs_2026_12_19/).
