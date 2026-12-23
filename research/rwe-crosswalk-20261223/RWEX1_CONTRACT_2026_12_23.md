# RWEX1 candidate contract (2026-12-23)

**Status: prepared, not dispatched.** Nothing here is qualified until a run is verified. One job; no artifacts consumed.

| Module | Root | Statement |
|---|---|---|
| `RotationalEnergyBound` | `rotational_bound` | For spatial vectors `x a, p a` (`a : Fin 3`, any finite dimension), any unit colour vector `n`, any orthonormal family of planes `(e k, f k)` and any `Λ` bounding `L = x pᵀ − p xᵀ` on orthonormal pairs: `√2 ‖x n‖ (Σ L(e k, f k) − Λ) ≤ ½ Σ‖p a‖² + Σ_{a<b} |x a ∧ x b|²` |
| | `rotational_bound_three` | in a normal form with plane momenta `λ₁ ≥ λ₂ ≥ λ₃`: `√2 ‖x n‖ (λ₂ + λ₃) ≤ E` |
| | `normalForm_card_le_three` | at most three plane momenta are nonzero |
| | `rotational_bound_sharp` | no constant above √2 works (explicit family in ℝ⁹, all three momenta equal) |
| `RotationalSourceBinding` | `source_potential`, `source_rotational_bound` | the potential above is `pairedAlgebraData.deformedBosonicPotential 1 0`; the bound for it |
| `TangentialMode` | `tangential_solution` | if `f'' = −r²f`, `r² = b² + v²t²`, `b ≠ 0`, then `g = (f' − (v²t/b²)f)/r` solves `g'' = −(r² + 3b²v²/r⁴)g` |
| | `wronskian_scaling` | `W(g, k) = (1 + v²/b⁴) W(f, h)` |
| `MixedAnticommutators` | `mixed_anticommutator` | `Q_a Q_b f + Q_b Q_a f = 0`, `a ≠ b`, on the original gauge-invariant smooth core |

**Reused, not rebuilt:** `deformedBosonicPotential_one_zero_eq_wedge` (P2C0, run 43169341680), `weightedSquarePoint`
(CSQ-E0b0, run 45491739968).

**Representation bindings and limits.**
- Colour basis: normalised Pauli, `f = √2 ε`, unit mass. In other normalisations √2 changes.
- The normal form is a hypothesis. That a real skew matrix has one is the classical spectral theorem, not proved here.
- Classical phase-space inequality. No conservation law, quantum operator, fermion or spectrum appears in it.
- The mode result concerns two differential equations on a straight path. That the second is the Gauss-reduced in-plane mode
  is RWE's hand derivation, not part of the statement.
- The anticommutator is a core statement; no closed-domain or eigenspace conclusion.

**Gate.** [`qualify_rwex1.py`](qualify_rwex1.py) (adapted from the GREEN W0C2B3 qualifier): `preflight`, `oai`, `build`; workflow
[`bfss-rwex1-rotational-bound-strict.yml`](../../.github/workflows/bfss-rwex1-rotational-bound-strict.yml), dispatch-only, main-only.
Sentinel `BFSS_RWEX1_STRICT_PASS`, four `MODULE … PASS` lines.

**Local evidence (L), 2026-12-23.** All three modes passed with the exact qualifier: strict compile and stock `leanchecker` replay of
the four modules (36, 30, 26, 186 s); every root uses only `propext`, `Classical.choice`, `Quot.sound`.
[Receipt](rwex1_local_receipt.json).
