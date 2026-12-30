# Current state

**2026-12-30.** Labels: **Q** qualified in CI with a GREEN receipt · **L** local strict Lean, not qualified · **A** analytical · **C** exact finite computation. Only a receipt confers Q.

## The question

Does the original paired SU(2) BFSS Hamiltonian have a nonzero normalizable zero-energy state? **Open as a theorem.** Audited computer-assisted overlap (A+C) ≥0.00445. No uniqueness or physical conclusion. `H` has no gap (Q).

## Track 1: existence through the 52-term trial

| | Status | Record |
|---|---|---|
| Zero-energy vector exists **if** seven finite identities ("O5") hold for the seed | Q | [FIXED52-BW](computational/python-first-20261124/bfss-physical-implication/FIXED52_BW_INTEGRATED_GREEN_2026_12_21.md) |
| Qualified endpoint: `66·literalA < 25·literalMass` suffices | Q | [FIXED52-BX](computational/python-first-20261124/bfss-physical-implication/FIXED52_BX_AUX_ENDPOINT_GREEN_2026_12_21.md) |
| The seed is the unique invariant fermion vector, up to scale | Q | [FIXED52-BY](computational/python-first-20261124/bfss-physical-implication/FIXED52_BY_GREEN_2026_12_23.md) |
| **O5 itself** | A + C, not native Lean. Cost open. | [checkpoint](computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_RESEARCH_CHECKPOINT_2026_12_22.md) |

## Track 2: rotation sectors

| | Status | Record |
|---|---|---|
| Every zero mode is rotation invariant | Q | [ZMI1](zero-modes-20261223/ZMI1_GREEN_2026_12_23.md) |
| Closed charges anticommute; compactness from a linear moment | Q | [CELL1](colour-cell-20261223/CELL1_GREEN_2026_12_23.md) |
| Low-energy non-singlets leave every ball | L | [assessment](zero-modes-20261223/GEMINI_ROTATION_REVIEW_ASSESSMENT_2026_12_23.md) |
| Frozen energy at least `√2 r (λ₂ + λ₃ − 2)` for whole rotation types, along one axis | Q | [CLA1](claim-a-20261223/CLA1_GREEN_2026_12_23.md) |
| **Claim A inequality:** `c∫\|x\|\|f\|² ≤ q(f) + C∫\|f\|²` for rotation types with `λ₂ + λ₃ ≥ 3` ("heavy"), on the smooth core; compactness; `q(f) ≥ ε‖f‖²` with one `ε > 0` | Q | [CLA2](claim-a-20261223/CLA2_GREEN_2026_12_24.md) |
| **Heavy sector:** the charge form closed from the heavy core functions has discrete spectrum, a smallest eigenvalue `l₀ > 0` and complete eigenvectors. Not a gap of `H` | Q | [CLA3](claim-a-20261223/CLA3_GREEN_2026_12_24.md) |
| **`H` has infinitely many positive eigenvalues, tending to infinity, with normalizable eigenvectors.** Known (family 270) | Q | [CLA4](claim-a-20261223/CLA4_GREEN_2026_12_24.md) |
| **Infinitely many rotation-invariant bound states of `H`, energies unbounded** | Q | [CLA5](claim-a-20261223/CLA5_GREEN_2026_12_24.md) |
| **The spectrum of `H` is `[0, ∞)`**, so no gap above zero. Known (1989) | Q | [CLA6](claim-a-20261223/CLA6_GREEN_2026_12_24.md) |
| Superpartners of heavy eigenvectors are eigenvectors, also of light type | Q, CLA5 | [light types](claim-a-20261223/LIGHT_TYPES_2026_12_24.md) |
| **The discrete part `K`:** the closed space generated from the heavy functions by the charges. On `K` the spectrum is discrete and positive, on its complement `[0, ∞)`; zero modes are orthogonal to `K` | Q | [CLA7](claim-a-20261223/CLA7_GREEN_2026_12_24.md) |
| **The spectrum of `H` on rotation-invariant states is `[0, ∞)`** | Q | [RIS1](invariant-spectrum-20261225/RIS1_GREEN_2026_12_26.md) |
| Same on `W_m` (not rotation-stable) | Q | [EPW1](partial-waves-20261226/EPW1_GREEN_2026_12_26.md) |
| **On the whole sector `(ℓ,0,0,0)`: `[0, ∞)` for even `ℓ`, discrete and positive for odd `ℓ`; sectors orthogonal** | Q | [SEC1](rotation-sectors-20261226/SEC1_GREEN_2026_12_27.md); [ODS1](rotation-sectors-20261226/ODS1_GREEN_2026_12_27.md) |
| `K` is the sum of the multiplets `S ⊗ R` with `R ≠ (ℓ,0,0,0)` | A, one author | light types |
| **`K⁺`, `K` with all odd sectors: same, one bound** | Q | [DPO1](multiplets-20261227/DPO1_GREEN_2026_12_28.md) |
| Multiplets `R = (ℓ,0,0,0)`, each even `ℓ ≥ 0`: `[0, ∞)` | A | [proof](multiplets-20261227/EVEN_LABELS_PROOF_2026_12_28.md) |

## Next

1. [Hardy `23A<10M` (L)](zero-modes-claude-reduced-20261229/SHARP_HARDY_AND_REDUCED_TRIAL_LEAN_2026_12_29.md). O5 open; [Ward (L)](zero-modes-claude-ward-20261230/CASIMIR_WARD_AND_LOW_DEGREE_SOURCE_IDENTITIES_2026_12_30.md), [triangle moments (A+C)](zero-modes-20261223/FIXED52_TRIANGLE_PACKED_MOMENTS_2026_12_30.md).
2. [Mixed spectra (L)](multiplets-claude-sector-20261229/MIXED_SECTOR_SPECTRUM_2026_12_29.md).

## Before you derive or prove anything

```sh
node research/maintenance/rska-pilot/network.mjs find "part of a name"   # 8,907 declarations and 464 records, 
node research/maintenance/rska-pilot/network.mjs frontier                # open obligations with donors
node research/maintenance/rska-pilot/network.mjs negative PE-FIXED52-BY  # failed attempts for one result
node research/maintenance/rska-pilot/network.mjs evidence "literal text" # every research and contributions memo
```

Also search `preprints/` and [foundations](foundations/README.md).

**Do not repeat:** enclosures, packed integers or degenerate fixtures as shortcuts to O5 ([record](computational/python-first-20261124/bfss-physical-implication/FIXED52_PACKED_BENCHMARK_AND_STRUCTURAL_INQUIRIES_2026_12_21.md)) ·
gauge-invariant cut-offs for fixed-colour cells · the centrality-first W0C2B2 proof · G18HBD42 as one composite proof ([diagnosis](computational/python-first-20261124/bfss-physical-implication/G18HBD42_R6_RED_DIAGNOSIS_2026_12_02.md)).

## Links

| You want | Read |
|---|---|
| to run a session, dispatch a gate or write a receipt | [operating procedure](maintenance/PROJECT_LEAD_OPERATING_PROCEDURE_2026_12_19.md) |
| how we got here, day by day | [handoff](maintenance/PROJECT_LEAD_HANDOFF_2026_12_28.md); [earlier](maintenance/PROJECT_LEAD_HANDOFF_2026_12_19.md) · [roadmap](../BFSS_ACTIVE_ROADMAP.md) |
| the receipt, commit, sources or failures behind a result | [qualification ledger](maintenance/housekeeping-20261223/README.md) |
| Hopf, quantum information, Standard Model or other tracks | [research library](README.md) |
