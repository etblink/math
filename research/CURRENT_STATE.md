# Current state

**As of 2026-12-24, gate CLA7 prepared.** One page, replaced in place at the end of every session. History belongs in dated records, not here.
Labels: **Q** qualified in CI with a GREEN receipt · **L** local strict Lean, not qualified · **A** analytical · **C** exact finite computation.
Only a receipt confers Q. A successful run without an assessed receipt does not.

## The question

Does the original paired SU(2) BFSS Hamiltonian have a nonzero normalizable zero-energy state? **Open as a theorem.** An audited computer-assisted argument (A + C) gives a squared overlap of at least
about 0.00445. No uniqueness or physical conclusion is claimed anywhere. `H` has no spectral gap (Q).

## Track 1: existence through the 52-term trial

| | Status | Record |
|---|---|---|
| Zero-energy vector exists **if** seven finite identities ("O5") hold for the seed | Q | [FIXED52-BW](computational/python-first-20261124/bfss-physical-implication/FIXED52_BW_INTEGRATED_GREEN_2026_12_21.md) |
| Weakest endpoint: `66·literalA < 25·literalMass` suffices | Q | [FIXED52-BX](computational/python-first-20261124/bfss-physical-implication/FIXED52_BX_AUX_ENDPOINT_GREEN_2026_12_21.md) |
| The seed is the unique invariant fermion vector, up to scale | Q | [FIXED52-BY](computational/python-first-20261124/bfss-physical-implication/FIXED52_BY_GREEN_2026_12_23.md) |
| **O5 itself** | A + C, not native Lean. **The only open premise.** Deferred for kernel cost. | [checkpoint](computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_RESEARCH_CHECKPOINT_2026_12_22.md) |

## Track 2: rotation sectors (active)

| | Status | Record |
|---|---|---|
| Every zero mode is rotation invariant | Q | [ZMI1](zero-modes-20261223/ZMI1_GREEN_2026_12_23.md) |
| Closed charges anticommute; compactness from a linear moment | Q | [CELL1](colour-cell-20261223/CELL1_GREEN_2026_12_23.md) |
| Low-energy non-singlet states leave every ball | L | [assessment](zero-modes-20261223/GEMINI_ROTATION_REVIEW_ASSESSMENT_2026_12_23.md) |
| Frozen energy at least `√2 r (λ₂ + λ₃ − 2)` for whole rotation types, on slices along one axis | Q | [CLA1](claim-a-20261223/CLA1_GREEN_2026_12_23.md) |
| **Claim A inequality:** `c∫\|x\|\|f\|² ≤ q(f) + C∫\|f\|²` for rotation types with `λ₂ + λ₃ ≥ 3` ("heavy"), on the smooth core; compactness; `q(f) ≥ ε‖f‖²` with one `ε > 0` | Q | [CLA2](claim-a-20261223/CLA2_GREEN_2026_12_24.md) |
| **Heavy sector:** the charge form closed from the heavy core functions has discrete spectrum, a smallest eigenvalue `l₀ > 0` and complete eigenvectors; the sector is not zero. Not a gap of `H` | Q | [CLA3](claim-a-20261223/CLA3_GREEN_2026_12_24.md) |
| **`H` has infinitely many positive eigenvalues, tending to infinity, with normalizable eigenvectors.** Known (family 270); new is the machine-checked proof | Q | [CLA4](claim-a-20261223/CLA4_GREEN_2026_12_24.md) |
| **Infinitely many rotation-invariant bound states of `H`, energies positive and tending to infinity.** No hypotheses | Q | [CLA5](claim-a-20261223/CLA5_GREEN_2026_12_24.md) |
| **The spectrum of `H` is `[0, ∞)`**, so no gap above zero. Known since 1989; new is the machine-checked proof | Q | [CLA6](claim-a-20261223/CLA6_GREEN_2026_12_24.md) |
| Superpartners of heavy eigenvectors are eigenvectors, also in light types (`λ₂ + λ₃ ≤ 2`) | Q, CLA5 | [light types](claim-a-20261223/LIGHT_TYPES_2026_12_24.md) |
| **The discrete part `K`:** the closed space generated from the heavy functions by the charges. On `K` the spectrum is discrete and positive, on its complement still `[0, ∞)`; zero-energy states are orthogonal to `K` | L, gate CLA7 | [record](claim-a-20261223/DISCRETE_PART_2026_12_24.md) |
| `K` is the sum of the multiplets `S ⊗ R` with `R ≠ (ℓ,0,0,0)` | A, one author | light types |
| Multiplets with `R = (ℓ,0,0,0)` (scattering expected for even `ℓ` only), and zero energy | open | light types, section 4 |

## Next

1. **CLA7 awaits the owner's dispatch** ([contract](claim-a-20261223/CLA7_CONTRACT_2026_12_24.md)). No successor gate before it is assessed.
2. Next gate that builds the BW targets compiles `BFSSFixed52SeedRecords` alone first ([why](claim-a-20261223/CLA5_GREEN_2026_12_24.md)).
3. O5 stays deferred.

## Before you derive or prove anything

```sh
node research/maintenance/rska-pilot/network.mjs find "part of a name"   # 8,907 declarations and 452 records, by substring
node research/maintenance/rska-pilot/network.mjs frontier                # open obligations with donors
node research/maintenance/rska-pilot/network.mjs negative PE-FIXED52-BY  # failed attempts for one result
node research/maintenance/rska-pilot/network.mjs evidence "literal text" # every research and contributions memo
```

Also search `preprints/` and [foundations](foundations/README.md). At least two results were derived again in December because the earlier record was not found.

**Do not repeat:** enclosures, packed integers or degenerate fixtures as shortcuts to O5 ([record](computational/python-first-20261124/bfss-physical-implication/FIXED52_PACKED_BENCHMARK_AND_STRUCTURAL_INQUIRIES_2026_12_21.md)) ·
gauge-invariant cut-offs for fixed-colour cells · the centrality-first W0C2B2 proof · G18HBD42 as one composite proof ([diagnosis](computational/python-first-20261124/bfss-physical-implication/G18HBD42_R6_RED_DIAGNOSIS_2026_12_02.md)).

## Where to go

| You want | Read |
|---|---|
| to run a session, dispatch a gate or write a receipt | [operating procedure](maintenance/PROJECT_LEAD_OPERATING_PROCEDURE_2026_12_19.md) |
| how we got here, day by day | [handoff](maintenance/PROJECT_LEAD_HANDOFF_2026_12_23.md), newest section last; [earlier](maintenance/PROJECT_LEAD_HANDOFF_2026_12_19.md) · [roadmap](../BFSS_ACTIVE_ROADMAP.md) |
| the receipt, commit, sources or failures behind a result | [qualification ledger](maintenance/housekeeping-20261223/README.md) |
| Hopf, quantum information, Standard Model or other tracks | [research library](README.md) |
