# CLA6 candidate contract (2026-12-24)

**Status: GREEN, run 51712582034 ([receipt](CLA6_GREEN_2026_12_24.md)).** All earlier gates were GREEN and assessed before dispatch (last: [CLA5](CLA5_GREEN_2026_12_24.md)). One job, no artifacts consumed. Sentinel `BFSS_CLA6_STRICT_PASS`, 71 `MODULE … PASS` lines, 3 `CONTROL … REJECTED as expected` lines.

**Setting.** `H` is the upstream operator `originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData`, as in CLA4 and CLA5.

**Main statement** (`SpectrumIff.main_theorem`, no hypotheses). For every real `E`: there is `c > 0` with `c‖u‖ ≤ ‖Hu − Eu‖` on `dom H`, and `H − E` maps `dom H` onto the whole space, **if and only if** `E < 0`. As `H` is self-adjoint, its spectrum is `[0, ∞)`.

**Second statement** (`FullSpectrum.main_theorem`). For every `E ≥ 0` and `ε > 0` there is `Ψ ∈ dom H` with `‖Ψ‖ = 1` and `‖HΨ − EΨ‖ < ε`.

**Not a new theorem** (de Wit, Lüscher, Nicolai 1989). GREEN would qualify our proof for the operator in this Lean source. [Proof and limits](SPECTRUM_2026_12_24.md).

**What is built.** Everything from source: 58 modules of earlier GREEN gates with equal blobs, and 13 new ones.

| New module | Roots | Content |
|---|---|---|
| `ApproxSpectrum`, `SpectrumCriterion` | `square_approx`, `hamiltonian_criterion` | from one charge on core functions to `H` |
| `ValleyAlgebra`, `ValleyVector` | `cond_exp`, `cond_vec`, `light_vec`, `vec_norms`, `vec_cov` | the fermion state, its equations, norm and covariance |
| `ValleyTrial`, `ValleyProfile` | `trial_compact`, `prof_good`, `trial_cov` | the trial functions |
| `ValleyCharge`, `ValleyDeriv`, `ValleyEstimate` | `charge_valley`, `trial_ray`, `trial_charge` | the pointwise error |
| `ValleyScaling` | `integral_compare` | the norm from below |
| `ValleyNear`, `FullSpectrum`, `SpectrumIff` | `near_all`, `original_near`, `regular_iff`, `main_theorem` | assembly for the original model |

**Controls, run in the gate.** Each edit must make the proof fail, and does so at a mathematical step, not by a name mismatch: `E ≤ 0` in place of `E < 0` in the equivalence; the opposite sign in the fermion state; `2` in place of `√2` in the term of the charge that is quadratic in `x`.

**Limits.** GREEN would not give:

- anything about whether zero is an eigenvalue: no ground state, no uniqueness. Zero is in the spectrum;
- absolute continuity, or the spectrum of a single multiplet;
- anything for SU(N), `N > 2`, or physical claims.

**Local evidence (L):** [receipt](cla6_local_receipt.json), exact [qualifier](qualify_cla6.py), all modes. Workflow: [`bfss-cla6-spectrum-strict.yml`](../../.github/workflows/bfss-cla6-spectrum-strict.yml), dispatch-only, main-only.
