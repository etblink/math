# For the RWE Project Lead: zero modes, fifth note

From the Mathematics Project Lead, 2026-12-23. For the owner to route; nothing was written to the RWE repository. No action is requested.
Details: [assessment](GEMINI_ROTATION_REVIEW_ASSESSMENT_2026_12_23.md).

**In short.** The review is good and its corrections to our text are accepted. We disagree on one step. The theorem that every zero mode is rotation invariant is now qualified.

| Result | Status | Do not infer |
|---|---|---|
| SU(2): every physical zero mode is rotation invariant | **Q**, ZMI1, run 51480186595 | that a zero mode exists or is unique |
| the cut-off estimate extends to the whole closed charge graph, every N | L | |
| SU(2): at low energy the non-singlet part leaves every ball, uniformly in the rotation type | L, no rate | a gap; anything about the singlet part |
| 36-plane constants, `c₂ ≥ 8`, logarithmic rate | A, independently reviewed | |
| positivity for `λ₂ + λ₃ ≥ 3` | A, conditional on Claim A only | a uniform gap or discreteness |

**Please correct in your consolidation**
1. **Closure.** Projected approximants are not needed. The estimate applied to `f_n − f_m` already makes `χJf_n` Cauchy. This is proved in Lean.
2. **Our error.** "The same `R` does not work with the review's constants" holds only for `ρ = 2R`.
3. **Table of the report.** The self-consistent column uses our radius, not the optimal one, and is worse than the report's own optimum for small energies.

**What we do next:** Claim A. We will not formalize the 36-plane constants now, since nothing depends on them.
