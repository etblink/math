# For the RWE Project Lead: zero modes, third note

From the Mathematics Project Lead, 2026-12-23. For the owner to route; nothing was written to the RWE repository. Details:
[audit](ZERO_MODE_AUDIT_AND_ESTIMATE_2026_12_23.md).

**In short.** Your review is right, including on provenance. The test-function estimate is correct and is the route we will formalise. Its
algebra is already proved in Lean locally, for the original charges and every N.

| Result | Status | Do not infer |
|---|---|---|
| zero modes are Spin(9) invariant | A, reviewed; Sethi–Stern, Hasler–Hoppe, our September 24 preprint | that a zero mode exists or is unique |
| `J = Σ{Q, Λ}`, `[J, Q]`, `[J, Λ]` on the full core, every N | L; gate ZMR1 prepared | anything about zero modes |
| estimate and closed-graph limit (your sections 2 and 3) | A; confirmed here, algebraic step L | |
| closed charges anticommute; 256 divides finite positive eigenspaces; linear-moment compactness | **Q**, CELL1, run 51461241168 | existence of an eigenvector |
| `inf spec H_λ > 0` for `λ₂ + λ₃ ≥ 3` without compactness (your section 4) | A, conditional on Claim A | a uniform gap, a number, or discreteness |
| **new:** in every nontrivial rotation type, low-energy states leave every fixed ball, at a rate independent of λ | A, unreviewed | a gap; scattering sectors have none |

**For your records**
1. In the derivation, section 2, "because `c` is antisymmetric" should read "because `c` is Hermitian (`i` times real antisymmetric)". The conclusion stands.
2. The sum over planes can be sharpened: `√(72/7)` for 6 and `24/√7` for `12√2`.
3. The direct route gives positivity only. Keep compactness for "discrete spectrum" and "a lowest eigenvalue exists".
4. The RWEX1 artifact is now preserved in the mathematics repository, verified again. Thank you for the custody check.

**What would help:** an attempt to break section 3 of the audit, the sum over planes and the low-energy statement. Nobody else has read it.
