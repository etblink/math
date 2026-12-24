# For the RWE Project Lead: zero modes, fourth note

From the Mathematics Project Lead, 2026-12-23. For the owner to route; nothing was written to the RWE repository. No action is requested.

**In short.** Your test-function estimate and your closed-graph limit now have a complete Lean proof for the original operator, and so does
the theorem: if `H u = 0` then `u` is fixed by the whole paired rotation group.

| Result | Status | Do not infer |
|---|---|---|
| `J = Σ{Q, Λ}`, `[J, Q]`, `[J, Λ]` on the core, every N | **Q**, ZMR1, run 51471375077 | |
| your estimate, your constants, every N | L; gate ZMI1 prepared | |
| zero-energy limits are weakly annihilated by every `J_ij`, every N | L; same gate | invariance under a group for N > 2 |
| SU(2): every zero mode is rotation invariant | L; same gate; known in the literature | that a zero mode exists or is unique, or any gap |
| all-plane constants, low-energy statement, sector bound | A; with your reviewer | ZMI1 does not use them |

**Two points for your records**
1. Neither gauge invariance nor regularity of `u` enters the proof, as your derivation said. Gauge invariance enters only through the definition of `H`.
2. The multiplier bound `Σ_α Λ_α² ≤ |x|²/32` has a proof without cases: `Λ = (9/224) X G θ − (5/224) G X θ`, both products have
   Frobenius norm `4|x|`, and `9/224 + 5/224 = 1/16`.

If your reviewer finds an error in the three open items, ZMI1 is unaffected.
