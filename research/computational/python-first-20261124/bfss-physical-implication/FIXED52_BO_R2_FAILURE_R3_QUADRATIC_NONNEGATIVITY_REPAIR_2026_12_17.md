# FIXED52-BO R2 failure / R3 quadratic nonnegativity repair — 2026-12-17

Status: **R2 RED; R3 unqualified pending exact strict replay**.

## Evidence

- R2 candidate: `3cc15324061cc31c2d97dd98946875919dcddb68`; template blob `569a22f60f2c619d4545dbb39a59fa5c8e30f522`.
- Run [50166536055](https://github.com/etblink/math/actions/runs/50166536055), job 154703137363, attempt 1.
- Dependency build: 9552 jobs, success; exact BN closure restoration passed (1236 modules; existing frozen donor).
- Compile failed at `diagnostics/Fixed52ExchangeChunks/TrialIntegrability.lean:177:8`, with a single application type mismatch: `norm_nonneg ?m.299` provides `0 ≤ ‖?m.299‖` but the goal is `0 ≤ |c| * ‖gaussianProfile (widths r.width) X‖ * ‖originalRow M v r X‖`.
- Six of eight root reports contained only propext, Classical.choice, Quot.sound, including both row-level derivative bounds/integrability and the full trial derivative integrability. The two quadratic-weight roots contained elaborator-generated sorryAx; neither is accepted. Compilation exited 1; fresh final kernel replay and strict sentinel did not run. No BO qualification or promotion.
- Receipt artifact 17173795953 (SHA-256 `8f9d84394f7e14876327090a1a5987819d6eb1c6aafcf2092674395928f3b6de`); proof/closure artifact 17173501056 (SHA-256 `c4778c9cb332b183fa496c917e1db3504fe70bc201432d81318c08cfab2af34a`). These are failure artifacts, not green donors.

## R3 repair

Source commit `5c4d509ca864e767c7b4593f1241eb63c979623f`, blob `f3353976e9340efe4ecec8e592bba166a2ed5b85`. Replace the erroneous single norm nonnegativity proof in the outer multiplication inequality with nested `mul_nonneg` on the absolute coefficient and the two norms. This proves the exact product shown in Lean's diagnostic; the separate radius-power nonnegativity proof is retained. The mathematical statement, all eight root declarations, finite-list assembly, Gaussian envelope, existing donor, timeout and strict checks are unchanged. No new axioms, relaxed guards, or heartbeat increases.

Re-run the same exact-candidate BO workflow on main. Require clean compilation, eight allowed-axiom root reports, fresh kernel replay, hash-preserved 1237-module closure, and `BFSS_FIXED52_BO_TRIAL_INTEGRABILITY_STRICT_GREEN`. Until then the candidate remains unqualified. No local full Lean build was performed for R3.
