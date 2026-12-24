# Project Lead handoff — December 19, 2026

> **Closed on 2026-12-23.** Continued in the [December 23 handoff](PROJECT_LEAD_HANDOFF_2026_12_23.md).

Baseline `63b7ae5785cb12dc1b8cda4a5dd83059bca07221` (main, 2026-12-19 07:26 Pacific). Incoming Project Lead: Claude (Opus 5.5), assigned by the owner today. Procedure: [Project Lead operating procedure](PROJECT_LEAD_OPERATING_PROCEDURE_2026_12_19.md). This record reconciles navigation and environment facts. It adds no mathematics, Lean, computation or CI, and changes no qualification status.

## 1. Where BFSS existence stands

The root README and the roadmap's obligation list still described the December 11 frontier (KN-COLOR-BIND, then physical membership, then weighted-trial binding). The receipts from December 12–18 supersede that list. Each run below was verified from provider metadata and native logs by the previous Project Lead, as its memo states. I read the memos. I did not download or replay the archives.

| Former obligation | Superseding GREEN receipts |
|---|---|
| Frozen color cancellation | AS–BA chain, then [BB](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BB_GREEN_OPERATOR_BINDING_HANDOFF_2026_12_15.md): `literal_two_planes_zero` over all 256 blocks, 144 exchange orbits and 19,136 records. Then [BC](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BC_GREEN_BD_GAUGE_BINDING_CONTRACT_2026_12_15.md)–[BI](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BI_R2_GREEN_BJ_PROFILE_CONTRACT_2026_12_17.md): `originalSeedCore_actualGauge_forward` |
| Physical membership | [BJ](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BJ_R2_GREEN_BK_PHYSICAL_MEMBERSHIP_HANDOFF_2026_12_17.md), [BK](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BK_R2_GREEN_BL_DOMAIN_REUSE_HANDOFF_2026_12_17.md): `original_fixed52_physical`, `normalized_fixed52_physical_unit` |
| Bind the weighted trial | [BL](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BL_R2_GREEN_BM_GAUSSIAN_DERIVATIVE_HANDOFF_2026_12_17.md)–[BQ](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BQ_R2_GREEN_NATIVE_DOMAIN_MILESTONE_2026_12_18.md) (native charge-form domain, unit norm), [BR](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BR_R1_GREEN_QUANTITATIVE_ENERGY_HANDOFF_2026_12_18.md) (energy), [BS](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BS_R2_GREEN_BT_WEIGHTED_INTEGRAL_HANDOFF_2026_12_18.md) (weighted graph), [BT](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BT_R2_GREEN_QUANTITATIVE_MARGIN_HANDOFF_2026_12_18.md) (exact integrals; at ε = 1/4 the ratio threshold is equivalent to `25M − 66(A + H/16) > 0`) |

The [post-BT audit](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BT_POST_QUALIFICATION_ENDPOINT_AND_SCALAR_SOURCE_AUDIT_2026_12_18.md) also records the following. AL already proves unconditional Haar-fixedness of the same normalized trial. G18HBD68E (independent) discharges the aggregate Hardy premise, and `original_kernel_of_fixed_weighted_trial` consumes it.

**Remaining native gaps, as I read the receipts:**

1. **The strict literal scalar margin.** This is the numerical inequality `25M − 66(A + H/16) > 0` for the literal integrals, or the common-scale bound in the [December 19 endpoint handoff](../computational/python-first-20261124/bfss-physical-implication/FIXED52_SCALAR_MARGIN_AND_ENDPOINT_HANDOFF_2026_12_19.md). It is established only by the exact Python and C++ replay and the reviewed analytical premises, not in Lean.
2. **A combined consumer.** BT, AL and G18HBD68E have to be compiled and replayed together. That hasn't been done.

Today's local Lean work is aimed at gap 1. The sphere law, orientation moments, Gaussian volume, weighted moments, first Gram moment, and inverse trace with angular evaluation each passed local replay and have receipts. `BFSSFixed52TraceAssembly.lean` is staged and **not elaborated**. The [trace derivation](../computational/python-first-20261124/bfss-physical-implication/FIXED52_TRACE_ASSEMBLY_DERIVATION_2026_12_19.md) and [error budget](../computational/python-first-20261124/bfss-physical-implication/FIXED52_ENDPOINT_ERROR_BUDGET_2026_12_19.md) are analytical. A symmetric relative error of 1/500 is sufficient for existence alone, and it has not been demonstrated.

Overall status is unchanged: an audited computer-assisted argument with a squared kernel projection of at least about 0.0044495397. It is not an integrated native theorem.

## 2. Environment facts found today

- **Clone and RSKA.** A shallow clone works. RSKA `check` passed (`"result": "PASS"`, 3,018 previous keys, 303 + 122 pins) after I fetched the two snapshot commits by SHA. `frontier` runs, but it still reports `KN-COLOR-BIND` as the next gate, because V6 (December 11) doesn't index AS–BT or the December 19 local records. The only working-tree drift it reports is the roadmap, which is mutable by design.
- **Lean.** Hosts for the toolchain and the Mathlib cache were rejected by the session network allowlist (`releases.lean-lang.org`, `lakecache.blob.core.windows.net`), so no local Lean replay was possible here today. `raw.githubusercontent.com` and GitHub were reachable.
- **CI.** The session `GH_TOKEN` was invalid. Unauthenticated public API reads worked, and dispatch was not attempted. The latest runs are BT R2 GREEN `50391328310` and its R1 failure `50385448743`.
- **Workflows.** 211 are present. All 211 can be dispatched manually, and 27 also have push triggers limited to two non-`main` branches. Details are in the procedure, section 4.

## 3. Time-sensitive risk

Donor closures for the combined consumer live in expiring run artifacts:

- G18HBD68E (`47680604891`) expires **2027-01-05**.
- AL (`48683264259`) expires 2027-01-10.
- BT (`50391328310`) expires 2027-01-17.

The December 19 endpoint handoff says the downloaded ZIP bytes existed only in scratch storage before a restart. Unless the consumer runs before January 5, or the bytes are preserved under the custody rules, the combined replay will have to rebuild G18HBD68E's closure from source.

## 3a. Addendum, 08:30 Pacific: AL depends on AF–AI artifacts

Static import analysis shows AL's Haar-fixedness can't be restored from AL's own artifact. Its closure includes the AJ global assembly, which AL rebuilt from the AF, AG, AH and AI artifacts, and those expire on January 8–9. The owner approved manual dispatch from `main`. The first dispatch is therefore the [donor artifact custody operation](../computational/python-first-20261124/bfss-physical-implication/FIXED52_DONOR_ARTIFACT_CUSTODY_CONTRACT_2026_12_19.md): 168 artifacts, 1.71 GB, re-uploaded with maximum retention. The combined consumer is staged as an unelaborated candidate. Its workflow follows once custody succeeds. **Update:** custody went [GREEN](../computational/python-first-20261124/bfss-physical-implication/FIXED52_DONOR_CUSTODY_GREEN_2026_12_19.md) in run 50510177934. All 168 artifacts are preserved until 2027-03-19, and the AL and BT digests match their earlier receipts. The BU R1 [contract and workflow](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BU_COMBINED_ENDPOINT_CONTRACT_2026_12_19.md) are committed for manual dispatch. They rebuild AL from custody, restore BT's closure with byte-identical overlaps, rebuild G18HBD68E from source, and compile the consumer. The consumer is unelaborated, so an R1 RED is plausible. **R1 result:** RED on `linter.unreachableTactic` only (run 50512177473). Everything upstream passed, including AL reproduced from custody, and all five roots elaborated. [R2 repair](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BU_R1_FAILURE_R2_UNREACHABLE_TACTIC_REPAIR_2026_12_19.md). **R2 result:** [GREEN](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BU_R2_GREEN_COMBINED_ENDPOINT_HANDOFF_2026_12_19.md) in run 50520343201. The combined consumer is qualified, and the strict literal scalar margin is now the only open native premise. Next session: start the native margin (section 4, item 2) and RSKA V7.

## 4. Proposed next operations (priority order)

1. **Combined conditional endpoint consumer, before January 5.** One strict gate with the theorem "literal margin `25M − 66(A+H/16) > 0` ⇒ a nonzero vector in the native Hamiltonian domain with Hamiltonian value zero." It reuses BT, AL and G18HBD68E exactly. This locks in the native implication while the donors still exist, and it isolates the margin as the only open premise. It needs the owner, or a valid token, to dispatch, plus a reviewed contract.
2. **Native scalar margin.** Elaborate the staged trace assembly in an environment that has the Mathlib cache. Then choose between exact rational evaluation of all seven contraction families and a certified enclosure within the error budget. Check the literal contraction degrees against the archive before choosing higher-moment targets (see the trace derivation).
3. **Navigation catch-up.** Build RSKA V7 to index AS–BT and the December 19 local records, so that `frontier` no longer points to a closed obligation.

Before any further proof, an independent review (a separate agent or an outside expert who hasn't seen this reasoning) should read the finite-to-analytic join in the [final analytical audit](../computational/python-first-20261124/bfss-physical-implication/local-exact/FINAL_ANALYTICAL_AUDIT.md). That join is still the residual assurance boundary.

## 5. Navigation changes in this commit

- The roadmap's "Current proof obligations" section and header date now reflect sections 1 and 4 above. Its earlier list stays readable at the baseline commit.
- The root README priority paragraph now names the remaining scalar margin and combined consumer.
- AGENTS.md, the research README and the maintenance register link to the procedure and to this handoff.
- No scientific record, receipt, Lean file or workflow was edited.

## 6. Addendum, 12:20 Pacific: local Lean

The owner allowed the Lean and Mathlib cache hosts, so local Lean now works. See procedure section 5 for setup and the GitHub toolchain workaround. The staged trace assembly elaborated and replayed on its first attempt, and the whole nine-module local margin chain replays from committed sources ([record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_TRACE_ASSEMBLY_LOCAL_REPLAY_2026_12_19.md)).

Next session: bind BT's `literalA`, `literalH` and `literalMass` to the local common-scale lemmas, and choose between exact rational evaluation and a certified enclosure. This needs either the BT/BU closure restored locally (the artifact host `productionresultssa3.blob.core.windows.net` is still blocked) or a CI gate that imports BU.

## 7. Addendum, 13:05 Pacific: option B, W2 steps 1–3

The owner chose [option B](../computational/python-first-20261124/bfss-physical-implication/FIXED52_NATIVE_MARGIN_SCOPE_2026_12_19.md): native moments and assembly, with the seven family identities as explicit hypotheses. Three W2 steps passed local Lean replay, each committed with its receipt and logs.

1. [`stein`](../computational/python-first-20261124/bfss-physical-implication/FIXED52_W2_STEIN_LOCAL_REPLAY_2026_12_19.md) (`d90e726`): `normalMoment (X i · P) = ½ normalMoment (∂ᵢ P)`.
2. [`correlated_stein`](../computational/python-first-20261124/bfss-physical-implication/FIXED52_W2_CORRELATED_STEIN_LOCAL_REPLAY_2026_12_19.md) (`0e50c8a`): the same identity through `pull T`, depending only on `T Tᵀ`.
3. [`covariance_recursion`](../computational/python-first-20261124/bfss-physical-implication/FIXED52_W2_COVARIANCE_MOMENTS_LOCAL_REPLAY_2026_12_19.md) (`090513c`): with `Bᵀ B = block K`, the moment functional obeys a recursion in `K⁻¹` alone.

**Next: W2 step 4, evaluation.** This is a design proposal, not yet started.

- **Avoid coordinate expansion.** Expanding degree-22 polynomials in the 27 coordinates is impractical. Instead, derive from `covariance_recursion` a Gram-level (Wishart) recursion: for `G = XᵀX` with 9 independent rows of covariance `S = K⁻¹/2`, express `E[G_ab · f(G)]` through `E[f]` and `E[∂f/∂G]`. That keeps the polynomials in the 6 Gram entries.
- **Build a verified evaluator.** Write a computable evaluator on an explicit polynomial representation (lists of exponent vectors with ℚ coefficients, not `Finsupp`). Its output is a polynomial in the entries of `S`. Prove it correct once against `normalMoment ∘ pull`, then let the kernel evaluate the 2,254 needed coefficients, as the AF–AJ gates did for their finite checks. Don't use `native_decide`.
- **Orientation integrals.** Substitute `K⁻¹ = adj K / det K` with `K = precision γ h k n m`, then integrate over the orientation parameter by extending `rationalOrientation`.
- **Cross-check against the archive.** The archive's determinant-MGF computation (`audit_mgf_integral.py`, `cap=11`) gives exact expected values. Its degree-10 attempt failed closed. Use these values as regression targets, never as inputs.

## 8. Addendum, afternoon: owner refinements after independent review

The owner relayed an independent review that supported the direction, and set six refinements. Results, each committed separately:

1. **Existence and uniqueness, square-root elimination** — [W2 step 4](../computational/python-first-20261124/bfss-physical-implication/FIXED52_W2_MOMENT_UNIQUENESS_LOCAL_REPLAY_2026_12_19.md), `e90f67e`, local replay (**L**).
2. **Obligation ledger** — [ledger](../computational/python-first-20261124/bfss-physical-implication/FIXED52_SOURCE_TO_INTEGRAL_OBLIGATION_LEDGER_2026_12_19.md), `b731be1`. It lists O0–O11. Only the seven literal family identities (O5) may stay hypotheses. The coordinate and measure bridge (O1), trial expansion (O2), charge action (O3), weighted integration by parts (O4), section assembly (O6), moment evaluation (O8), orientation (O9) and normalization (O10) are explicit open obligations.
3. **Compression** — [exact Wishart check](../computational/python-first-20261124/bfss-physical-implication/FIXED52_WISHART_COMPRESSION_EXPLORATION_2026_12_19.md), `002a051`, exact computation (**C**). A Gram-level recursion matches an independent determinant MGF on all 12,376 monomials to degree 11. It reproduces the audit's 3,430 nonzero moments, needs no eigenvalue square roots, and catches both negative controls. **Decision:** W2 works at the Gram level with general covariance S = K⁻¹/2. Earlier records' figure of "2,254 coefficients" is corrected: the quantities actually needed are 155 covariance moments and 1,220 integrated requests.
4. **General-covariance Gram recursion in Lean** — [W2 step 5](../computational/python-first-20261124/bfss-physical-implication/FIXED52_W2_GRAM_RECURSION_LOCAL_REPLAY_2026_12_19.md), `d8af154`, local replay (**L**).

**The environment restarted once,** during the compression check. Only outputs actually observed are recorded, and the affected runs were repeated afterwards.

**Archive custody — closed.** The owner supplied the November 28 supplemental archive. It is committed unchanged at `14a997c`, SHA-256 `049469a0…` verified. The pinned MGF audit now replays from GitHub alone, and its output is identical to the committed result ([receipt](../computational/python-first-20261124/bfss-physical-implication/fixed52_mgf_audit_archive_replay_receipt_2026_12_19.json)).

**Next steps, in order:**

- **(a)** *Superseded by a smaller object.* An [invariant exploration](../computational/python-first-20261124/bfss-physical-implication/FIXED52_HAFF_INVARIANT_RECURSION_EXPLORATION_2026_12_19.md) (`768fba9`, **C**) shows that the trial's 155 moments are triples αI + βK⁻¹ + γK⁻² over ℚ[e₁, e₂, e₃], about 1,900 coefficients in all. The [matrix Stein–Haff identity](../computational/python-first-20261124/bfss-physical-implication/FIXED52_W2_HAFF_IDENTITY_LOCAL_REPLAY_2026_12_19.md) is proved for every moment functional (`d95d62e`, **L**). **Next:** Cayley–Hamilton for `Gm` and K⁻¹ in power-sum form; then a computable triple evaluator, built level by level in Gram weight, with correctness by induction from `haff`; then the 155 values. **Done the same day:** [step 7](../computational/python-first-20261124/bfss-physical-implication/FIXED52_W2_HAFF_POWER_SUM_LOCAL_REPLAY_2026_12_19.md) (`7f0cbc6`) and [step 8](../computational/python-first-20261124/bfss-physical-implication/FIXED52_W2_MOMENT_TABLE_LOCAL_REPLAY_2026_12_19.md): the checker with `checkAll_sound` (`107e2b3`) and a 244-entry table checked by `decide +kernel`. Both are **L**. **Next:** convert to the (s,u,v) basis for the 155 requests; then O9; then O1. Kernel-decision tip: write the definitions with explicit `Option.bind`, not `do`; merge with fuel, not well-founded recursion; and pass explicit arguments where elaboration would otherwise unify against projections of metavariables (that caused the timeouts).
- **(b)** O9, orientation integration, generalizing `rationalOrientation`.
- **(c)** O1, the native coordinate and measure bridge. It is independent of the archive and can proceed in parallel.
- **(d)** With the archive: state O5 natively as hypotheses and assemble O6.
- **(e)** CI: one integrated milestone gate that reuses the BU closure, once (a) through (c) are in place.

## 9. Addendum, late afternoon: O9 proved at local-replay level

- [Inverse pair-matrix formulas](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O9_PAIR_INVERSE_LOCAL_REPLAY_2026_12_19.md) (`9f07774`, **L**).
- [Exact chain check](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O9_ORIENTATION_CHAIN_CHECK_2026_12_19.md) of all 1,220 audit requests through the Lean-proved formulas (`12f6bd3`, **C**).
- [Orientation sums](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O9_ORIENTATION_SUM_LOCAL_REPLAY_2026_12_19.md) (`0860b81`, **L**).
- [Bridge](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O9_ORIENTATION_BRIDGE_LOCAL_REPLAY_2026_12_19.md): `kind_integral` for every table triple and contraction kind (`19bb364`, **L**). Compiled evaluation of the Lean definitions matches the Python chain on 63 sample cases.

**Next, in order:**

1. A Lean statement of the Gram invariants s, u, v as Polys, with u = (p₁² − p₂)/2 and det G = (p₁³ − 3p₁p₂ + 2p₃)/6.
2. O5 as explicit hypotheses, and the O6 section assembly. The trial weight must be written as Σ frozen coefficient × invariant monomial × contraction kind, by width pair. Read the frozen reconstruction's field structure (`records[f][pair]` → `exponents`, `G_power`, `coefficient`) and the audit's `calc` calls (which families feed mass, H and aux, with factors ±1/2, ±1/8, and the s-shift for H→aux).
3. A kernel-decided total, and the margin 66(A + H/16) < 25M as a theorem conditional on O1–O5.
4. Then propose the CI milestone gate, reusing the BU closure.

**Tactic notes.**
- `field_simp` can hit a recursion limit on big real expressions. Restate the term with `gR`/`dltR`-style definitions, `generalize` them to atoms, then use `ring`.
- With `<;>`, a closing tactic that never runs on any goal is flagged as "does nothing" under the strict linters.

## 10. Addendum, evening: local margin proved in Lean

[`trial_local_margin`](../computational/python-first-20261124/bfss-physical-implication/FIXED52_TRIAL_LOCAL_MARGIN_LOCAL_REPLAY_2026_12_19.md) is proved: 66(auxLoc + HLoc/16) < 25·massLoc. These quantities are sums of double Gaussian–orientation integrals assembled from the frozen rows by the audit's rule. The totals equal the audit's exact Mq, Hq and Aq. The evidence is local replay with kernel decisions (**L**), not CI.

Commits, in order: Gram invariants `5def76d`; request integrals `7c66bde`; certificate `ffb4a5b`; assembly layer `aec6430`; request chunks `cdc9c3f`/`70d097e`; hinted sums `dde8aa4`; slices and margin in the commit that adds this addendum.

**Next, in order:**

1. A CI milestone gate for the local margin. Note that the closure is large: 33 request chunks and 23 slices, with roughly 8 GB peaks per module. Plan the runner memory, or rebuild the modules sequentially in the job.
2. O1, the native coordinates and measure versus the local `Boson`/`law`, including the 1/2 in the profile exponent.
3. O2–O4, stating the integrand decomposition as theorems.
4. O5, as explicit hypotheses on native cores.

**Build tips.**

- Keep kernel-decided modules small: chunks of 25–100 requests, slices of at most 1,000 contributions with index hints.
- Run modules sequentially, never in parallel, on 15 GB.
- Commit after each verified batch; the environment restarts.

## 11. Addendum, night: BV dispatched; O1 part 1; plan for O2/O5 (mass first)

- **BV gate.** Candidate `9b9ba8d3457a515b106a89b5e446643228144f9e`, [contract](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BV_LOCAL_MARGIN_CONTRACT_2026_12_19.md). The owner dispatched run **50566577644**. Its identity and source preflight passed in CI, including byte-identical regeneration of the 36 generated modules. The build step was running at the time of writing. Record GREEN or RED in a dated memo; on GREEN, mark O6–O9 and O11 as **Q** *for the local objects* in the ledger.
- **[O1 part 1](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O1_NATIVE_PROFILE_BINDING_LOCAL_REPLAY_2026_12_19.md)** (`040cde2`, **L**). The native `Boson 2`, `profileSphereMeasure` and `gaussianProfile` are the local `Boson`, `law` and `averaged`, and the product of two profiles is the local pair kernel. Note that native modules build quickly with `lake build OAI.…` in `lean/` (cache), and local-exact modules can then import them.
- **Plan for the mass bridge:**
  1. The generic expansion ‖Σ_r c_r F_r v_r‖² = Σ c_r c_r′ F_r F_r′ Re⟨v_r, v_r′⟩ for the native `trial`.
  2. Read the exact normalization (the common factor 330, the seed norm √8072064, and the (√2)^(D mod 2) factors) from the reconstruction's `designs`/`scope` and the literal-source replay. State the O5 mass hypothesis per section pair: the sum over the pair's rows of c c′ Re⟨rowPoly, rowPoly′⟩ equals the frozen polynomial divided by N.
  3. Use `profile_product` and Fubini (integrability is available from `kernel_integrable`).
  4. Conclude `literalMass = N·massLoc` under the O5 mass hypothesis.

  H and A additionally need O3 (the charge-action formula) and O4 (the weighted integration by parts). Do mass first, because it exercises the whole O1/O2/O5/O6 interface.

## 12. Addendum: BV GREEN

Run 50566577644 is **GREEN** at `9b9ba8d`: 83/83 modules, 97-minute build. See the [record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BV_LOCAL_MARGIN_GREEN_2026_12_20.md). The artifact expires 2027-03-20 and cannot be downloaded here; the job log is preserved in the repository. Next is the mass bridge (O2 + O5 mass hypotheses + Fubini), following §11.

## 13. Addendum: mass bridge (O2 mass part, O5 mass as hypothesis)

`BFSSFixed52MassBridge` passes local strict replay ([memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_MASS_BRIDGE_LOCAL_REPLAY_2026_12_19.md)). For arbitrary cores, if the native row-pair Gram sums equal one common `N` times the frozen mass polynomials on all 256 ordered section pairs, then `∫‖trial‖² = N·massLoc`. `gaussian_mass_bridge` states this for `originalGaussianTrial M v`. `literalMass` is its instance by definition. The unfolding is left for the next CI integration, because `BFSSFixed52WeightedIntegral` needs the BT closure, which is not built locally. `native_s` and `native_u` identify the audit's `s`, `u` with the native invariants.

Lessons: `DecidableEq (List (ℚ × RKey))` needs `set_option synthInstance.maxSize 2000`. Wrap `List.map_congr_left` in `congrArg List.sum`. Private native names such as `gram` are reached by `rfl` restatement.

Next steps, in order:

1. **Check O5 mass against the native cores (Python, exact).** The engine's parity divisor `(1+(d mod 2))` and the native `1/√2` factors suggest one common `N`. This is unverified. Rank the cost before running anything in the 2²⁴-dimensional Fock space: the engine uses sparse integer vectors with 19,136 seed entries.
2. Then the H and aux bridges: O3 (charge action on the trial), O4 (weighted IBP), and O5 for the six other families.

## 14. Addendum: O5 mass checked natively (N = 1)

[Exact check](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_MASS_NATIVE_CHECK_2026_12_19.md): independent Python transcribes the native cores (K, Y, Φ, H3 with the literal ordered tensor, scaled seed). At fixtures (0,0,1), (2,3,4) and (1,3,5) it reproduces all 256 frozen mass pair polynomials exactly, with common factor 1. The controls fail as they should. Runtime is about 18 min per generic fixture on one core; the two runs can go in parallel.

Next: the same harness extends to the other families once O3 gives the charge action on cores. Before that, decide how to state the off-diagonal extension of O5 (covariance plus polynomial identification) so that it is one explicit hypothesis per family, not 256.

## 15. Addendum: O4 (unit weight) proved abstractly

`BFSSFixed52ChargeIBP` ([memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O4_CHARGE_IBP_LOCAL_REPLAY_2026_12_19.md)) imports Mathlib only and passes local strict replay. For Schwartz `ψ` and abstract operators satisfying the four Clifford relations, it proves the audit's H identity. It builds on Mathlib's Schwartz integration by parts (`integral_bilinear_lineDerivOp_right_eq_neg_left`).

Lean lessons:
- Inside a `variable` declaration, write `𝓢(EuclideanSpace ℝ ι, V)` explicitly. With a `local notation` the type silently elaborated to `sorry`.
- Wrap `∂_{v}` in a named function (`dpart`). The bare notation leaves an `outParam` metavariable that blocks `⟪·,·⟫` elaboration.
- `rw [integral_add]` with integrability side goals beats passing `Integrable.add` terms, which produce `f + g` and do not match the `fun` form.
- Deprecations in this Mathlib: `integral_finset_sum` is now `integral_finsetSum`; several `ContinuousLinearMap.*_apply` names are also deprecated.

Next steps, in order:
1. The weighted identity (`W = r² + δ²`) for `literalA`, generalising the same proof. The weight is not Schwartz but has temperate growth, so `bilinLeftCLM` still applies.
2. Native binding: `ordinaryChargeField = Q` with explicit `T` and `B`, and the four relations from `AlgebraData` axioms. This needs the BT closure, so it is CI work.
3. The H-family expansion, reusing the mass bridge pattern.

## 16. Addendum: O4 weighted

`BFSSFixed52ChargeIBPWeighted` ([memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O4_CHARGE_IBP_WEIGHTED_LOCAL_REPLAY_2026_12_19.md)) passes local strict replay. It proves the audit's weighted identity for any temperate real weight. The audit's corrections follow after the diagonal `A_dd = 16` cancels. O4 is now analytically complete in Lean for abstract data.

What remains of the source-to-integral chain, in order of risk:
1. **O3 native binding, CI-scale.** Show that `ordinaryChargeField = Q` with `T_{α,(i,A)} = Σ_b γ^i_{αb} t^A_b` and the native potential, and derive the four relations from `AlgebraData`. The first relation is a short Clifford/CAR computation. The relations for `B` (`ΣB†B = 16u`, skewness and divergence) are the substantive part. They are audit **C**, abstract Clifford audit `872b58b7`.
2. **Schwartz regularity of the native trial.** The trial is polynomials times averaged Gaussians. Mathlib's Schwartz API needs an explicit construction, for example via the decay bound `A_n ≥ 29/20`.
3. **The H and aux family expansions,** in the mass-bridge pattern, with O5 hypotheses for `y, τ, ν, β, v, t`. They can be checked natively with the O5 harness.

## 17. Addendum: O3 native Clifford relations

`BFSSFixed52NativeClifford` ([memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O3_NATIVE_CLIFFORD_LOCAL_REPLAY_2026_12_19.md)) passes local strict replay. For every `AlgebraData N`, the literal native charge (kinetic plus `potentialOperator`) satisfies the unit-weight and weighted identities, with `un` and `Zn` explicit.

Lean lesson: in this Mathlib, operator-level smul simp lemmas do not fire on `Fermion N →L[ℂ] Fermion N`. Compute on vectors, and wrap `Matrix` entries in plain functions.

Next, in order:
1. **`un = invariantU`, `Zn = coreZ (originalTrialK)` for `pairedAlgebraData`.** First find where `pairedAlgebraData` and its structure constants live natively, and whether they build locally. Check numerically with the O5 harness at a fixture before proving.
2. **Regularity of the trial.**
3. **H and aux expansions.**
4. **One CI gate** for the integrated chain: BV + mass bridge + O3/O4 + `ordinaryChargeField` and `literalMass` unfoldings in the BT closure.

## 18. Addendum: native `u` equals the trial invariant

`BFSSFixed52NativePotential` ([memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O3_NATIVE_POTENTIAL_U_LOCAL_REPLAY_2026_12_19.md)) proves `un = invariantU ∘ trialCoordinates` for `pairedAlgebraData`. On the way it proves the 4-gamma trace and the `γ_{ij}` contraction for any `AlgebraData N`.

Lean lessons:
- `ColorIndex 2` has no `OfNat` instances. Write `(0 : Fin 3)` and rely on defeq.
- For reordering finite sums, small helpers (`push_in4`, `swap22`) beat ad hoc `Finset.sum_comm` chains.
- A `show T from Prod.ext …` fixes the unification target.
- Do not register antisymmetry lemmas as simp lemmas, because they loop.

Next: `Zn = coreZ (originalTrialK)`. The hand derivation is in the memo. It needs `fderiv` of `potentialOperator` (quadratic). Prove `fderiv` coordinatewise, on vectors.

## 19. Addendum: native `Zn` equals the trial core

`BFSSFixed52NativeYukawa` ([memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O3_NATIVE_YUKAWA_ZN_LOCAL_REPLAY_2026_12_19.md)) proves `Zn pairedAlgebraData x = coreZ (originalTrialK pairedAlgebraData) (trialCoordinates x)`. On the way it proves the coordinate derivative of `potentialOperator` and the closed form of the divergence term for any `AlgebraData N`. Local strict replay: 149 s. The earlier exact check (`zn_check.py`, C) agrees.

The O3 coordinate correspondence is now **L** for both `u` and `Z`. Next, in order:
1. The H and aux family expansions with the O5 hypotheses, using the mass-bridge pattern. Check each with the O5 harness first.
2. Schwartz regularity of the native trial.
3. Prepare one integrated CI gate: BV, the mass bridge, O3/O4, and the `ordinaryChargeField`/`literal*` unfoldings in the BT closure. Give the owner the dispatch SHA.

## 20. Addendum: potential part of H, H split, O5 y check

* `BFSSFixed52PotentialBridge` and `BFSSFixed52NativePotentialBridge` ([memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_POTENTIAL_BRIDGE_LOCAL_REPLAY_2026_12_19.md)): O5 mass and O5 y imply that the potential part of `native_charge_ibp` for the paired trial equals `N · potLoc`. `family_bridge` is the reusable integration half of the mass bridge. Use it for every scalar, Gram-power-0 family.
* `BFSSFixed52HSplit`: `HLoc = potLoc + kinLoc` (kernel `cH_eq`, `maxRecDepth 100000`).
* O5 y native check: 256/256 pairs equal, `N = 1`, at three fixtures. Mind the normalization: `ops.theta` is `t = √2 θ`, so `ops.K` *is* the native `originalTrialK`. A first run that assumed otherwise reported the ratio 2. That factor is now a negative control.

**Kinetic bridge plan** (next). Write `ψ = Σ c_ρ F_ρ P_ρ`, with `F` the Gaussian profile and `P` the row polynomial. Then:
1. Product rule: `∂_d ψ = Σ c (∂_d F · P + F ∂_d P)`. `gaussianProfile_hasFDerivAt` (local `BFSSFixed52GaussianDerivative`) gives `∂F = ∫ e_n (−A_n X)`.
2. Expand `½ Σ_d ‖∂_d ψ‖²` into section pairs. There are three groups: `½ Σ_d ∂F_l ∂F_r ⟨P,P'⟩`, which gives the mass `½ BA` via `Σ_{i,a} (X A_n)(X A_m) = tr(A_n A_m G)`; `½ F F' Σ_d ⟨∂P, ∂P'⟩`, which gives `½ τ`; and the two cross terms, which give `−½ tr(A ν(l,r))` and `−½ tr(B ν(r,l))` with `ν_{ab} = Σ_i X_{ib} ⟨P_l, ∂_{ia} P_r⟩`.
3. Integrate. Generalize `term_integral` and `profile_product` to the kinds `trace/uu/vv/uvt` with Gram power `p` (`conM`, `gaussMat`).
4. State O5 τ (scalar) and O5 ν (matrix, Gram power 0–2) as hypotheses on the native cores, and check their native normalization before relying on them. Each check needs core derivatives (27 directions), so it is heavy in Python. Consider a C helper or the covariance shortcut of the literal replay.

## 21. Addendum (2026-12-20): kinetic bridge and full H bridge

Seven new local modules ([memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_KINETIC_AND_H_BRIDGE_LOCAL_REPLAY_2026_12_20.md)), all strict-replayed: ProfileGradient, KindIntegral, GradientKernels, KindFamily, KineticExpand, KineticBridge and HBridge. `H_bridge` holds for any differentiable trial under O5 mass, y, τ and ν. Reusable tools:

* `kind_Jint` handles any request key, of any kind or Gram power, as an iterated integral.
* `rows_integral` integrates any `rowsContribs` H list.
* `grad_grad`, `grad_val` and `val_grad` give profile-gradient products in the audit's kinds.
* `conM_symm`: only symmetric parts matter.

The O5 ν orientation is fixed by an exact Euler-trace test on the frozen records (`nu_trace_check.py`): the derivative falls on the **right** section, and all 256 pairs pass.

Next, in order:
1. A native τ check (C). Interpolate `t ↦ core(x + t e_d)` exactly at a diagonal fixture: 9 in-plane directions plus 1 transverse direction per color, the latter ×6 by SO(6). Write it in C, because Python is too slow.
2. Native differentiability of `originalTrialCore` rows (polynomial). Then instantiate `H_bridge` for `pairedAlgebraData` with `Yn`.
3. Schwartz regularity of the native trial, so that `native_charge_ibp` applies. This gives `(1/16) Σ_α ∫‖Q_α ψ‖² = N · HLoc`.
4. The aux list for the weighted identity, then one integrated CI gate (owner dispatch).

## 22. Addendum (2026-12-20): native H bridge, τ/ν native check

* `BFSSFixed52NativeHBridge` proves `native_H_bridge`: the right side of `native_charge_ibp` equals `N · HLoc` for `originalGaussianTrial pairedAlgebraData v`. Use `open private … in <decl>` to unfold private `PolynomialCores` definitions.
* `o5_tau_native_check.py` computes exact dual jets. At (0,0,1) τ and sym ν are 256/256 with `N = 1`, and the class symmetries hold. Performance notes: keep every vector integral (Fractions slow the run by about 50×), and cache the x-only `H0 = Σ T K K K v`. A direction takes about 5–7 min at this fixture. Fixtures with u, v ≠ 0 should move to C.

Next, in order:
1. Schwartz regularity of `originalGaussianTrial`: smooth, with polynomial times Gaussian-average decay. This closes H as `literalH/16 = N · HLoc`.
2. The aux list from the audit's weighted IBP with W = s. It adds the corrections `−1/16 Re⟨ψ, B2_e ∂_e ψ⟩` and `−√2/16 Re⟨ψ, CV ψ⟩`, with frozen β, t and v as given in FINAL_ANALYTICAL_AUDIT §3. It needs native `B2_e = Σ_{d≠e} X_d A_de` and `CV = i Σ X_d C_d`. Reuse `charge_ibp_weighted`, `kind_Jint` and `rows_integral`.
3. One integrated CI gate (owner dispatch).

## 23. Addendum (2026-12-20): trial Schwartz regularity, native charge H

GaussDecay, ProfileSchwartz and NativeTrialSchwartz are strict-replayed ([memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_TRIAL_SCHWARTZ_AND_NATIVE_CHARGE_H_LOCAL_REPLAY_2026_12_20.md)). `native_charge_H` gives `(1/16) Σ_α ∫‖Q_α ψ‖² = N · HLoc` for the literal native charge of the paired trial, under O5. The generic `averageSchwartz` (Mathlib only) may be useful elsewhere: smooth compact averages of Gaussian-type functions are Schwartz.

Next, in order:
1. The A part. Apply `native_charge_ibp_weighted` with W = s (temperate: `S_tg`). Then derive the native weighted integrand: the s-weighted common terms, which follow from the H pieces multiplied by s; and the corrections `−1/16 Re⟨ψ, B2_e ∂_e ψ⟩` and `−√2/16 Re⟨ψ, CV ψ⟩`, which give the frozen β, t and v (FINAL_ANALYTICAL_AUDIT §3). Check the O5 β, t and v hypotheses natively first, with the dual-jet harness.
2. One integrated CI gate: BV plus all the local bridges, and the identification of BT's `literal*` with the integrals proved here (owner dispatch).


## 24. Addendum (2026-12-20): A part

See the [memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_A_SPLIT_CORRECTIONS_AND_BETA_CHECK_2026_12_20.md).

Strict-replayed (**L**):
- ASplit, ACommon, CorrExpand, ACorr, WeightAlgebra, ChargeIBPWeightS and NativeAOps.
- NativeABridge (`native_commonS_bridge`, `native_corr_bridge`). Strict replay takes about 9 GB and 174 s.

Checked (**C**): native O5 β at (0,0,1), 256/256 pairs with ratio 2 and 128 nonzero. The v/t check at (0,0,1) is degenerate.

Next, in order:
1. **`native_charge_A` assembly.** Combine `kinetic_eq`, `charge_ibp_s` for `trialSchwartz`, `auxLoc_split`, and the two native bridges. Then do two pointwise identifications:
   - the common part, via `simp only [dpart_apply, trialSchwartz_coe, trialSchwartz_apply]`, `normsq_eq_s` and `rfl`;
   - the corrections, via `corrS`, `re_inner_corr_t/v`, `Gd_apply`, `inner_Btn/CVn`, `Gop_apply` and `rfl`.

   Even the rewrite chain alone, with both pointwise goals `sorry`, exceeded 11.8 GB. Lessons:
   - Integrals over `Boson 2` and over `GaussianVolume.Boson` must meet through `rw [← bridge]; integral_congr_ae`. A term-mode `exact` unfolds the volume measures.
   - Close evals across index types with `with_reducible_and_instances rfl`. `congr 1` and plain `rfl` recurse.

   Try next: state the theorem's LHS as `charge_ibp_s`'s RHS directly, which avoids rewriting inside the big charge expression, and split the `rw` chain into separate `have`s.
2. **v/t at (1,3,5) and (2,3,4).** `o5_vt_native_check.py` (modified, uncommitted copy in the tree: streaming plus the `part I M` / `combine` modes) needs about 2.5 GB and 3 or more hours. Never run it alongside native Lean, because the cgroup OOM-kills at about 12.8 GB. Use `/home/claude/lx/chkw.sh` (budget watchdog).
3. β at a nondegenerate fixture.
4. One integrated CI gate.

## 25. Addendum (2026-12-20): native_charge_A and the conditional literal margin

Done (**L**): `native_charge_A` and `literal_margin` ([memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_NATIVE_CHARGE_A_AND_CONDITIONAL_MARGIN_LOCAL_REPLAY_2026_12_20.md)). The memory blocker was elaboration, not mathematics. Generic and handwritten instance paths met on the concrete 2²⁴-dimensional carrier. The fix was to do the generic-to-native glue at symbolic `N`. The memo lists the failed patterns.

Next, in order:
1. v/t at (1,3,5) and (2,3,4), run one after another with no native Lean running. Use `part I M` shards, keep a receipt per shard, and run `combine`, which asserts complete and nonduplicated coverage.
2. Draft a reviewed candidate contract for the integrated gate. It needs BV, the local bridge modules, `literal* = lit*` at `originalFixed52Seed` and `literalMass_pos`. Give the owner a dispatch SHA only after a local replay of that assembly.

## 26. Addendum (2026-12-20): BT boundary reached locally; O5 v/t at (1,3,5)

- `BFSSFixed52LiteralBoundary` replays against the restored BU closure 17327040900 (digest-checked). Its `fixed52_conditional_quarter_energy` gives BT's quarter-energy statement under the seven O5 identities at the seed, with one common `N`. The [BW scope](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BW_INTEGRATED_GATE_SCOPE_2026_12_20.md) records the environment recipe: merged OAI root, locally compiled OAI gap, and replay scope.
- The O5 v/t check at (1,3,5) passes on 256/256 pairs (v: ratio 1, 128 nonzero; t: symmetric and full). It ran as four sequential shards with receipts.

Local scratch (not in the repo):
- `/home/claude/bu_art`: the artifact.
- `/home/claude/btroot`: the merged symlink root.
- `/home/claude/lx/chk_bt.sh`: a check with the BT environment.

Next:
1. v/t at (2,3,4).
2. The BW candidate contract (pins, qualifier, workflow) built from the scope. The owner dispatches.

## 27. Addendum (2026-12-20): v/t at (2,3,4); state at session end

v and t pass at (2,3,4): 256/256 pairs, ratio 1 (**C**). Both nondegenerate fixtures now agree for v and t.

Next, in order:
1. **BW candidate contract.** Build it from the [scope](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BW_INTEGRATED_GATE_SCOPE_2026_12_20.md). It needs:
   - module pins for the 114-module native closure and the consumer;
   - artifact restore with a digest check;
   - a merged OAI root plus a lake build of the OAI gap;
   - a strict sequential build with leanchecker.

   Give the owner a SHA only after the qualifier passes locally.
2. **β, τ, ν at a nondegenerate fixture.** The dual-jet harnesses need 15 directions (no class reduction) on cores about 10× larger than at (0,0,1). Estimate several hours each. Run them sequentially, with no Lean, in the shard/receipt style.

## 28. Addendum (2026-12-20): BW staged; O5 feasibility (mass)

The owner asked for two things on 2026-12-20 at 16:06: proceed with BW without widening its scope, and, if inexpensive, add a theorem composing the result with BU's existence endpoint. Then begin O5 with one representative family.

- **Composition theorem (L).** `fixed52_conditional_nonzero_kernel` is in `BFSSFixed52LiteralBoundary`. It gives the nonzero normalizable zero-energy vector of the original minimal physical normalized Hamiltonian under exactly the seven O5 identities.
- **BW candidate.** The pieces are `qualify_fixed52_bw.py` (modes preflight, oai, restore and build), the dispatch-only workflow `bfss-fixed52-bw-integrated-strict.yml` and the [contract](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BW_INTEGRATED_CONTRACT_2026_12_20.md).
- **Local replay.** All four modes pass. That covers 115 modules and 300 roots with standard axioms, in 137.8 min of module time.
- **Search-path check.** Every OAI import of the 6,182 closure `.olean` files resolves either to the closure or to the 697-module source closure of the 57 targets, with no overlap.
- **Restore modes.** The restore uses `GH_TOKEN` in CI; locally, `BW_LOCAL_ARTIFACT` was used.
- **O5 feasibility (mass)** ([memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_MASS_CERTIFICATE_FEASIBILITY_2026_12_20.md)). Covariance, support and uniqueness are cheap and generic. The one missing generic lemma is orbit reduction to diagonal. Kernel evaluation on the full carrier is infeasible: measured at about 3.4 ms and 0.5 MB per entry, against about 10^9 entry operations per generic fixture. Negative knowledge, process: an exploratory Python run during the native build caused an OOM kill. Never run anything alongside native Lean.

Next:
1. Owner dispatches BW at the SHA given in chat (must be main HEAD), then record GREEN or RED.
2. Owner's choice on O5: option 2, the A+C discharge of mass at the 12 remaining fit fixtures (about 3 h sequential), and/or option 3, the Spin(6)-singlet reduction. The first analytic step of option 3 needs no Lean.
3. §27 item 2 (β, τ, ν at nondegenerate fixtures) is withdrawn as confidence-only.

## 29. Addendum (2026-12-20 evening): option (b) investigation

The owner authorized option (b) first, with (a) as the fallback. BW run 50716249847 was dispatched at `bd69da1b6`; it passed preflight, the OAI build and the restore, and was in the strict build at the time of writing. Record its conclusion.

[Analysis memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_SINGLET_REDUCTION_ANALYSIS_2026_12_20.md); exact scripts in `local-exact/o5_singlet_reduction/`, all seconds-scale with no enumeration of the full carrier.

- **Seed.** The seed is the unique Spin(9)×SU(2) singlet times one scalar (native vacuum coefficient −84). The singlet count is 1 (**C**), and the invariances are **Q**. Literature: 0809.5270, 1004.3397.
- **Algebras.** The diagonal algebra is su(3) (dimension 8); the active algebra is su(6)⊗1₄ (dimension 35), the commutant of Spin(6) on ℂ⁶ = ℂ²⊗ℂ³. This is a mathematical correspondence only.
- **Counts.** 7,898, 142 and 16 are reproduced per sector; 2,066 is reproduced from 2611.09837 App. D. The seed's sector norms are exact: 7056, 95256, 2005920, 3855600, …; U(su(6))·seed has dimension 7,897.
- **Binding.** The intertwiner splits into 12 two-mode blocks, and the derivative families need the 16,422-dimensional Spin(6)-vector sector.

Next: build the explicit small model (App. D basis), bind the seed, and reproduce the native mass Gram at 001, 135 and 234. Scope Lean only after that agreement. Uniqueness in Lean is the hard step; avoid it with the seed = ι(s) single-pass route.

## 30. Addendum (2026-12-21): BW GREEN

Run 50716249847 at `bd69da1b6` succeeded. The owner reported it, and the public API confirms it, including every step of job 156497992364. [Record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BW_INTEGRATED_GREEN_2026_12_21.md).

`fixed52_conditional_nonzero_kernel` is now **Q**: existence holds conditional on exactly the seven O5 identities. The contents of receipt artifact 17409877169 were not inspected, because its storage host is not allowed in this session; the provider digest is recorded. Its `.olean` hashes are still to be compared with the local replay receipt.

## 31. Addendum (2026-12-21): Howe model checkpoint

Details are in [memo §8](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_SINGLET_REDUCTION_ANALYSIS_2026_12_20.md).

- **Model built.** The Howe model (Sym⁴(Λᵏℂ⁶)) is built and validated: K = h⊗1₄ exactly, invariant dims (1, 1, 4, 4, 4, 1, 1), and the native quadratic moments are reproduced. The exact native moments are stored.
- **Open: binding.** The seed's direction in I_k for k = 2, 3, 4 is not yet bound, because quadratic moments have rank 2.
- **Correction.** The H3 core contains transverse Σ_j K K (baryon operators), so the model needs baryon maps even for mass.

The scripts are float and stage-C, and no Lean was run. Next: baryon maps, then the binding moments, then the Gram reproduction.

## 32. Addendum (2026-12-21, night): seed bound by symmetry; native mass Gram reproduced

Details are in [memo §9](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_SINGLET_REDUCTION_ANALYSIS_2026_12_20.md).

- **Seed bound.** G₀₃ S = 0 on the 16-dimensional invariant space gives a one-dimensional kernel. That S reproduces the native sector norms exactly and all 567 native moments.
- **Gram reproduced.** The adapted simulator reproduces all 3 × 144 native mass Gram entries to ≤ 1.2×10⁻¹⁴.
- **Status.** Float, level C; no Lean was run.

Decision for the owner: which next step comes first, exact multi-prime evaluation (cheap option (a) for all families), the baryon-map reduction (Lean route), or both.

## 33. Addendum (2026-12-21): O5 exact discharge and A+C existence

[Record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_ALL_SEVEN_EXACT_DISCHARGE_AND_EXISTENCE_2026_12_21.md); scripts and certificates in `local-exact/o5_exact_modular/`.

- **Method.** The unchanged native checkers ran on an exact multi-prime C backend (`ops_c.py`, `o5fock.c`). CRT is certified by integer norm bounds, with no floating point.
- **Results.** All seven families are 256/256 exact at every design fixture.
  - **β.** β uses a fused `B2` copy, validated bit-identical, on a 10-fixture full-rank subset.
  - **Designs.** All designs have full rank over ℚ.
  - **Lean data.** The TrialRows data are identical to the reconstruction.
  - **Controls.** Perturbed-seed controls are detected for every family. Note that t vanishes identically at fixtures with equal entries.

**Milestones, kept distinct:**
- O5 at A+C;
- existence at A+C (Q implication plus the A+C identities);
- **not** native Lean qualification.

Process notes:
- Background jobs survived three worker restarts.
- Commit `fit_runs` with autostash, because the queue writes logs.
- Delete `cores_*.pkl` caches; they are prime-set specific and must never be reused across prime sets.
- The β queue was stopped after the 10-fixture subset.

Next, per the owner's ordering: route (b), the true reduction (baryon maps, derivative and vector sectors), and an exact uniqueness certificate for the seed.


## 34. Addendum (2026-12-21): route (b), mass Gram entirely in the singlet model

[Record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_MODEL_MASS_GRAM_2026_12_21.md). Evidence level C: float validation against exact native data.

- The transverse K enter H3 only via Q_bc = Σ_t K_bt K_ct and R = Σ_t K_at [K_bj, K_ct].
- Both are now model operators on ⊕_k Sym⁴(Λᵏℂ⁶): baryon maps (κ = 24, validated k = 0..5), u(6) words and the constant 192 δ_bc.
- The native mass core Gram is reproduced at 001, 135 and 234 to ≤ 1.2·10⁻¹⁴, from the bound singlet alone.
- Pitfalls:
  - prune float cancellation noise before extracting the structure;
  - the weighted-adjoint argument order is W_k⁻¹ M^H W_{k+1};
  - keep three dimensions distinct: the ambient spanning space (15,229), the Cartan model (7,898) and the invariant subspace (16).

Next:
1. Make the model computation exact over F_p, and compare with the 13 exact mass certificates.
2. Model the Spin(6)-vector and derivative sectors for the other six families.
3. Scope Lean.

## 35. Addendum (2026-12-21, afternoon): all seven families touched by the singlet model

[Record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_MODEL_MASS_GRAM_2026_12_21.md) §§3a–3b. Evidence level C.

**Reproduced in the model:**
- y at 001, 135 and 234;
- ν at 001, 135 and 234;
- v and t at 135 and 234 (identically zero at 001);
- τ and β at 001.

Open: τ and β at generic fixtures need the transverse directions. Those need the Spin(6)-vector highest-weight sector, pattern (m+1, m+1, m, m). The plan is in §3b.

Corrections made today:
- The first mass comparison copied the native zeros at odd escalation instead of computing them (fixed, `ad2de4acc`).
- Errors must be scaled by Cauchy–Schwarz bounds, not by the terms themselves.

Reprioritized: the exact modular model computation for mass is deferred. It would re-establish an identity already discharged exactly natively (confidence-only), so it waits until a Lean target makes the model the object to certify.

## 36. Addendum (2026-12-21, evening): τ and β at generic fixtures via the vector highest-weight sector

[Record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_MODEL_MASS_GRAM_2026_12_21.md) §3c. Evidence level C.

- **Results.** τ at 123, 134 and 122, and β at 123 and 122, match the exact native values to ≤ 2.3·10⁻¹⁵ of scale.
- **Method.** Schur reduces the transverse class to the unit complex direction u = (e₃ + i e₄)/√2. The d_u cores lie in the single pattern (m+1, m+1, m, m) (asserted). The dT tensor has the asserted covariant form (single index plus α, β, γ).
- **Control.** Dropping the three-transverse-index terms is detected, with errors of order 10⁻³.

**Status.** Every O5 family now reproduces through the reduction at the tested fixtures. The vector states are still Fock-simulated (≤ 193k entries).

**Next.**
1. A symmetric model of S_(4^m,2).
2. Then scope Lean (seed = ι(s); model operators; intertwining).

Keep runs sequential; each fixture takes about 330 s.

## 37. Addendum (2026-12-21, late): native Lean feasibility and the binding pilot

Owner objective (14:52): unconditional native Lean qualification. [Feasibility memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_NATIVE_O5_LEAN_FEASIBILITY_2026_12_21.md).

- **Key negative finding (measured).** Kernel arithmetic costs about 1–8 ms per element-wise multiply-add. Parsing large numerals is quadratic. The reduced model still needs about 10⁸ operations per fixture, which is days per fixture. **So L5 (fixture evaluation) is not kernel-feasible as currently formulated.** It needs smaller certificates, packed structured operators, or symbolic su(6) evaluation.
- **Smallest consequential binding theorem: B1.**
  - Statement: CAR for 24 Gaussian-integer adapted modes, plus one diagonal and one transverse commutator identity for `originalTrialK` on `pairedAlgebraData`.
  - Method: it reduces through `thetaMode_commutator` and `quantizeFrequency` to 48-dimensional identities over ℤ[i].
  - Plan: formalize it next, with local replay only.
- **Go/no-go tests before large formalization.**
  - G-L5: exact measurement of the smallest fixture certificates.
  - G-L3: the seed-binding route. Direct evaluation is infeasible; uniqueness needs Howe completeness or weight-block ranks.
- **Seed (owner interest).** Next, make the uniqueness upper bound independent of Howe and Casimir, using direct exact weight-block ranks plus the ring argument.
- **RI-LEAN-07.** Preserve; do not reopen BV or BW. It does not address O5.

## 38. Addendum (2026-12-21, evening): B1 passes local strict replay; algebraic-expectation pilot

- **B1 (L).** `BFSSFixed52AdaptedModeBinding.lean` (blob `1b543f46`, [receipt](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52AdaptedModeBinding.receipt.json)) proves CAR plus the diagonal and transverse commutators on `pairedAlgebraData`. Root axioms only. Lean pitfalls are recorded in the pilot memo §0.
- **Algebraic route for mass** ([memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_ALGEBRAIC_EXPECTATION_PILOT_2026_12_21.md)).
  - The K generate all of so(48), so there is no finite closure.
  - Adjointness and invariance reduce the number of quantities: six moment sequences; 236 coefficients, exact, with 706 checks.
  - They do not reduce the cost of computing any one of them.
  - The spectral measure of Z has 151 atoms at generic fixtures.
  - **Verdict: no 2–3 order reduction.**
  - A single entry (S3|S3, about 3·10⁶ multiply-adds) is a feasible kernel pilot.
- **Correction.** The Dec 20 "Krylov dimension 24" is wrong; the true value is 151.
- **Seed uniqueness.** A direct native rank certificate is infeasible (about 10⁹–10¹² operations). Formalize one standard theorem instead: Howe completeness, or the multiplicity formula with a packed character count. Scope which one first.
- **Process note.** The Lie-closure Python job overlapped the end of the B1 replay. The replay completed (exit 0), but keep heavy jobs strictly sequential.

## 39. Addendum (2026-12-21, night): seed-uniqueness scoping; closure notions

[Record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_SEED_UNIQUENESS_SCOPING_AND_CLOSURE_2026_12_21.md).

- **Mathlib** has no Weyl character formula, Casimir theory or Howe/FFT invariant theory, so both standard routes are large.
- **New exact route (C).** Invariance implies annihilation by every weight component of the generators on the 14,288-dimensional zero-weight space. Exact F_p elimination leaves one free coefficient. The certificate uses only 30,895 nonzeros; rank lifting then gives dim ≤ 1 over ℂ.
- **Recommendation.** Formalize this route. Its theory is elementary plus a reusable adapted-Fock-basis library, which seed binding also needs.
- **Closure.**
  - so(48) is the Lie closure.
  - The bounded-degree expressions collapse to six moment sequences.
  - Modulo seed-expectation identities, the required words span at most 236 coefficients. The seed itself is fully determined (relational determination), but access is computational.

## 40. Addendum (2026-12-21, late night): S3|S3 kernel pilot; review 27e5b357 integrated

[Record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_S3S3_KERNEL_PILOT_2026_12_21.md).

- **Exact precheck (C).** The model reproduces the native exact S3|S3 at (1,2,3) mod p.
- **Kernel check.** The entry was verified in 826 local kernel theorems: about 25 min and 1.9 GB. Kernel rules learned:
  - literal input trees;
  - recursion depth at most about 150;
  - one declaration per row group, since memory accumulates within a declaration;
  - checkpoints between steps.
- **Verdict.** Not scalable as is: roughly 10²–10³ kernel-hours for all families. The pilot was **not** extended to three fixtures.
  - Levers to measure: kernel engineering, degenerate-fixture designs, characteristic-0 cost.
  - Owner-level alternative: an enclosure proof of the margin (error-budget memo) instead of exact O5.
- **Review (ChatGPT).**
  - B1 finite data reproduced independently.
  - so(48) exact; wording corrected.
  - Weyl-multiplicity count = 1, independently computed.
  - The spectral bound of 151 is exact. The cyclic dimension at (1,2,3) is now **exactly 151**, by F_p Hankel rank.
- Pilot Lean sources are regenerable; hashes are in the receipt.

## 41. Addendum (2026-12-21, night): enclosure-route scoping

[Record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_ENCLOSURE_ROUTE_SCOPING_2026_12_21.md). No new substantial kernel experiment was run; the owner did not authorize the 100–1,000 kernel-hours.

- **Weakest statement (L).** The endpoint holds at every ε > 0 with one constant, so `C_H·literalA < literalMass` suffices, with no condition on H. `BFSSFixed52AuxMarginEndpoint.lean` was elaborated strictly against the restored BU closure and replayed with leanchecker (root axioms only). Slack 1.135% (66/25) against 0.445%. No O5 family is removed.
- **Enclosure verdict (C, A).**
  - The margin is a heavy cancellation: family contributions reach 874·A, κ_family ≈ 2,031 and κ_pair ≈ 35,720.
  - Enclosures need about 1e-7 relative precision per datum (about 23 bits). Precision is not the obstacle; the number of contractions is. Exact small-integer data make enclosures no cheaper in the kernel.
- **Negative results kept.**
  - Seed truncation fails: invariance forces orbit-equal magnitudes, and keeping 1 − 10⁻⁴ of the norm needs 18,935 of 19,136 states.
  - Section dropping fails: the best Minkowski floor is −4.76.
  - Family dropping fails: t is 13% of A.
  - Positive-form reorganization gives no saving.
- **Rank-lifting audit.**
  - Ring map sound (p prime, ≡ 1 mod 8); CAR exact mod p; Lie homomorphism verified on all 741 generator pairs; union-find sound.
  - The Hankel bound holds without Hermiticity (H = AᴴWB). The docstring's "Krylov Gram" rationale is corrected in the memo; the script is unchanged.
  - Remaining A gap: the generators must match Lean's Haar and gauge action.
- **Next (owner decision).** A ≤ 15 min packed-GMP kernel micro-benchmark with a ≥ 100× decision rule, and degenerate-fixture designs.
- **Data note.** `reconstruction_13fit_2hold.json` is not in the working tree; `family_breakdown.py` takes its directory as an argument and checks the blob pin.

## 42. Addendum (2026-12-21, late night): BX package, packed benchmark, structural inquiries

[Record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_PACKED_BENCHMARK_AND_STRUCTURAL_INQUIRIES_2026_12_21.md). Owner request of 20:32, items A–F.

- **A, BX (prepared, not dispatched).** The [contract](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BX_AUX_ENDPOINT_CONTRACT_2026_12_21.md), qualifier and workflow reuse BW's pinned `oai` and `restore` modes for one module. Local `preflight` and `build` pass, and the `.olean` is byte-identical. Dispatch commit: the `main` SHA reported to the owner.
- **B, benchmark (authorized: 15 min, 4 GB, 100×).** 626 s used; peak 1.66 GB.
  - The 100× threshold was not met. Kronecker packing gains 1× including packing. Lanes gain 18.9×/66.1× unreduced and 14.2×/43.6× reduced (K = 16/64).
  - Front-end elaboration costs 1–2 ms per input element.
  - Signed split arithmetic is exact, and the negative control was rejected.
  - Not expanded. Generated sources are regenerable; their hashes are in `results/expected_full.json`.
- **C, cancellation.** The cancellations are coefficient-contingent, not structural:
  - per-pair ρ median 0.93;
  - family forms of full rank 7 and 4;
  - random coefficients give A/M median 340 and κ_family median 1.65;
  - the frozen trial is the generalized minimizer, with λ_min = 0.374488 and second eigenvalue 45.5;
  - the margin survives perturbations of 10⁻³ but not 10⁻².
- **D, degenerate fixtures.** Exact ranks: 18s, 14t, 16t and 18t are not identifiable from degenerate fixtures. With every cheap fixture used, families need 3–6 expensive fixtures instead of 7. The cyclic dimension is 9–25 at cheap fixtures and 139–151 otherwise.
- **E, correspondence.** Uniqueness holds with only the 8 star planes (i,8) plus colour, exactly Lean's `planeK` set: 32,911 certificate nonzeros, one free coefficient. Six finite obligations remain (memo §5). Unconfirmed: which declaration gives colour annihilation of the seed.
- **Process.** Heavy jobs ran sequentially; the data elaboration cost for the full sector-2 operator was found during calibration and the benchmark was rescaled to a 400-row block.

## 43. Addendum (2026-12-21, night): BX GREEN, seed pilot, variational inquiry

[Record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_SEED_PILOT_VARIATIONAL_AND_DECISION_SUFFICIENCY_2026_12_21.md). Owner request of 22:30.

- **BX GREEN.** Run 50978201610 at `af57257bb`, confirmed through the API; the job log is preserved. [Record and review packet](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BX_AUX_ENDPOINT_GREEN_2026_12_21.md). The artifact host is blocked, so the `.olean` cross-check is pending.
- **Colour invariance.** `FCP.BFSSFixed52SeedKBinding.originalSeed_actualGauge_fixed` (BE R3, run 49907672429). It comes from `frozenFiber_two_generators_zero` (c = 2, 1), the flows and the ZYZ factorization. The source blobs are unchanged since BE. The AM gauge-scalar audit is bosonic and conditional only.
- **Uniqueness with exactly the Lean generator set.** The 8 star planes plus colour 1 and 2 leave one free coefficient. The system is a single connected block, and all zero-weight states are even.
- **Pilot (authorized: 15 min, 4 GB).** Reflective checker `SeedElimChecker.lean`, whose `check_sound` uses only `propext` and `Quot.sound`. Prefixes of 4k and 8k facts: replays of 55 s and 80 s, about 8 ms per fact, peak 1.72 GB (**unreliable**, corrected in §44), 569 s used. The certificate has 250,227 facts, 236k of them path compressions; union-by-size is the next optimization.
- **Variational.**
  - Exact inertia: 66A − 25M has exactly one negative direction, and 45 < λ₂ < 45.5.
  - The frozen ratio equals λ₁ to about 10⁻¹¹.
  - No witness with fewer than 16 sections or lower degree works; the best 15-section witness gives 0.38013 against 0.37879.
  - No family form is negative semidefinite.
- **Open correspondence obligations:** (i) generator lemmas, (iii) adapted vacuum and basis, (iv) equations in Lean, (v) the F_p → ℂ determinant lift.


## 44. Addendum (2026-12-22): native seed characterization, full F_p kernel check, research checkpoint

Owner request of 2026-12-21 23:05 (A–E). Records: [native seed characterization](../computational/python-first-20261124/bfss-physical-implication/FIXED52_NATIVE_SEED_CHARACTERIZATION_2026_12_22.md) · [FIXED52 O5 research checkpoint](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_RESEARCH_CHECKPOINT_2026_12_22.md) · [receipt](../computational/python-first-20261124/bfss-physical-implication/local-exact/native_uniqueness/native_uniqueness_receipt.json).

- **Strategy change (A).** I used Lean's native `Fermion 2` basis instead of building an adapted vacuum and basis; open item (iii) of §43 is no longer needed.
  - The torus is diagonal.
  - There are 79,712 zero-weight states and 5,516,160 equations over ℤ[i], from the 36 planes and 3 colours (the Lean set and its commutators).
  - The seed satisfies every equation exactly (**C**).
  - With the Lean set alone, two-term elimination stalls at 18,016 roots: a heuristic limit, not a rank fact.
- **Full certificate (B; 60 min, 4 GB).**
  - Union-by-size uses 79,711 steps, the minimum.
  - Static time-stamped checker with a soundness proof (**L**).
  - `native_line` is kernel-checked in 114 segments of 700 unknowns: at most 3.27 GB, 1,913 s for the full run, about 2,844 s recorded including all calibration and failures. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
  - Sampled `leanchecker` replay passed; a full replay has not been run.
  - Failed designs, with time and memory, are in the record (§4).
- **Rank lifting (A item 3).** `complex_kernel_trivial_of_mod` (**L**, generic). It applies to the actual ring ℤ[i]. Instantiation for the 79,711-square system is open.
- **Measurement correction.** The 2026-12-21 seed-pilot peak (1.72 GB) is **unreliable**: the watchdog missed `lean` under `lake env`. Annotated in the pilot receipt, the 2026-12-21 memo, §43 and atlas T3; the values are kept for provenance. The packed-benchmark figures stand (lean ran directly).
- **Open for the native uniqueness theorem**, so it is not yet ready for strict qualification:
  - (a) basis action of Majoranas on coordinate vectors;
  - (b) the coordinate formula for G·v, including commutator generators;
  - (c) zero-weight support completeness, the main new obstacle (proposed per-colour 256-state convolution argument, H);
  - (d) assembly through §5 of the record.
- **C. BX.** The artifact cross-check is still blocked by the host allowlist. The qualified endpoint is distinct from the unqualified antecedent and is not reopened.
- **D. Checkpoint.** Written. Atlas T4–T5 added; N1 extended.
- **E.** Native O5 remains unauthorized; none was done. No CI dispatch is needed for this commit.

## 45. Addendum (2026-12-22, morning): native seed uniqueness proved in Lean (local), exact route

Owner request of 00:49 (complete native seed characterization; full independent replay). [Record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_NATIVE_SEED_UNIQUENESS_LOCAL_2026_12_22.md) · [receipt](../computational/python-first-20261124/bfss-physical-implication/local-exact/native_uniqueness/native_uniqueness_exact_receipt.json).

- **Result (L).** `FCP.NativeUniquenessFinal.native_invariant_line`: on Lean's `Fermion 2`, a nonzero vector annihilated by the eight star-plane `planeK` and colour generators 1, 2 spans all such vectors; `native_seed_characterization` specialises to the frozen seed with the qualified AJ/BE annihilation and nonvanishing as hypotheses. Hence the invariant space is exactly the seed line: existence **Q**, uniqueness **L**. Standard axioms only.
- **Route.** Bracket lemma `[K(A),K(B)] = K(AB−BA)` from qualified LB1C1 (the historical W0C2B2 statement, proved locally by a different route; W0C2B2 stays unqualified); packed equations; prefix-parity phases; term-list correspondence by kernel `decide`; torus support; bucket completeness; exact `ℚ(i)` static certificate with derived rows (309 segments); assembly. Rank lifting not needed; the F_p certificate and lifting lemma are retained as superseded **L** evidence.
- **Measurements.** In the record §4 and the receipt (kernel profile, failed designs, segment times and memory).
- **Replay.** Stock `leanchecker`: 343/343 modules passed (all 309 segments included); 309 segments checked in 8,812 s, peak 7.2 GB.
- **Not done.** No CI candidate staged; no dispatch. Native O5 untouched. BX artifact cross-check still blocked by host allowlist.
- **Next.** If the owner wants qualification: a strict contract importing AJ/BE directly, with the 309 segments regenerated in CI (about 2.5–3 h of kernel time on two cores; can be sharded).

## 46. Addendum (2026-12-22, day): FIXED52-BY and W0C2B3 qualification packages

Owner request of 09:03 (strict qualification of the native seed characterization with direct consumption of AJ/BE R3 and
nonvanishing; W0C2B2 audit; preserve the superseded routes; reassess after qualification).

- **BY candidate (prepared, not dispatched).** [Contract](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BY_NATIVE_SEED_CHARACTERIZATION_CONTRACT_2026_12_22.md). `FCP.NativeSeedCharacterization.invariantSubspace_eq_span`: the common kernel of the eight star-plane generators and colour generators 1, 2 on `Fermion 2` equals `ℂ ∙ originalFixed52Seed`; `finrank_invariantSubspace = 1`; group form `groupInv_iff_mem_span` (actual gauge action and plane unitaries). AJ `original_fixed52_nonzero_annihilation`, BC `frozenFiber_two_generators_zero`, BE R3 `originalSeed_eq_scaled_frozen` and AK are imported from the BU closure, not assumed. Workflow: 8 segment shards plus a final job (BW `oai`/`restore` reused unchanged).
- **W0C2B3 candidate (prepared, not dispatched).** [Contract and audit](../computational/python-first-20261124/bfss-physical-implication/W0C2B3_LIE_BRACKET_CONTRACT_2026_12_22.md). The bracket proof resolves W0C2B2 entirely (all four frozen roots) and proves the prospective W0C2B3 bracket directly, with only `A` skew. Separate one-job workflow; local qualifier passed all modes.
- **Local evidence (L).** BY: full rehearsal with the exact qualifier, every mode, all 8 shards (1,264–1,395 s each, peak ≤ 12.2 GB) and the final job (35 modules, 2,286 s, peak 12.6 GB); segment dependencies byte-identical across jobs; [receipt](../computational/python-first-20261124/bfss-physical-implication/local-exact/native_uniqueness/by_local_rehearsal_receipt.json). W0C2B3: all three modes passed locally.
- **Preserved.** F_p route (commit `86fc00be1`), exact route, `NativeUniquenessFinal` (hypothesis form, superseded), failed designs (uniqueness record §§4–5).
- **Reassessment.** Pending a BY GREEN, as the owner asked; a preliminary scoping is in the BY contract's last section.

## 47. Addendum (2026-12-22, evening): W0C2B3 GREEN, BY R1 RED

- **W0C2B3 GREEN**, run 51220489437 on `7fdca37`: bracket, defect zero and the four frozen W0C2B2 roots qualified
  ([record](../computational/python-first-20261124/bfss-physical-implication/W0C2B3_GREEN_2026_12_22.md)).
- **FIXED52-BY R1 RED**, run 51170827078 on `7fdca37`: shards GREEN (309 segments), final job killed by a runner shutdown
  (exit 143) during BW's unchanged OAI step, no assertion failed
  ([record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BY_R1_RED_RUNNER_SHUTDOWN_2026_12_22.md)).
  Recommended: fresh dispatch on the current main head, whose candidate files are byte-identical to `7fdca37` (not "re-run failed jobs", which cannot find attempt-1 shard
  artifacts). If it recurs, lower OAI build parallelism in a new candidate.
- Job logs stored in `fixed52_by_run_51170827078/` and `w0c2b3_run_51220489437/`. Reassessment still waits for a BY GREEN.

## 48. Addendum (2026-12-23): FIXED52-BY GREEN; RWE crosswalk

- **FIXED52-BY GREEN**, run 51232966025 on `e4942e4` ([record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BY_GREEN_2026_12_23.md)). The native seed characterization is qualified.
- **RWE crosswalk** (owner request 2026-12-23 11:41): [assessment](../rwe-crosswalk-20261223/RWE_CROSSWALK_ASSESSMENT_2026_12_23.md), [note for the RWE Lead](../rwe-crosswalk-20261223/RETURN_TO_RWE_LEAD_2026_12_23.md) (for the owner to route; RWE repository read only, pins recorded).
- **New L:** four modules in `research/rwe-crosswalk-20261223/lean/`, exact qualifier passed locally with replay. **RWEX1 prepared, not dispatched** ([contract](../rwe-crosswalk-20261223/RWEX1_CONTRACT_2026_12_23.md)).
- **New A, unreviewed:** [sector bound](../rwe-crosswalk-20261223/SECTOR_BOUND_LAMBDA2_PLUS_LAMBDA3_2026_12_23.md), λ₂ + λ₃ ≥ 8 confines, ≤ 2 scatters, 58 types open. It should get an independent review before anyone relies on it.
- **Reassessment after BY:** no simplification of O5; a gain for the sector theorem (explicit seed states, qualified fermion rotation action).
- **Next:** RWEX1 dispatch; review of the sector bound; near-valley estimate for R = 128, 84; `S ⊗ R` on eigenvectors.

## 49. Addendum (2026-12-23, later): RWEX1 GREEN; colour-cell confinement assessed; CELL1 prepared

- **RWEX1 GREEN**, run 51435670941 on `7dbb0506a` ([record](../rwe-crosswalk-20261223/RWEX1_GREEN_2026_12_23.md)); job log stored. The artifact ZIP is not downloadable from this session and expires 2027-03-23.
- **Assessment** (owner request 14:21): [colour-cell assessment](../colour-cell-20261223/COLOUR_CELL_ASSESSMENT_2026_12_23.md) with the obligation table; [second note for the RWE Lead](../colour-cell-20261223/RETURN_TO_RWE_LEAD_2_2026_12_23.md), for the owner to route.
- **Independent findings.** Claim A sound. Claim B's type set is right (Gemini's correction concerns the proof only); half-turn sign computed, +. [Zero modes are rotation invariant](../colour-cell-20261223/ZERO_MODES_ARE_ROTATION_INVARIANT_2026_12_23.md) (A, unreviewed).
- **New L:** `CliffordDimension`, `ClosedMultiplet`, `LinearMomentCompactness`; exact qualifier passed in all modes. **CELL1 prepared, not dispatched** ([contract](../colour-cell-20261223/CELL1_CONTRACT_2026_12_23.md)).
- **Corrected:** suggestion 4 of the first RWE note (−10, not −2, for classical bosons).
- **Next:** CELL1 dispatch; independent review of the zero-mode argument; core identity in Lean; frozen spectrum of `B`.

## 50. Addendum (2026-12-23, evening): CELL1 GREEN; zero-mode audit; ZMR1 prepared

- **CELL1 GREEN**, run 51461241168 on `3abe2bc35` ([record](../colour-cell-20261223/CELL1_GREEN_2026_12_23.md)); log stored. Artifact 17718698467: ZIP supplied by the owner, verified (digest, blobs, oleans, axioms) and stored beside the record.
- **RWEX1 artifact preserved** and verified ([record](../rwe-crosswalk-20261223/RWEX1_GREEN_2026_12_23.md)).
- **Zero modes** (owner request 15:39): [audit](../zero-modes-20261223/ZERO_MODE_AUDIT_AND_ESTIMATE_2026_12_23.md); RWE's review copied by blob; [third note for the RWE Lead](../zero-modes-20261223/RETURN_TO_RWE_LEAD_3_2026_12_23.md), for the owner to route.
- **Lesson.** The operator was already in our September 24 preprint. Search `preprints/` before deriving, not only the research records.
- **New L:** `RotationMultiplier`, `RotationAlgebra`, `CoreRotation`, `CutoffIdentity`; exact qualifier passed in all modes. **ZMR1 prepared after CELL1 was assessed, not dispatched** ([contract](../zero-modes-20261223/ZMR1_CONTRACT_2026_12_23.md)).
- **Boundary (owner):** no uniform gap, ground-state existence or uniqueness conclusion.
- **Next:** ZMR1 dispatch; the estimate on the core; then `H u = 0` implies the Haar projection fixes `u`.

**Later on 2026-12-23:** the owner reports ZMR1 in progress and has routed the third note to the RWE Lead. Standing instruction: wait for the RWE Lead's direction before proceeding; do not formalise the estimate or dispatch anything until then. Assess ZMR1 from its log when the owner reports it.

## 51. Addendum (2026-12-23, night): ZMR1 GREEN; zero-mode theorem in Lean; ZMI1 prepared

- **RWE released us** to continue; its reviewer (Gemini) is checking the all-plane estimate, the low-energy statement and the sector bound. No RWE requests are open. The wait instruction in §50 is lifted.
- **ZMR1 GREEN**, run 51471375077 on `88b2bf67` ([record](../zero-modes-20261223/ZMR1_GREEN_2026_12_23.md)); log stored. Artifact 17722341090: ZIP supplied by the owner, verified and stored beside the record.
- **New L, the main result:** `ZeroModeInvariance.zero_mode_rotation_invariant`: `H u = 0` implies `pairedRotationHaarProjection u = u`, for the original physical SU(2) Hamiltonian, no further hypothesis. On the way: `MultiplierSize`, `CoreEstimate`, `WeakRotation` (every N) and `PairingDerivative`. Standard axioms only.
- **ZMI1 prepared after ZMR1 was assessed** ([contract](../zero-modes-20261223/ZMI1_CONTRACT_2026_12_23.md)); dispatched by the owner as run 51480186595 on `0fd0ac1f`, result to be assessed before any successor gate. The owner is routing the fourth RWE note. It uses only the single-plane estimate, not the items under review.
- **For the main programme:** the kernel lies in the rotation-fixed space, so restricting trial vectors to that space (as FIXED52 does) loses no overlap with the kernel. This says nothing about whether the kernel is nonzero.
- **Boundary (owner, still in force):** no uniform gap, ground-state existence or uniqueness conclusion.
- **Next:** assess ZMI1; then, depending on the RWE review, the all-plane estimate or the type-λ projection needed for sector positivity.

## 52. Addendum (2026-12-23, night): ZMI1 GREEN; Gemini review assessed; next is Claim A

- **ZMI1 GREEN**, run 51480186595 on `0fd0ac1f` ([record](../zero-modes-20261223/ZMI1_GREEN_2026_12_23.md)): **Q**, every zero mode of the original SU(2) Hamiltonian is rotation invariant. Log stored. Artifact 17725964327: ZIP supplied by the owner, verified and stored beside the record.
- **Review received through RWE** ([assessment](../zero-modes-20261223/GEMINI_ROTATION_REVIEW_ASSESSMENT_2026_12_23.md); report, script and output stored). Constants confirmed; six corrections to our audit accepted and entered there, original text kept. One disagreement: the closure needs no projection.
- **New L** (strict compile and `leanchecker` replay, standard axioms): `LocalAngularDomain` (estimate on the whole closed charge graph; `⟨Jφ, f_n⟩ → 0` for bounded low-energy sequences; every N) and `NonsingletEscape` (SU(2): the non-singlet part leaves every ball, uniformly in the type, no rate). Not staged: they go into the next gate that uses them.
- **Plan changed.** The 36-plane constants and the Casimir bound are not formalized now. **Claim A** is the only missing analytical input for positivity when `λ₂ + λ₃ ≥ 3`. First step: the frozen bound for fixed colour directions on states of one rotation type.
- **For the owner:** [fifth RWE note](../zero-modes-20261223/RETURN_TO_RWE_LEAD_5_2026_12_23.md) is being routed. No gate is prepared or awaiting dispatch.
- **Boundary (owner, still in force):** no uniform gap, ground-state existence or uniqueness conclusion.

## 53. Addendum (2026-12-23, night): Claim A started; shorter route to the frozen bound

- **ZMI1 evidence complete:** ZIP verified and stored. The owner is routing the fifth RWE note.
- **New route** ([note](../claim-a-20261223/CLAIM_A_ROUTE_2026_12_23.md)) to `h ≥ √2 r (λ₂ + λ₃ − 2)`: no branching theorem, oscillator spectrum or level count. **L:** `WeightRestriction` (rotations fixing one axis generate a type from its highest-weight vector) and `CompressionBound` (a bound on weight-`N` vectors extends to the type). **C:** the fermion inequality is exact at −10.
- **Claim A itself is still A.** The note lists the remaining steps. **Next:** the operator inequality `h ≥ √2 r (J₃₄ + J₅₆ − 2)` in Lean, bosonic and fermionic parts separately.
- No gate is prepared or awaiting dispatch. Boundary unchanged: no uniform gap, ground-state existence or uniqueness conclusion.

## 54. Addendum (2026-12-23, night): the frozen operator inequality is proved in Lean

- **New L** ([route note](../claim-a-20261223/CLAIM_A_ROUTE_2026_12_23.md)): `slice_frozen_bound`, `h ≥ √2 r (J_ab + J_a'b' − 2)` on every slice of the original smooth core, with modules `FrozenInequality`, `FrozenForm`, `FrozenSource`, `SliceBound`. Strict compile, `leanchecker` replay, standard axioms.
- The fermion constant −10 is now proved for the original gamma matrices, no longer only computed.
- **Claim A itself is still A.** Remaining rows are in the note. **Next:** `[J, J]` on the core and commutation of the frozen form, then the bound for a whole type at one slice.
- Build note: `slice_frozen_bound` needs `maxHeartbeats 1600000` (about 80 s); everything else uses the default.
- No gate is prepared or awaiting dispatch. Boundary unchanged: no uniform gap, ground-state existence or uniqueness conclusion.

## 55. Addendum (2026-12-23, night): frozen bound for a whole rotation type; CLA1 prepared

- **New L** ([route note](../claim-a-20261223/CLAIM_A_ROUTE_2026_12_23.md)): `frozenEnergy_type_bound`. On the slice `x_{·c} = r e_o` of the original paired SU(2) core, every function in a finite-dimensional space generated by highest-weight vectors of weight `N = λ₂ + λ₃` has frozen energy at least `√2 r (N − 2)`. New modules: `GeneratorRelations`, `TypeBound`, `SliceTypeBound`, `SliceField`.
- **Correction to our own route:** the restriction and compression lemmas used one highest-weight vector, which covers one irreducible copy. They now take a set of vectors, so isotypic states are covered. `WeightRestriction` and `CompressionBound` changed; the receipt has the new blobs.
- **CLA1 prepared, not dispatched** ([contract](../claim-a-20261223/CLA1_CONTRACT_2026_12_23.md)): all ten Claim A modules in one gate, 102 OAI modules built. All earlier gates are assessed, so it may be dispatched.
- **Claim A itself is still A.** **Next:** other directions and colour vectors, Fubini over `u`, then the cells.
- Build notes: `sub_eq_zero.mp` against `Commute` on `Module.End` hits the recursion limit; prove the `Commute` lemma for an abstract ring first. Generalize concrete operators before `LinearMap.congr_fun`.
- Boundary unchanged: no uniform gap, ground-state existence or uniqueness conclusion.

## 56. Addendum (2026-12-23, late): CLA1 GREEN; frozen bound for every direction and colour vector

- **CLA1 GREEN**, run 51503355189 on `f0c341a26` ([record](../claim-a-20261223/CLA1_GREEN_2026_12_23.md)): **Q**, the frozen bound for whole rotation types on slices `x_{·c} = r e_o`. Log stored. Artifact 17735567302: ZIP supplied by the owner, verified and stored beside the record.
- **New L** ([route note](../claim-a-20261223/CLAIM_A_ROUTE_2026_12_23.md), [receipt](../claim-a-20261223/lean/LOCAL_RECEIPT_FRAMES_2026_12_23.json)): `direction_bound`, the same bound for every valley direction and every colour vector, with highest-weight vectors for the original axes. Modules `FrameChange`, `FrameExp`, `FrameWeights`, `FrameSlice`, `FrameField`.
- **Plan changed:** the rotation and gauge actions on functions (HBD20 to HBD32) are not needed. The canonical relations are frame independent, and the weights are turned inside a finite-dimensional module.
- **Claim A itself is still A.** **Next:** `T ≥ T_n`, `V ≥ V_n` and integration over the valley coordinate; then cells and the outer region.
- Build note: a `def` of type `SmoothCore 2 →ₗ[ℂ] SmoothCore 2` built from a generic operator stores its own copies of instance proofs, and later unification then exhausts the recursion limit. State the generic operator inline.
- No gate is prepared or awaiting dispatch. Boundary unchanged: no uniform gap, ground-state existence or uniqueness conclusion.
