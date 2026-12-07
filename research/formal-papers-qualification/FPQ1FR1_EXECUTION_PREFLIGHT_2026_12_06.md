# FPQ-1F R1 — execution preflight and isolated replay packet

2026-12-06 Pacific. **READY_FOR_REVIEWED_EXECUTION / NATIVE_NOT_RUN**. Not a RED compilation, not a GREEN qualification. R0 candidate contract at 7f9b96dca024e8a2e263dbeac1b7b61720216a16 remains historical. Scope: four core and two independent consumer roots, not the full rectangular factorization or a physical theorem.

## Source correction and exact target

The pinned Mathlib Basic.lean blob 75aac879ab48e009bb05b5a71a189750e85382e9 declares norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero with explicit vector arguments and norm products rather than powers. Replace that draft invocation with norm_add_sq_real and the actual orthogonality hypothesis; use linarith to combine squared bounds. No target change. Both drafts now explicitly disable autoImplicit. Core R1 blob 81355961c6a52e9ce26843a5425d17d251f717d3, consumer R1 blob a3e354e9b58a3183f60dd290baa659bdeb7ae191. Prior bytes preserved by history. Further elaboration defects remain possible.

Exact approved execution candidate for the proposed launcher: **16a831242c62c8454765b5016607b30e37b52517**. Runner [qualify_fpq1f.mjs](qualify_fpq1f.mjs), blob 37e85714b3c764d255c811399f2569567d4ad282. Pure validator self-test executed before storage: three positive and twelve rejecting controls (eight axiom report controls, four source controls). Both fetched exact R1 sources passed import, root, option and prohibited-token checks. These are static controls, not actual axiom reports. All 42 baseline manifest packages are Git-pinned with no subDir; runner verifies each provisioned dependency revision and tracked cleanliness rather than relying solely on the Mathlib pin. The runner wrapper itself has not been executed from a real checkout.

## Execution blocker and two permissible routes

Local shell inspection: lean, lake, elan not found; GitHub DNS lookup failed during git ls-remote. Git and Node 22 are present. No native attempt was made. Main was observed at original 209fbeb4930fd06426a9a1d3fec2af142042e7f0; all 142 workflow files inspected by name were BFSS-specific. The sampled most recent G18HBD68E workflow requires exact main SHA and its own source/consumer pins, so it is not an appropriate generic runner. No existing workflow is repurposed.

1. Local or Codespaces pinned checkout of candidate above, with existing Lean project dependencies provisioned (historical procedure: pinned Elan installer, then cd lean; lake exe cache get). From repository root execute:

    node research/formal-papers-qualification/qualify_fpq1f.mjs --approved-sha 16a831242c62c8454765b5016607b30e37b52517 --evidence /tmp/fpq-1f-r1-evidence

Evidence directory must not already exist and must be outside checkout. Runner checks HEAD, clean tracked state, allowed scope, exact blobs, all package revisions, Lean version, both exact computational replays, two distinct compiler processes, compiled artifacts and six exact root axiom reports. Logs and receipt retained even on runner-stage failure. It does not modify main or activate CI. The runner requires a real provisioned checkout and has no automatic provisioning.
2. [Inactive manual workflow template](native-draft/fpq-1f-r1-manual-workflow.yml), commit b68c4755eefc3f9554a07c474821489b81c2b91c. Least privilege contents:read, checkout and upload actions pinned to historical project versions, exact immutable target, no push trigger, bounded timeouts, evidence on failure. It checks out the research candidate, NOT main for compilation. GitHub's workflow_dispatch requires a workflow registered on default branch (https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#workflow_dispatch). Registration would therefore require a narrowly scoped, reviewed operational main commit adding this launcher only; no research merge or native source change. The owner has not expressly authorized this exception to the branch-only boundary. Template remains inactive outside .github/workflows. Do not call a branch-only template dispatchable. No run ID exists.

## Disposition

Preserve first actual receipts before any promotion. If failure arises, distinguish provisioning, source elaboration, consumer and axiom/report failure; retain exact run and logs. Do not weaken the mathematical statement, enlarge imports indiscriminately or claim all three axioms necessarily occur. The allowed set is propext, Classical.choice, Quot.sound; subsets permitted. Next scientific step after strict native pass remains the rectangular-factorization adapter. Main, native Lean tree and existing workflows unchanged. FPQ-0A external axiom audit remains outstanding independently.
