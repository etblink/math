# Project Lead operating procedure

December 19, 2026 Pacific. Written by the incoming Project Lead (Claude, Opus 5.5) at baseline `63b7ae5785cb12dc1b8cda4a5dd83059bca07221`, under the owner's instruction to document the procedure so successors can continue the work. This is a repository-management record. It does not qualify, promote or demote any mathematical result. Where it describes earlier practice, it describes what the repository shows, not a new rule. Owner instructions override it.

Read this first, then the latest dated `PROJECT_LEAD_HANDOFF_*.md` in this folder, then the [roadmap](../../BFSS_ACTIVE_ROADMAP.md).

## 1. Mandate and authority

- The [truth-first charter](../methodology/TRUTH_FIRST_FOUNDATIONAL_RESEARCH_CHARTER_2026_11_18.md) governs every track. The goal is to learn which claims survive scrutiny, not to prove BFSS or any favored framework. A counterexample, a RED run or a failed premise is a result.
- The owner (`etblink`) sets scope. The Project Lead sequences the work, keeps the records honest and makes routine decisions. Owner approval is needed to change qualification policy, write to retention branches or upstream repositories, rewrite history, delete evidence, or open a new track. A sequencing decision the owner hasn't approved is recorded as a proposal.
- Since December 19 the owner has left working style to the Project Lead, on condition that the procedure is documented. Research records go on canonical `main` ([AGENTS.md](../../AGENTS.md)).

## 2. Starting a session

The workspace may be new, and nothing from earlier chats is remembered, so the repository is the only memory.

1. **Clone shallowly.** The repository holds about 183,000 files and 2.9 GB, and a full-history clone is unnecessary.
   ```sh
   git clone --depth 50 https://github.com/etblink/math
   ```
2. **Fetch the RSKA snapshot commits.** The network reads exact Git objects from pinned commits, and a shallow clone lacks them. Fetch each by SHA (both fetches below were tested on December 19).
   ```sh
   git fetch --depth=1 origin 893a62a6ebadb41123fb0c821486701d8f4e188f   # V6 current snapshot
   git fetch --depth=1 origin 5ba395965deedcea2a3c7c554fc03c134fba17ea   # historical validation snapshot
   node research/maintenance/rska-pilot/network.mjs check      # expect "result": "PASS"
   node research/maintenance/rska-pilot/network.mjs frontier
   ```
   If the baselines in `rska-pilot/network-current.json` or `network-extension.json` have changed, fetch those SHAs instead. A "missing or changed snapshot object" error means a commit is missing, not that the evidence has drifted.
3. **Read the latest handoff and the commits since it.** Run `git log --format='%h %ci %s' -40`. The commit subject verbs (Prove, Check, Preserve, Stage, Record) separate qualified results from local checks and candidates. Read the memo each commit touches, not only the subject line.
4. **Check CI history.** Run `gh run list -R etblink/math -L 20`, and `env -u GH_TOKEN gh api repos/etblink/math/actions/runs/RUN/artifacts` for artifact expiry. These are public and readable without credentials. A success or failure in provider metadata is not theorem status, and receipts govern.
5. **Reconcile before you build.** The RSKA frontier, the roadmap and the root README have lagged the actual qualification sequence in the past. If they disagree, the newest GREEN receipts and handoff memos control. Record the discrepancy and fix the navigation (see section 7).

## 3. Kinds of evidence

Use these labels exactly, and never let a weaker kind stand in for a stronger one.

| Label | What it means | What it does not mean |
|---|---|---|
| `GREEN_QUALIFIED` (strict) | A manual CI run on an exact `main` candidate SHA with pinned Lean `v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The exact donor closure is restored. Every root's `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. A fresh `leanchecker` replay and strict sentinels pass, and artifacts are recorded with SHA-256, size and expiry. | That the Lean statement equals the physical claim, or that it has been downloaded and replayed independently, unless the receipt says so. |
| RED, FAILURE, interruption | A preserved failed attempt with its first causal diagnosis. A harness RED, a source-native RED, a consumer RED and an infrastructure interruption (runner shutdown, HTTP 503) are different things. | Evidence against the mathematics, unless the diagnosis shows that. |
| Local Lean replay | Elaborated with strict warnings and checked with `leanchecker` outside CI, with a receipt JSON. | Qualification. Records say "passed local Lean replay". |
| Staged candidate | Lean source committed but not elaborated. Mark it in the file header and keep it out of the qualified import closure. | Anything checked. |
| Analytical derivation | A handwritten argument in a memo. | Kernel-checked. |
| Exact finite computation | An exact-arithmetic script with pinned inputs, an output receipt and negative controls. | A verified program. The arithmetic bounds are argued, and compiler correctness is assumed. |
| `AUDITED_COMPUTER_ASSISTED_ARGUMENT` | Reviewed analytical premises combined with accepted exact certificates (the current BFSS existence status). | An integrated native theorem or external acceptance. |
| External or reported | Upstream manuscripts, Formal Papers, PaperLib, announcements, and inquiries from the `etblink/relational-intelligence` (RI) repository. | Usable before the AGENTS.md external-lemma audit (revision, declaration, statement comparison, axiom report). RI inquiries are documentary and provisional. |

**Only record what actually ran.** If a claimed computation has no tool output or receipt, say so. The [endpoint error budget](../computational/python-first-20261124/bfss-physical-implication/FIXED52_ENDPOINT_ERROR_BUDGET_2026_12_19.md) already records one such case. Don't repeat it.

## 4. The native gate lifecycle

This is the sequence the FIXED52 and G18HBD gates followed. Letters (AA, AB, … BT) number gates in order, `Rn` is a candidate revision, and an attempt number counts reruns of the same revision.

1. **Contract memo** (`<GATE>_..._CONTRACT_<date>.md`). Give the exact target statement, its difference from existing qualified results, the reused donors with pinned blobs, the independent consumer, and the stop conditions. Check RSKA (`reuse`, `negative`, `evidence`, `route`) before designing new infrastructure.
2. **Candidate.** Add the Lean module under `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/` or `research/.../local-exact/`, an audit or diagnostic module in `lean/diagnostics/`, a qualifier script (`qualify_*.py`) that validates axiom reports and sentinels, and one dedicated workflow `.github/workflows/bfss-<gate>-<name>-strict.yml`.
3. **Workflow shape** (copy the newest GREEN gate, currently FIXED52-BT). Use `workflow_dispatch` with a `candidate_sha` input that must equal `GITHUB_SHA` on `refs/heads/main`. Set `permissions: contents: read, actions: read` and pin every action by commit. The preflight asserts there is no diff in `lean/` against the donor commit, checks the toolchain and Mathlib pins, and lists the tested blobs. Then restore elan and the Mathlib cache, build the frozen donors, restore the donor closure artifacts, compile and replay the new modules, and upload a receipt artifact and a full-closure artifact.
4. **Dispatch.** Dispatch manually, once, on the exact candidate. Never mass-dispatch and never reactivate archived workflows. The [November 28 release](MAINTENANCE_EXIT_SCOPED_RELEASE_2026_11_28.md) and [December 5 release](MAINTENANCE_EXIT_NETWORK_REVIEW_2026_12_05.md) require a reviewed contract first.
5. **Verify and record.** Read the job log and provider metadata. Write `<GATE>_Rn_GREEN_<next>_HANDOFF_<date>.md` (run, candidate, attempt, job, dependency count, closure count, roots and axioms, artifact IDs, SHA-256 and expiry) or `<GATE>_Rn_FAILURE_Rn+1_<repair>_<date>.md`. Never edit an old receipt. Supersede it with a new dated record.
6. **Update navigation.** Update the roadmap row, and the RSKA network when the frontier changes.

**Trigger safety.** On December 19, 184 workflows were dispatch-only. Another 27 also trigger on `push`, but only for the branches `research/hopf-persistence-conjecture-20261203` and `consolidation/fpq-1t-20261207`. Pushing to `main` starts no workflow. Never push to those two branch names. Only `fpq-release-evidence-custody.yml` has `contents: write`.

**Artifacts expire.** GitHub keeps run artifacts about 30 days. For example, the G18HBD68E endpoint closure expires 2027-01-05, AL 2027-01-10 and BT 2027-01-17. A gate that restores a donor closure from an earlier run fails once that artifact expires. Before then, either run the consumer or preserve the bytes under the custody rules in the [evidence provenance index](artifact-audit/EVIDENCE_PROVENANCE_INDEX.json). Record the measured SHA-256 either way.

## 5. Local work

- Do analytical work and bounded exact computation locally, under the scoped releases. Pin the exact inputs, keep failed controls next to passing ones, and separate direct computation from derived identities.
- **Local Lean works (since December 19, 11:55 Pacific).** The owner allowed `cache.mathlib.org`, `lakecache.blob.core.windows.net` and `releases.lean-lang.org`. Elan downloads toolchains from `release.lean-lang.org` (singular), which was still blocked, so install the pinned toolchain from GitHub instead. GitHub serves the same release:
  ```sh
  curl -fsSL https://raw.githubusercontent.com/leanprover/elan/3cc76985a1becb3c03cd65c1c5007e6f186ae474/elan-init.sh | sh -s -- -y --default-toolchain none
  curl -fsSLO https://github.com/leanprover/lean4/releases/download/v4.34.1/lean-4.34.1-linux.tar.zst
  pip install --break-system-packages zstandard   # no zstd binary in the workspace
  # extract into ~/.elan/toolchains/leanprover--lean4---v4.34.1 with the top-level folder stripped
  cd lean && lake exe cache get                    # 8908 files from cache.mathlib.org, a few minutes
  ```
  Then run [`tools/local_lean_strict.sh`](tools/local_lean_strict.sh) `SRC_DIR OUT_DIR MODULE...`. It compiles each module with CI's strict flags, replays it with `leanchecker`, and prints blob, `.olean` hash and axioms. Standalone `local-exact` modules take 10–40 seconds each. Building the OAI donor library (for anything that imports `lean/OAI` or `diagnostics`) is far heavier on 2 CPUs. For those, prefer CI dispatch, or restore a closure artifact once the artifact host (`productionresultssa3.blob.core.windows.net`) is allowed. Record the exact command in every receipt.
- **Strict-mode Lean pitfall.** `warningAsError` turns every linter warning into an error. In particular, unused alternatives in `first | … | …` fail under `linter.unreachableTactic` (see [FIXED52-BU R1](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BU_R1_FAILURE_R2_UNREACHABLE_TACTIC_REPAIR_2026_12_19.md)). The same goes for unused `have`s and similar leftovers. When a candidate can't be elaborated locally, write exactly one proof path per step.
- **Dispatching CI needs a valid token.** On December 19 the session's `GH_TOKEN` was invalid. Git push worked through the session proxy and public API reads worked unauthenticated, but `gh workflow run` needs a valid token. Without one, the owner dispatches.

## 5a. Preserving work: commit each result immediately

The workspace is temporary. Anything not pushed to `main` can disappear on a restart: scratch logs, downloaded ZIPs, compiled objects. The [December 19 endpoint handoff](../computational/python-first-20261124/bfss-physical-implication/FIXED52_SCALAR_MARGIN_AND_ENDPOINT_HANDOFF_2026_12_19.md) records donor ZIPs lost from scratch this way, and [FIXED52 literal source replay](../computational/python-first-20261124/bfss-physical-implication/FIXED52_LITERAL_SOURCE_REPLAY_2026_12_18.md) records a mid-run restart. Earlier Project Leads worked as follows, and successors should too.

1. **One result, one commit, pushed right away.** Commit before starting the next step. Each commit holds the source, a dated memo, a machine receipt and the roadmap line. On December 19, for example, `3effcf7`, `fb748188`, `79fea682` and `c53b1dd9` each record one proved step, minutes apart. Failures, transient infrastructure errors and unchanged retries get their own commits too (`d548fe43`, `990b7c86`, `158d51d4`).
2. **Logs and receipts go in the repository**, not just scratch. Each receipt carries the exact command, source blob, output hash, exit codes and the full axiom report. A short log goes in as a file with a SHA-256 index (example: `fixed52_local_chain_replay_logs_2026_12_19/`). For CI runs, save the decoded job log, which the public API serves.
3. **Check every commit before pushing.** Run `git show --stat HEAD` and confirm the files match the message, and run `git status --short` to confirm nothing intended was left unstaged. A bad pathspec makes `git add` abort without staging anything; that's how `708e198` was pushed holding only a rename.
4. **Correct with a follow-up, never a rewrite.** A new commit should say which earlier commit it completes or corrects, and why (examples: `4248f99`, `349b5f7`). Don't amend or force-push anything already pushed.
5. **After a restart, record only what you observed.** If a run's output is lost, record the checks you actually saw finish, mark the rest not executed, and rerun before relying on it.
6. **Push before the reply ends.** Background processes stop a few minutes after a reply, and the workspace may not survive until the next message. Before replying, `main` should hold everything this session produced.

## 6. Repository rules

- Never rewrite history, force-push, delete evidence or bulk-rename. Don't rename or move `preprints/` folders, and don't reformat `CONTENTS.md` or `overview.tex`.
- Make one coherent record per commit, with an imperative subject naming the evidence kind. Recent examples: `Prove FIXED52 …` for local Lean replay with a receipt, `Stage unqualified …` for a candidate, `Preserve …` for a derivation or audit.
- Dated file names are immutable. To correct a record, add a newer one that supersedes it and say which parts it supersedes.
- A graph edge, a filename, an old status heading or a successful computation doesn't confer qualification.
- Preserve all four classical Hopf cases. FPQ, Hopf persistence and exotic results stay separate evidence types and don't add BFSS premises.
- The community-manuscript rules in the rest of AGENTS.md apply to `preprints/`.

## 7. Ending a session

1. Write `PROJECT_LEAD_HANDOFF_<date>.md` in this folder covering the baseline SHA, what changed, its evidence kind, what failed, what is staged but unchecked, and time-sensitive risks such as artifact expiry. List the next one to three operations in priority order, with the reasoning, and mark which need owner approval.
2. Update the roadmap's obligations, the root README priority paragraph if the frontier moved, and the [maintenance register](README.md).
3. Check that every new relative link resolves, then push to `main` and confirm the remote head matches.

## 8. Related repositories

- [`etblink/Foundational-Convergence-Program`](https://github.com/etblink/Foundational-Convergence-Program) (FCP). The cross-framework comparison program that preceded this repository, with no commits since 2026-10-09 (`cf06212`). Its firewalls carry over here: representation is not identity, model success is not framework confirmation, null subtraction comes before any residue claim, and negative results are kept. Its live state is in its `CURRENT_STATE.md`. Its `README.md` "current frontier" paragraph trails that file. Historical FCP evidence imported here is catalogued under [artifact-audit](artifact-audit/).
- `etblink/relational-intelligence` (RI). Provenance inquiries cited by some FIXED52 memos (for example BK). Treat them as documentary leads.
- Upstream `mathcommunity/oai-math-revised` and `openai/math`: never write to them.
