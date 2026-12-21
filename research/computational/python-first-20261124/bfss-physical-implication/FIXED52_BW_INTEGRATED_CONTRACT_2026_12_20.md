# FIXED52-BW candidate contract: integrated conditional existence (2026-12-20)

**Status: GREEN (run 50716249847 at `bd69da1b6`, 2026-12-21). See [FIXED52_BW_INTEGRATED_GREEN_2026_12_21.md](FIXED52_BW_INTEGRATED_GREEN_2026_12_21.md).** The original candidate-contract text below is preserved unchanged. This contract supersedes the [scope draft](FIXED52_BW_INTEGRATED_GATE_SCOPE_2026_12_20.md) and keeps its scope. The only addition is the composition with BU's qualified endpoint, which the owner asked for on 2026-12-20 at 16:06.

## Target

`FCP.BFSSFixed52LiteralBoundary.fixed52_conditional_nonzero_kernel` (`local-exact/BFSSFixed52LiteralBoundary.lean`) states the following. Fix any real `N`, and suppose the seven O5 identities (`hmass`, `hy`, `htau`, `hnu`, `ht`, `hb`, `hv`) hold at `originalFixed52Seed` with that same `N`. Then

> ∃ k : (originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData).domain, H₀ k = 0 ∧ (k : physicalSpace) ≠ 0.

The theorem has **no other premises**. It is BU's qualified `quarter_margin_nonzero_kernel` applied to `literal_margin_seed`.

Other key roots required by the qualifier:
- `literalMass_eq_lit`, `literalH_eq_lit`, `literalA_eq_lit`, `literal_margin_seed` and `fixed52_conditional_quarter_energy`;
- `native_charge_A`, `native_charge_ibp_s`, `corrS_eq`, `literal_margin`, `native_charge_H`, `gaussian_mass_bridge`;
- BV's `trial_local_margin`.

## What GREEN qualifies, and what it does not

- **Qualified (Q on GREEN):** the implication from the seven O5 identities to existence of a nonzero normalizable zero-energy vector. Qualification also covers the conditional literal margin and the quarter-energy bound.
- **Not qualified:** the O5 identities themselves. They remain explicit option-B hypotheses (H): universal polynomial identities over all 256 ordered section pairs. Native agreement at finite fixtures (C) is evidence for them, not a proof:
  - mass and y at three fixtures;
  - τ, ν and β at (0,0,1);
  - v and t at (0,0,1), (1,3,5) and (2,3,4).
- **No physical claim.** Mathematical qualification implies nothing about physical validity.

## Pinned inputs

- **Qualifier.** `local-exact/qualify_fixed52_bw.py` pins all 115 local-exact modules by Git blob, in topological order. They are BV's 83 (identical pins, asserted against `qualify_fixed52_local_margin.py`), the 31 modules of the native chain, and the consumer `BFSSFixed52LiteralBoundary`.
- **Workflow.** `.github/workflows/bfss-fixed52-bw-integrated-strict.yml` is dispatch-only and main-only. It requires `candidate_sha == GITHUB_SHA` and checks the workflow identity. Lean is 4.34.1 and Mathlib is `d13f23b7`. Its permissions are `contents: read` and `actions: read`; the token is used only to read the BU artifact. Actions are pinned as in BV.
- **BU closure.** Run 50520343201, attempt 1, job 155884079610, head `4a9c037c64ef51f481294a94fe4a1f55a459f233`. Artifact 17327040900:
  - name `bfss-fixed52-bu-combined-closure-4a9c037c…-1`;
  - size 1,240,024,073 bytes;
  - digest `sha256:be88ab591dcae427270ee570f88312e7a6c5bda02ed1d45e3f3439d94efccafc`;
  - expires 2027-03-19.

  The qualifier checks the run, job and artifact metadata through the API. It then checks the zip's sha256, rejects absolute paths, `..` and symlinks, and requires exactly 6,182 `.olean` files plus `bu-final-hashes.json`. Every file must match its recorded hash.
- **OAI source targets.** 57 lake targets: the 5 OAI modules the native chain imports directly, plus the 52 further OAI modules with source that the BU closure imports but does not contain. Their source closure has 697 modules.

## Gate steps (markers)

1. `preflight` → `BFSS_FIXED52_BW_PREFLIGHT_PASS`. This step:
   - checks the pins;
   - scans for `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` and `extern`;
   - checks import discipline (local imports in topological order; `diagnostics.` only in the consumer; OAI imports only from the 5 listed);
   - runs BV's full preflight, including byte-identical regeneration of the 36 generated modules.
2. `oai` → `BFSS_FIXED52_BW_OAI_PASS`: `lake build` of the 57 targets.
3. `restore` → `BFSS_FIXED52_BW_RESTORE_PASS`. This step verifies custody and assembles a merged search root from the lake-built OAI tree and the closure's OAI and diagnostics trees. It **asserts that no relative path occurs in both.**
4. `build` → `BFSS_FIXED52_BW_BUILD_PASS`. The 115 modules are compiled sequentially with `-DElab.async=false -DautoImplicit=false -DwarningAsError=true` and `LEAN_PATH=root:$LEAN_PATH:obj`, then each is replayed with stock `leanchecker`. This step also requires:
   - every reported root uses only `propext`, `Classical.choice` and `Quot.sound`;
   - every key root is present;
   - `git diff --exit-code HEAD -- lean` passes.

   The workflow also counts 115 `MODULE … PASS` lines and writes `BFSS_FIXED52_BW_INTEGRATED_STRICT_PASS`.

## Search-path facts (verified locally)

- Lean resolves the package `OAI` from the first search-path root that contains it, so the merged root is required.
- Two sets were computed: every import of the 6,182 closure `.olean` files (read with `Lean.readModuleData`), and the native chain's direct OAI imports. Each import resolves either to a closure file or to a module in the 697-module source closure of the 57 targets. The two sets have no overlap and no import is unresolved (checked 2026-12-20).

## Trust boundary

`leanchecker` replays the declarations of the 115 local modules. The imported BT/BU `.olean` files are trusted because BU's qualified CI run produced them, and custody is established by the artifact digest and the per-file hashes. The OAI modules are compiled from source in the same run.

## Cost

- **OAI build.** Estimated under 60 minutes (BU's broader build step took about 63 minutes).
- **Local-exact build and replay.** BV's 83 modules took 97 minutes in CI; the native chain adds 32 modules, the heaviest peaking around 9.2 GB.
- **Job timeout.** The job has a 360-minute timeout.

## Local full-gate replay (L, 2026-12-20)

All four modes passed locally with the exact qualifier: `BFSS_FIXED52_BW_PREFLIGHT_PASS`, `…_OAI_PASS`, `…_RESTORE_PASS` and `…_BUILD_PASS`.
- **Restore.** Restore used a local copy of the same zip (`BW_LOCAL_ARTIFACT`), with the API metadata checks executed. The merged root has 7,576 entries and no overlap.
- **Build.** All 115 modules compiled strictly and replayed with `leanchecker`. That gives 300 root reports, all using only `propext`, `Classical.choice` and `Quot.sound`, including `fixed52_conditional_nonzero_kernel`. Module wall time was 137.8 min on 2 cores, and `BFSSFixed52RequestValues08` peaked at about 12.2 GB during compile.
- **Interruption.** The build ran in two parts. A concurrent exploratory Python process caused an OOM kill of `leanchecker` on RequestValues08, so the build resumed from that module.
- **Receipt.** [`fixed52_bw_local_full_replay_receipt_2026_12_20.json`](fixed52_bw_local_full_replay_receipt_2026_12_20.json) records the source blob, `.olean` sha256 and wall time of every module. It supersedes the earlier consumer-only receipt for blob `86be7fbe`.

CI step bounds: OAI build 160 min, restore 30 min, build 280 min, all within the 360-minute job.
