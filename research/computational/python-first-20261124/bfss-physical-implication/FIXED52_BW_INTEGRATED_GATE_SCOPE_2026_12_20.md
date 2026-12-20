# FIXED52-BW integrated gate: scope draft (2026-12-20)

**Status: scope draft. This is not a candidate contract, and nothing is staged or dispatched. The local prerequisite is now satisfied (see below).** A candidate contract with pins follows only after the full consumer assembly replays locally (owner instruction, 2026-12-20).

## What a GREEN BW would qualify (target)

`FCP.BFSSFixed52LiteralBoundary.fixed52_conditional_quarter_energy`: for one common `N`, the seven O5 identities at `originalFixed52Seed` imply

> ‖normalizedWeightedOutput (1/4)‖² / 16 < 25/66,

which is BT's quarter-energy statement. The pieces would be:
- `literalMass = litMass`, `literalH = litH`, `literalA = litA`, by unfolding `ordinaryChargeField`;
- `literal_margin`, built from `native_charge_A`, `native_charge_H` and `gaussian_mass_bridge`;
- `trial_local_margin` (Q, BV);
- BT's `literalMass_pos` and `fixed52_quarter_energy_iff` (Q, BT/BU).

## What it would not qualify

- **The O5 identities.** They remain explicit option-B hypotheses: universal polynomial identities on all 256 ordered section pairs. Native agreement at finite fixtures (mass, y at three fixtures; τ, ν, β at (0,0,1); v, t pending) is evidence, not proof.
- **Native BFSS existence.** The analytic continuation of these statements beyond the fixed trial is not covered, and no physical validity follows from a mathematical qualification.

## Environment

- **BT side.** Restore the qualified BU closure artifact 17327040900, with digest `sha256:be88ab591dcae427270ee570f88312e7a6c5bda02ed1d45e3f3439d94efccafc` (verified locally 2026-12-20; expires 2027-03-19). It contains 3,866 diagnostics and 2,316 OAI `.olean` files, and no module name overlaps the native chain.
- **Native side.** The 114-module local-exact closure of `BFSSFixed52NativeLiteralMargin` and the consumer `BFSSFixed52LiteralBoundary`. This includes BV's 83 modules. Every module is built sequentially in strict mode and replayed with `leanchecker`.
- **Memory.** Native modules peak at about 9.2 GB (`BFSSFixed52NativeABridge`, `BFSSFixed52NativeAAssembly`), which fits the 16 GB runner if modules run one at a time.

## Local prerequisite (satisfied 2026-12-20, L)

`BFSSFixed52LiteralBoundary` (blob `86be7fbe`) passes strict elaboration and `leanchecker` replay against the restored closure. All four roots use only `propext`, `Classical.choice` and `Quot.sound`. The receipt is `fixed52_bw_literalboundary_receipt_2026_12_20.json`, with logs in `fixed52_bw_boundary_logs_2026_12_20/`.

Facts the candidate contract must carry:

1. **Search path.** Lean resolves the package `OAI` from the first search-path root that contains it. A merged root is therefore needed: the local OAI build, the artifact's OAI tree, and the artifact's diagnostics tree. No module names overlap.
2. **Missing OAI modules.** Some OAI modules imported by the artifact's `.olean`s are in neither the artifact nor a fresh tree. These were found by scanning the import tables of all 6,182 artifact `.olean`s with `Lean.readModuleData` (`artifact_import_scan.lean`) and compiled from `lean/OAI` sources. CI must compile them too, or restore them from its Mathlib/OAI cache.
3. **Replay scope.** The replay checks the consumer's own declarations; the imported BT/BU `.olean`s are taken as qualified by their CI runs.
4. **Cost.** The consumer elaborates in about 18 s with a peak of about 7.5 GB.
