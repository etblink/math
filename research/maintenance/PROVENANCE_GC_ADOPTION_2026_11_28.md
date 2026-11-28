# Provenance-preserving garbage collection — canonical adoption

2026-11-28 Pacific. Owner delegated the bounded integration decision to Project Lead following the reviewed two-phase pilot. This decision supersedes the pilot-only/no-merge disposition in the historical reviews and catalogue status strings; it does not supersede their evidence limitations.

## Retention contract

- Complete pre-cleanup evidence snapshot: `cab6a648457fbedfbb2451fd4b148323ec5a08ec`, retained at [archive/pre-gc-evidence-20261128](https://github.com/etblink/math/tree/archive/pre-gc-evidence-20261128).
- Pilot checkpoint: `836475b34a3ad1103482d16b4b488c3d524b6e45`, retained at [research/provenance-gc-pilot-20261128](https://github.com/etblink/math/tree/research/provenance-gc-pilot-20261128).
- Original workflow checkpoint: `3f38e7d79ef7e49f5c8a5dcf37276d7b4d1e77bd`.
- Preserve these refs; use immutable commits in evidence citations. No server-side branch protection or independent offsite backup has been established.

The canonical working tree removes only the reviewed 864 duplicate historical workflow files, 225 recovered provider ZIPs and five historical FCP decoded logs. All 1,094 paths, blob identities and byte sizes match the retained checkpoint and their catalogues. Total removed payload: 17,767,878 bytes; the two catalogues total 350,143 bytes, excluding guides. The 68 historical workflow pin occurrences resolve through the archived tree; the 230 vault records retain their receipt joins. Existing evidence statuses and 370/372 known original-provider-artifact custody remain unchanged. Two known originals remain unlocated. No new hash/CRC replay, provider-wide census or native checkout validation is asserted.

[Workflow provenance](../../archive/ci-workflows/WORKFLOW_PROVENANCE_INDEX.json) and [evidence provenance](artifact-audit/EVIDENCE_PROVENANCE_INDEX.json) are the live retrieval indices. Preserve historical paths in receipts; resolve them via commit/path/blob, not through assumptions about the current checkout. Materialize a needed original in a scratch checkout and verify its hash before use. Historical relative links may require viewing the corresponding snapshot. Do not restore archived executable workflows.

## Integration boundary

Compared both complete untruncated archive and research subtrees to the pre-cleanup checkpoint; verified catalogue identities and exact removal sets. The Lean tree, historical gate registry, all proof sources, active computational files, remaining 148 research ZIPs, other track diagnostics, Atlas V7 and RSKA replay inputs remain unchanged. No further removals in this adoption. No destructive history rewriting, force push, object pruning, new CI, Lean proof gate or mathematical experiments. Native and dynamic dependency checks remain limited as recorded in the pilot.

The pilot is concluded. Garbage collection is an occasional maintenance activity, not an independent research objective. Keep current scientific work on main; preserve original evidence in immutable snapshots and index it by relational provenance. Maintenance freeze remains in force until release-readiness is reviewed explicitly.
