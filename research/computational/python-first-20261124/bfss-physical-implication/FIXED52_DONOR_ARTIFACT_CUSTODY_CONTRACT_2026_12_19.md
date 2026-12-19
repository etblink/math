# FIXED52 donor artifact custody — dispatch contract

December 19, 2026 Pacific. Project Lead record. This is an evidence-custody operation, not a proof gate. No Lean, build or mathematical status changes.

## Why custody comes first

The proposed combined endpoint consumer (FIXED52-BU) needs three qualified results in one Lean build: BT's weighted integrals, AL's Haar-fixedness, and the G18HBD68E endpoint.

- **G18HBD68E** rebuilds from sources on `main`. Its own workflow downloads nothing.
- **BT** can be restored from its full-closure artifact `17270529900`, which holds 1,242 modules.
- **AL can't be restored from its own artifact.** The diagnostics import closure of `diagnostics.BFSSFixed52HaarAudit` has 14 modules. One of them, `diagnostics.BFSSFixed52GlobalAudit`, has no source in the repository. AL rebuilt it inside its run from the AF, AG, AH and AI artifacts, through the AJ global assembly (8 `GlobalPlane` modules and a 4,897-entry manifest). AL's own 19 MB artifact holds 15 compiled objects, not that closure.
- The AL and BT diagnostics closures overlap in five modules, all with sources in `lean/diagnostics`: `GaussianProfileAudit`, `HilbertMassAudit`, `PackedSeedAudit`, `PolynomialCoresAudit` and `YukawaAnchorAudit`. They overlap with the G18HBD68E closure in none. This was computed statically from import lines on December 19.

Provider expiry, checked through the public API on December 19:

| Donor | Run | Candidate | Artifacts | Earliest expiry |
|---|---|---|---:|---|
| G18HBD68E | 47680604891 | `8171524518b9` | 2 | 2027-01-05 |
| AF | 48399566171 | `90c67b804b47` | 5 | 2027-01-08 |
| AG | 48417453436 | `8cdf9bbae927` | 124 | 2027-01-08 |
| AH | 48496341153 | `a04b36faf9c6` | 31 | 2027-01-09 |
| AI | 48591292462 | `3331929cfc71` | 1 | 2027-01-09 |
| AL | 48683264259 | `e4311692fda5` | 1 | 2027-01-10 |
| BS | 50374232342 | `e3b1781a7f7d` | 2 | 2027-01-17 |
| BT | 50391328310 | `30fabb1b7c5c` | 2 | 2027-01-17 |

That's 168 artifacts and 1,706,293,137 bytes. A metadata-only dry run of the custody script (`list`) matched these counts and found nothing expired. After January 8, native reconstruction of AL's Haar-fixedness needs custody copies.

## Operation

The workflow is [`bfss-fixed52-donor-artifact-custody.yml`](../../../../.github/workflows/bfss-fixed52-donor-artifact-custody.yml), run by [`custody_fixed52_donor_artifacts.py`](local-exact/custody_fixed52_donor_artifacts.py). It is dispatch-only, with `contents: read` and `actions: read`, and its actions are pinned by commit. The preflight requires `candidate_sha` to equal `GITHUB_SHA` on `refs/heads/main`.

For each run, the script:
1. checks the head SHA, attempt and success conclusion;
2. lists every artifact, with pagination checked against `total_count`;
3. downloads each ZIP and checks its byte size and the provider's `sha256` digest;
4. tests every ZIP member CRC;
5. writes `custody-manifest.json` and `custody-summary.json`.

It then re-checks every file against the manifest and prints `BFSS_FIXED52_DONOR_ARTIFACT_CUSTODY_COMPLETE`.

The workflow uploads two artifacts with `retention-days: 90`. The service caps that at the repository maximum, which is recorded from `GITHUB_RETENTION_DAYS` in the summary. One artifact is the receipt (logs, manifest, summary, tested blobs). The other is the unchanged donor ZIPs, uploaded with `compression-level: 0`. Later gates must check each restored ZIP against the manifest's SHA-256 and the original provider digest.

## Success and failure

- **GREEN:** the sentinel appears last in `custody.log`, and both uploads succeed. The custody record then gives the custody artifact IDs, the measured retention and the new expiry.
- **Any failure:** record it with its first causal cause. That includes a digest mismatch, an expired artifact, a CRC error or an upload error. Don't retry by weakening a check.

## What follows

FIXED52-BU is the [staged combined consumer](local-exact/candidates/BFSSFixed52CombinedEndpoint.lean). It is unelaborated. Its roots are:

- `quarter_weighted_kernel`
- `quarter_literal_kernel`
- `quarter_margin_nonzero_kernel`: if `66(A + H/16) < 25M`, a nonzero vector exists in the native Hamiltonian domain with Hamiltonian value zero.

Its workflow still has to be written. It would restore BT's closure, rebuild the AJ, AK and AL chain from the custody copies following AL's recorded steps, rebuild G18HBD68E from source, compare the five shared modules byte for byte, then compile and replay the consumer. The margin premise stays open, and no existence theorem is claimed.
