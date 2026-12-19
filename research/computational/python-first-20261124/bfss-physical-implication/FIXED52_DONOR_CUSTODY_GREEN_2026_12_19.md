# FIXED52 donor artifact custody — GREEN

December 19, 2026 Pacific. This is an evidence-custody receipt, not a qualification. No theorem status changed.

[Run 50510177934](https://github.com/etblink/math/actions/runs/50510177934), attempt 1, job 155852513567, candidate `99910de6739b1ddae9b79a49f357446660ee41e4` on `main`. The owner dispatched it manually under the [custody contract](FIXED52_DONOR_ARTIFACT_CUSTODY_CONTRACT_2026_12_19.md). Every step succeeded. The decoded job log shows `BFSS_FIXED52_CUSTODY_EXACT_PREFLIGHT_PASS`, 168 `CUSTODY` lines and `BFSS_FIXED52_DONOR_ARTIFACT_CUSTODY_COMPLETE`. The workflow enforces that last line as the final output of the download step.

## Result

The run downloaded and checked all 168 donor artifacts, 1,706,293,137 bytes. For every one, the size matched, the provider SHA-256 digest matched (none was missing), and every ZIP member passed its CRC test. Per run: G18HBD68E 2, AF 5, AG 124, AH 31, AI 1, AL 1, BS 2, BT 2. The repository's retention limit is 90 days.

| Custody artifact | Bytes | Provider digest | Expires |
|---|---:|---|---|
| [17318936734](https://github.com/etblink/math/actions/runs/50510177934/artifacts/17318936734) donor ZIPs, uncompressed container | 1,706,348,525 | `sha256:8f5f0b9ff7f1e996638f5f58ddb5ded400c882daa3106e2d4ec3588f4ff73a20` | 2027-03-19 |
| [17318542167](https://github.com/etblink/math/actions/runs/50510177934/artifacts/17318542167) manifest, summary, logs | 23,617 | `sha256:47218e7fd8f801db3c74b6305b10c76e1c84c8da6478e23d5a8ebceb781d68f3` | 2027-03-19 |

The measured SHA-256 values independently match the digests recorded in earlier receipts:

| Donor | Artifact | SHA-256 | Earlier receipt |
|---|---|---|---|
| AL | 16477065440 | `152a19bb…2b8627c` | AL R1 |
| BT full closure | 17270529900 | `7f8d24ef…a9ef48c9b929aa204afbd` | BT R2 |
| BT receipt | 17272763064 | `80c8850c…7c234ab22a` | BT R2 |

The full per-artifact list, with IDs, names, bytes and SHA-256, is in the [machine receipt](fixed52_donor_custody_receipt_2026_12_19.json). The [decoded job log](FIXED52_DONOR_CUSTODY_original_job_155852513567.log) is preserved byte for byte, and its SHA-256 is recorded in the receipt.

## What this changes

AL's closure, including the AJ global assembly, can now be rebuilt until 2027-03-19 instead of January 8. Later gates must check each restored ZIP against the per-artifact SHA-256 here. A custody copy carries the same evidential weight as the original provider artifact, and no more.

**Limits.** I inspected the run metadata and decoded job log through the public API. The custody ZIPs weren't downloaded or rehashed outside the run, because the blob storage host isn't on this session's allowlist.

## Next

The FIXED52-BU combined endpoint workflow restores BT's closure, rebuilds AJ, AK and AL from these custody copies following AL's recorded steps, and rebuilds G18HBD68E from source. It then compares the five shared diagnostics modules byte for byte and compiles and replays the [staged consumer](local-exact/candidates/BFSSFixed52CombinedEndpoint.lean). The scalar margin remains the open premise.
