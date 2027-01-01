# FIXED52 original CI source custody and Lead review

2027-01-01. Mathematics Project Lead. Recovery candidate
`7cf3253a14cd603bec4996f34c0440f970d4ff2c`.

## Disposition

Accept the source-recovery delivery for independent review at L.
The author-reported complete build is strong evidence that the BU archive
is unnecessary. It remains an author-side reproduction, with 4,640
project modules still unchecked. This record does not qualify existence
or uniqueness. No new qualification workflow was run and main was unchanged.

## Independent evidence checked here

* Read the candidate's report, recipe, receipt, closure and measured
  table, and the source replay implementation.
* Independently recomputed both canonical source and object list
  digests in the receipt. The closure and measured tables contain the
  same 7,328 distinct project module names (1,221 committed, 6,107
  generated), and all 6,180 archived-object digests equal the measured
  rebuilt-object digests. All 2,688 reported checker measurements are
  accounted for: 2,464 outside the Fixed52Generated family and 224
  within it. Job time and memory figures reconcile.
* The receipt's earlier_objects_compared field is 0. The author's
  separate reported comparison of 1,148 later objects to older local
  builds has not been independently verified here.
* Downloaded the original AX artifact, the eight final BA artifacts
  (R2 shards 0 and 2–7, R3 shard 1), and the original BB global artifact.
  All ten raw ZIP SHA-256 digests and lengths match GitHub's recorded
  artifact metadata. See artifacts.json.
* Independently compared the exact original AX joined group and global
  sources, BA generated sources, and BB canonical and copied BA
  sources against the recovered closure's source digests. 2,891 of
  2,891 source-file occurrences match, covering 1,207 distinct
  modules: 1,201 generated colour-template, colour-partition and
  exchange modules and six committed modules. This covers the entire
  recovered colour/exchange families, including both global consumers.
  The remaining 4,906 generated project modules were not compared to
  their original CI source text in this check.
* No replay of Lean was performed by the Lead in this review.
  Object equality above is a comparison of published digests, not
  a fresh build.

## Durable custody

The three large private backup files contain the exact original ZIPs:
AX, BB, and an uncompressed ZIP containing the eight individually
digest-verified BA final ZIPs. Their lengths, contents and check
digests were verified before saving; all three save operations returned
success and the expected byte lengths. The BA wrapper SHA-256 is
4d96aff8a9fa513b876c8b00290cc9b884fdabf2a8baa56060fd2d19f4189400.
No original full ZIP has been added to Git.

This branch preserves every .lean source member from all ten ZIPs as
an independent compact content-addressed archive:
`original_lean_sources.tar.xz` contains 1,858 distinct byte strings
representing all 5,505 occurrences. `members.tsv` records every
ZIP-member path, size and SHA-256. `source_comparisons.tsv` identifies
every direct comparison and its exact module name. The unselected
raw, repeat, and R1 assembly source members are preserved too, but
were not all used as canonical comparisons. All original source
bytes are available independently of Actions retention.

`compare.py` and `pack_originals.py` reproduce the source comparisons
and archive from AX.zip, BA0.zip through BA7.zip, BB.zip, and closure.tsv
in one directory. Hash each original zip against artifacts.json first.
`verify_preserved.py` needs only this directory and the sibling
fixed52-source-first-20261231 recovery package. It verifies byte
coverage and table consistency without the raw original ZIPs.

## Review recommendation

Send the exact candidate to a fresh independent reviewer with the
review request in this directory. No archived project object, no
author object, no --unpack, and no --learn for that replay.
The two warning exceptions are explicit, and should be checked for
actual deprecations. Pin actual toolchain and library/package inputs
and preserve the base object list digest across any resume.
The current script's checkpoint key includes the toolchain version and
Mathlib revision, not the byte digest of all the base objects. This is
a reason to establish immutable base custody on the review machine,
not a defect in the claimed clean build.

The reviewer should not assume independently verified definitions or
physical interpretation merely because the same Lean kernel replays
the proof. The exact source theorem and native Hamiltonian domain
binding remain the subject of review. Keep the BMN uniqueness track
separate.
