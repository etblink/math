# FIXED52: recovered sources and a replay without the BU archive

2026-12-31 to 2027-01-01. Mathematical Assistant (Claude), for the Mathematics Project Lead. Baseline `8b4899ba`. Answers the assignment after [FIXED52_LOCAL_EXISTENCE](../zero-modes-20261223/FIXED52_LOCAL_EXISTENCE_2026_12_31.md).

**M** measured on my machine, **E** estimate. This is a reproduction by the author of part of the proof. It is not an independent validation, and nothing here is qualified.

## Summary

1. **The archive is not needed (M).** All project modules in the import closure of `FCP.Fixed52End.fixed52_nonzero_kernel` were compiled from source into an empty directory. The theorem comes out with the same statement and only `propext`, `Classical.choice`, `Quot.sound`.
2. **More sources were missing than the receipts showed.** The receipts name one direct import, the directional receipt a second module. In fact 6,107 of the 7,328 project modules are in no commit.
3. **All 6,107 are recovered (M).** The historical generators, unmodified, write them in about 20 seconds.
4. **The recovery is exact (M).** All 6,180 objects of the archive that the theorem needs are reproduced byte for byte, including all those of the recovered modules.
5. **Ready for a reviewer.** [Recipe](REPLAY_RECIPE.md): one command, bounded memory, checkpoints, `leanchecker` for every project module. On my machine the build is complete and the checker covers 2,688 modules, among them all outside one uniform generated family.

No statement, seed, proof or earlier file was changed.

## 1. The closure

The enumeration starts from the sources alone and follows `import` lines (`enumerate_closure.py`). It agrees exactly with the import lists in the compiled objects.

| Origin | Modules | Where |
|---|---:|---|
| committed | 1,221 | 761 under `lean/`, 460 under `research/` |
| generated, in no commit | 6,107 | regenerated; now also in `data/generated_sources.tar.xz` |
| **project, together** | **7,328** | `data/closure.tsv` |
| Mathlib | 8,530 | pinned revision `d13f23b7` |
| packages pinned by Mathlib | 378 | batteries, aesop, Qq, plausible, proofwidgets, importGraph, LeanSearchClient |
| Lean toolchain | 1,836 | 4.34.1 |

- None of the other packages in `lean/lake-manifest.json` is used.
- The theorem reaches 863,592 constants through types and values. They lie in 6,982 of the 7,328 project modules. The other 346 are imported but not used.
- The archive holds 6,182 objects; 6,180 belong to the closure.

## 2. The recovered sources

| Family | Modules | Generator | Gate |
|---|---:|---|---|
| `Fixed52Generated`: `Source`, `P·B·All`, `P·B·Audit`, `P·R·Range` | 4,864 | `generate_fixed52_byte_shard.py`, 64 shards | AE, AF, AG, AH |
| `Fixed52BlockChecks` | 33 | `generate_fixed52_block_checks.py` | AI |
| **`BFSSFixed52GlobalAudit`**, `BFSSFixed52GlobalPlane0`–`7` | 9 | `assemble_fixed52_global.py`, `emit` | AJ, AL |
| `Fixed52ColorTemplates` | 41 | `generate_fixed52_color_template_library.mjs` | AO |
| `Fixed52ColorPartitionFull.G·` | 642 | `generate_fixed52_color_partition_pilot.py`, then `transformed` | AW |
| `Fixed52ColorPartitionFull.GlobalAssembly`, `GlobalConsumer` | 2 | `qualify_fixed52_color_global_assembly.py`, `generate_global` | AX |
| `Fixed52ExchangeChunks.B·`, `T·`, `Shard·` | 514 | `generate_fixed52_exchange_shards.mjs`, then `patch_assembly` | BA |
| **`Fixed52ExchangeChunks.GlobalExchange`, `GlobalConsumer`** | 2 | `qualify_fixed52_exchange_global.py`, `global_source` | BB |

**Inputs.** Seventeen files: the seed `BFSSFixed52SeedData.lean`, the gamma table `SU2RealGammaProbe.lean`, and fifteen scripts. `provenance.json` compares their Git blobs with the tested commits of fourteen gates. Every file that existed at a gate has the same blob, with one exception: `recover_fixed52_exchange_shards.py` at BA R2. The BB script records that BA R3 changed only a digest in it.

**What my script adds.** `recover_sources.py` calls these functions in a temporary copy. Two of them also start Lean after writing a file, and there the starting calls are replaced by functions that do nothing. The result was the same in every run, and a check requires that the pins cover every Python script that was loaded.

**Three copies now exist:** the generators with their inputs, the packed sources, and the readable assembly files in `recovered/`.

## 3. Checks of the recovery

| Check | Result |
|---|---|
| imports of each recovered source against the archived object | equal for all (M) |
| recovered sources with a committed twin (`B`, `T` 036, 041, 050) | equal (M) |
| objects compiled from recovered and committed sources against the archive | 6,180 of 6,180 byte-identical (M) |
| the 1,148 later objects against my builds of December 28 to 31 | identical (M) |
| comparison with the source files inside the original CI artifacts | **not done**, see section 5 |

Identical objects mean identical compiled declarations. They do not prove identical source text: a comment or a space could differ.

## 4. The replay

Two cores, 16 GB, two jobs at a time, budget 12.5 GB. Started in an empty directory. The script never opens the archive, except that `closure.tsv` holds its digests for the comparison.

| Stage | Modules | Job time | Peak memory |
|---|---:|---:|---:|
| sources, generated and compared with the table | 7,328 | 1 min | small |
| build | 7,328 | 32.8 h, about 16.5 h of wall time | 11.9 GB |
| axioms and statement | 1 | 1 min | not measured |
| `leanchecker`, all modules outside `Fixed52Generated` | 2,464 of 2,464 | 10.7 h | 11.8 GB |
| `leanchecker`, sample of `Fixed52Generated` | 224 of 4,864 | 0.6 h | 2.7 GB |

**The checker run is not complete.** 4,640 modules of the one uniform family `Fixed52Generated` are left. I stopped there, because the reviewer has to check all modules anyway. At the measured rate they take about 6 more hours on this machine (E). For these modules there is other evidence: their objects equal the archived ones, and by the gate records AF and AH replayed those in the kernel. [RECEIPT.json](RECEIPT.json) therefore says `INCOMPLETE_CHECK`.

**Controls of the script (M).** A damaged object was rebuilt, and the result had the original digest. A foreign object in the search path was removed. A source with one added space was rejected.


- **Largest jobs:** `BFSSFixed52TrialSums21` and its neighbours up to 11.9 GB, `BFSSFixed52SeedRecords` 10.3 GB. The script runs such jobs alone.
- **Most of the time** goes to 2,048 files `P·B·Audit`, about 24 s each.
- **Warnings.** All modules compile with `warningAsError`, except `BFSSBIL0BOriginalFockColorPairGaugeInvariant` and `BFSSBIL0COriginalFockQuadraticGaugeInvariant`. They use deprecated Mathlib names.
- **Forbidden words.** No source contains `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` or `unsafe` outside comments and strings.
- **Checkpoints were used for real:** the build ran in nine segments. One was killed at the two-hour limit of my environment, and the next continued from the log.

**Estimates for a reviewer (E).** With 8 cores and 64 GB the build should take 4 to 5 hours and the complete checker run 3 to 4. I have not measured that.

## 5. Negative findings and remaining obstacles

- **No obstacle remains to building without the BU archive.** Only Lean and Mathlib are still taken as given. `lake exe cache get` downloads Mathlib's objects; building Mathlib from source is possible but was not tried.
- **Original CI artifacts not opened.** I tried to download the BB closure (16937887790) and the custody ZIP (17318936734). My environment blocks GitHub's artifact storage. So the comparison with the original source files is open. The equal objects make a difference unlikely.
- **Some artifacts expire earlier than the archive:** AX (16718513347) on January 13, 2027, BA and BB on January 14. They hold the original generated sources of the colour and exchange families. They are not needed for a rebuild, but are the only original copies. If you want this comparison or a durable copy, it must be made before then.
- **The old replay script remains archive-based.** `replay_local.py` is unchanged. Its receipts stay valid as archive-backed evidence.
- **My first count of the missing modules was wrong.** A search by file name gave 5,948, because short names such as `Block042` also occur elsewhere. The table now uses full module names.
- **Same kernel.** `leanchecker` uses the kernel of the toolchain. A second kernel was not tried.
- **Definitions.** A replay does not review them.

## 6. Recommendation

1. Give the recipe to the fresh reviewer, on another machine, with this commit and no objects from me.
2. Ask the reviewer to run the generators rather than `--unpack`, and to read `recovered/`, which shows how the generated families enter the proof.
3. Save the three artifacts that expire in January, if you want the original files kept.
4. Consider a second kernel for the final assembly only after this replay.
