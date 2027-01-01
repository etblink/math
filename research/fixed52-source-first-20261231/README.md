# Source-first reproduction of `fixed52_nonzero_kernel`

2026-12-31. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/source-recovery-claude-20261231`, baseline `8b4899bad59658720cd04fe32f5785e92ef4ed7c`. No gate, no workflow, no change of any statement, seed, proof or earlier file.

- **[Report](SOURCE_RECOVERY_2026_12_31.md):** closure, recovery, what was measured, what is open.
- **[Recipe for the reviewer](REPLAY_RECIPE.md).**
- `tools/recover_sources.py`: runs the historical generators. `tools/source_replay.py`: build, check, scan. `tools/closure.lean`: dependencies of one constant. `tools/enumerate_closure.py`, `tools/check_provenance.py`: write the tables.
- `data/closure.tsv`: every project module with origin, path, options and SHA-256 of the source, and the SHA-256 of the archived object where one exists.
- `data/generated_sources.tar.xz`: all generated sources (2.9 MB). `recovered/`: 23 assembly modules among them, readable.
- `data/provenance.json`: Git blobs of the generators in the tested commits of fourteen gates, with the workflow files and their commands.
- `data/measured.tsv`, `RECEIPT.json`: results of the replay on my machine. The build is complete; the checker run covers 2,688 of 7,328 modules.
