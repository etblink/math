# Replay recipe

For a reviewer on a separate machine. No object of this project is downloaded or reused: not the BU archive, not my objects.

## Needs

- Linux, 16 GB of memory, about 30 GB of disk, Python 3.12 or later, Git. Node is needed only to run the generators (20 or later; `--unpack` avoids it).
- The toolchain of `lean/lean-toolchain` (`leanprover/lean4:v4.34.1`).
- **Trusted base:** Mathlib at the revision in `lean/lake-manifest.json` with the packages that it pins. `source_replay.py` checks the revision. To avoid Mathlib's cache as well, run `lake build` there instead of `lake exe cache get`.

```sh
git clone https://github.com/etblink/math && cd math && git checkout <commit of this directory>
git clone https://github.com/leanprover-community/mathlib4 ../mathlib4
(cd ../mathlib4 && git checkout d13f23b723b8a846827a245b89c10fc7d3f11612 && lake exe cache get)
LEAN=$(dirname "$(cd lean && elan which lean)")
R=research/fixed52-source-first-20261231
python3 -I $R/tools/source_replay.py ../mathlib4 "$LEAN" ../replay
```

The last command generates the sources, compares every source with `data/closure.tsv`, compiles, runs `leanchecker` on every project module, and scans the axioms. It ends with `../replay/receipt.json`.

## Resuming, memory, several machines

- `--minutes=110` stops in time and exits with code 3. The same command continues. An object is kept only if its source, toolchain, Mathlib revision, all its imports and its own SHA-256 agree with the log.
- `--budget=12000` bounds the memory of the running jobs together, `--workers=2` their number. On a machine with 16 GB keep both. With more memory use one worker for each core and about 5,000 MB for each worker.
- `--only=REGEX` splits the work, for example `--phase=build --only='Fixed52Generated\.P[01]'`. The header of the script says how to join two directories.
- `--phase=build`, `check`, `scan` run one stage.

## What to look at

- `receipt.json`: `status` must be `LOCAL_SOURCE_FIRST_NOT_QUALIFIED` (otherwise a module was not checked), `leanchecker_exit_0` must equal `modules.project`, `axioms_reached` must be the three standard ones, and `statement_and_axioms` holds the statement as Lean prints it.
- `compiled_without_warningAsError`: two old modules that use deprecated Mathlib names.
- `archived_objects_different`: should be empty. This comparison is information only. The proof does not depend on it.

## Independence

- **Same kernel.** `leanchecker` replays the objects with the kernel of the same toolchain. It detects objects that the elaborator did not obtain honestly, not an error in the kernel. A second kernel (`lean4lean`, `nanoda`) was not tried here. The file to export would have about 860,000 constants, many of them proved by long computations with large numbers.
- **The generators are not trusted.** They write sources. Every statement in these sources is proved by Lean, and the final assembly states the result for the committed seed.
- **The definitions are not reviewed by a replay.** See the Lead's audit in [FIXED52_LOCAL_EXISTENCE](../zero-modes-20261223/FIXED52_LOCAL_EXISTENCE_2026_12_31.md).
