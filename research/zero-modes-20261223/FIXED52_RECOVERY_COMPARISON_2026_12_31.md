# FIXED52 source recovery comparison

December 31, 2026 Pacific. Lead check (C). The local existence theorem stays L. No Lean run or qualification here.

I used the [recovery snapshot](https://github.com/etblink/math/tree/117be56c95b2fd33717315295bd58e8445f167de/research/fixed52-source-first-20261231) against main `8b4899bad59658720cd04fe32f5785e92ef4ed7c`. The snapshot was on the Assistant's separate branch. See the [prior model and theorem reading](FIXED52_LOCAL_EXISTENCE_2026_12_31.md). This comparison supersedes the pending source regeneration item there. Custody of the historical BU binary archive remains a separate question.

## What reproduced

I retrieved the generator inputs and recovery package via GitHub, checked all 17 Git blob IDs, ran the supplied recovery driver in a separate workspace without the unpack option and compared each Lean file directly against the pinned source tar. [Independent comparison code](verify_recovery_20261231.py) and [actual output](recovery_comparison_20261231.json).

All **6,115** files (110,641,790 bytes) agree, as do the 23 exposed review copies. The original pack used Python 3.13.18 and Node v22.24.0. My run used 3.12.16 and v24.24.0. The versions in the two manifests differ. The module and input maps agree exactly.

- **6,107** generated modules enter the project table. Each fresh digest matches. All eight families are represented.
- **6** further outputs duplicate committed exchange modules B and T at 036, 041 and 050. They also match the checkout.
- **2** outputs are outside the table, `diagnostics.BFSSFixed52GlobalConsumer` and `diagnostics.Fixed52ColorTemplates.Catalog`. The first name is distinct from the required `diagnostics.Fixed52ExchangeChunks.GlobalConsumer`.
- Thus the proposed project closure counts **6,107 + 1,221 = 7,328**. This comparison did not validate the other 1,215 committed source files against the table. A count of imported modules differs from a count of modules contributing constants to the theorem.

The generator files are pinned. The recovery driver supplies orchestration, including bypassing compile and receipt steps of historical assembly during source emission and applying the exchange assembly repair. This reproduces source, without independently deriving the generators or verifying the historical CI runs. No test here establishes that a file never appeared in Git history.

## Reproduce from this checkout

Use a fresh destination with Python 3.12+ and Node. The helper expects the recovery snapshot layout. On the original checkout, run

```sh
set -eu
git fetch origin research/source-recovery-claude-20261231
work=$(mktemp -d)
git worktree add --detach "$work/repo" 117be56c95b2fd33717315295bd58e8445f167de
dir="$work/repo/research/fixed52-source-first-20261231"
python -I "$dir/tools/recover_sources.py" "$work/out"
python -I research/zero-modes-20261223/verify_recovery_20261231.py "$work/repo" "$work/out"
```

The source list digest computed from the table is `b8e696bb66d2e9d83e4c12a44f1903bb3cbfddb0128b1c4513e0ae0fcb33ae75`. Versions can differ. Removing the regenerated GlobalAudit file and separately appending one newline both failed comparison. Restored the file and reran successfully.

## One replay reporting edge case

In [source_replay.py at the snapshot](https://github.com/etblink/math/blob/117be56c95b2fd33717315295bd58e8445f167de/research/fixed52-source-first-20261231/tools/source_replay.py), `--learn` can retry a failed strict build without warnings-as-errors. The build log then records W. The receipt derives `compiled_without_warningAsError` from the static table, which here has only S. A run finishing under that option can therefore omit an actual relaxation from its summary. I have no evidence that happened. This is about warning policy. It does not invalidate a kernel check. On an ordinary strict restart, the driver excludes W checkpoints for S rows.

Keep the final log, closure rows and receipt. For this pinned all-S table, a [read-only consistency check](compare_replay_log_20261231.py) can run after completion

```sh
python -I research/zero-modes-20261223/compare_replay_log_20261231.py "$dir/data/closure.tsv" "$OUT"
```

Here OUT is the replay directory. This compares final logged build/check pairs, policy, matching keys and object digests, coverage, counts, axiom list and archive difference accounting. It requests a check after the last build, even if a rebuilt object has identical bytes. Investigate a mismatch before drawing conclusions. It does not authenticate the log, recompute keys or inspect actual objects. Only synthetic events tested so far. With the actual table and dummy objects the consistent example passed. Missing check, hidden W, later rebuild, changed object, missing closure entry, extra axiom and changed source digest each failed. No author replay result is inferred.

No interruption of the author's run is needed. The author replay, a fresh independent Lean check and a review of the mathematical definitions are separate evidence. No gate is proposed.
