# The good-shell lower bound S2a for the original trial

2026-12-29. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/multiplets-claude-shell-lower-20261229`, baseline `e1e24b612f8ff916399a871bcdddfc70e3a15f3a`. No gate, no workflow, no change of status anywhere.

- **[Report](GOOD_SHELL_LOWER_BOUND_2026_12_29.md):** the result, the examination of the uniform-continuity argument, checks, failed approaches, what is left.
- `lean/ShellPenalty.lean` (generic), then `lean/ShellLower.lean` (original trial). Status **L** ([receipt](LOCAL_RECEIPT_2026_12_29.json)).

```sh
python3 research/multiplets-claude-shell-20261229/tools/replay_local.py MATHLIB LEAN_BIN BU_ZIP OUTPUT_DIR --check --controls
```

`BU_ZIP` is artifact 17327040900 of run 50520343201 (1.24 GB); GitHub lists it as expiring on 2027-03-19. With an empty `OUTPUT_DIR` the script compiles 800 donor modules first, about an hour with two workers.
