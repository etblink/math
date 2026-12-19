#!/bin/bash
# Strict local Lean build and replay for standalone research modules (Project Lead tool).
# Usage: local_lean_strict.sh SRC_DIR OUT_DIR MODULE...
#   Each MODULE is SRC_DIR/MODULE.lean, compiled with the CI strict flags against the repository's
#   pinned toolchain and Mathlib (run `lake exe cache get` in lean/ first), written to OUT_DIR,
#   then replayed with stock leanchecker. Earlier modules in the list are importable by later ones.
# Prints one line per module: exit codes, wall seconds, source blob, olean SHA-256, axiom reports.
# Not CI qualification. See research/maintenance/PROJECT_LEAD_OPERATING_PROCEDURE_2026_12_19.md.
set -uo pipefail
source "$HOME/.elan/env"
ROOT="$(git rev-parse --show-toplevel)"
SRC="$(cd "$1" && pwd)"; OUT="$(mkdir -p "$2" && cd "$2" && pwd)"; shift 2
mkdir -p "$OUT/logs"
cd "$ROOT/lean"
for m in "$@"; do
  start=$(date +%s)
  lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$OUT\" lean -R '$SRC' -DElab.async=false -DautoImplicit=false -DwarningAsError=true -o '$OUT/$m.olean' '$SRC/$m.lean'" > "$OUT/logs/$m.compile.log" 2>&1
  lean_exit=$?
  chk_exit=skipped
  if [ $lean_exit -eq 0 ]; then
    lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$OUT\" leanchecker -v '$m'" > "$OUT/logs/$m.replay.log" 2>&1
    chk_exit=$?
  fi
  echo "MODULE $m lean_exit=$lean_exit leanchecker_exit=$chk_exit secs=$(( $(date +%s)-start )) blob=$(git -C "$ROOT" hash-object --no-filters "$SRC/$m.lean") olean_sha256=$( [ -f "$OUT/$m.olean" ] && sha256sum "$OUT/$m.olean" | cut -d' ' -f1)"
  grep -E "depends on axioms|does not depend on any axioms|error" "$OUT/logs/$m.compile.log" | grep -v "has local changes"
  [ $lean_exit -eq 0 ] && [ "$chk_exit" = 0 ] || exit 1
done
