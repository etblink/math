#!/usr/bin/env bash
# Usage: bash replay.sh REPO MATHLIB LEAN_BIN NEW_OUTPUT_DIR
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$1" && pwd)
base=$(cd "$2" && pwd)
bin=$(cd "$3" && pwd)
previous="$repo/research/zero-modes-20261223/bmn-form-consumers-20270101"
bash "$previous/replay.sh" "$repo" "$base" "$bin" "$4"
work=$(cd "$4" && pwd)
export PATH="$bin:$PATH"
export LEAN_PATH="$work:$base/.lake/build/lib/lean"
while IFS='|' read -r name hash; do
  if [[ "$name" != mathlib ]]; then
    export LEAN_PATH="$LEAN_PATH:$base/.lake/packages/$name/.lake/build/lib/lean"
  fi
done < "$previous/base-pins.txt"
cd "$work"
cp "$here"/lean/*.lean .
while IFS='|' read -r mod count; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" 2>&1 | tee "$mod.compile.log"
  test "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$mod.compile.log")" -eq "$count"
  test "$(grep -cF 'depends on axioms:' "$mod.compile.log")" -eq "$count"
  leanchecker -v "$mod" 2>&1 | tee "$mod.check.log"
  echo "PASS $mod ($count axiom declarations)"
done < "$here/modules.txt"
