#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$1" && pwd)
base=$(cd "$2" && pwd)
bin=$(cd "$3" && pwd)
prior="$repo/research/zero-modes-20261223/bmn-direct-energy-20270101"
bash "$prior/replay.sh" "$repo" "$base" "$bin" "$4"
work=$(cd "$4" && pwd)
export PATH="$bin:$PATH"
export LEAN_PATH="$work:$base/.lake/build/lib/lean"
while IFS='|' read -r name hash; do
  if [[ "$name" != mathlib ]]; then export LEAN_PATH="$LEAN_PATH:$base/.lake/packages/$name/.lake/build/lib/lean"; fi
done < "$repo/research/zero-modes-20261223/bmn-form-consumers-20270101/base-pins.txt"
cd "$work"
cp "$here"/lean/*.lean .
while IFS='|' read -r mod count; do
  lean -j 2 -DwarningAsError=true -o "$mod.olean" "$mod.lean" 2>&1 | tee "$mod.build"
  test "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$mod.build")" -eq "$count"
  test "$(grep -cF 'depends on axioms:' "$mod.build")" -eq "$count"
  leanchecker -v "$mod" 2>&1 | tee "$mod.check"
done < "$here/modules.txt"
python3 "$here/turns.py" "$repo" > turns.json
diff -u "$here/turns.json" turns.json
