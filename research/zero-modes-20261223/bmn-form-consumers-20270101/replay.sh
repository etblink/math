#!/usr/bin/env bash
# Usage: bash replay.sh REPO MATHLIB LEAN_BIN NEW_OUTPUT_DIR
# Requires the pinned Mathlib caches; no BFSS project objects are reused.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$1" && pwd)
base=$(cd "$2" && pwd)
bin=$(cd "$3" && pwd)
mkdir "$4"
work=$(cd "$4" && pwd)
cd "$work"
export PATH="$bin:$PATH"
export LEAN_PATH="$work:$base/.lake/build/lib/lean"
while IFS='|' read -r name hash; do
  if [[ "$name" == mathlib ]]; then p="$base"; else
    p="$base/.lake/packages/$name"
    export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
  fi
  test "$(git -C "$p" rev-parse HEAD)" = "$hash"
  echo "pin $name $hash"
done < "$here/base-pins.txt"
lean --version | tee toolchain.log
grep -F 'commit 5045d0056413266e57c625dcd7c365b10e377c52' toolchain.log
while IFS='|' read -r path mod hash; do
  test "$(git hash-object "$repo/$path")" = "$hash"
  mkdir -p "$(dirname "$mod")"
  cp "$repo/$path" "$mod.lean"
  echo "donor $mod $hash"
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$(basename "$mod").compile.log" 2>&1
  echo "build $mod exit=0"
  leanchecker -v "${mod//\//.}" > "$(basename "$mod").check.log" 2>&1
  echo "check $mod exit=0"
done < "$here/donors.txt"
cp "$here"/lean/*.lean .
while IFS='|' read -r mod count; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.compile.log"
  test "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$mod.compile.log")" -eq "$count"
  test "$(grep -cF 'depends on axioms:' "$mod.compile.log")" -eq "$count"
  echo "build $mod exit=0, axioms $count"
  leanchecker -v "$mod" | tee "$mod.check.log"
  echo "check $mod exit=0"
done < "$here/modules.txt"
echo "PASS focused fresh-directory replay"
