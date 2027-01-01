#!/usr/bin/env bash
# Usage: bash replay.sh /path/to/etblink-math
# Requires the pinned Lean 4.34.1 / Mathlib environment in PATH and LEAN_PATH.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$1" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# Copy exact upstream donor blobs in dependency order.
while IFS='|' read -r src mod hash; do
  test "$(git hash-object "$repo/$src")" = "$hash"
  mkdir -p "$tmp/$(dirname "$mod")"
  cp "$repo/$src" "$tmp/$mod.lean"
done < "$here/donors.txt"
previous="$repo/research/zero-modes-20261223/bmn-r1-20261231/lean"
while IFS='|' read -r m hash; do
  test "$(git hash-object "$previous/$m.lean")" = "$hash"
  cp "$previous/$m.lean" "$tmp/"
done < "$here/previous.txt"
cp "$here"/lean/*.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
lean --version
while IFS='|' read -r src mod hash; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done < "$here/donors.txt"
for m in BMNR1Spin BMNR1Binding BMNR1Unit; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
while IFS='|' read -r m count; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  test "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$m.log")" -eq "$count"
  test "$(grep -cF 'depends on axioms:' "$m.log")" -eq "$count"
  leanchecker -v "$m"
done < "$here/modules.txt"
