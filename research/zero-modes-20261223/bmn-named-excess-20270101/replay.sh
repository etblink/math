#!/usr/bin/env bash
# REPO MATHLIB LEAN_BIN NEW_WORK
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$1" && pwd)
base=$(cd "$2" && pwd)
bin=$(cd "$3" && pwd)
prior="$repo/research/zero-modes-20261223/bmn-graph-parseval-20270101"
bash "$prior/replay.sh" "$repo" "$base" "$bin" "$4"
work=$(cd "$4" && pwd)
export PATH="$bin:$PATH"
export LEAN_PATH="$work:$base/.lake/build/lib/lean"
while IFS='|' read -r name hash; do
  if [[ "$name" != mathlib ]]; then export LEAN_PATH="$LEAN_PATH:$base/.lake/packages/$name/.lake/build/lib/lean"; fi
done < "$repo/research/zero-modes-20261223/bmn-form-consumers-20270101/base-pins.txt"
cd "$work"
mkdir src
cp "$here"/{pins,angular.pins,bundle.py} .
cat pins angular.pins | while IFS='|' read -r m path hash; do
  test "$(git hash-object "$repo/$path")" = "$hash"
  cp "$repo/$path" "src/$m.lean"
done
python3 bundle.py
sha256sum -c "$here/bundles.sha256"
cp "$here"/lean/*.lean .
while IFS='|' read -r mod count; do
  lean -j 2 -DwarningAsError=true -o "$mod.olean" "$mod.lean" 2>&1 | tee "$mod.build"
  diff -u "$here/logs/$mod.build" "$mod.build"
  test "$(grep -cF 'depends on axioms:' "$mod.build")" -eq "$count"
  leanchecker -v "$mod" 2>&1 | tee "$mod.check"
done < "$here/modules.txt"
