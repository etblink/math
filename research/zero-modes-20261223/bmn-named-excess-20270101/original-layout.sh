#!/usr/bin/env bash
# REPO NEW_WORK. Set PATH and LEAN_PATH to the pinned Lean and Mathlib,
# the reviewed G0 project cone and the graph-Parseval development compiled
# against that same cone. Use a separate work directory with no bundles.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$1" && pwd)
mkdir "$2"
cd "$2"
export LEAN_PATH="$PWD:$LEAN_PATH"
cat "$here/pins" "$here/angular.pins" | while IFS='|' read -r name path hash; do
  test "$(git hash-object "$repo/$path")" = "$hash"
  case "$path" in
    lean/*) continue ;;
  esac
  cp "$repo/$path" "$name.lean"
  lean -j 2 -DwarningAsError=true -o "$name.olean" "$name.lean" 2>&1 | tee "$name.build"
  leanchecker -v "$name" 2>&1 | tee "$name.check"
done
sed 's/^import NamedSources$/import MassColumn\nimport BMNChargeSplit/' "$here/lean/NamedBridge.lean" > NamedBridge.lean
sed 's/^import AngularSources$/import BMNFormBridge/' "$here/lean/DirectOdd.lean" > DirectOdd.lean
cp "$here/drafts/PairedNamed.lean" .
for name in NamedBridge DirectOdd PairedNamed; do
  lean -j 2 -DwarningAsError=true -o "$name.olean" "$name.lean" 2>&1 | tee "$name.build"
  leanchecker -v "$name" 2>&1 | tee "$name.check"
done
