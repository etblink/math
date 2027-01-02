#!/bin/bash
set -euo pipefail
# Run from the completed finite-spin work directory, with the same
# LEAN_PATH and PATH as the parent replay. Argument is repository root.
here=$(cd "$(dirname "$0")" && pwd)
pin=a0a919348081aa69106071347f4e0546fd62e15d
build_module() {
  lean -j 2 -DwarningAsError=true -o "$1.olean" "$1.lean" > "$1.build" 2>&1
  leanchecker -v "$(echo "$1" | tr / .)" > "$1.check" 2>&1
}
while read -r hash p; do
  mkdir -p "$(dirname "$p")"
  git -C "$1" show "$pin:lean/$p.lean" > "$p.lean"
  test "$(git hash-object "$p.lean")" = "$hash"
  build_module "$p"
done < "$here/deps"
git -C "$1" show "$pin:lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/OperatorDependencies/SU2BFSSG1APairedThetaProbe.lean" > G1.lean
python3 "$here/prefix.py"
cmp FockSources.lean "$here/FockSources.lean"
cp "$here"/Joint.lean .
for name in FockSources Joint; do build_module "$name"; done
