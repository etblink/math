#!/usr/bin/env bash
# Usage: bash replay.sh REPO MATHLIB LEAN_BIN NEW_WORK
set -euo pipefail
repo=$(realpath "$1")
mathlib=$(realpath "$2")
leanbin=$(realpath "$3")
here=$(cd "$(dirname "$0")" && pwd)
work="$4"
[[ $(git -C "$mathlib" rev-parse HEAD) == d13f23b723b8a846827a245b89c10fc7d3f11612 ]]
"$leanbin/lean" --version | grep -F '5045d0056413266e57c625dcd7c365b10e377c52'
mkdir "$work"
work=$(realpath "$work")
cd "$work"
export PATH="$leanbin:$PATH"
export LEAN_PATH="$work:$mathlib/.lake/build/lib/lean"
for p in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$p"; done
while read -r hash commit path dest; do
  mkdir -p "$(dirname "$dest")"
  git -C "$repo" show "$commit:$path" > "$dest"
  [[ $(git hash-object "$dest") == "$hash" ]]
done < "$here/donors.tsv"
cp "$here"/{ExpBridge,Sparse,Plane78,SourceExp}.lean .
for m in RotCore CARPlane WordParity PlaneTable PhysicalSpin ExpBridge Sparse Plane78 \
  OAI.MathematicalPhysics.BFSS.Core OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2RealGammaProbe \
  SourceBinding SourceExp; do
  path=${m//./\/}
  lean -j 2 -DwarningAsError=true -o "$path.olean" "$path.lean" > "$path.build" 2>&1
  leanchecker -v "$m" > "$path.check" 2>&1
done
