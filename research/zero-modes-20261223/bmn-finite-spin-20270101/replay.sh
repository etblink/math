#!/usr/bin/env bash
# Usage: bash replay.sh REPO MATHLIB LEAN_BIN NEW_WORK
set -euo pipefail
repo=$(realpath "$1")
mathlib=$(realpath "$2")
leanbin=$(realpath "$3")
here=$(cd "$(dirname "$0")" && pwd)
work="$4"
parent=a4195edec49dffe1da7a1b159a4df2e0132dbd45
[[ $(git -C "$mathlib" rev-parse HEAD) == d13f23b723b8a846827a245b89c10fc7d3f11612 ]]
"$leanbin/lean" --version | grep -F '5045d0056413266e57c625dcd7c365b10e377c52'
mkdir "$work"
work=$(realpath "$work")
cd "$work"
export PATH="$leanbin:$PATH"
export LEAN_PATH="$work:$mathlib/.lake/build/lib/lean"
for p in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$p"
done
# Rebuild the two direct project imports from pinned source; no project
# objects from prior research checkpoints are needed.
while read -r hash path; do
  mkdir -p "$(dirname "$path")"
  git -C "$repo" show "$parent:lean/$path" > "$path"
  [[ $(git hash-object "$path") == "$hash" ]]
done < "$here/source.pins"
cp "$here"/lean/*.lean .
while read -r mod; do
  path=${mod//./\/}
  "$leanbin/lean" -j 2 -DwarningAsError=true -o "$path.olean" "$path.lean" > "$path.build" 2>&1
  "$leanbin/leanchecker" -v "$mod" > "$path.check" 2>&1
done < "$here/modules.txt"
