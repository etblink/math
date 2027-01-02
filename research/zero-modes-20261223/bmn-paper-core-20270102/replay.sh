#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(realpath "$1")
B=$(realpath "$2")
export PATH="$(realpath "$3"):$PATH"
mkdir "$4"
cd "$4"
mkdir src
export LEAN_PATH="$PWD:$B/.lake/build/lib/lean"
for p in "$B"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$p"; done
while read -r hash name path; do
  git -C "$repo" show "551592c332e232fa3ee150bcac08d12843364dac:$path" > "src/$name"
  test "$(git hash-object "src/$name")" = "$hash"
done < "$here/pins"
python3 "$here/assemble.py"
cmp Endpoints.lean "$here/Endpoints.lean"
cp "$here"/{Bind,Restricted}.lean .
for mod in Table Ordered Compare Core Endpoints Bind Restricted; do
  if test -f "src/$mod"; then cp "src/$mod" "$mod.lean"; fi
  lean -j 2 -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.build" 2>&1
  leanchecker -v "$mod" > "$mod.check" 2>&1
done
