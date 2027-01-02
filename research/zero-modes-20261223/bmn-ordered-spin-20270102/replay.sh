#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$(realpath "$2"):$PATH"
B=$(realpath "$1")
mkdir "$3"
cd "$3"
export LEAN_PATH="$PWD:$B/.lake/build/lib/lean"
for p in "$B"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$p"; done
cp "$here"/*.lean .
for mod in Table Ordered Compare; do
  lean -j 2 -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.build" 2>&1
  leanchecker -v "$mod" > "$mod.check" 2>&1
done
