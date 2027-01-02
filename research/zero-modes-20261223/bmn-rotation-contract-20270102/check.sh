#!/bin/bash
set -euo pipefail
B=$(realpath "$1")
export PATH="$(realpath "$2"):$PATH"
export LEAN_PATH="$PWD:$B/.lake/build/lib/lean"
for p in "$B"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$p"; done
test "$(git -C "$B" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
lean --version | grep '4.34.1,.*5045d0056413266e57c625dcd7c365b10e377c52'
test "$(git hash-object RotCore.lean)" = daefdcd350809b7c7b4a8e6a9b4e85942ec5a5e9
test "$(git hash-object CARPlane.lean)" = 0f24e24eb9cd346727da08073b31c9b86e777daa
for m in RotCore CARPlane Consumer; do
  test ! -e "$m.olean"
  lean -j 2 -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.build" 2>&1
  leanchecker -v "$m" > "$m.check" 2>&1
  echo "$m replay passed"
done
