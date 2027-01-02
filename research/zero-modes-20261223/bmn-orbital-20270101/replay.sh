#!/bin/bash
set -euo pipefail
# Run from the completed paired-turn work directory with its Lean environment.
here=$(cd "$(dirname "$0")" && pwd)
for mod in Orbital ColorRows; do
  cp "$here/$mod.lean" .
  lean -j 2 -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.build" 2>&1
  leanchecker -v "$mod" > "$mod.check" 2>&1
done
