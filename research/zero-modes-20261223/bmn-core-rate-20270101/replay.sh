#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
for mod in Velocity CoreRate ModeRate; do
  cp "$here/$mod.lean" .
  lean -j 2 -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.build" 2>&1
  leanchecker -v "$mod" > "$mod.check" 2>&1
done
