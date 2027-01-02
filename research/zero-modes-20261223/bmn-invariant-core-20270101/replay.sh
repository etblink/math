#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
for n in ColorMatrices GaugeCore; do
  git -C "$1" show "4eaad278dc47182a0d36f37e617f386cbe015ae9:lean/OAI/MathematicalPhysics/BFSS/$n.lean" > "$n.src"
done
python3 "$here/extract.py"
cmp GaugeDefs.lean "$here/GaugeDefs.lean"
cp "$here/GaugeBind.lean" .
for mod in GaugeDefs GaugeBind; do
  lean -j 2 -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.build" 2>&1
  leanchecker -v "$mod" > "$mod.check" 2>&1
done
