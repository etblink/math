#!/bin/bash
set -euo pipefail
B=$(realpath "$1")
export PATH="$(realpath "$2"):$PATH"
export LEAN_PATH="$PWD:$B/.lake/build/lib/lean"
for p in "$B"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$p"; done
test "$(git hash-object Consumer.lean)" = 450940dfb008947b7f17b9188e031c7ec9062698
sed 's/Real.sin (t\/2) • (K\*a)/Real.sin (t\/2) • (a*K)/' Consumer.lean > WrongOrder.lean
sed 's/U L (2\*Real.pi) = L.prod/U L (2*Real.pi) = -L.prod/' Consumer.lean > WrongTurn.lean
for m in WrongOrder WrongTurn; do
  if lean -j 2 -DwarningAsError=true "$m.lean" > "$m.log" 2>&1; then exit 1; fi
  grep -i 'error: Type mismatch' "$m.log"
done
