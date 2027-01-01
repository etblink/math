#!/usr/bin/env bash
# Usage: bash replay.sh /path/to/etblink-math
# Run in a pinned Lean/Mathlib environment, with LEAN_PATH set.
# This compiles the two unchanged upstream donors and the seven research files.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$1" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
core=OAI/MathematicalPhysics/BFSS/Core
gamma=OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe
for pair in "$core:9882359ced78b0a3bd7e2f057974bd0a031b3e60" "$gamma:b9b8192055c70f0d001d7982669b9823c55562ed"; do
  mod=${pair%%:*}; hash=${pair#*:}
  test "$(git hash-object "$repo/lean/$mod.lean")" = "$hash"
  mkdir -p "$tmp/$(dirname "$mod")"
  cp "$repo/lean/$mod.lean" "$tmp/$mod.lean"
done
cp "$here"/lean/BMNR1*.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
lean --version
for mod in "$core" "$gamma"; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
for m in BMNR1Spin BMNR1Form BMNR1Binding BMNR1Covariance BMNR1CovarianceBinding BMNR1Unit BMNR1Controls; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  case "$m" in
    BMNR1Spin) count=9;;
    BMNR1Form) count=6;;
    BMNR1Binding) count=16;;
    BMNR1Covariance) count=1;;
    BMNR1CovarianceBinding) count=4;;
    BMNR1Unit) count=6;;
    BMNR1Controls) count=3;;
  esac
  test "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$m.log")" -eq "$count"
  test "$(grep -cF 'depends on axioms:' "$m.log")" -eq "$count"
  leanchecker -v "$m"
done
cp "$here/controls/FalseVariants.lean" "$tmp/"
if lean -DwarningAsError=true FalseVariants.lean > false-variants.log 2>&1; then
  echo "false variants passed" >&2; exit 1
fi
test "$(grep -c 'error:' false-variants.log)" -eq 3
test "$(grep -c 'is false' false-variants.log)" -eq 2
grep -q 'unsolved goals' false-variants.log
if grep -Ei 'timeout|heartbeat|out of memory|stack overflow' false-variants.log; then
  echo "unexpected resource failure" >&2; exit 1
fi
cat false-variants.log
