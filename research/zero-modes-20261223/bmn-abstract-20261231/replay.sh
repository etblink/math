#!/usr/bin/env bash
# Run in the pinned Lean/Mathlib environment, with LEAN_PATH available.
set -euo pipefail
src=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src"/BMN*.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
lean --version
for m in BMNClosedRange BMNFiniteProjection BMNClosedRangeConsumer; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  if grep -F 'depends on axioms:' "$m.log" | grep -vF 'depends on axioms: [propext, Classical.choice, Quot.sound]'; then
    echo "unexpected axiom" >&2
    exit 1
  fi
  case "$m" in BMNClosedRange) count=3;; BMNFiniteProjection) count=11;; BMNClosedRangeConsumer) count=1;; esac
  test "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$m.log")" -eq "$count"
  leanchecker -v "$m"
done
# Weaken the quarter-overlap hypothesis and double the adjoint bound.
sed 's/(hρ : ‖U.starProjection w‖ ≤ 1\/4)/(hρ : ‖U.starProjection w‖ ≤ 3\/4)/' \
  BMNFiniteProjection.lean > WrongOverlap.lean
sed 's/g \* ‖(LinearMap.range B.toFun).starProjection (x : E)‖/2 * g * ‖(LinearMap.range B.toFun).starProjection (x : E)‖/; s/change g \* ‖p‖ ≤/change 2 * g * ‖p‖ ≤/' \
  BMNClosedRange.lean > WrongGap.lean
for m in WrongOverlap WrongGap; do
  if lean -DwarningAsError=true "$m.lean" > "$m.log" 2>&1; then
    echo "unexpected control success: $m" >&2; exit 1
  fi
  if grep -Ei 'timeout|heartbeat|out of memory|stack overflow' "$m.log"; then
    echo "resource failure is not a control rejection" >&2; exit 1
  fi
  if ! grep -E 'error: (Tactic `(n?linarith)` failed|(n?linarith) failed)' "$m.log"; then
    cat "$m.log"; echo "control failed at an unexpected point" >&2; exit 1
  fi
  echo "$m: expected rejection"
done
python3 "$src/check_controls.py"
