#!/usr/bin/env bash
set -euo pipefail
[[ $# = 3 ]] || { echo 'usage: bash replay.sh MATHLIB LEAN_BIN NEW_WORK' >&2; exit 2; }
src="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(realpath "$1")"
bin="$(realpath "$2")"
work="$(realpath -m "$3")"
[[ "$(git -C "$mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612 ]]
export PATH="$bin:$PATH"
lean --version | grep -F '5045d0056413266e57c625dcd7c365b10e377c52'
mkdir "$work"
(cd "$src" && sha256sum -c SHA256SUMS)
cp "$src"/*.lean "$work/"
cd "$work"
export LEAN_PATH="$work:$mathlib/.lake/build/lib/lean"
for p in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$p"
done
for m in MassCov PlaneWeights SpinPolar ChargeColumn AssembleMass; do
  lean -j 2 -DwarningAsError=true -o "$m.olean" "$m.lean" 2>&1 | tee "$m.build"
  leanchecker -v "$m" 2>&1 | tee "$m.check"
done
