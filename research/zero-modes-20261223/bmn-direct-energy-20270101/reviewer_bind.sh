#!/usr/bin/env bash
# Usage: bash reviewer_bind.sh REPO MATHLIB LEAN_BIN REVIEWER_OBJ BASE_OBJECTS_TSV NEW_WORK
# NOT a source replay of the existing cone. It checks and reuses the prior
# reviewer's source-built checked objects, not the BU archive or author's objects.
# Run only when the reviewer is free, without modifying their checkpoint.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$1" && pwd)
base=$(cd "$2" && pwd)
bin=$(cd "$3" && pwd)
robj=$(cd "$4" && pwd)
bt=$(realpath "$5")
mkdir "$6"
work=$(cd "$6" && pwd)
a="$repo/research/zero-modes-20261223/bmn-form-consumers-20270101"
b="$repo/research/zero-modes-20261223/bmn-dilation-source-20270101"
(cd "$a"; sha256sum -c SHA256SUMS)
(cd "$b"; sha256sum -c SHA256SUMS)
(cd "$here"; sha256sum -c SHA256SUMS)
export PATH="$bin:$PATH"
lean --version | tee "$work/toolchain.log"
grep -F 'commit 5045d0056413266e57c625dcd7c365b10e377c52' "$work/toolchain.log"
libs=("$base/.lake/build/lib/lean")
while IFS='|' read -r name hash; do
  if [[ "$name" == mathlib ]]; then p="$base"; else
    p="$base/.lake/packages/$name"
    libs+=("$p/.lake/build/lib/lean")
  fi
  test "$(git -C "$p" rev-parse HEAD)" = "$hash"
done < "$a/base-pins.txt"
python3 "$here/stage_reviewer.py" "$robj" "$work/obj" "$bt" "${libs[@]}" "$(lean --print-prefix)/lib/lean"
export LEAN_PATH="$work:$work/obj"
for lib in "${libs[@]}"; do export LEAN_PATH="$LEAN_PATH:$lib"; done
cd "$work"
cp "$a/lean/BMNRealGram.lean" "$a/lean/BMNDilationTransport.lean" .
cp "$b"/lean/*.lean "$here"/lean/*.lean "$here"/drafts/*.lean .
{ printf '%s\n' 'BMNRealGram|4' 'BMNDilationTransport|2' 'CoreDilation|16' 'SourceDilation|10'; cat "$here/modules.txt"; printf '%s\n' 'PairedDirectSourceEnergy|1' 'GaugeDilationBinding|1' 'PairedScaledEnergy|1'; } > modules.txt
while IFS='|' read -r mod count; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" 2>&1 | tee "$mod.compile.log"
  test "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$mod.compile.log")" -eq "$count"
  test "$(grep -cF 'depends on axioms:' "$mod.compile.log")" -eq "$count"
  leanchecker -v "$mod" 2>&1 | tee "$mod.check.log"
done < modules.txt
printf '%s\n' 'PASS literal paired-source consumers'
