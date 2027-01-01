#!/usr/bin/env bash
# Usage: bash replay.sh /path/to/etblink-math
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$1" && pwd)
prior="$repo/research/zero-modes-20261223/bmn-cubic-20261231"
r1="$repo/research/zero-modes-20261223/bmn-r1-20261231/lean"
while IFS='|' read -r f hash; do
  test "$(git hash-object "$prior/$f")" = "$hash"
done < "$here/prior.txt"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$prior" "$tmp/cubic"
while IFS='|' read -r m hash count; do
  test "$(git hash-object "$r1/$m.lean")" = "$hash"
  cp "$r1/$m.lean" "$tmp/cubic/lean/"
  echo "$m|$count" >> "$tmp/cubic/modules.txt"
done < "$here/extra.txt"
cp "$here"/lean/*.lean "$tmp/cubic/lean/"
cat "$here/modules.txt" >> "$tmp/cubic/modules.txt"
bash "$tmp/cubic/replay.sh" "$repo"
