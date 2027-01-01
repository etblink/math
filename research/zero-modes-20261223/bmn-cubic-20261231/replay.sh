#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$1" && pwd)
parent="$repo/research/zero-modes-20261223/bmn-mass-square-20261231"
while IFS='|' read -r f hash; do
  test "$(git hash-object "$parent/$f")" = "$hash"
done < "$here/parent.txt"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$parent" "$tmp/base"
cp "$here"/lean/*.lean "$tmp/base/lean/"
cat "$here/modules.txt" >> "$tmp/base/modules.txt"
bash "$tmp/base/replay.sh" "$repo"
