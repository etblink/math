#!/bin/bash
# Run from a full etblink/math checkout. Output directory must be new, outside repo.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
base=35fd362722e432fccc0cf2e1a8f47e046760591e
donor=a0a919348081aa69106071347f4e0546fd62e15d
test -z "$(git status --porcelain)"
out=$(realpath -m "$1")
case "$out/" in "$PWD/"*) exit 2;; esac
mkdir "$out"
git rev-parse HEAD > "$out/head"
net=research/maintenance/rska-pilot/network.mjs
contract=research/zero-modes-20261223/bmn-rotation-contract-20270102
git diff --exit-code "$base" HEAD -- research/maintenance/rska-pilot "$contract"
for ref in 5ba395965deedcea2a3c7c554fc03c134fba17ea 893a62a6ebadb41123fb0c821486701d8f4e188f ebb075c31b77fc80011634a590c2a1eea306a463 "$donor"; do
 git cat-file -e "$ref^{commit}"
done
(cd "$contract"; sha256sum -c SHA256SUMS)
test "$(git rev-parse "$base:$contract/Consumer.lean.txt")" = 450940dfb008947b7f17b9188e031c7ec9062698
p=research/zero-modes-20261223/bmn-finite-spin-20270101/lean
test "$(git rev-parse "$donor:$p/RotCore.lean")" = daefdcd350809b7c7b4a8e6a9b4e85942ec5a5e9
test "$(git rev-parse "$donor:$p/CARPlane.lean")" = 0f24e24eb9cd346727da08073b31c9b86e777daa
node "$net" check > "$out/check.json"
node -e 'if (require(process.argv[1]).result!=="PASS") process.exit(1)' "$out/check.json"
for id in PE-G18G PE-G18H PE-G18HBD2 PE-G18HBD4 PE-G18HBD19 PE-G18HBD21; do
 for cmd in reuse negative route evidence; do
   node "$net" "$cmd" "$id" > "$out/$id-$cmd.json"
 done
done
(cd "$out"; sha256sum head *.json > SHA256SUMS)
echo 'Checkout reports prepared for review. No CI activation or qualification.'
