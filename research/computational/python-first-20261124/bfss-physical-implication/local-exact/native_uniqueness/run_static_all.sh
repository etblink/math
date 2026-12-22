#!/bin/bash
# Sequential strict compilation of the static certificate: data, segments, gluing. Stops at the first failure
# or when the cumulative budget (seconds, $1) is exhausted. Each module runs under watch_run.py (4 GiB, session RSS).
BUDGET=$1; DIR=$2; LOG=$3; HERE=$(cd "$(dirname "$0")" && pwd)
LP=$(cat /tmp/nuo/lean_path.txt); LEANBIN=~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean
START=$(date +%s)
mods="SeedStaticData $(ls $DIR | grep -E '^SeedStaticSeg[0-9]+\.lean$' | sed 's/\.lean//' | sort -V) SeedStaticLine"
for m in $mods; do
  [ -f "$DIR/$m.olean" ] && [ "$m" = SeedStaticData ] && continue
  NOW=$(( $(date +%s) - START )); LEFT=$(( BUDGET - NOW ))
  if [ $LEFT -lt 60 ]; then echo "BUDGET_EXHAUSTED before $m"; exit 2; fi
  out=$(python3 -I $HERE/watch_run.py $LOG $m $LEFT $DIR -- env LEAN_PATH="$LP:$DIR" $LEANBIN -R $DIR -DElab.async=false -DautoImplicit=false -DwarningAsError=true -o $DIR/$m.olean $DIR/$m.lean)
  echo "$out" | head -1
  echo "$out" | grep -q '"exit": 0' || { echo "FAILED at $m"; echo "$out" | tail -5; exit 1; }
  echo "$out" | grep "depends on axioms" 
done
echo ALL_STATIC_PASS total=$(( $(date +%s) - START ))s
