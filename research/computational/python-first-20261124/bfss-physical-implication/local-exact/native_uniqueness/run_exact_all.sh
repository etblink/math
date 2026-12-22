#!/bin/bash
# Sequential strict compilation of the exact certificate segments and gluing module (each under watch_run.py).
# Usage: run_exact_all.sh DIR LOG [WATCH_GB]. Skips segments whose .olean exists; stops at the first failure.
DIR=$1; LOG=$2; export WATCH_GB=${3:-8}; HERE=$(cd "$(dirname "$0")" && pwd)
LP=$(cat /tmp/nuo/lean_path.txt); LEANBIN=~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean
START=$(date +%s)
mods="$(ls $DIR | grep -E '^ExactSeg[0-9]+\.lean$' | sed 's/\.lean//' | sort -V) ExactLine"
for m in $mods; do
  [ -f "$DIR/$m.olean" ] && continue
  out=$(cd $DIR && python3 -I $HERE/watch_run.py $LOG $m 1800 $DIR -- env LEAN_PATH="$LP:$DIR" $LEANBIN -DElab.async=false -DautoImplicit=false -DwarningAsError=true -o $DIR/$m.olean $DIR/$m.lean)
  echo "$out" | head -1
  echo "$out" | grep -q '"exit": 0' || { echo "FAILED at $m"; echo "$out" | tail -5; exit 1; }
done
echo ALL_EXACT_PASS total=$(( $(date +%s) - START ))s
