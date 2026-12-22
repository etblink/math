#!/bin/bash
# Stock leanchecker replay of the given modules (each under watch_run.py); skips modules already recorded as
# passed in LOG; continues past failures and reports them at the end.
# Usage: replay_all.sh DIR LOG WATCH_GB MODULE...
DIR=$1; LOG=$2; export WATCH_GB=$3; shift 3; HERE=$(cd "$(dirname "$0")" && pwd)
LP=$(cat /tmp/nuo/lean_path.txt); LCHK=~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/leanchecker
fails=0
for m in "$@"; do
  if [ -f "$LOG" ] && python3 -c "import json,sys; r=json.load(open('$LOG')); sys.exit(0 if any(x['label']=='replay_$m' and x['exit']==0 for x in r) else 1)"; then continue; fi
  out=$(cd $DIR && python3 -I $HERE/watch_run.py $LOG replay_$m 3600 $DIR -- env LEAN_PATH="$LP:$DIR" PATH="$(dirname $LCHK):$PATH" $LCHK -v $m)
  echo "$out" | head -1
  echo "$out" | grep -q '"exit": 0' || { echo "REPLAY FAILED $m"; fails=$((fails+1)); }
done
echo REPLAY_DONE fails=$fails
