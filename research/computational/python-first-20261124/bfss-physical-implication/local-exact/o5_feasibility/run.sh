#!/bin/bash
# run.sh FILE : time a core-only Lean file; kill it if RSS exceeds 900 MB
LEANB=~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean
S=$(date +%s.%N); $LEANB -DmaxHeartbeats=0 "$1" > "$1.out" 2>&1 & P=$!; PEAK=0
while kill -0 $P 2>/dev/null; do r=$(ps -o rss= -p $P 2>/dev/null); r=${r:-0}; [ $r -gt $PEAK ] && PEAK=$r
  if [ $r -gt 900000 ]; then kill $P; echo KILLED; fi; sleep 0.2; done
wait $P; RC=$?; E=$(date +%s.%N); echo "$1 rc=$RC secs=$(echo "$E - $S" | bc) peakKB=$PEAK"; tail -3 "$1.out"
