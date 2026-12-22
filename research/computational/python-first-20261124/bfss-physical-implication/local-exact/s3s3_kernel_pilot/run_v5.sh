#!/bin/bash
LEAN=~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean
for k in 1 2 4 5 3; do
  s=$(date +%s.%N)
  (timeout 1800 $LEAN S3S3PilotV5Sector$k.lean > v5s$k.log 2>&1; echo $? > v5s$k.rc) & pid=$!
  peak=0
  while kill -0 $pid 2>/dev/null; do
    m=$(ps -C lean -o rss= 2>/dev/null | sort -n | tail -1)
    [ -n "$m" ] && [ "$m" -gt "$peak" ] && peak=$m
    [ "$peak" -gt 11000000 ] && pkill -f "S3S3PilotV5Sector$k.lean" && echo "sector $k stopped at 11GB" >> v5_summary.txt
    sleep 2
  done
  e=$(date +%s.%N)
  echo "sector $k rc=$(cat v5s$k.rc) secs=$(echo "$e - $s" | bc) peak_MB=$((peak/1024)) theorems=$(grep -c '^theorem' S3S3PilotV5Sector$k.lean) sha256=$(sha256sum S3S3PilotV5Sector$k.lean | cut -c1-16)" >> v5_summary.txt
done
echo DONE >> v5_summary.txt
