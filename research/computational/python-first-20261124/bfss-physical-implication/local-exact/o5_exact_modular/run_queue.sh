#!/bin/bash
# Sequential exact runs of the unchanged native checkers (C backend) at the 13 Dec 18 fit fixtures.
# One process at a time; per-run output dir; caches removed after each run; stops on the first failure.
set -u
L=/home/claude/repos/math/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52LiteralFirstJet.lean
FIX="1 2 3 0 0 1 0 1 2 0 1 1 1 1 1 0 1 3 1 1 2 0 2 3 1 1 3 1 2 2 1 3 4 1 2 5 1 1 4"
mkdir -p fit_runs
for chk in $*; do
  set -- $FIX
  while [ $# -ge 3 ]; do
    d="$1$2$3"; out=fit_runs/${chk}_${d}.json
    if [ -f "$out" ] && grep -q '"pairs": 256' "$out"; then shift 3; continue; fi
    s=$(date +%s)
    O5_NPRIMES=${O5_NPRIMES:-7} python3 -I run_with_modular_ops.py ../o5_mass_native_check/o5_${chk}_native_check.py /tmp/arch52/x $L $1 $2 $3 $out > fit_runs/${chk}_${d}.log 2>&1
    rc=$?; rm -f fit_runs/cores_*.pkl fit_runs/*.grams
    echo "$chk $d rc=$rc secs=$(( $(date +%s) - s ))" >> fit_runs/queue.log
    [ $rc -ne 0 ] && { echo "STOP on failure $chk $d" >> fit_runs/queue.log; exit 1; }
    shift 3
  done
done
echo QUEUE_DONE >> fit_runs/queue.log
