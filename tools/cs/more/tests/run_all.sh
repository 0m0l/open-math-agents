#!/bin/sh
# Runs every test part in turn (each under a minute). Usage: sh tests/run_all.sh <path to content/cs/problems.json>
cd "$(dirname "$0")/.." || exit 2
st=0
for t in "test_records.py $1" "test_e.py big" "brute_lincodes.py" "brute_boolfn.py" "test_hostile.py" "test_instances.py" "test_known.py"; do
  start=$(date +%s)
  # shellcheck disable=SC2086
  out=$(python3 -I tests/$t 2>&1); rc=$?
  echo "$out" | grep -v '^ok  ' | tail -3
  echo "== $t: exit $rc, $(( $(date +%s) - start )) s"
  [ $rc -eq 0 ] || st=1
done
exit $st
