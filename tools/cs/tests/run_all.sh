#!/bin/sh
# Runs every test part in turn (each under a minute). Usage: sh tests/run_all.sh <path to content/cs/problems.json>
cd "$(dirname "$0")/.." || exit 2
st=0
for t in "test_records.py $1" "test_words.py" "test_graphs.py" "test_networks.py fast" "test_networks.py big" \
         "test_matmul.py" "test_hostile.py files" "test_hostile.py worst"; do
  start=$(date +%s)
  # shellcheck disable=SC2086
  out=$(python3 -I tests/$t 2>&1); rc=$?
  echo "$out" | grep -v '^ok  '
  echo "== $t: exit $rc, $(( $(date +%s) - start )) s"
  [ $rc -eq 0 ] || st=1
done
exit $st
