#!/usr/bin/env bash
# A review that keeps failing before a decision backs off. The merger counts a failure when it reaps a worker that
# failed on its own account (tools/merger_loop.sh note_review_failure; ordering waits and deferred group pushes do not
# count). tools/merger_turn.py recover keeps 120 s for the first two failures, then waits 240, 480,
# ... seconds after the last failure, up to MERGER_RETRY_MAX. Never dropped. Batch rows and rows holding a writer
# turn keep 120 s. The count goes with the row.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); trap 'rm -rf "$ROOT"' EXIT
rows="$ROOT/review-rows"; ORDER_ROWS=$rows; mkdir -p "$rows" "$ROOT/spool" "$ROOT/done"
head=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
printf '%s\t%s\t1\tlink\twhen\tsuccess\tcheck-proof #77\n' 177 "$head" > "$rows/177.1"
eval "$(sed -n '/^note_review_failure() {/,/^}/p' "$root/tools/merger_loop.sh")"
log="$ROOT/log.txt"
# Ordering waits and deferred group pushes are not counted.
for line in 'Tphases=pr=0 orderstart=5 orderstop=305 end=305' 'waiting for an older checked writer on proofs/x.lean' \
            'git merge (3): durable group publication not confirmed' 'writer cooldown' 'publisher offer deferred' 'publisher owns main'; do
  echo "$line" > "$log"; note_review_failure 177.1 "$log"
done
record=$rows/.fails/177.1
[[ ! -e $record ]]
shopt -s nullglob
recover_at() {  # seconds after t, expected number of rows
  rm -f "$ROOT"/spool/c.*
  python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$((t + $1))"
  local -a sent=("$ROOT"/spool/c.*)
  if (( ${#sent[@]} != $2 )); then
    echo "after $1 s expected $2 retries, got ${#sent[@]}" >&2
    exit 1
  fi
  if (( $2 )); then cmp "$rows/177.1" "${sent[0]}"; fi
}
# Each worker fails 60 s after its row was queued. The third failure starts its own backoff.
t=1800000000
echo 'gh: Server Error (HTTP 502)' > "$log"
note_review_failure 999.1 "$log"; [[ ! -e "$rows/.fails/999.1" ]]
date() { echo "$t"; }
n=0
# Seconds remaining at the failure time. With no failure the whole 120 s remains.
for delay in 120 60 60 240 480 960 1920 3600 3600; do
  t=$((t + 4000))
  stamp=$t
  if (( n )); then stamp=$((t - 60)); fi
  touch -d "@$stamp" "$rows/177.1"
  if (( n )); then
    note_review_failure 177.1 "$log"
    [[ $(cat "$record") == "$n $t" ]]
  fi
  recover_at "$((delay - 1))" 0
  recover_at "$delay" 1
  n=$((n + 1))
done
unset -f date
echo "30 $t" > "$record"; touch -d "@$t" "$rows/177.1"
MERGER_RETRY_MAX=600 recover_at 599 0
MERGER_RETRY_MAX=600 recover_at 600 1
echo "9 $t" > "$record"; touch -d "@$t" "$rows/177.1"
MERGER_RETRY_FREE=100 recover_at 120 1
# recover() itself never counts: the count is unchanged after a respool.
[[ $(cat "$record") == "9 $t" ]]
# A row holding a writer turn keeps 120 s: younger reviews of its file wait behind it.
mkdir -p "$ROOT/writer-turns"; printf '77\tproofs/x.lean\n' > "$ROOT/writer-turns/177.1"; touch -d "@$t" "$ROOT/writer-turns/177.1"   # (saved at t: 45 minutes, holding_turns)
touch -d "@$t" "$rows/177.1"; recover_at 120 1
rm "$ROOT/writer-turns/177.1"
# A garbled record reads as no failures.
echo junk > "$rows/.fails/177.1"; touch -d "@$t" "$rows/177.1"
recover_at 120 1
shopt -u nullglob
# Batch rows waiting for a verdict file keep 120 s whatever their record says.
b="b12-${head:0:12}.1"
printf '%s\t%s\t1\tlink\twhen\tsuccess\tbatch #12\tbatch\n' "b12-${head:0:12}" "$head" > "$rows/$b"
echo "9 $t" > "$rows/.fails/$b"; touch -d "@$t" "$rows/$b"; rm -f "$ROOT"/spool/c.*
python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$((t + 120))"; grep -q 'batch #12' "$ROOT"/spool/c.*
# The count goes when the row goes; the settled worker also removes it.
rm "$rows/177.1"
python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$t"
[[ ! -e "$rows/.fails/177.1" ]]
grep -q '"$ORDER_ROWS/.fails/${ORDER_ROW##\*/}"' "$root/tools/merger_order.sh"
grep -q 'note_review_failure "$ID.$ATT" "$W/log.txt"' "$root/tools/merger_loop.sh"
echo "test_merger_retry_backoff: ok"
