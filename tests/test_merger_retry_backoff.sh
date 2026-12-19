#!/usr/bin/env bash
# A review that keeps failing before a decision backs off. The merger counts a failure when it reaps a worker that
# failed on its own account (tools/merger_loop.sh note_review_failure; ordering waits and deferred group pushes do not
# count). tools/merger_turn.py recover keeps 120 s for the first MERGER_RETRY_FREE (3) failures, then waits 240, 480,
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
fails() { cat "$rows/.fails/177.1" 2>/dev/null | cut -d' ' -f1 || :; }
# Ordering waits and deferred group pushes are not counted.
for line in 'Tphases=pr=0 orderstart=5 orderstop=305 end=305' 'waiting for an older checked writer on proofs/x.lean' \
            'git merge (3): durable group publication not confirmed'; do
  echo "$line" > "$log"; note_review_failure 177.1 "$log"
done
[[ -z $(fails) ]]
# Own failures are counted, with their time; a row that is gone is not.
echo 'gh: Server Error (HTTP 502)' > "$log"
note_review_failure 177.1 "$log"; [[ $(fails) == 1 ]]
note_review_failure 999.1 "$log"; [[ ! -e "$rows/.fails/999.1" ]]
t=1800000000
recover_at() {  # $1 failure count, $2 seconds since that failure; prints 1 when the row went back
  rm -f "$ROOT"/spool/c.*
  echo "$1 $t" > "$rows/.fails/177.1"
  touch -d "@$t" "$rows/177.1"
  python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$((t + $2))"
  cat "$ROOT"/spool/c.* 2>/dev/null | grep -c 'check-proof #77' || :
}
# The usual 120 s (last attempt) for failures 0-2.
for n in 0 1 2; do [[ $(recover_at $n 119) == 0 && $(recover_at $n 120) == 1 ]]; done
# Then 240, 480, 960, 1920 after the last failure, capped at 3600.
n=3
for wait in 240 480 960 1920 3600 3600; do
  [[ $(recover_at $n $((wait - 1))) == 0 && $(recover_at $n "$wait") == 1 ]]
  n=$((n + 1))
done
[[ $(MERGER_RETRY_MAX=600 recover_at 30 600) == 1 ]]
[[ $(MERGER_RETRY_FREE=100 recover_at 9 120) == 1 ]]
# recover() itself never counts: the count is unchanged after a respool.
[[ $(fails) == 9 ]]
# A row holding a writer turn keeps 120 s: younger reviews of its file wait behind it.
mkdir -p "$ROOT/writer-turns"; printf '77\tproofs/x.lean\n' > "$ROOT/writer-turns/177.1"
[[ $(recover_at 9 120) == 1 ]]
rm "$ROOT/writer-turns/177.1"
# A garbled record reads as no failures.
rm -f "$ROOT"/spool/c.*; echo junk > "$rows/.fails/177.1"; touch -d "@$t" "$rows/177.1"
python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$((t + 120))"; [[ $(cat "$ROOT"/spool/c.* | grep -c '#77') == 1 ]]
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
