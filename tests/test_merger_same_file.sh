#!/usr/bin/env bash
# One file under review at a time: a review that finds an older pull request's review of its file running (or its file
# turn saved) leaves its slot, keeps its row and its turn, and goes back to the queue once the file is free
# (tools/merger_turn.py step_back and recover, tools/verdict_one.sh same_file_hold).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
turn="$root/tools/merger_turn.py"
D=$(mktemp -d); live=""
stop_reviews() { kill $live 2>/dev/null || :; wait 2>/dev/null || :; live=""; }
trap 'stop_reviews; rm -rf "$D"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
O="$D/merger-order.x"; R="$D/review-rows"; W="$D/writer-turns"
head=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
reset() { stop_reviews; rm -rf "$D"/*; mkdir -p "$O" "$R" "$D/spool" "$D/done"; }
row() { printf '%s\t%s\t1\tlink\twhen\tsuccess\tcheck-proof #%s\n' "$1" "$head" "$1" > "$R/$1.1"; touch "$D/done/$1.1"; }
# These are the limits with .github/merger-keep-turn off (on, a turn has its own: tests/test_merger_oldest_first.py).
eval "empty_$(declare -f reset)"
reset() { empty_reset; mkdir -p "$D/base/.github"; echo off > "$D/base/.github/merger-keep-turn"; }
review() {  # $1 ticket, $2 pull request, $3 file ("": not known yet): a review running in a slot
  local lease; printf -v lease '%s/%012d.lock' "$O" "$1"
  row "$2"; echo "$2.1" > "$lease.row"; [[ -z $3 ]] || echo "$3" > "$lease.path"
  # The tracked PID must be the sleeper itself so cleanup releases the lease.
  flock -F -x "$lease" sleep 60 & live+=" $!"
  for _ in {1..100}; do flock -n "$lease" true || return 0; sleep 0.02; done
  fail "no lease"
}
ended() { [[ $live == " $1" ]] || fail "expected one live review"; stop_reviews; rm -f "$R/10.1"; }  # (10 settled)
same() {  # $1 ticket, $2 pull request, $3 file
  local lease; printf -v lease '%s/%012d.lock' "$O" "$1"
  [[ -e "$R/$2.1" ]] || row "$2"
  python3 -I "$turn" same "$lease" "$3" "$W/$2.1" "$R/$2.1" "$2"
}
sweep() {
  rm -f "$D"/spool/c.*
  # A failed recover must not look like a successful empty sweep in [[ $(sweep) == "" ]].
  python3 -I "$turn" recover "$D" "${1:-$(date +%s)}" "${ACTIVE:-none}" ||
    { echo "recover failed" >&2; echo failed; return 1; }
  { cat "$D"/spool/c.* 2>/dev/null || :; } | cut -f1 | sort -n | tr '\n' ' '
}
F=proofs/mo-1.lean

# An older review of the file runs: the younger one steps back, waits, and goes as soon as that review ends.
reset; review 1 10 $F; first=${live##* }
same 2 20 $F || fail "did not step back"
[[ $(cat "$W/20.1") == $'20\t'$F && -s "$R/20.1" && -s "$R/.samefile/20.1" ]] || fail "row, turn or mark missing"
[[ $(sweep) == "" && -e "$D/done/20.1" ]] || fail "queued again while the file is taken"
ended "$first"
cp "$R/20.1" "$D/expected"
[[ $(sweep) == "20 " && ! -e "$D/done/20.1" ]] || fail "not queued again once the file is free"
cmp "$D/expected" "$D"/spool/c.* || fail "released row changed"
[[ $(sweep $(( $(date +%s) + 60 ))) == "" ]] || fail "queued twice"
! same 3 20 $F || fail "stepped back from nobody"
[[ -s "$W/20.1" && -s "$R/20.1" ]] || fail "its turn must stay while it is under review"
# ... its review ends without a decision: the ordinary retry, its turn kept, but no longer than the limit
touch "$D/done/20.1"
[[ $(sweep) == "" && -s "$W/20.1" ]] || fail "its place was lost at once"
[[ $(sweep $(( $(date +%s) + 121 ))) == "20 " && -s "$W/20.1" ]] || fail "the ordinary retry"
touch "$D/done/20.1"; sweep $(( $(date +%s) + 901 )) >/dev/null
[[ ! -e "$W/20.1" && ! -e "$R/.samefile/20.1" && -s "$R/20.1" ]] || fail "turn or mark left behind"

# Oldest first when a younger review started before its file was known (tickets 8 and 9): 20 keeps its turn.
reset; review 1 10 $F; first=${live##* }; same 2 20 $F; ended "$first"; [[ $(sweep) == "20 " ]]
review 8 30 ""; review 9 20 $F; ! same 9 20 $F || fail "20 is first"
echo $F > "$O/000000000008.lock.path"
same 8 30 $F || fail "30 passed 20"
! python3 -I "$turn" writer "$W" 30 $F || fail "30 may publish before 20"
python3 -I "$turn" writer "$W" 20 $F || fail "20 is blocked"

# A row sent back once that fails before its file is known (a refused GitHub read) keeps its place and is retried after
# 120 s; past the limit it is an ordinary row (back-off), and the younger ones no longer wait for it.
reset; review 1 10 $F; first=${live##* }; same 2 20 $F; same 3 30 $F; ended "$first"; now=$(date +%s)
[[ $(sweep) == "20 " ]]; touch "$D/done/20.1"; mkdir -p "$R/.fails"; echo "9 $now" > "$R/.fails/20.1"
[[ $(sweep $((now + 60))) == "" && -s "$W/20.1" ]] || fail "sent back twice, or 30 may pass"
! python3 -I "$turn" writer "$W" 30 $F || fail "30 may publish before 20"
[[ $(sweep $((now + 130))) == "20 " ]] || fail "not retried after 120 s"
touch "$D/done/20.1"; [[ $(sweep $((now + 905))) == "30 " && ! -e "$W/20.1" ]] || fail "30 still waits past the limit"
released=$(sweep $((now + 1000)))
[[ $released != *"20 "* ]] || fail "back-off skipped"
[[ $(sweep $((now + 4000))) == *"20 "* ]] || fail "never tried again"
reset; review 1 10 $F; first=${live##* }; same 2 20 $F; ended "$first"; now=$(date +%s); sweep >/dev/null; touch "$D/done/20.1"
mkdir -p "$R/.restwait"; touch -d "@$((now + 60))" "$R/.restwait/20.1"
[[ $(sweep $((now + 659))) == "" && -s "$W/20.1" ]] || fail "REST wait skipped"
[[ $(MERGER_REST_WAIT=601 sweep $((now + 660))) == "" ]] || fail "configured REST wait skipped"
[[ $(sweep $((now + 660))) == "20 " ]] || fail "REST wait too long"
# a turn that the review itself saved since stays, as before
reset; review 1 10 $F; first=${live##* }; same 2 20 $F; ended "$first"; sweep >/dev/null; sleep 0.02; printf '20\t%s\n' $F > "$W/20.1"
touch "$D/done/20.1"; sweep $(( $(date +%s) + 901 )) >/dev/null; [[ -s "$W/20.1" && ! -e "$R/.samefile/20.1" ]] || fail "the review's own turn was removed"
# still queued (not started): its turn stays
reset; review 1 10 $F; first=${live##* }; same 2 20 $F; ended "$first"; sweep >/dev/null; sweep $(( $(date +%s) + 300 )) >/dev/null
[[ -s "$W/20.1" && -s "$R/.samefile/20.1" ]] || fail "a queued row lost its turn"

# Switched off while a row waits: it goes back at the next sweep.
reset; review 1 10 $F; same 2 20 $F; mkdir -p "$D/base/.github"; echo off > "$D/base/.github/merger-same-file"
[[ $(sweep) == "20 " && $(sweep) == "" ]] || fail "switched off, still waiting"
reset; review 1 10 $F; same 2 20 $F; [[ $(MERGER_SAME_FILE=0 sweep) == "20 " ]] || fail "variable off, still waiting"

# An older pull request that comes second, another file, an unknown file, a later ticket: no step back, no trace.
reset; review 1 30 $F; ! same 2 20 $F || fail "the older pull request stepped back"
reset; review 1 10 proofs/mo-2.lean; ! same 2 20 $F || fail "another file"
reset; review 1 10 ""; ! same 2 20 $F || fail "file not known yet"
reset; review 5 10 $F; ! same 2 20 $F || fail "a later ticket"
[[ ! -e "$W/20.1" && ! -e "$R/.samefile/20.1" ]] || fail "trace left"
reset; review 1 10 $F; review 2 30 $F; ! same 3 20 $F || fail "a younger one runs too: waits in its slot, as before"
# a lease whose row cannot be read tells no number
reset; review 1 10 $F; rm "$R/10.1"; ! same 2 20 $F || fail "unknown number"

# Oldest first: 20, then 30, whatever the order they stepped back in.
reset; review 1 10 $F; first=${live##* }
same 2 30 $F; same 3 20 $F; ended "$first"
[[ $(sweep) == "20 " ]] || fail "30 must wait for 20"
review 4 20 $F; first=${live##* }; ! same 4 20 $F
released=$(ACTIVE=20.1 sweep)
[[ $released != *30* && -s "$W/20.1" ]] || fail "30 queued while 20 runs"
# a third one that arrives now steps back behind them
same 5 40 $F || fail "40 did not step back"
ended "$first"; rm "$R/20.1" "$W/20.1"   # settled (tools/merger_order.sh finish_ordered_review)
[[ $(sweep) == "30 " ]] || fail "30 is next"

# A saved turn of an older pull request holds too; a younger one's does not. A turn that was there before stays.
reset; mkdir "$W"; row 10; printf '10\t%s\n' $F > "$W/10.1"
same 2 20 $F || fail "older saved turn"
released=$(sweep)
[[ $released != *20* ]] || fail "queued again before the older turn"
rm "$W/10.1" "$R/10.1"; [[ $(sweep) == "20 " ]] || fail "older turn gone"
reset; mkdir "$W"; row 30; printf '30\t%s\n' $F > "$W/30.1"; ! same 2 20 $F || fail "younger saved turn"
reset; mkdir "$W"; review 1 10 $F; first=${live##* }; printf '20\t%s\n' $F > "$W/20.1"
same 2 20 $F; ended "$first"; sweep >/dev/null; ! same 3 20 $F; touch "$D/done/20.1"; sweep $(( $(date +%s) + 901 )) >/dev/null; [[ -s "$W/20.1" ]] || fail "an earlier turn was removed"

# Bounded: past the limit the row goes back and its review does not step back, although the file is still taken.
reset; review 1 10 $F; same 2 20 $F
read -r since _ < "$R/.samefile/20.1"
[[ $(ACTIVE=10.1 sweep $((since + 899))) == "" ]] || fail "too early"
[[ $(ACTIVE=10.1 MERGER_SAME_FILE_MAX=901 sweep $((since + 900))) == "" ]] || fail "configured limit ignored"
[[ $(ACTIVE=10.1 sweep $((since + 900))) == "20 " ]] || fail "held past the limit"
old=$(( $(date +%s) - 901 )); sed -i "s/^[0-9]*/$old/" "$R/.samefile/20.1"
! same 3 20 $F || fail "stepped back past the limit"
# ... and may step back again at a later try, once that review has ended undecided
touch "$D/done/20.1"; sweep >/dev/null; [[ ! -e "$W/20.1" ]] || fail "turn kept past the limit"
same 4 20 $F || fail "no new round"

# A broken turn file: the review goes on, and the sweep still serves every other row.
reset; mkdir "$W"; echo broken > "$W/9.1"; ! same 2 20 $F 2>/dev/null || fail "broken turn"
mkdir -p "$R/.samefile"; echo "$(date +%s) 1 wait 1 1" > "$R/.samefile/20.1"; row 50; touch -t 202001010000 "$R/50.1"
[[ $(sweep) == *"20 50 "* ]] || fail "the sweep stopped"
# marks of settled rows go
reset; mkdir -p "$R/.samefile"; echo "1 1 back 1 1" > "$R/.samefile/77.1"; sweep >/dev/null; [[ ! -e "$R/.samefile/77.1" ]] || fail "old mark"
# A checkpoint keeps the row and its turn.
reset; review 1 10 $F; same 2 20 $F; mkdir "$D/snap"; echo x > "$D/snap/queue.tsv"; echo 20.1 > "$D/snap/done.list"
python3 -I "$turn" checkpoint "$R" "$D/snap"
grep -q '^20'$'\t' "$D/snap/queue.tsv" && grep -q '^20.1'$'\t''20' "$D/snap/writer-turns.tsv" && [[ ! -s "$D/snap/done.list" ]] || fail "checkpoint"

# The review script: right after its file is published, before main is read; every other case goes on.
awk '/^same_file_hold\(\) \{$/{f=1} f{print} f && /^fi$/{exit}' "$root/tools/verdict_one.sh" > "$D/block.sh"
grep -q 'merger_turn.py same' "$D/block.sh"
awk '/then publish_order_path "\$FPATH"; fi$/{p=NR} /^same_file_hold\(\)/{h=NR} /^tick decide$/{d=NR} END{exit !(p && h && d && p < h && h < d)}' "$root/tools/verdict_one.sh" || fail "place"
reset; awk '/^same_file_hold\(\) \{$/{f=1} f{print} f && /^fi$/{exit}' "$root/tools/verdict_one.sh" > "$D/block.sh"
mkdir -p "$D/slot/base" "$D/ws/base/.github"; ln -s "$root/tools" "$D/slot/base/tools"
review 1 10 $F; row 20
hold() {  # VAR=value overrides; prints the ticks, "on" when the review goes on
  ( cd "$D/slot"; tick() { TL="${TL:-} $1=5"; }
    VERDICT=accepted OMA_ORDER_MODE=use PR=20 FPATH=$F GITHUB_WORKSPACE="$D/ws" OMA_ORDER_TICKET="$O/000000000002.lock"
    OMA_ORDER_ROW="$R/20.1" OMA_WRITER_TURN="$W/20.1" TL=""
    for kv in "$@"; do printf -v "${kv%%=*}" %s "${kv#*=}"; done
    trap 'echo "T$TL"' EXIT; source "$D/block.sh"; TL=" on" )
}
rc=0; out=$(hold) || rc=$?
[[ $rc == 1 && $out == *"same file: an older review of $F goes first"*"T samefile=5 orderstop=5" ]] || fail "hold: rc $rc $out"
for skip in VERDICT=rejected OMA_ORDER_MODE=observe OMA_ORDER_MODE=off MERGER_SAME_FILE=0 OMA_ORDER_TICKET= OMA_WRITER_TURN= OMA_ORDER_ROW= PR=x; do
  [[ $(hold "$skip") == "T on" ]] || fail "$skip"
done
# The decision store is configured, as in production: the same, unless it holds a decision or stops main.
for kind in writer-has-claims writer-block-main; do
  touch "$D/ws/$kind"; [[ $(hold OMA_DEDICATED_WRITER_STORE=1) == "T on" ]] || fail "$kind"
  [[ $(hold) == *"T samefile=5 orderstop=5" ]] || fail "$kind left by a store no longer used"
  rm "$D/ws/$kind"
done
( # ... from the review's step back to its second pass, the sweep in that mode too
  export OMA_DEDICATED_WRITER_STORE=1; : > "$D/writer-pending.tsv"; rm -rf "$W" "$R/.samefile"
  hold > "$D/log" && fail "store: did not step back"
  grep -q "T samefile=5 orderstop=5" "$D/log" && [[ $(cat "$W/20.1") == $'20\t'$F && -s "$R/.samefile/20.1" ]] || fail "store: $(cat "$D/log")"
  [[ $(sweep) == "" ]] || fail "store: queued again while the file is taken"
  rm "$R/10.1"; mv "$O/000000000001.lock" "$O/000000000001.ended"   # (its review ended)
  [[ $(sweep) == "20 " ]] || fail "store: not queued again"
  [[ $(hold) == "T on" && -s "$W/20.1" ]] || fail "store: its second pass" ) || exit 1
rm -f "$D/writer-pending.tsv"
echo off > "$D/ws/base/.github/merger-same-file"; [[ $(hold) == "T on" ]] || fail "switch"
# not a failure of its own: no retry back-off
eval "$(sed -n '/^note_review_failure() {/,/^}/p' "$root/tools/merger_loop.sh")"
echo "$out" > "$D/log"; ORDER_ROWS=$R note_review_failure 20.1 "$D/log"; [[ ! -e "$R/.fails/20.1" ]] || fail "counted as a failure"
echo "test_merger_same_file: ok"
