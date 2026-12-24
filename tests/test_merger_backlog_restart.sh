#!/usr/bin/env bash
# C1e round 2: tools/merger_loop.sh starts the backlog pass inside slow_poll, a background subshell, so the pass's pid
# never reached the main loop: the restart's kill never ran, and the new version's slow_poll could start a second pass
# that deleted the first one's checkout. Here, with REAL processes: slow_poll runs the loop's own start block (cut from
# merger_loop.sh) as a background subshell and starts a fake pass (a timeout-wrapped script with a grandchild); the main
# shell stops the pollers as the restart does and runs the restart block's own lines. Checked: the pass and everything
# under it are gone; while a pass runs, a new slow_poll's backlog_due says no (no second pass, its checkout untouched);
# a recorded pid whose start token does not match (a reused pid) is never believed or killed; an unrecorded pass left
# by an older loop still blocks a second pass; the shutdown stops it. Round 3: the stop is graceful (BACKLOG_STOP_FILE):
# a pass that checks the file finishes the pull request it is on and ends, unkilled; one that does not end is killed
# after BACKLOG_STOP_WAIT; no new pass starts while a stop is asked for; a new loop removes a stale stop file.
# Round 7: a restart late in the job saves the state before the pass's wait and that wait ends at the shutdown's cap
# (END + 1350 + 60); the stop file is created before the drain even when no pass runs, so none starts during it.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
loop="$repo/tools/merger_loop.sh"
ROOT=$(mktemp -d); export ROOT
WD=""; OTHER=""; SPPID=""
cleanup() {
  local f p
  for f in "$ROOT"/*.pid; do
    [[ -s $f ]] && read -r p _ < "$f" && [[ $p =~ ^[1-9][0-9]*$ ]] && kill -KILL "$p" 2>/dev/null || :
  done
  # The watchdog's sleep holds the output pipe open even after its shell exits.
  [[ $WD =~ ^[1-9][0-9]*$ ]] && pkill -KILL -P "$WD" sleep 2>/dev/null || :
  for p in "$WD" "$OTHER" "$SPPID"; do [[ $p =~ ^[1-9][0-9]*$ ]] && kill -KILL "$p" 2>/dev/null || :; done
  rm -rf "$ROOT"
}
trap cleanup EXIT
( sleep 120; echo "backlog restart test: hung" >&2; kill -KILL $$ ) & WD=$!; disown "$WD"
# Neither unexpected success nor an execution error is an expected negative result.
expect_false() {
  local rc=0
  "$@" || rc=$?
  [[ $rc == 1 ]] || { echo "line ${BASH_LINENO[0]}: expected $* to return 1, got $rc" >&2; exit 1; }
}
gone() { local s; s=$(ps -o stat= -p "$1" 2>/dev/null) || return 0; [[ $s == Z* ]]; }
waitfor() { local _; for _ in $(seq 200); do [[ -s $1 ]] && return 0; sleep 0.05; done; echo "no $1" >&2; return 1; }

# The loop's own code: the restart helpers (restart_log .. iso, which hold the backlog pass record), backlog_due, and
# slow_poll's start block for the pass.
sed -n '/^restart_log() {/,/^iso() {/{ /^iso() {/!p; }' "$loop" > "$ROOT/restart.sh"
source "$ROOT/restart.sh"
source <(sed -n '/^backlog_due() {/,/^}/p' "$loop")
start=$(awk '/^    if backlog_ready; then$/ { on = 1 } on { print } on && /^    fi$/ { exit }' "$loop")
grep -q 'backlog_pass.sh' <<< "$start"
restart_lines=$(sed -n '/new version on main, restarting in place/,/exec bash "\$SELF"/p' "$loop" |
  sed -n '/restart_drain; stop_pollers/,/wait_durable_writer/{ /restart_drain; stop_pollers/d; /wait_durable_writer/d; p; }')
[[ -n $restart_lines ]]

# A fake checkout and pass: the pass runs until killed, with a grandchild, and marks its checkout.
mkdir -p "$ROOT/base/tools"
cat > "$ROOT/base/tools/backlog_pass.sh" <<'EOF'
echo $$ > "$ROOT/pass.pid"; sleep 600 & echo $! > "$ROOT/grandchild.pid"; touch marker
while :; do sleep 0.2; done
EOF
backlog_ready() { backlog_due; }
END=$(( $(date -u +%s) + 7200 ))
# The restart's checkpoint (state_save: tests/test_merger_checkpoint.sh): record whether the pass still ran at the save.
state_save() { if backlog_pass_pid > /dev/null; then echo "alive $(date -u +%s)"; else echo "none $(date -u +%s)"; fi >> "$ROOT/saves.log"; }
review_disk_fits() { return 0; }
remaining() { echo 5000; }
SZ=0; LAST_BACKLOG=0; LAST_BACKLOG_COPY=0; LAST_STATE=0; : > "$ROOT/queue.tsv"; cd "$ROOT"
slow_poll() {  # as the loop's slow_poll: its own BPID, the real start block, then idle
  local BPID="" NOW B
  NOW=$(date -u +%s)
  eval "$start"
  echo "$BPID" > "$ROOT/slowpoll-bpid"
  while :; do sleep 0.2; done
}
slow_poll & SPPID=$!
waitfor "$ROOT/pass.pid"; waitfor "$ROOT/grandchild.pid"; waitfor "$ROOT/slowpoll-bpid"
PASS=$(cat "$ROOT/pass.pid"); GRAND=$(cat "$ROOT/grandchild.pid"); SUB=$(cat "$ROOT/slowpoll-bpid")
[[ -e $ROOT/backlog/marker ]]
# the record: the pass subshell's pid and its start token
read -r rec_pid rec_token < "$ROOT/backlog.pid"
[[ $rec_pid == "$SUB" && $(backlog_pass_pid) == "$SUB" && -n $rec_token ]]

# The main loop never sees slow_poll's BPID: it is empty here, as in the loop.
BPID=""
# While the pass runs, a NEW version's slow_poll (its own BPID empty) must not start a second pass over its checkout.
NOW=$(( $(date -u +%s) + 7200 ))
expect_false backlog_due
( BPID=""; NOW=$(( $(date -u +%s) + 7200 )); B=""; eval "$start" ) && :
[[ $(cat "$ROOT/pass.pid") == "$PASS" && -e $ROOT/backlog/marker ]]

# The restart: stop the pollers (TERM to slow_poll: the pass is orphaned and keeps running), then the block's own lines.
stop_pollers() { kill "$SPPID" 2>/dev/null; wait "$SPPID" 2>/dev/null || :; SPPID=""; }
stop_pollers
expect_false gone "$PASS"
eval "$restart_lines" > "$ROOT/restart.out"
grep -q "restart: stopping the backlog pass ($SUB)" "$ROOT/restart.out"
for p in "$SUB" "$PASS" "$GRAND"; do gone "$p" || { echo "backlog process $p survived the restart" >&2; exit 1; }; done
[[ ! -e $ROOT/backlog.pid ]]
NOW=$(( $(date -u +%s) + 7200 )); backlog_due    # nothing runs: the new version may start its pass

# PID reuse: a record naming a live process with another start token is not believed and not killed.
sleep 600 & OTHER=$!
echo "$OTHER 1" > "$ROOT/backlog.pid"
expect_false backlog_pass_pid
backlog_pass_stop restart > "$ROOT/reuse.out"
expect_false gone "$OTHER"
[[ ! -s $ROOT/reuse.out && ! -e $ROOT/backlog.pid ]]
# a dead pid is not believed either
( exit 0 ) & DEAD=$!; wait "$DEAD" || :
echo "$DEAD $(awk '{print $22}' /proc/self/stat)" > "$ROOT/backlog.pid"
expect_false backlog_pass_pid
kill -KILL "$OTHER"; wait "$OTHER" 2>/dev/null || :; OTHER=""

# A pass left by a loop without the record (the first rollout: the old version's restart cannot stop it): no record,
# yet backlog_due refuses while it runs, so the new version never deletes its checkout under it.
rm -f "$ROOT/pass.pid" "$ROOT/grandchild.pid" "$ROOT/backlog.pid"
mkdir -p "$ROOT/backlog/base/tools"; cp "$ROOT/base/tools/backlog_pass.sh" "$ROOT/backlog/base/tools/"
( cd "$ROOT/backlog" && exec bash "$ROOT/backlog/base/tools/backlog_pass.sh" ) & ORPHAN=$!
waitfor "$ROOT/grandchild.pid"
NOW=$(( $(date -u +%s) + 7200 )); expect_false backlog_due
kill -KILL "$ORPHAN" "$(cat "$ROOT/grandchild.pid")"; wait "$ORPHAN" 2>/dev/null || :
NOW=$(( $(date -u +%s) + 7200 )); backlog_due

# The shutdown: after the final drain the loop stops a pass still running (again started by a real slow_poll).
rm -f "$ROOT/pass.pid" "$ROOT/grandchild.pid" "$ROOT/slowpoll-bpid"
slow_poll & SPPID=$!
waitfor "$ROOT/pass.pid"; waitfor "$ROOT/grandchild.pid"
PASS=$(cat "$ROOT/pass.pid"); GRAND=$(cat "$ROOT/grandchild.pid")
stop_pollers
END=$(( $(date -u +%s) - 1400 ))   # (the job's end: the shutdown's stop waits at least 5 s, until END + 1410 at most)
shutdown=$(awk '/^final_drain \$\(\( END/ { on = 1; next } on && /backlog_pass_stop/ { print; exit } on && /^[a-z]/ && !/^#/ { exit }' "$loop")
[[ -n $shutdown ]]
eval "$shutdown" > /dev/null
END=$(( $(date -u +%s) + 7200 ))
for p in "$PASS" "$GRAND"; do gone "$p" || { echo "backlog process $p survived the shutdown" >&2; exit 1; }; done

# C1e round 3: a graceful stop. The pass (tools/backlog_pass.sh) checks BACKLOG_STOP_FILE before each pull request;
# the restart's backlog_pass_stop asks, waits up to BACKLOG_STOP_WAIT for the pass to end, and kills only then. Here a
# fake pass works through "pull requests" of 1.5 s each, as the real one does, checking the file before each.
cat > "$ROOT/base/tools/backlog_pass.sh" <<'EOF2'
echo $$ > "$ROOT/pass.pid"
for pr in 1 2 3 4 5 6 7 8 9; do
  if [[ -n ${BACKLOG_STOP_FILE:-} && -e $BACKLOG_STOP_FILE ]]; then echo "stopped before $pr" >> "$ROOT/prs.log"; exit 0; fi
  echo "start $pr" >> "$ROOT/prs.log"; sleep 1.5; echo "done $pr" >> "$ROOT/prs.log"
done
EOF2
rm -f "$ROOT/pass.pid" "$ROOT/prs.log" "$ROOT/slowpoll-bpid"
slow_poll & SPPID=$!
waitfor "$ROOT/pass.pid"; waitfor "$ROOT/prs.log"; PASS=$(cat "$ROOT/pass.pid")
stop_pollers
backlog_pass_request_stop
[[ -e $ROOT/backlog.stop ]]
NOW=$(( $(date -u +%s) + 7200 )); expect_false backlog_due     # no new pass while a stop is asked for
eval "$restart_lines" > "$ROOT/restart.out"
grep -q "restart: asking the backlog pass" "$ROOT/restart.out"
grep -q "restart: the backlog pass ended" "$ROOT/restart.out"
expect_false grep "restart: stopping the backlog pass" "$ROOT/restart.out"   # not killed
gone "$PASS"
last=$(grep '^start ' "$ROOT/prs.log" | tail -1 | cut -d' ' -f2)
grep -qx "done $last" "$ROOT/prs.log" || { echo "the current pull request ($last) did not finish" >&2; cat "$ROOT/prs.log" >&2; exit 1; }
grep -qx "stopped before $(( last + 1 ))" "$ROOT/prs.log"
[[ ! -e $ROOT/backlog.stop && ! -e $ROOT/backlog.pid ]]
NOW=$(( $(date -u +%s) + 7200 )); backlog_due

# A pass that does not end when asked is killed after BACKLOG_STOP_WAIT (BACKLOG_STOP_FILE named, never read).
cat > "$ROOT/base/tools/backlog_pass.sh" <<'EOF2'
# ignores BACKLOG_STOP_FILE
echo $$ > "$ROOT/pass.pid"; sleep 600 & echo $! > "$ROOT/grandchild.pid"
while :; do sleep 0.2; done
EOF2
rm -f "$ROOT/pass.pid" "$ROOT/grandchild.pid" "$ROOT/slowpoll-bpid"
slow_poll & SPPID=$!
waitfor "$ROOT/pass.pid"; waitfor "$ROOT/grandchild.pid"; PASS=$(cat "$ROOT/pass.pid"); GRAND=$(cat "$ROOT/grandchild.pid")
stop_pollers
t0=$(date +%s)
BACKLOG_STOP_WAIT=2 backlog_pass_stop restart > "$ROOT/restart.out"
(( $(date +%s) - t0 >= 2 ))
grep -q "restart: asking the backlog pass" "$ROOT/restart.out"
grep -q "restart: stopping the backlog pass" "$ROOT/restart.out"
for p in "$PASS" "$GRAND"; do gone "$p" || { echo "backlog process $p survived the timed-out stop" >&2; exit 1; }; done
[[ ! -e $ROOT/backlog.stop && ! -e $ROOT/backlog.pid ]]
# (round 6) The wait counts from the request (the restart asks before its drain): asked 3 s ago with a 2 s wait, the
# stop kills at once. The wait is 1320 s by default (one pull request's worst case) and never over 1350 s.
rm -f "$ROOT/pass.pid" "$ROOT/grandchild.pid" "$ROOT/slowpoll-bpid"
slow_poll & SPPID=$!
waitfor "$ROOT/pass.pid"; waitfor "$ROOT/grandchild.pid"; PASS=$(cat "$ROOT/pass.pid")
stop_pollers
backlog_pass_request_stop; sleep 3
t0=$SECONDS
BACKLOG_STOP_WAIT=2 backlog_pass_stop restart > "$ROOT/restart.out"
(( SECONDS - t0 <= 1 ))
gone "$PASS"
grep -q "restart: stopping the backlog pass" "$ROOT/restart.out"
grep -q 'wait=${BACKLOG_STOP_WAIT:-1320}' "$loop"
grep -q '(( 10#$wait <= 1350 )) || wait=1320' "$loop"

# (round 7) A restart late in the job. The checkpoints stopped with the pollers, so the state is saved before the
# backlog pass's wait (the pass still runs at the save), and that wait ends at the shutdown's cap (END + 1350 + 60, 5 s
# at least), not 1320 s after the request: here 3 s are left before the cap, with the default BACKLOG_STOP_WAIT.
block=$(sed -n '/new version on main, restarting in place/,/exec bash "\$SELF"/p' "$loop")
awk '
  /backlog_pass_request_stop/ { req = NR }
  /restart_drain; stop_pollers/ { drain = NR }
  /^ *state_save/ { save = NR }
  /backlog_pass_stop "restart"/ { stop = NR }
  /wait_durable_writer/ { waited = NR }
  END { exit !(req && req < drain && drain < save && save < stop && stop < waited) }
' <<< "$block" || { echo "the restart does not ask, drain, save, then wait for the pass" >&2; exit 1; }
cat > "$ROOT/base/tools/backlog_pass.sh" <<'EOF2'
# ignores BACKLOG_STOP_FILE
echo $$ > "$ROOT/pass.pid"; sleep 600 & echo $! > "$ROOT/grandchild.pid"
while :; do sleep 0.2; done
EOF2
rm -f "$ROOT/pass.pid" "$ROOT/grandchild.pid" "$ROOT/slowpoll-bpid" "$ROOT/saves.log"
slow_poll & SPPID=$!
waitfor "$ROOT/pass.pid"; waitfor "$ROOT/grandchild.pid"; PASS=$(cat "$ROOT/pass.pid"); GRAND=$(cat "$ROOT/grandchild.pid")
backlog_pass_request_stop; stop_pollers
END=$(( $(date -u +%s) - 1350 - 60 + 3 ))
t0=$SECONDS
( unset BACKLOG_STOP_WAIT MERGER_FINAL_DRAIN_AFTER_END; eval "$restart_lines" ) > "$ROOT/restart.out" 2>&1 & LATE=$!
for _ in $(seq 60); do gone "$LATE" && break; sleep 0.5; done
if ! gone "$LATE"; then
  kill -KILL "$LATE" 2>/dev/null || :; wait "$LATE" 2>/dev/null || :
  echo "the late restart's wait for the backlog pass was not capped at END + 1410" >&2; exit 1
fi
wait "$LATE"
(( SECONDS - t0 <= 12 ))
grep -q "restart: stopping the backlog pass" "$ROOT/restart.out"
for p in "$PASS" "$GRAND"; do gone "$p" || { echo "backlog process $p survived the late restart" >&2; exit 1; }; done
[[ -s $ROOT/saves.log ]] || { echo "the late restart did not save the state" >&2; exit 1; }
[[ $(wc -l < "$ROOT/saves.log") == 1 ]] && grep -q '^alive ' "$ROOT/saves.log" ||
  { echo "the late restart did not save the state before the backlog pass's wait" >&2; cat "$ROOT/saves.log" >&2; exit 1; }
[[ ! -e $ROOT/backlog.stop && ! -e $ROOT/backlog.pid ]]
END=$(( $(date -u +%s) + 7200 ))

# (round 7) No new pass during the restart's drain: the restart's own request creates the stop file even when no pass
# runs, and a slow_poll running on through the drain (the pollers stop after it) starts nothing.
rm -f "$ROOT/pass.pid" "$ROOT/grandchild.pid" "$ROOT/slowpoll-bpid" "$ROOT/saves.log" "$ROOT/backlog.stop"
expect_false backlog_pass_pid > /dev/null
req=$(sed -n '/new version on main, restarting in place/,/restart_drain; stop_pollers/p' "$loop" | grep -m1 'backlog_pass_request_stop')
eval "$req"
[[ -e $ROOT/backlog.stop ]] || { echo "the restart's request made no stop file while no pass ran" >&2; exit 1; }
NOW=$(( $(date -u +%s) + 7200 )); expect_false backlog_due
slow_poll & SPPID=$!            # (the drain: the pollers run on)
waitfor "$ROOT/slowpoll-bpid"; sleep 0.5
[[ -z $(tr -d '[:space:]' < "$ROOT/slowpoll-bpid") && ! -e $ROOT/pass.pid ]] ||
  { echo "a backlog pass started during the restart's drain" >&2; exit 1; }
stop_pollers
eval "$restart_lines" > "$ROOT/restart.out"
[[ ! -e $ROOT/backlog.stop && ! -e $ROOT/backlog.pid ]]
grep -q '^none ' "$ROOT/saves.log"

# A new loop (start or restart in place) removes a stale stop file: its passes are not stopped by an old request.
: > "$ROOT/backlog.stop"
source "$ROOT/restart.sh"
[[ ! -e $ROOT/backlog.stop ]]
grep -q 'BACKLOG_STOP_FILE="$BACKLOG_STOP_FILE"' <<< "$start"   # the start block hands the pass the file
echo "backlog pass: recorded by slow_poll, stopped gracefully (then by a kill) by the restart and the shutdown, no second pass, PID reuse guarded: passed."
