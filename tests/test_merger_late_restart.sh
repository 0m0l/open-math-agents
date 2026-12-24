#!/usr/bin/env bash
# C1e round 8: a restart in place whose waits (the drain, the backlog pass's stop, the durable writer's stop) end past
# END must not exec the new version: the job has 1800 s after END, and the new version's start-up plus the final saves
# would not fit (a credit retry written after the restart's early save, and the last ledger lines, were lost). It goes
# to the normal shutdown instead: the final drain, the backlog pass's stop, the queue and state save and the ledger's
# last lines run; the pollers, the writer's stop and its wait are not repeated. A restart before END still execs.
# With the loop's own code: the restart block (from `if merger_version_changed` to its `fi`) and everything after the
# main loop, run in a harness whose helpers are stubs that log their calls.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
loop="$repo/tools/merger_loop.sh"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
block=$(awk '/^    if merger_version_changed \|\|$/ { on = 1 } on { print } on && /^    fi$/ { exit }' "$loop")
grep -q 'exec bash "\$SELF"' <<< "$block" || { echo "restart block not found" >&2; exit 1; }
last_done=$(grep -n '^done$' "$loop" | tail -n 1 | cut -d: -f1)
tail_lines=$(tail -n +"$(( last_done + 1 ))" "$loop")
grep -q 'final_drain' <<< "$tail_lines"
grep -q 'time is up' <<< "$tail_lines"
restart_log_def=$(sed -n '/^restart_log() {/p' "$loop")

run() {  # $1 name, $2 END offset (s from now), $3 how long the backlog pass's stop takes
  local R="$tmp/$1"; mkdir -p "$R/base/tools"
  printf 'echo ledger "$1" >> "%s/calls.log"\n' "$R" > "$R/base/tools/ledger_post.sh"
  printf 'echo exec >> "%s/calls.log"; echo "new version started"\n' "$R" > "$R/new_version.sh"
  : > "$R/calls.log"; : > "$R/merger_out.txt"
  {
    echo 'set -uo pipefail'
    echo "$restart_log_def"
    cat <<STUBS
ROOT="$R"; SELF="$R/new_version.sh"; cd "\$ROOT"
END=\$(( \$(date -u +%s) + $2 )); START=\$(( END - 19500 )); INITIAL_BACK=0; NOW=\$(date -u +%s)
QL=(done-row kept-row-1 kept-row-2); QI=1; LATE_RESTART=0
c() { echo "\$*" >> "\$ROOT/calls.log"; }
dispatcher_refresh() { return 0; }
merger_version_changed() { return 0; }
request_durable_writer_stop() { c request_durable_writer_stop; }
backlog_pass_request_stop() { c backlog_pass_request_stop; }
restart_drain() { c restart_drain; }
stop_pollers() { c stop_pollers; }
state_save() { c "state_save \$(awk 'NF' queue.tsv | tr '\n' ' ')"; }
backlog_pass_stop() { c "backlog_pass_stop \$1"; sleep $3; }
wait_durable_writer() { c wait_durable_writer; }
final_drain() { c final_drain; }
# Record ledger shutdown without leaving a background process across the early exec.
LLOOP=ledger
kill() { c kill "\$@"; }
wait() { c wait "\$@"; }
STUBS
    echo 'while :; do'
    echo "$block"
    echo '  echo "no restart" >&2; exit 3'
    echo 'done'
    echo "$tail_lines"
  } > "$R/harness.sh"
  local rc=0; timeout 60 bash "$R/harness.sh" > "$R/out" 2>&1 || rc=$?
  echo "$rc" > "$R/rc"
}

# Late: 2 s before END, and the backlog pass's stop takes 3 s, so the waits end past END.
run late 2 3
R=$tmp/late
if grep -q '^exec$' "$R/calls.log"; then
  echo "a restart whose wait ended past END still exec'd the new version" >&2; cat "$R/calls.log" >&2; exit 1
fi
[[ $(cat "$R/rc") == 0 ]] || { echo "late restart: rc $(cat "$R/rc")" >&2; cat "$R/out" >&2; exit 1; }
expected='backlog_pass_request_stop
restart_drain
stop_pollers
state_save kept-row-1 kept-row-2 
backlog_pass_stop restart
wait_durable_writer
final_drain
backlog_pass_stop final drain
state_save kept-row-1 kept-row-2 
kill ledger
ledger once
wait ledger'
[[ $(grep -v '^request_durable_writer_stop$' "$R/calls.log") == "$expected" ]] ||
  { echo "late restart: unexpected shutdown sequence" >&2; cat "$R/calls.log" >&2; exit 1; }
for f in request_durable_writer_stop stop_pollers wait_durable_writer; do
  [[ $(grep -c "^$f\$" "$R/calls.log") == 1 ]] || { echo "late restart: $f ran $(grep -c "^$f\$" "$R/calls.log") times" >&2; exit 1; }
done
grep -q 'restart: the wait ended past END; shutting down instead of the exec' "$R/merger_out.txt"
grep -q 'merger: time is up' "$R/out"
[[ $(cat "$R/queue.tsv") == $'kept-row-1\nkept-row-2' ]]

# Early: an hour before END, the restart execs the new version as before (no shutdown, one save).
run early 3600 0
R=$tmp/early
[[ $(cat "$R/rc") == 0 ]] || { echo "early restart: rc $(cat "$R/rc")" >&2; cat "$R/out" >&2; exit 1; }
[[ $(tail -n 1 "$R/calls.log") == exec ]] || { echo "a restart before END did not exec the new version" >&2; cat "$R/calls.log" >&2; exit 1; }
rc=0; grep -e '^final_drain$' -e 'ledger' "$R/calls.log" || rc=$?
[[ $rc == 1 ]]
[[ $(grep -c '^state_save' "$R/calls.log") == 1 ]]
grep -q 'new version started' "$R/out"
rc=0; grep 'time is up' "$R/out" || rc=$?
[[ $rc == 1 ]]
echo "late restart: a restart whose wait ends past END shuts down (drain, backlog stop, saves, ledger) without the exec; an earlier one still execs: passed."
