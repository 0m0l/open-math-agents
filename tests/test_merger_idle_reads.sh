#!/usr/bin/env bash
# Run only the local admission checks, with a stub for every quota and clock read.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
src=$repo/tools/merger_loop.sh
ROOT=$(mktemp -d)
trap 'rm -rf -- "$ROOT"' EXIT
cd "$ROOT"
source "$repo/tools/merger_workers.sh"
source "$repo/tools/merger_backoff.sh"
sed -n '/^BACKLOG_PID_FILE=/p; /^proc_start_token() {/,/^}/p; /^backlog_pass_pid() {/,/^}/p
  /^backlog_due() {/,/^}/p; /^backlog_ready() {/,/^}/p' "$src" > backlog.sh
source ./backlog.sh
grep -q '^    if backlog_ready; then' "$src"
# Simulate a live pass without starting a separate worker or scanning host processes.
pgrep() { [[ $# == 3 && $* == "-f -- $ROOT/backlog/base/tools/backlog_pass.sh" && -e running ]]; }
remaining() {
  echo read >> quota
  case $change in
    claim) touch writer-has-claims ;;
    block) touch writer-block-main ;;
    enqueue) echo row > queue.tsv ;;
    stop) touch backlog.stop ;;
    running) touch running ;;
  esac
  printf '%s\n' "$reply"
}
check_backlog() { # expected readiness, number of reads
  local ok=0
  local -a reads
  : > quota
  if backlog_ready; then ok=1; fi
  mapfile -t reads < quota
  [[ $ok == "$1" && ${#reads[@]} == "$2" ]] || {
    echo "backlog at $NOW ($change): expected $1/$2, got $ok/${#reads[@]}" >&2; exit 1
  }
}
BPID=""; LAST_BACKLOG=10000; LAST_BACKLOG_COPY=10000; reply='1501 0'; change=
NOW=10899; check_backlog 0 0
NOW=10900; check_backlog 1 1
echo row > queue.tsv
NOW=13599; check_backlog 0 0
NOW=13600; check_backlog 1 1
BPID=$$; check_backlog 0 0; BPID=""
# C1e round 2: a pass recorded by slow_poll (pid and start token) holds the next one; a stale token does not.
echo "$$ $(proc_start_token $$)" > backlog.pid; check_backlog 0 0
echo "$$ 1" > backlog.pid; check_backlog 1 1; rm backlog.pid
LAST_BACKLOG_COPY=13541; check_backlog 0 0
LAST_BACKLOG_COPY=13540; check_backlog 1 1
for reply in '' 'error' '999 0' '1500 0'; do check_backlog 0 1; done
reply='1501 0'
: > queue.tsv
NOW=14000; LAST_BACKLOG=13000
for change in claim block enqueue stop running; do
  check_backlog 0 1  # state changed while reading the quota
  check_backlog 0 0  # next tick sees the blocker before any request
  rm -f writer-has-claims writer-block-main queue.tsv backlog.stop running
done
change=; check_backlog 1 1

# Extract the gate after slot cleanup, up to the first possible checkout.
awk '/^    unset "SLOT_HEADS/ {emit=1;next} /^    ready_review_slot / {exit} emit' "$src" > gate.sh
grep -q MERGER_ADMIT_STOP_BEFORE_END gate.sh
date() { echo "$# $*" >> clock; echo "$stamp"; }
check_slot() { # expected eligible slot numbers and clock reads
  local i
  local -a slots=() reads
  : > clock
  for i in 1 2 3; do
    source ./gate.sh
    slots+=("$i")
  done
  mapfile -t reads < clock
  [[ ${slots[*]} == "$1" && ${#reads[@]} == "$2" ]] || {
    echo "slot: expected [$1]/$2, got [${slots[*]}]/${#reads[@]}" >&2; exit 1
  }
}
SLOTS=3; TARGET_SLOTS=3; LIVE_SLOT_LIMIT=3; RUNNING_REVIEWS=0; QI=0; QL=()
GH_BACKOFF_CAP=0; GH_BACKOFF_UNTIL=0; GH_FF_UNTIL=0; ORDER_ADMIT_AFTER=0
NOW=10000; END=11000; unset MERGER_ADMIT_STOP_BEFORE_END; stamp=10819
check_slot "" 0
QL=(row); QI=1; check_slot "" 0; QI=0
ORDER_ADMIT_AFTER=10001; check_slot "" 0; ORDER_ADMIT_AFTER=10000
touch budget_low; check_slot "" 0; rm budget_low
GH_BACKOFF_UNTIL=10001; check_slot "" 0; GH_BACKOFF_UNTIL=10000
GH_BACKOFF_CAP=1; RUNNING_REVIEWS=1; check_slot "" 0; RUNNING_REVIEWS=0
LIVE_SLOT_LIMIT=1; check_slot 1 1
LIVE_SLOT_LIMIT=2; check_slot "1 2" 2
stamp=10820; check_slot "" 2
MERGER_ADMIT_STOP_BEFORE_END=179; check_slot "1 2" 2
unset END; check_slot "1 2" 0

# Explicit modes never need to parse the update time. Normal rows still do.
sed -n '/^    OLD=0/,/^    SLOT_ROW\[/ { /^    SLOT_ROW\[/!p; }' "$src" > age.sh
START=10000; UPD=example; stamp=9999; : > clock
for MODE in batch remerge; do OLD=1; source ./age.sh; [[ $OLD == 0 && ! -s clock ]]; done
MODE=''; source ./age.sh; [[ $OLD == 1 && $(<clock) == "4 -u -d $UPD +%s" ]]
stamp=10000; : > clock; source ./age.sh; [[ $OLD == 0 && $(<clock) == "4 -u -d $UPD +%s" ]]
echo 'ok: backlog eligibility, admission deadlines and run age'
