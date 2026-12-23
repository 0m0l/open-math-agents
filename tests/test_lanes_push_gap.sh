#!/usr/bin/env bash
# .github/lanes-push-gap on main (tools/batch_lib.sh gap_wait_for): 100 replaces the usual 150 s between two landings of
# the lanes while the merger lands; a late or blocked merger, or anything else, is 150; a job given another gap keeps it.
# No network.
# Run: bash tests/test_lanes_push_gap.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
WS=$T/ws; BC=$T/bc; mkdir -p "$BC"; git init -q -b main "$WS"; REPO=o/r; G=(git -C "$WS")
source "$here/tools/batch_lib.sh"
put() {  # <content, - for no file>: main with that file, then a lane's landing just now
  mkdir -p "$WS/.github"; rm -rf "$WS/.github/lanes-push-gap"
  [[ $1 == - ]] || printf -- "$1" > "$WS/.github/lanes-push-gap"
  "${G[@]}" add -A; "${G[@]}" commit -q --allow-empty -m "set"; "${G[@]}" commit -q --allow-empty -m "[site] 3 files (claim c1)"
}
near() {  # <want> <what>: the wait right after a landing, within 5 s of the gap
  local w; w=$(BATCH_PUSH_GAP=${GAP:-150} BATCH_STARVED_GAP=${STARVED:-0} gap_wait_for main); (( w <= $1 && w >= $1 - 5 )) || fail "$2: waits $w s, want $1"
}
group() { eval "merger_group() { echo 'x $(( $(date +%s) - $1 ))'; }"; }   # the merger's newest group, <s> old
group 200
put -; near 150 "no file"
put '100\n'; near 100 "100"
for v in '' '0\n' '1\n' '75\n' '100' '100\n\n' '100 \n' 'off\n' '-5\n' '99999\n'; do put "$v"; near 150 "[$v]"; done
put '100\n'; GAP=200 near 200 "a job's own gap"
[[ $(BATCH_PUSH_GAP=0 gap_wait_for main) == 0 ]] || fail "no gap: still none"
# the merger late or blocked (its newest group 10 minutes old or more): 150, with the starved gap off as batch-pr.yml has it
group 590; near 100 "a group 590 s old"; group 700; near 150 "a late merger"; group 1700; near 150 "a very late merger"; group 1900; near 150 "no group for 31 minutes"; group 7200; near 150 "no group for two hours"
merger_group() { :; }; near 150 "no group seen"
group 1200; STARVED=480 near 480 "the starved gap, where it is on"
group 200; rm -rf "$WS/.github/lanes-push-gap"; ln -s 100 "$WS/.github/lanes-push-gap"; "${G[@]}" add -A; "${G[@]}" commit -qm link; "${G[@]}" commit -q --allow-empty -m "[batch] x"; near 150 "a link"
(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "lanes push gap: all checks passed"
