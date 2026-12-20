#!/usr/bin/env bash
# merger_loop.sh keeps only some of the backlog pass's lines in merger_out.txt (BACKLOG_LOG_RE). The reserve-writers
# review (P2): the holds at a pull request's final path reservation ("#N: held: ...", tools/backlog_pass.sh
# backlog_reserve) were dropped. Every hold line backlog_pass.sh can print, and its merges, must pass the filter; the
# filter must be the one the loop uses.
# Run: bash tests/test_backlog_log_filter.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fail() { echo "FAIL: $*" >&2; exit 1; }
re=$(sed -n "s/^BACKLOG_LOG_RE='\(.*\)'\$/\1/p" "$here/tools/merger_loop.sh")
[[ -n $re ]] || fail "no BACKLOG_LOG_RE in tools/merger_loop.sh"
grep -q 'grep --line-buffered -E "$BACKLOG_LOG_RE" | sed -u .s/^/backlog: /. | tee -a "$ROOT/merger_out.txt"' "$here/tools/merger_loop.sh" ||
  fail "the backlog pass's output is not filtered by BACKLOG_LOG_RE"
# (every "held:" line of backlog_pass.sh, its arguments as a pull request would give them)
mapfile -t held < <(grep -o 'echo "#$1: held: [^"]*"' "$here/tools/backlog_pass.sh" | sed 's/^echo "//; s/"$//; s/\$1/123/g; s/\$2/proofs\/x.lean/g; s/\$by/site-2/g')
(( ${#held[@]} >= 5 )) || fail "fewer hold lines than expected in backlog_pass.sh: ${#held[@]}"
for l in "${held[@]}" "#7: merged" "done: 3 merged" "budget low (10 left): stopping this pass"; do
  grep -qE "$re" <<< "$l" || fail "dropped from merger_out.txt: $l"
done
! grep -qE "$re" <<< "#9: checking statements/a.lean" || fail "the filter keeps everything"
echo "backlog log filter: all checks passed"
