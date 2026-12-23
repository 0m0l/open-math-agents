#!/usr/bin/env bash
# .github/site-larger-first on main (tools/site_batch.sh small_hold, tools/batch_lib.sh gap_wait_for): with the line "1", a
# landing of fewer than 8 files leaves the first 75 s after the push gap to a larger one, 600 s a landing at most; a
# landing of 8 files, no file, or anything else in it: as before. The push gap itself is never shorter. The lines are
# taken from the script itself. No network.
# Run: bash tests/test_site_larger_first.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
WS=$T/ws; BC=$T/bc; mkdir -p "$BC"; git init -q -b main "$WS"; REPO=o/r
source "$here/tools/batch_lib.sh"; G=(git -C "$WS")
code=$(sed -n '/^SMALL_FILES=8 SMALL_WAIT=75 SMALL_MAX=600$/,/^}$/p' "$here/tools/site_batch.sh")
[[ $code == *'small_hold() {'* ]] || { echo "FAIL: small_hold was not found in tools/site_batch.sh" >&2; exit 1; }
eval "$code"; export BATCH_PUSH_GAP=150 BATCH_STARVED_GAP=0; merger_group() { :; }
put() {  # <content, - for no file> <s ago>: main with that file, then a lane's landing that long ago
  mkdir -p "$WS/.github"; rm -f "$WS/.github/site-larger-first"
  [[ $1 == - ]] || printf -- "$1" > "$WS/.github/site-larger-first"
  "${G[@]}" add -A; "${G[@]}" commit -q --allow-empty -m "set"
  GIT_COMMITTER_DATE="$(( $(date +%s) - $2 )) +0000" "${G[@]}" commit -q --allow-empty -m "[site] 3 files (claim c1)"
}
near() { local w; w=$(small_hold main); (( w <= $1 && w >= $1 - 5 )) || fail "$2: waits $w s more, want $1"; }
is0() { local w; w=$(small_hold main); [[ $w == 0 ]] || fail "$1: waits $w s, want 0"; }
Q=("4 9 11"); small_t0=0
put '1\n' 150; near 75 "the gap just over, 3 files"
[[ $(gap_wait_for main) == 0 ]] || fail "the gap itself: changed"
put '1\n' 200; near 25 "50 s after the gap"
put '1\n' 226; is0 "75 s after the gap"
put '1\n' 0; near 225 "right after a landing"; w=$(gap_wait_for main); (( w >= 145 && w <= 150 )) || fail "the gap right after a landing: $w"
put '1\n' 150; Q=("1 2 3 4 5 6 7"); near 75 "7 files"; Q=("1 2 3 4 5 6 7 8"); is0 "8 files"; Q=("5" "1 2 3 4 5 6 7 8"); near 75 "the queue's head alone counts"
Q=("4"); small_t0=$(( $(date +%s) - 590 )); near 75 "waiting for 590 s"; small_t0=$(( $(date +%s) - 601 )); is0 "waiting for 601 s"; small_t0=0
for v in - '' '1' '0\n' '2\n' '1 \n' '1\n\n' 'off\n'; do put "$v" 150; is0 "[$v]"; done
rm -f "$WS/.github/site-larger-first"; ln -s 1 "$WS/.github/site-larger-first"; "${G[@]}" add -A; "${G[@]}" commit -qm link; is0 "a link"
put '1\n' 150; BATCH_PUSH_GAP=0; is0 "no push gap"; BATCH_PUSH_GAP=150
for v in x -5 99999 ''; do w=$(gap_wait_for main "$v"); [[ $w == 0 ]] || fail "gap_wait_for main [$v]: $w"; done
(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "site larger first: all checks passed"
