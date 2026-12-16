#!/usr/bin/env bash
# verdict_one.sh recent_runner_main / lint_live_retry (13 Dec): lint on the runner's recently read main instead of a
# fetch of main per review; a lint failure there is checked on live main, and an unreadable live main gives no verdict
# (exit 1, file turn kept), never a rejection.
set -u
cd "$(dirname "$0")/.."
TOP=$PWD; fail=0
ok() { echo "ok: $*"; }; bad() { echo "FAIL: $*"; fail=1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
WS=$T/ws; mkdir -p "$WS/base"; git -C "$WS/base" init -q -b main
mkdir -p "$WS/base/statements" "$WS/base/reductions" "$WS/base/data" "$WS/base/proofs"
echo s1 > "$WS/base/statements/A.lean"; echo r > "$WS/base/reductions/R.lean"; mkdir -p "$WS/base/content/proposals"; echo prop > "$WS/base/content/proposals/A.json"; echo '{}' > "$WS/base/data/catalog.json"; echo p > "$WS/base/proofs/A.lean"
git -C "$WS/base" add -A && git -C "$WS/base" commit -qm main
SHA=$(git -C "$WS/base" rev-parse HEAD); : > "$WS/base.lock"
W=$T/work_1; mkdir -p "$W/base/statements" "$W/base/data"; echo stale > "$W/base/statements/OLD.lean"
eval "$(sed -n '/^recent_runner_main() {/,/^}/p;/^lint_live_retry() {/,/^}/p;/^main_lacks_proposals() {/,/^}/p;/^lint_keep_turn() {/,/^}/p' tools/verdict_one.sh)"
tick() { TICKS+=" $1"; }
run() {  # $1 stamp age (s) or '' for none, $2 sha in the stamp; prints rc and the main read
  ( cd "$W"; export GITHUB_WORKSPACE=$WS; WRITER_ADMISSION=${WA:-}
    rm -f "$WS/base_refreshed_at"; [[ -z $1 ]] || printf '%s %s\n' $(( $(date -u +%s) - $1 )) "$2" > "$WS/base_refreshed_at"
    recent_runner_main; rc=$?; echo "$rc ${RECENT_MAIN:-none} ${RECENT_MISS:-}" )
}
[[ $(run 10 "$SHA") == "0 $SHA "* ]] && ok "fresh stamp: runner main used" || bad "fresh: $(run 10 "$SHA")"
[[ $(run 250 "$SHA") == "0 $SHA "* ]] && ok "250 s old: still used (window 300 s)" || bad "250 s"
[[ $(run 400 "$SHA") == "1 none stale" ]] && ok "stale stamp (400 s): not used" || bad "stale stamp used"
[[ $(run 10 0123456789012345678901234567890123456789) == "1 none headmoved" ]] && ok "stamp of another HEAD: not used" || bad "sha mismatch used"
[[ $(run '' "$SHA") == "1 none nostamp" ]] && ok "no stamp: not used" || bad "no stamp used"
[[ $(WA=use run 10 "$SHA") == "1 "* ]] && ok "durable-writer admission: not used" || bad "writer admission used"
[[ $(MERGER_LOCAL_MAIN=0 run 10 "$SHA") == "1 "* ]] && ok "env off" || bad "env off ignored"
mkdir -p "$WS/base/.github"; echo off > "$WS/base/.github/merger-local-main"
[[ $(run 10 "$SHA") == "1 "* ]] && ok "switch off" || bad "switch off ignored"; rm -f "$WS/base/.github/merger-local-main"
# local_lint_main: a refresh holding base.lock exclusively is exit 2 (lintmiss_lockbusy), not a failed transfer
eval "$(sed -n '/^local_lint_main() (/,/^)/p' tools/verdict_one.sh)"
( exec 8>> "$WS/base.lock"; flock -x 8; cd "$W"; GITHUB_WORKSPACE=$WS local_lint_main "$SHA"; echo "rc=$?" ) > "$T/lb" 2>&1
grep -q 'rc=2' "$T/lb" && grep -q 'elif (( lrc == 2 )); then tick lintmiss_lockbusy' tools/verdict_one.sh &&
  ok "busy base.lock: lintmiss_lockbusy" || bad "lock busy: $(cat "$T/lb")"
# lint_live_retry
out=$(cd "$W"; lint_main_live=1; lint_base_ready=1; lint_live_retry; echo "rc=$?")
[[ $out == *rc=1 ]] && ok "lint failure on live main: rejected, no second try" || bad "retry on live: $out"
mkdir -p "$W/base"; git -C "$W/base" init -q 2>/dev/null; git -C "$W/base" remote add origin "$T/nowhere" 2>/dev/null
mkdir -p "$T/turns"
( cd "$W"; FPATH=statements/A.lean PR=12 OMA_WRITER_TURN=$T/turns/t1; lint_main_live=1; lint_base_ready=0  # live fetch whose checkout failed
  trusted_lint() { echo LINTED; return 0; }; lint_live_retry; echo "rc=$?" ) > "$T/o" 2>&1; rc=$?
[[ $rc == 1 ]] && ! grep -q 'rc=' "$T/o" && grep -q 'GitHub read failed or timed out' "$T/o" &&
  ok "tree not live + live main unreadable: exit 1, counted by the back-off" || bad "unreadable live: rc $rc $(cat "$T/o")"
[[ $(cat "$T/turns/t1" 2>/dev/null) == $'12\tstatements/A.lean' ]] && ok "file turn kept" || bad "file turn not saved"
git -C "$W/base" remote set-url origin "file://$WS/base"
echo mine > "$W/base/statements/A.lean"; rm -rf "$W/base/content"
( cd "$W"; FPATH=statements/A.lean PR=12; lint_main_live=0; lint_base_ready=1
  trusted_lint() { echo "LINTED $(cat base/statements/A.lean) $(cat base/reductions/R.lean) $(cat base/content/proposals/A.json)"; return 0; }
  lint_live_retry; echo "rc=$? live=$lint_main_live" ) > "$T/o" 2>&1
grep -q 'LINTED mine r prop' "$T/o" && grep -q 'rc=0 live=1' "$T/o" && ok "lint again on live main, proposals checked out, the checked file kept" || bad "live relint: $(cat "$T/o")"
# a good fetch whose checkout fails locally (leftover index.lock): exit 1 without the GitHub string
touch "$W/base/.git/index.lock"
( cd "$W"; FPATH=statements/A.lean PR=12; lint_main_live=0; lint_base_ready=1; trusted_lint() { echo LINTED; }
  lint_live_retry; echo "rc=$?" ) > "$T/o" 2>&1; rc=$?
rm -f "$W/base/.git/index.lock"
[[ $rc == 1 ]] && grep -q 'checkout or the file restore failed' "$T/o" && ! grep -q 'GitHub read failed' "$T/o" &&
  ok "local checkout failure: exit 1, not counted as GitHub's" || bad "local checkout failure: rc $rc $(cat "$T/o")"
# the keep-copy failing still keeps the turn
mkdir -p "$W/base/statements"; echo x > "$W/base/statements/K.lean"; chmod 000 "$W/base/statements/K.lean"
( cd "$W"; FPATH=statements/K.lean PR=13 OMA_WRITER_TURN=$T/turns/t2; lint_main_live=0; lint_base_ready=1; lint_live_retry ) > "$T/o" 2>&1; rc=$?
chmod 644 "$W/base/statements/K.lean"
if [[ $(id -u) == 0 ]]; then ok "keep-copy failure (skipped as root)"
else [[ $rc == 1 && $(cat "$T/turns/t2" 2>/dev/null) == $'13\tstatements/K.lean' ]] && ok "keep-copy failure: exit 1, turn kept" || bad "keep-copy failure: rc $rc"; fi
# main_lacks_proposals: absent only when the trees say so
L=$T/lp; git init -q -b main "$L/src"; mkdir -p "$L/src/content/other"; echo 1 > "$L/src/content/other/f"; git -C "$L/src" add -A; git -C "$L/src" commit -qm a
mkdir -p "$L/w"; git -C "$L/w" init -q 2>/dev/null; mkdir -p "$L/w/base"; git -C "$L/w/base" init -q; git -C "$L/w/base" fetch -q "file://$L/src" main
c=$(git -C "$L/w/base" rev-parse FETCH_HEAD)
( cd "$L/w"; main_lacks_proposals "$c" ) && ok "no proposals dir: absent" || bad "absent not seen"
mkdir -p "$L/src/content/proposals"; echo p > "$L/src/content/proposals/x"; git -C "$L/src" add -A; git -C "$L/src" commit -qm b
git -C "$L/w/base" fetch -q "file://$L/src" main; c=$(git -C "$L/w/base" rev-parse FETCH_HEAD)
( cd "$L/w"; ! main_lacks_proposals "$c" ) && ok "proposals present: not absent" || bad "present read as absent"
( cd "$L/w"; ! main_lacks_proposals 0123456789012345678901234567890123456789 ) && ok "unreadable tree: unknown, not absent" || bad "unreadable read as absent"
# wiring: rejection needs a live, complete tree; the recent runner main is never live; the dispatcher stamps main
grep -q 'elif ! trusted_lint && ! lint_live_retry; then' tools/verdict_one.sh &&
  grep -q 'lint_main=""; lint_main_live=0; lint_live_main=1' tools/verdict_one.sh &&
  grep -q '(( lint_base_ready && lint_props && lint_live_main )) && lint_main_live=1' tools/verdict_one.sh &&
  grep -q 'if recent_runner_main; then' tools/verdict_one.sh && grep -q 'tick "lintmiss_${RECENT_MISS:-unknown}"' tools/verdict_one.sh &&
  grep -q '&& ${lint_main_live:-0} == 1 && -z ${WRITER_ADMISSION:-} && ${MERGER_EARLY_ON_MAIN:-1} == 1 ]]' tools/verdict_one.sh &&
  grep -q 'lint_main=$RECENT_MAIN; lint_live_main=0; tick lintrecent' tools/verdict_one.sh &&
  grep -q 'timeout -k 5 "${LINT_MAIN_FETCH_TIMEOUT:-60}" git -C base fetch' tools/verdict_one.sh &&
  ok "reject and early on-main only on a complete live tree, recent main wired before the bounded fetch" || bad "lint call site"
grep -A1 'elif ! trusted_lint && ! lint_live_retry; then' tools/verdict_one.sh | grep -q 'VERDICT=rejected' &&
  grep -q 'elif (( ! (lint_base_ready && lint_props) )) && ! lint_live_retry; then' tools/verdict_one.sh &&
  grep -q 'lint_base_ready=0; lint_props=0; lint_main=""' tools/verdict_one.sh &&
  grep -q 'lint_main_live=1; lint_base_ready=1; lint_props=1' tools/verdict_one.sh &&
  ok "a pass with no main read at all goes through the live re-check" || bad "no-main pass not re-checked"
grep -q 'mv -f "$ROOT/base_refreshed_at.tmp" "$ROOT/base_refreshed_at"' tools/merger_loop.sh &&
  grep -q 'printf .%s %s\\n. "$read_at" "$BASE_REV" > "$ROOT/base_refreshed_at.tmp"' tools/merger_loop.sh &&
  grep -q '^  read_at=$(date -u +%s)$' tools/merger_loop.sh &&
  grep -q 'frc=2; rm -f "$ROOT/base_refreshed_at"' tools/merger_loop.sh && ok "refresh stamp written / dropped" || bad "refresh stamp"
(( fail == 0 )) && echo "verdict lint local main: all checks passed"
exit $fail
