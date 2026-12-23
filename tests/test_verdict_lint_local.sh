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
eval "$(sed -n '/^recent_runner_main() {/,/^}/p;/^lint_live_retry() {/,/^}/p;/^main_lacks_proposals() {/,/^}/p;/^main_lacks_physics() {/,/^}/p;/^lint_keep_turn() {/,/^}/p' tools/verdict_one.sh)"
tick() { TICKS+=" $1"; }
run() {  # $1 stamp age (s) or '' for none, $2 sha in the stamp; prints rc and the main read
  ( cd "$W"; export GITHUB_WORKSPACE=$WS; WRITER_ADMISSION=${WA:-}
    rm -f "$WS/base_refreshed_at"; [[ -z $1 ]] || printf '%s %s\n' $(( $(date -u +%s) - $1 )) "$2" > "$WS/base_refreshed_at"
    recent_runner_main; rc=$?; echo "$rc ${RECENT_MAIN:-none} ${RECENT_MISS:-}" )
}
[[ $(run 10 "$SHA") == "0 $SHA "* ]] && ok "fresh stamp: runner main used" || bad "fresh: $(run 10 "$SHA")"
[[ $(run 250 "$SHA") == "0 $SHA "* ]] && ok "250 s old: still used (window 300 s)" || bad "250 s"
[[ $(run 400 "$SHA") == "1 none stale" ]] && ok "stale stamp (400 s): not used" || bad "stale stamp used"
[[ $(MODE=new run 400 "$SHA") == "0 $SHA "* && $(MODE=new run 850 "$SHA") == "0 $SHA "* && $(MODE=new run 950 "$SHA") == "1 none stale" ]] &&
  ok "a new file: window 900 s (a failed refresh is retried after 300 s)" || bad "new file window"
[[ $(MODE=replace run 250 "$SHA") == "0 $SHA "* && $(MODE=replace run 400 "$SHA") == "1 none stale" ]] &&
  ok "a replacement: window still 300 s" || bad "replacement window"
[[ $(MERGER_LOCAL_MAIN_AGE=300 MODE=new run 400 "$SHA") == "1 none stale" ]] && ok "MERGER_LOCAL_MAIN_AGE wins" || bad "age override"
[[ $(run 10 0123456789012345678901234567890123456789) == "1 none headmoved" ]] && ok "stamp of another HEAD: not used" || bad "sha mismatch used"
[[ $(run '' "$SHA") == "1 none nostamp" ]] && ok "no stamp: not used" || bad "no stamp used"
[[ $(WA=use run 10 "$SHA") == "1 "* ]] && ok "durable-writer admission: not used" || bad "writer admission used"
[[ $(MERGER_LOCAL_MAIN=0 run 10 "$SHA") == "1 "* ]] && ok "env off" || bad "env off ignored"
mkdir -p "$WS/base/.github"; echo off > "$WS/base/.github/merger-local-main"
[[ $(run 10 "$SHA") == "1 "* ]] && ok "switch off" || bad "switch off ignored"; rm -f "$WS/base/.github/merger-local-main"
# local_lint_main: a refresh holding base.lock exclusively is exit 2 (lintmiss_lockbusy), not a failed transfer
eval "$(sed -n '/^local_copy_seconds() {/,/^}/p;/^local_lint_main() (/,/^)/p' tools/verdict_one.sh)"
( exec 8>> "$WS/base.lock"; flock -x 8; cd "$W"; MERGER_LOCAL_LOCK_WAIT=0 GITHUB_WORKSPACE=$WS local_lint_main "$SHA"; echo "rc=$?" ) > "$T/lb" 2>&1
grep -q 'rc=2' "$T/lb" && grep -q 'elif (( lrc == 2 )); then tick lintmiss_lockbusy' tools/verdict_one.sh &&
  ok "busy base.lock: lintmiss_lockbusy" || bad "lock busy: $(cat "$T/lb")"
# lint_live_retry
eval "$(sed -n '/^live_main_api() {/,/^}/p;/^local_lint_try() {/,/^}/p' tools/verdict_one.sh)"
out=$(cd "$W"; lint_main_live=1; lint_base_ready=1; lint_live_retry; echo "rc=$?")
[[ $out == *rc=1 ]] && ok "lint failure on live main: rejected, no second try" || bad "retry on live: $out"
mkdir -p "$W/base"; git -C "$W/base" init -q 2>/dev/null; git -C "$W/base" remote add origin "$T/nowhere" 2>/dev/null
export LINT_LIVE_PAUSE=0
( cd "$W"; FPATH=statements/none.lean PR=12; lint_main_live=0; lint_base_ready=1; : > "$T/asked"
  timeout() { echo x >> "$T/asked"; return 128; }; lint_live_retry ) > "$T/o" 2>&1; rc=$?
[[ $rc == 1 && $(grep -c x "$T/asked") == 4 ]] && ok "a refused read of live main is asked four times" || bad "asked $(grep -c x "$T/asked") times, rc $rc"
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
# the live main the API names, on the dispatcher's disk meanwhile: copied from there, GitHub's Git is not asked
echo s2 > "$WS/base/reductions/R.lean"; git -C "$WS/base" commit -qam main2; SHA2=$(git -C "$WS/base" rev-parse HEAD)
git -C "$W/base" fetch -q --depth 1 "file://$WS/base" "$SHA" 2>/dev/null; git -C "$W/base" update-ref HEAD "$SHA"
mkdir -p "$WS/base/.github" "$W/base/tools"; echo on > "$WS/base/.github/merger-api-refs"
echo 'import os; print(os.environ["LIVE"] + "\trefs/heads/main")' > "$W/base/tools/verify_writer_head.py"
livelocal() {  # $1 the main the API names; prints what was linted and whether origin was asked
  ( cd "$W"; export GITHUB_WORKSPACE=$WS LIVE=$1; FPATH=statements/A.lean PR=12 TICKS=""; lint_main_live=0; lint_base_ready=1; : > "$T/asked"
    timeout() { [[ " $* " != *" origin main "* ]] || { echo x >> "$T/asked"; return 128; }; command timeout "$@"; }
    trusted_lint() { echo "LINTED $(cat base/statements/A.lean) $(cat base/reductions/R.lean)"; return 0; }
    lint_live_retry; echo "rc=$? live=$lint_main_live main=$lint_main review=$review_live_main$TICKS" ) 2>&1
}
out=$(livelocal "$SHA2")
[[ $out == *"LINTED mine s2"* && $out == *"rc=0 live=1 main=$SHA2 review=$SHA2 lintlive lintlivelocal"* && ! -s $T/asked ]] &&
  ok "live main on the runner's disk: linted there, no fetch" || bad "live local: $out"
out=$(livelocal 0123456789012345678901234567890123456789)
[[ $out == *"GitHub read failed or timed out"* && $out != *LINTED* && $(grep -c x "$T/asked") == 4 ]] &&
  ok "the API names a main that is not here: GitHub is asked as before, never the older local main" || bad "live not local: $out"
rm -rf "$WS/base/.github" "$W/base/tools"
# A busy dispatcher and four origin refusals must not trigger four API reads and lock waits.
refusals() (
  cd "$W"; FPATH=statements/none.lean PR=12 lint_main_live=0 lint_base_ready=1
  LINT_LIVE_FETCH_TIMEOUT=$1 MERGER_LOCAL_LOCK_WAIT=10
  : > "$T/retry"
  live_main_api() { echo api >> "$T/retry"; echo 0123456789012345678901234567890123456789; }
  local_lint_main() { echo lock >> "$T/retry"; return 2; }
  timeout() { echo fetch >> "$T/retry"; return 128; }
  lint_live_retry
)
refusals 120 > "$T/o" 2>&1; rc=$?
[[ $rc == 1 && $(cat "$T/retry") == $'api\nlock\nfetch\nfetch\nfetch\nfetch' ]] &&
  ok "only one local attempt across live fetch retries" || bad "repeated local attempt: $(cat "$T/retry")"
refusals 8 > "$T/o" 2>&1; rc=$?
[[ $rc == 1 && $(cat "$T/retry") == fetch ]] &&
  ok "skip the API when the fetch timeout is short" || bad "short timeout: $(cat "$T/retry")"
refusals 15 > "$T/o" 2>&1; rc=$?
[[ $rc == 1 && $(cat "$T/retry") == $'api\nfetch\nfetch\nfetch\nfetch' ]] &&
  ok "skip the lock wait when the copy cannot fit" || bad "short copy timeout: $(cat "$T/retry")"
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
# main_lacks_physics: the same rule for content/physics/problems (Lean-contract physics problems are extra problems)
( cd "$L/w"; main_lacks_physics "$c" ) && ok "no physics dir: absent" || bad "physics absent not seen"
mkdir -p "$L/src/content/physics/other"; echo q > "$L/src/content/physics/other/y"; git -C "$L/src" add -A; git -C "$L/src" commit -qm c
git -C "$L/w/base" fetch -q "file://$L/src" main; c=$(git -C "$L/w/base" rev-parse FETCH_HEAD)
( cd "$L/w"; main_lacks_physics "$c" ) && ok "physics without problems: absent" || bad "physics/problems absent not seen"
mkdir -p "$L/src/content/physics/problems"; echo '{}' > "$L/src/content/physics/problems/z.json"; git -C "$L/src" add -A; git -C "$L/src" commit -qm d
git -C "$L/w/base" fetch -q "file://$L/src" main; c=$(git -C "$L/w/base" rev-parse FETCH_HEAD)
( cd "$L/w"; ! main_lacks_physics "$c" ) && ok "physics problems present: not absent" || bad "physics present read as absent"
( cd "$L/w"; ! main_lacks_physics 0123456789012345678901234567890123456789 ) && ok "physics: unreadable tree: unknown, not absent" || bad "physics unreadable read as absent"
# wiring: rejection needs a live, complete tree; the recent runner main is never live; the dispatcher stamps main
grep -q 'elif ! trusted_lint && ! lint_live_retry; then' tools/verdict_one.sh &&
  grep -q 'lint_main=""; lint_main_live=0; lint_live_main=1' tools/verdict_one.sh &&
  grep -q '(( lint_base_ready && lint_props && lint_live_main )) && lint_main_live=1' tools/verdict_one.sh &&
  grep -q 'lrc=0; recent_main_copy || lrc=$?' tools/verdict_one.sh && grep -q 'tick "lintmiss_${RECENT_MISS:-unknown}"' tools/verdict_one.sh &&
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
# 16 Dec: the dispatcher's gc dropped the main a slot was copied with, so the local copy sent all of main and timed
# out. Recent mains are kept as refs/oma/recent-main/<epoch>; a slot whose main base no longer has is skipped at once.
R=$T/keep; mkdir -p "$R/base/statements" "$R/slot"; git -C "$R/base" init -q -b main
gcrun() {  # the refresh's prune + gc, extracted from merger_loop.sh
  ( ROOT=$R; eval "$(sed -n '/^      cutoff=\$(( \$(date -u +%s) - \${MERGER_RECENT_MAIN_KEEP/,/^      timeout 120 git -C "\$ROOT\/base" gc -q --prune=now/p' tools/merger_loop.sh)" )
}
keepref() {  # the refresh's own ref write after a good reset, extracted from merger_loop.sh
  ( set -o pipefail; ROOT=$R frc=0; eval "$(sed -n '/^      if (( frc == 0 )) && kept=\$(git -C "\$ROOT\/base" rev-parse/,/^      fi$/p' tools/merger_loop.sh)" )
}
nrefs() { git -C "$R/base" for-each-ref refs/oma/recent-main/ | wc -l; }
oldref() { git -C "$R/base" update-ref "refs/oma/recent-main/$(( $(date -u +%s) - $1 ))-${2:0:12}" "$2"; }
for i in $(seq 1 30); do echo "$i $RANDOM$RANDOM" > "$R/base/statements/B$i.lean"; done
echo m1 > "$R/base/statements/A.lean"; git -C "$R/base" add -A; git -C "$R/base" commit -qm m1
M1=$(git -C "$R/base" rev-parse HEAD); : > "$R/base.lock"
mkdir -p "$R/slot/base"; cp -a "$R/base/.git" "$R/slot/base/.git"
keepref; sleep 1; keepref
[[ $(nrefs) == 1 ]] && ok "refresh on an unchanged main: one ref per distinct main" || bad "refs per main: $(nrefs)"
[[ ! -s $R/merger_out.txt ]] && ok "good ref writes log nothing (pipefail)" || bad "false log: $(cat "$R/merger_out.txt")"
# main moves on as an orphan (a shallow refetch keeps no parent): only the kept ref holds m1
git -C "$R/base" checkout -q --orphan next && git -C "$R/base" commit -qm m2 && M2=$(git -C "$R/base" rev-parse HEAD)
git -C "$R/base" branch -qD main; keepref; gcrun
[[ ! -s $R/merger_out.txt ]] && ok "moved main: ref written, no log line" || bad "false log on move: $(cat "$R/merger_out.txt")"
git -C "$R/base" cat-file -e "$M1^{commit}" 2>/dev/null && ok "recent main kept through gc" || bad "kept ref pruned"
( cd "$R/slot"; GITHUB_WORKSPACE=$R local_lint_main "$M1"; echo "rc=$?" ) > "$T/k0" 2>&1
grep -q 'rc=6' "$T/k0" && ok "dispatcher moved past the commit: exit 6 (lintmiss_basemoved), not a failed copy" || bad "moved: $(cat "$T/k0")"
git -C "$R/slot/base" checkout -q --detach HEAD   # a detached slot HEAD: only the found commit is offered
( cd "$R/slot"; GITHUB_WORKSPACE=$R local_lint_main "$M2"; echo "rc=$?" ) > "$T/k1" 2>&1
grep -q 'rc=0' "$T/k1" && git -C "$R/slot/base" cat-file -e "$M2^{commit}" && ok "slot main kept: local copy works" || bad "kept: $(cat "$T/k1")"
grep -q -- '--negotiation-tip="$have" "file://$root/base"' tools/verdict_one.sh && ok "copy offers only the commit found" || bad "negotiation tip"
# 22 Dec: a review waits up to 10 s for a refresh to let go of base.lock, once
held() {  # $1 seconds the refresh keeps the lock, $2 the wait allowed ('' for the default); prints the exit code
  ( exec 8>> "$R/base.lock"; flock -x 8; : > "$T/held"; sleep "$1" ) & while [[ ! -e $T/held ]]; do sleep 0.05; done
  ( cd "$R/slot"; [[ -z $2 ]] || MERGER_LOCAL_LOCK_WAIT=$2; GITHUB_WORKSPACE=$R local_lint_main "$M2" ) > /dev/null 2>&1; echo $?; rm -f "$T/held"; wait
}
[[ $(held 1 '') == 0 ]] && ok "base.lock freed after 1 s: the copy waits and works" || bad "lock wait: $(held 1 '')"
[[ $(held 2 1) == 2 && $(held 1 0) == 2 ]] && ok "base.lock held past the wait: exit 2, as before" || bad "lock kept"
# The refresh that holds the lock moves main and writes its new stamp just after: the review then takes that main
eval "$(sed -n '/^recent_main_copy() {/,/^}/p' tools/verdict_one.sh)"
grep -q 'llrc=0; local_lint_try "$candidate"' tools/verdict_one.sh && grep -q 'lrc=0; recent_main_copy || lrc=' tools/verdict_one.sh && ok "callers" || bad "callers"
moving() {  # $1 seconds the refresh keeps the lock; prints the code and whether the review has the new main
  local n last V=$T/mv m; rm -rf "$V"; mkdir -p "$V/slot"; git init -q -b main "$V/base"; m="git -C $V/base -c user.name=n -c user.email=e"
  for n in 1 2 3; do echo $n > "$V/base/f"; $m add f; $m commit -qm $n; done; git clone -q --depth 1 "file://$V/base" "$V/slot/base"
  for n in 4 5; do echo $n > "$V/base/f"; $m commit -qam $n; done; last=$($m rev-parse HEAD); $m reset -q --hard HEAD^
  : > "$V/base.lock"; echo "$(date +%s) $($m rev-parse HEAD)" > "$V/base_refreshed_at"; rm -f "$T/held"
  ( ( flock -x 8; : > "$T/held"; sleep "$1"; git -C "$V/base" reset -q --hard "$last" ) 8>> "$V/base.lock"
    sleep 0.3; echo "$(date +%s) $last" > "$V/base_refreshed_at" ) & while [[ ! -e $T/held ]]; do sleep 0.05; done
  ( cd "$V/slot"; export GITHUB_WORKSPACE=$V; MODE=new WRITER_ADMISSION="" local_lint_failed=""; unset MERGER_LOCAL_LOCK_WAIT; rc=0
    recent_main_copy || rc=$?; [[ $RECENT_MAIN == "$last" ]] && echo "$rc new" || echo "$rc old" ); wait
}
mv1=$(moving 1); [[ $mv1 == "0 new" ]] && ok "main moved while the review waited: it takes the new main" || bad "moved main: $mv1"
( local_lint_main() { sleep 2; return 2; }; local_lint_try x || :; [[ $MERGER_LOCAL_LOCK_WAIT == 0 ]] ) &&
  ( unset MERGER_LOCAL_LOCK_WAIT; local_lint_main() { return 6; }; rc=0; local_lint_try x || rc=$?; [[ $rc == 6 && -z ${MERGER_LOCAL_LOCK_WAIT:-} ]] ) &&
  ok "one wait per review, and none counted when the lock was free" || bad "second wait"
# 22 Dec: the copy's limit. .github/merger-local-copy "use N <expiry>" sets it (6-40 s); anything else keeps 6 s
limit() {  # $1 the file's text ('' for none); prints the limit local_lint_main gives its copy
  mkdir -p "$R/base/.github"; rm -f "$R/base/.github/merger-local-copy"
  [[ -z $1 ]] || printf '%s\n' "$1" > "$R/base/.github/merger-local-copy"
  ( cd "$R/slot"; timeout() { echo "$3" > "$T/limit"; command timeout "$@"; }
    GITHUB_WORKSPACE=$R local_lint_main "$M2" ) > /dev/null 2>&1; echo "$? $(cat "$T/limit")"; rm -f "$T/limit"
}
soon=$(( $(date -u +%s) + 3600 )); past=$(( $(date -u +%s) - 60 ))
[[ $(limit '') == "0 6" ]] && ok "no control file: 6 s as before" || bad "no file: $(limit '')"
[[ $(limit "use 20 $soon") == "0 20" ]] && ok "use 20: the copy may take 20 s" || bad "use 20: $(limit "use 20 $soon")"
wrong=""
for c in "use 20 $past" "use 5 $soon" "use 41 $soon" "use 020 $soon" "use 20" "use 20 $soon x" "20 $soon" "off 20 $soon" "use x $soon" "use 20 soon"; do
  [[ $(limit "$c") == "0 6" ]] || wrong+=" [$c]"
done
[[ -z $wrong ]] && ok "expired, out of range or malformed: 6 s" || bad "read as valid:$wrong"
rm -rf "$R/base/.github"
# 50 min later m1's ref ages out and gc drops m1 (the 3 newest refs always stay)
for r in $(git -C "$R/base" for-each-ref --format='%(refname)' refs/oma/recent-main/); do git -C "$R/base" update-ref -d "$r"; done
oldref 3000 "$M1"; oldref 2990 "$M2"; oldref 2980 "$M2"; oldref 2970 "$M2"; gcrun   # 2nd-4th newest: same main
! git -C "$R/base" cat-file -e "$M1^{commit}" 2>/dev/null && [[ $(nrefs) == 3 ]] && ok "refs older than 45 min pruned, the 3 newest kept" || bad "prune: $(nrefs) refs left"
rm -rf "$R/slot"; mkdir -p "$R/slot/base"; git -C "$R/slot/base" init -q; git -C "$R/slot/base" commit -q --allow-empty -m other
( cd "$R/slot"; GITHUB_WORKSPACE=$R local_lint_main "$M2"; echo "rc=$?" ) > "$T/k2" 2>&1
grep -q 'rc=4' "$T/k2" && ! git -C "$R/slot/base" cat-file -e "$M2^{commit}" 2>/dev/null && ok "slot main gone from base: skipped (lintmiss_oldhead)" || bad "oldhead: $(cat "$T/k2")"
git -C "$R/base" checkout -q --orphan m3 && git -C "$R/base" commit -qm m3 && M3=$(git -C "$R/base" rev-parse HEAD)
git -C "$R/slot/base" fetch -q "file://$R/base" "$M2" && git -C "$R/slot/base" update-ref refs/oma/review/main "$M2"
( cd "$R/slot"; GITHUB_WORKSPACE=$R local_lint_main "$M3"; echo "rc=$?" ) > "$T/k3" 2>&1
grep -q 'rc=0' "$T/k3" && ok "slot HEAD gone but refs/oma/review/main kept: copy used" || bad "review main: $(cat "$T/k3")"
grep -q 'elif (( lrc == 4 )); then tick lintmiss_oldhead' tools/verdict_one.sh &&
  grep -q 'elif (( lrc == 6 )); then tick lintmiss_basemoved' tools/verdict_one.sh &&
  grep -q 'return "$local_lint_rc"   # same commit: same reason' tools/verdict_one.sh &&
  grep -q 'elif (( llrc != 2 && llrc != 6 )); then local_lint_failed=$candidate local_lint_rc=$llrc' tools/verdict_one.sh &&
  ok "caller: same commit not copied twice, real reason kept, moved base not a failure" || bad "caller wiring"
(( fail == 0 )) && echo "verdict lint local main: all checks passed"
exit $fail
