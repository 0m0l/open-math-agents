#!/usr/bin/env bash
# The dispatcher's GitHub back-off (tools/merger_backoff.sh): what is recorded, when the cap halves and pauses,
# how it recovers, the switch, and that merger_loop.sh calls it where admissions happen.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); export ROOT
trap 'rm -rf "$ROOT"' EXIT
mkdir -p "$ROOT/base/.github"
# Exercise the defaults even in a shell with merger settings exported.
unset MERGER_GIT_BACKOFF GH_FF_QUIET GH_FF_PAUSE GH_FF_SINCE GH_FF_UNTIL
unset GH_BACKOFF_CAP GH_BACKOFF_UNTIL GH_BACKOFF_PAUSE GH_BACKOFF_LAST GH_BACKOFF_SINCE
source "$repo/tools/merger_backoff.sh"
now=$(date -u +%s); control="$ROOT/base/.github/merger-github-backoff"
fail() { echo "FAIL: $*" >&2; exit 1; }

# Off without the switch, with a malformed or expired one: nothing recorded, no cap.
printf 'gh: HTTP 503\n' > "$ROOT/log.txt"
github_backoff_record 1 "$ROOT/log.txt"; [[ ! -e $ROOT/gh-health.tsv ]] || fail "recorded without the switch"
for config in "use" "use 12" "other $(( now + 600 ))" "use $(( now + 600 )) extra" "use $(( now - 1 ))" "use $now"; do
  echo "$config" > "$control"
  github_backoff_on "$now" && fail "switch '$config' is on"
done
echo "use $(( now + 3600 ))" > "$control"; github_backoff_on "$now" || fail "valid switch is off"

# Recording: a GitHub server error is F, exit 0 is S, any other failure is not counted.
for msg in 'gh: HTTP 503' 'gh: The request could not be processed because too many files changed (HTTP 422)' \
           'gh: haproxy queue timeout' 'GitHub read failed or timed out: repos/x/pulls/1' 'heavy server load (HTTP 429)'; do
  printf '%s\n' "$msg" > "$ROOT/log.txt"; github_backoff_record 1 "$ROOT/log.txt"
done
github_backoff_record 0 "$ROOT/log.txt"
printf 'lint: unknown id\n' > "$ROOT/log.txt"; github_backoff_record 1 "$ROOT/log.txt"
[[ $(grep -c ' F$' "$ROOT/gh-health.tsv") == 5 && $(grep -c ' S$' "$ROOT/gh-health.tsv") == 1 ]] || fail "recording: $(cat "$ROOT/gh-health.tsv")"

# Seven fresh failures are too few. Neither a stale nor a future failure may be the eighth.
for _ in {1..7}; do echo "$now F"; done > "$ROOT/gh-health.tsv"
GH_BACKOFF_LAST=0; github_backoff_update "$now" 54
(( GH_BACKOFF_CAP == 0 && GH_BACKOFF_UNTIL == 0 )) || fail "acted on 7 outcomes"
printf '%s F\n' "$(( now - 181 ))" "$(( now + 1 ))" >> "$ROOT/gh-health.tsv"
GH_BACKOFF_LAST=0; github_backoff_update "$now" 54
(( GH_BACKOFF_CAP == 0 && GH_BACKOFF_UNTIL == 0 )) || fail "counted an out-of-window outcome"

# At the edge of the three-minute window, 3/8 holds and 4/8 halves the cap.
for m in F F F S S S S S; do echo "$(( now - 180 )) $m"; done > "$ROOT/gh-health.tsv"
GH_BACKOFF_LAST=0; github_backoff_update "$now" 54
(( GH_BACKOFF_CAP == 0 && GH_BACKOFF_UNTIL == 0 )) || fail "acted on 3 of 8 failures"
for m in F F F F S S S S; do echo "$(( now - 180 )) $m"; done > "$ROOT/gh-health.tsv"
GH_BACKOFF_LAST=0; github_backoff_update "$now" 54
(( GH_BACKOFF_CAP == 27 && GH_BACKOFF_PAUSE == 30 && GH_BACKOFF_UNTIL == now + 30 )) || fail "first step: $GH_BACKOFF_CAP $GH_BACKOFF_PAUSE"
RUNNING_REVIEWS=0
github_backoff_admits "$now" && fail "admitted during the pause"
github_backoff_admits $(( now + 30 )) || fail "not admitted after the pause"
RUNNING_REVIEWS=27; github_backoff_admits $(( now + 30 )) && fail "admitted at the cap"
RUNNING_REVIEWS=0
# A fresh burst would halve the cap again. It must wait the full minute.
t=$now
for want in "13 60" "6 120" "4 240" "4 300" "4 300"; do
  for _ in {1..8}; do echo "$(( t + 59 )) F"; done >> "$ROOT/gh-health.tsv"
  before="$GH_BACKOFF_CAP $GH_BACKOFF_UNTIL"
  github_backoff_update "$(( t + 59 ))" 54
  [[ "$GH_BACKOFF_CAP $GH_BACKOFF_UNTIL" == "$before" ]] || fail "updated twice within a minute"
  t=$(( t + 60 ))
  github_backoff_update "$t" 54
  [[ "$GH_BACKOFF_CAP $GH_BACKOFF_PAUSE" == "$want" ]] || fail "at +$(( t - now )) s: got $GH_BACKOFF_CAP $GH_BACKOFF_PAUSE, want $want"
done
grep -qE 'github backoff: [0-9]+ of [0-9]+ worker reads failed in 3 min; cap 4, admissions paused 300s' "$ROOT/merger_out.txt" || fail "no log line"

# Outcomes older than three minutes are not counted; mostly successes raise the cap by 8, then lift it.
t=$(( t + 400 )); for _ in 1 2 3 4; do echo "$t S" >> "$ROOT/gh-health.tsv"; done
github_backoff_update "$t" 20
(( GH_BACKOFF_CAP == 12 && GH_BACKOFF_PAUSE == 0 )) || fail "recovery step: $GH_BACKOFF_CAP $GH_BACKOFF_PAUSE"
t=$(( t + 60 )); echo "$t S" >> "$ROOT/gh-health.tsv"; github_backoff_update "$t" 20
(( GH_BACKOFF_CAP == 0 )) || fail "cap not lifted: $GH_BACKOFF_CAP"
grep -q 'github backoff: lifted' "$ROOT/merger_out.txt" || fail "no lift line"

# Recovery requires strictly fewer than one in five failures.
GH_BACKOFF_CAP=4; t=$(( t + 400 ))
for m in F S S S S; do echo "$t $m" >> "$ROOT/gh-health.tsv"; done
github_backoff_update "$t" 54; (( GH_BACKOFF_CAP == 4 )) || fail "recovered at 1 in 5"
t=$(( t + 60 )); echo "$t S" >> "$ROOT/gh-health.tsv"
github_backoff_update "$t" 54; (( GH_BACKOFF_CAP == 12 )) || fail "did not recover at 1 in 6"

# Recovery during a pause ends the pause at once (the old deadline must not keep blocking admissions).
t=$(( t + 400 )); GH_BACKOFF_CAP=4; GH_BACKOFF_PAUSE=240; GH_BACKOFF_UNTIL=$(( t + 240 ))
for _ in 1 2 3 4; do echo "$t S" >> "$ROOT/gh-health.tsv"; done
github_backoff_update "$t" 54
(( GH_BACKOFF_CAP == 12 && GH_BACKOFF_PAUSE == 0 && GH_BACKOFF_UNTIL == 0 )) || fail "pause kept on recovery: $GH_BACKOFF_UNTIL"
RUNNING_REVIEWS=0; github_backoff_admits "$t" || fail "recovery still blocks admissions"

# Sparse outcomes from a capped pool of slow workers: one success and no failure still recovers;
# a failure among fewer than four outcomes holds.
t=$(( t + 400 )); GH_BACKOFF_CAP=4; echo "$t S" >> "$ROOT/gh-health.tsv"
github_backoff_update "$t" 54; (( GH_BACKOFF_CAP == 12 )) || fail "sparse success did not recover: $GH_BACKOFF_CAP"
t=$(( t + 400 )); GH_BACKOFF_CAP=4; printf '%s F\n%s S\n%s S\n' "$t" "$t" "$t" >> "$ROOT/gh-health.tsv"
github_backoff_update "$t" 54; (( GH_BACKOFF_CAP == 4 )) || fail "sparse outcomes with a failure changed the cap"

# Turning the switch off clears the cap and the pause at once.
GH_BACKOFF_PAUSE=30; GH_BACKOFF_UNTIL=$(( t + 30 )); rm -f "$control"; github_backoff_update "$t" 54
(( GH_BACKOFF_CAP == 0 && GH_BACKOFF_UNTIL == 0 && GH_BACKOFF_PAUSE == 0 )) || fail "switch off kept the back-off"
github_backoff_admits "$t" || fail "switch off still blocks"

# The file is trimmed when it grows.
echo "use $(( now + 3600 ))" > "$control"
for _ in $(seq 1 2100); do echo "$t S"; done >> "$ROOT/gh-health.tsv"
GH_BACKOFF_LAST=0; github_backoff_update "$t" 54
(( $(wc -l < "$ROOT/gh-health.tsv") == 400 )) || fail "not trimmed"


# 16 Dec: gitmon fail-fast refusals ($ROOT/gh-failfast.tsv) pause admissions on the next dispatcher pass, with their
# own deadline (the old back-off's recovery or step-down cannot shorten it), no 60 s gate, no cap change.
echo "use $(( now + 86400 ))" > "$control"
: > "$ROOT/gh-health.tsv"; : > "$ROOT/gh-failfast.tsv"
GH_BACKOFF_CAP=0; GH_BACKOFF_UNTIL=0; GH_BACKOFF_PAUSE=0; GH_BACKOFF_SINCE=0; GH_FF_PAUSE=0; GH_FF_SINCE=0; GH_FF_UNTIL=0
RUNNING_REVIEWS=0; f=$(( now + 100 ))
echo "$f" >> "$ROOT/gh-failfast.tsv"
GH_BACKOFF_LAST=$f; github_backoff_update "$f" 54; github_failfast_update "$f"   # inside the 60 s gate: still acts
(( GH_FF_PAUSE == 20 && GH_FF_UNTIL == f + 20 && GH_BACKOFF_CAP == 0 )) || fail "fail-fast pause: $GH_FF_PAUSE $GH_FF_UNTIL"
! github_backoff_admits "$f" || fail "fail-fast pause admits"
# refusals during the pause (the same burst, from running workers) neither extend it nor start the next one
echo "$(( f + 4 ))" >> "$ROOT/gh-failfast.tsv"; github_failfast_update "$(( f + 10 ))"
(( GH_FF_UNTIL == f + 20 )) || fail "refusal during a pause extended it"
github_failfast_update "$(( f + 21 ))"; (( GH_FF_UNTIL == f + 20 )) && github_backoff_admits "$(( f + 21 ))" || fail "one burst paused twice"
# real recovery and step-down of the old back-off during a pause do not cut it
echo "$(( f + 30 ))" >> "$ROOT/gh-failfast.tsv"; github_failfast_update "$(( f + 30 ))"   # 10 s after the end: doubled
(( GH_FF_PAUSE == 40 && GH_FF_UNTIL == f + 70 )) || fail "no doubling: $GH_FF_PAUSE $GH_FF_UNTIL"
GH_BACKOFF_CAP=4; GH_BACKOFF_LAST=0; for _ in 1 2 3 4; do echo "$(( f + 31 )) S" >> "$ROOT/gh-health.tsv"; done
github_backoff_update "$(( f + 31 ))" 54; (( GH_BACKOFF_UNTIL == 0 )) || fail "setup: no recovery"
! github_backoff_admits "$(( f + 31 ))" || fail "recovery cut the fail-fast pause"
GH_BACKOFF_LAST=0; for _ in $(seq 8); do echo "$(( f + 32 )) F" >> "$ROOT/gh-health.tsv"; done
github_backoff_update "$(( f + 32 ))" 54; (( GH_BACKOFF_UNTIL < f + 65 )) && ! github_backoff_admits "$(( f + 65 ))" || fail "step-down shortened the pause"
GH_BACKOFF_CAP=0; GH_BACKOFF_UNTIL=0; GH_BACKOFF_PAUSE=0; : > "$ROOT/gh-health.tsv"
# a refusal 41 s after the end doubles again; then capped at 240
echo "$(( f + 111 ))" >> "$ROOT/gh-failfast.tsv"; github_failfast_update "$(( f + 111 ))"
(( GH_FF_PAUSE == 80 )) || fail "refusal 41 s after the end did not double: $GH_FF_PAUSE"
for k in 1 2 3; do g=$(( GH_FF_UNTIL + 1 )); echo "$g" >> "$ROOT/gh-failfast.tsv"; github_failfast_update "$g"; done
(( GH_FF_PAUSE == 240 )) || fail "not capped at 240: $GH_FF_PAUSE"
# a quiet spell (> 300 s after the last pause ended) resets to 20
g=$(( GH_FF_UNTIL + 301 )); echo "$g" >> "$ROOT/gh-failfast.tsv"; github_failfast_update "$g"
(( GH_FF_PAUSE == 20 )) || fail "quiet spell did not reset: $GH_FF_PAUSE"
g=$(( GH_FF_UNTIL + 300 )); echo "$g" >> "$ROOT/gh-failfast.tsv"; github_failfast_update "$g"
(( GH_FF_PAUSE == 40 )) || fail "quiet period reset at exactly 300 s"
# On restart, ignore stale and future refusals but count one exactly 180 seconds old.
GH_FF_SINCE=0; GH_FF_UNTIL=0; GH_FF_PAUSE=0; h=$(( g + 3 * 3600 ))
printf '%s\n' "$(( h - 181 ))" "$(( h + 1 ))" > "$ROOT/gh-failfast.tsv"
github_failfast_update "$h"; (( GH_FF_UNTIL == 0 )) || fail "an out-of-window refusal replayed"
echo "$(( h - 180 ))" > "$ROOT/gh-failfast.tsv"; github_failfast_update "$h"
(( GH_FF_UNTIL == h + 20 )) || fail "missed a refusal 180 seconds old"
# the switch set to off ends a running pause at once; refusals noted while off are not acted on when back on
mkdir -p "$ROOT/base/.github"; echo off > "$ROOT/base/.github/merger-git-backoff"
github_failfast_update "$(( h + 1 ))"; (( GH_FF_UNTIL == 0 && GH_FF_PAUSE == 0 )) && github_backoff_admits "$(( h + 1 ))" || fail "switch off kept the pause"
echo "$(( h + 2 ))" >> "$ROOT/gh-failfast.tsv"; github_failfast_update "$(( h + 3 ))"
echo on > "$ROOT/base/.github/merger-git-backoff"; github_failfast_update "$(( h + 4 ))"
(( GH_FF_UNTIL == 0 )) || fail "a refusal noted while off replayed when on"
echo "$(( h + 5 ))" >> "$ROOT/gh-failfast.tsv"; github_failfast_update "$(( h + 5 ))"; (( GH_FF_UNTIL == h + 25 )) || fail "on again: no pause"
# end-of-worker scan: any exit code, worker log and git_merge.log, every refusal kept; off with the switch
W1=$ROOT/worker; mkdir "$W1"; echo "fatal: remote error: gitmon refuses to schedule us: fail-fast:network" > "$W1/log.txt"
echo off > "$ROOT/base/.github/merger-git-backoff"
: > "$ROOT/gh-failfast.tsv"; github_backoff_record 1 "$W1/log.txt"; [[ ! -s $ROOT/gh-failfast.tsv ]] || fail "switch off still notes"
rm -f "$ROOT/base/.github/merger-git-backoff"
github_backoff_record 0 "$W1/log.txt"; [[ $(wc -l < "$ROOT/gh-failfast.tsv") == 1 ]] || fail "exit 0 refusal not noted"
echo ok > "$W1/log.txt"; echo "remote: gitmon refuses to schedule us: fail-fast:network" > "$W1/git_merge.log"
github_backoff_record 1 "$W1/log.txt"; [[ $(wc -l < "$ROOT/gh-failfast.tsv") == 2 ]] || fail "git_merge.log refusal not noted"
rm -f "$W1/git_merge.log"; echo "group push throttled by GitHub (HTTP 429)" > "$W1/log.txt"
github_backoff_record 1 "$W1/log.txt"; [[ $(wc -l < "$ROOT/gh-failfast.tsv") == 3 ]] || fail "push throttle not noted"
# 'head: unread' counts as a failed read; a real head move does not
echo "git_merge: the pull request's head moved (refs/pull/291423/head: unread, checked abc)" > "$W1/log.txt"
: > "$ROOT/gh-health.tsv"; github_backoff_record 1 "$W1/log.txt"; grep -q ' F$' "$ROOT/gh-health.tsv" || fail "head unread not counted"
echo "the pull request's head moved (refs/pull/12/head: 0123abc, checked abc)" > "$W1/log.txt"
: > "$ROOT/gh-health.tsv"; github_backoff_record 1 "$W1/log.txt"; [[ ! -s $ROOT/gh-health.tsv ]] || fail "a real head move counted"
# the worker-side note (verdict_one.sh and git_merge.sh carry the same helper); two refusals, two notes
eval "$(sed -n '/^note_failfast() {/,/^}/p' "$repo/tools/verdict_one.sh")"
( cd "$W1"; echo "remote: gitmon refuses to schedule us: fail-fast:network" > e; : > "$ROOT/ffw"
  OMA_FAILFAST_FILE=$ROOT/ffw note_failfast e; OMA_FAILFAST_FILE=$ROOT/ffw note_failfast e
  [[ $(wc -l < "$ROOT/ffw") == 2 ]] ) || fail "worker note"
( cd "$W1"; echo "fatal: unable to access" > e; : > "$ROOT/ffw"; OMA_FAILFAST_FILE=$ROOT/ffw note_failfast e
  [[ ! -s $ROOT/ffw ]] ) || fail "other errors noted as fail-fast"
cmp <(sed -n '/^note_failfast() {/,/^}/p' "$repo/tools/verdict_one.sh") <(sed -n '/^note_failfast() {/,/^}/p' "$repo/tools/git_merge.sh") >/dev/null || fail "helpers differ"
grep -q 'note_failfast head_fetch.err' "$repo/tools/verdict_one.sh" && grep -q 'note_failfast gm_ls.err' "$repo/tools/git_merge.sh" &&
  grep -q 'note_failfast gm_head.err' "$repo/tools/git_merge.sh" || fail "reads not wired"
grep -q 'OMA_FAILFAST_FILE="$ROOT/gh-failfast.tsv"' "$repo/tools/merger_loop.sh" || fail "file not passed to workers"

# merger_loop.sh loads it, records each worker and checks it at admission.
loop="$repo/tools/merger_loop.sh"
grep -q 'source "$ROOT/base/tools/merger_backoff.sh"' "$loop" || fail "not sourced"
vfn=$(sed -n '/^verdict() {/,/^}/p' "$loop"); grep -q 'github_backoff_record "$RC" "$W/log.txt"' <<< "$vfn" || fail "verdict does not record"
admit=$(sed -n '/^  # every free slot takes/,/^  sleep 1/p' "$loop")
grep -q 'github_backoff_update "$NOW" "$TARGET_SLOTS"' <<< "$admit" || fail "dispatcher does not update"
grep -q 'github_failfast_update "$NOW"' <<< "$admit" || fail "dispatcher does not check fail-fast"
grep -q 'github_backoff_admits "$NOW"' <<< "$admit" || fail "admission does not check"
echo "merger back-off: all checks passed"
