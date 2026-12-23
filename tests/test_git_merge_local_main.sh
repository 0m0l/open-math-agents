#!/usr/bin/env bash
# The leader copies the live-confirmed main from the runner base or a worker slot (copy_local_main, 17 Dec) instead of
# fetching it from GitHub.
set -euo pipefail
unset OMA_LOCAL_MAIN_COPY OMA_LOCAL_MAIN_TIMEOUT OMA_SLOT_BATCH_FASTPACK OMA_SLOT_BATCH_FASTPACK_MIN_MB
ROOT=$(cd "$(dirname "$0")/.." && pwd)
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
eval "$(sed -n '/^slot_batch_limit() {/,/^}/p;/^fetch_slot_batch() (/,/^)/p;/^local_main_limit() {/,/^}/p;/^copy_local_main() {/,/^}/p' "$ROOT/tools/git_merge.sh")"
for f in slot_batch_limit fetch_slot_batch local_main_limit copy_local_main; do declare -F "$f" >/dev/null; done
gm_tick() { echo "$1" >> "$W/ticks"; }
expect_missing() {
  local result
  # A failed Git invocation is not evidence that the object is missing.
  result=$($G --no-lazy-fetch cat-file --batch-check <<< "$1")
  [[ $result == "$1 missing" ]] || { echo "unexpected leader object: $result" >&2; exit 1; }
}
expect_refusal() {
  local rc=0 seen
  : > ticks
  copy_local_main "$1" || rc=$?
  seen=$(cat ticks)
  [[ $rc == 1 && $seen == "${2:-}" ]] || { echo "copy_local_main $1: exit $rc, ticks '$seen'" >&2; exit 1; }
}
# limit clamps
[[ $(local_main_limit) == 20 ]]
[[ $(OMA_LOCAL_MAIN_TIMEOUT=3 local_main_limit) == 5 ]]
[[ $(OMA_LOCAL_MAIN_TIMEOUT=99 local_main_limit) == 30 ]]
[[ $(OMA_LOCAL_MAIN_TIMEOUT=abc local_main_limit) == 20 ]]
[[ $(OMA_LOCAL_MAIN_TIMEOUT=007 local_main_limit) == 7 ]]
[[ $(OMA_LOCAL_MAIN_TIMEOUT=100 local_main_limit) == 30 ]]
[[ $(OMA_LOCAL_MAIN_TIMEOUT=-4 local_main_limit) == 5 ]]
[[ $(OMA_LOCAL_MAIN_TIMEOUT=08 local_main_limit) == 8 ]]
# the wait budgets count it
[[ $(grep -c '+ 120 + $(local_main_limit) < 1200' "$ROOT/tools/git_merge.sh") == 2 ]]
# runner layout: an upstream, a shallow leader slot on an older main, the runner base and a worker slot on newer mains
cd "$W"
git init -q -b main up && ( cd up && mkdir proofs && echo a > proofs/a.lean && git add -A && git commit -qm m1 )
export GITHUB_WORKSPACE=$W/ws; mkdir -p "$GITHUB_WORKSPACE"
git clone -q --bare --depth 1 "file://$W/up" "$GITHUB_WORKSPACE/base_1/.git"
( cd up && echo b > proofs/b.lean && git add -A && git commit -qm m2 )
m2=$(git -C up rev-parse HEAD)
git clone -q "$W/up" "$GITHUB_WORKSPACE/base"
( cd up && echo c > proofs/c.lean && git add -A && git commit -qm m3 )
m3=$(git -C up rev-parse HEAD)
MYREPO=$GITHUB_WORKSPACE/base_1/.git; G="git --git-dir=$MYREPO"
expect_missing "$m2"
# switch off: nothing copied
OMA_LOCAL_MAIN_COPY=0 expect_refusal "$m2"
expect_missing "$m2"
# Only the runner base has m2 until we create the other worker.
: > ticks; copy_local_main "$m2"
$G --no-lazy-fetch cat-file -e "$m2^{commit}"
[[ $(cat ticks) == gmmainlocal ]]
# from a worker slot (the base does not have it)
git clone -q --bare "$W/up" "$GITHUB_WORKSPACE/base_2/.git"
expect_missing "$m3"
: > ticks; copy_local_main "$m3"
$G --no-lazy-fetch cat-file -e "$m3^{commit}"
$G --no-lazy-fetch cat-file -e "$m3:proofs/c.lean"
[[ $(cat ticks) == gmmainlocal ]]
# a slot with alternates is never a source; an unknown commit is not found (no tick, no GitHub-free claim)
( cd up && echo d > proofs/d.lean && git add -A && git commit -qm m4 )
m4=$(git -C up rev-parse HEAD)
git clone -q --bare "$W/up" "$GITHUB_WORKSPACE/base_3/.git"
echo "$W/up/.git/objects" > "$GITHUB_WORKSPACE/base_3/.git/objects/info/alternates"
expect_refusal "$m4"
expect_missing "$m4"
expect_refusal 0123456789012345678901234567890123456789
expect_refusal not-a-sha
# a copy that fails (limit hit) is reported and leaves the GitHub path to the caller
rm -f "$GITHUB_WORKSPACE/base_3/.git/objects/info/alternates"
timeout() { echo "$3" >> limits; return 124; }
expect_refusal "$m4" gmmainlocalfail
OMA_LOCAL_MAIN_TIMEOUT=11 expect_refusal "$m4" gmmainlocalfail
[[ $(cat limits) == $'20\n11' ]]
expect_missing "$m4"
unset -f timeout
# fetch_group uses it before adding main to the GitHub fetch
grep -q 'if \[\[ -n $verified_main \]\] && copy_local_main "$verified_main"; then' "$ROOT/tools/git_merge.sh"
echo "test_git_merge_local_main: ok"
