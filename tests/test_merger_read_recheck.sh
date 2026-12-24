#!/usr/bin/env bash
# Test the real read decision with a shared failure history, without a remote.
set -euo pipefail
# Bound the contention case even if a future probe uses a blocking lock.
[[ ${1:-} == --timed ]] || exec timeout -k 2 15 bash "$0" --timed
cd "$(dirname "$0")/.."
eval "$(sed -n '/^git_read_note() {/,/^}/p; /^git_reads_paused() {/,/^}/p; /^merge_ref_allowed() {/,/^}/p' tools/verdict_one.sh)"
grep -q '^elif (( ! GIT_READS_PAUSED )) && merge_ref_allowed &&' tools/verdict_one.sh
GITHUB_WORKSPACE=$(mktemp -d)
trap 'rm -rf "$GITHUB_WORKSPACE"' EXIT
cd "$GITHUB_WORKSPACE"
mkdir -p base/.github
echo auto > base/.github/merger-git-reads
OMA_GITREAD_FILE=$PWD/reads
PR=17 GIT_READS_PAUSED=0 HEAD_FETCH_FAILED=0 GIT_READ_ROLE=
tick() { echo "$1" >> ticks; }
clock=$(date -u +%s)
date() { echo "$clock"; }
# A pause returns 0. Only an admitted probe or control should record a tick.
check_reads() {
  local rc=0
  GIT_READ_ROLE=
  : > ticks
  git_reads_paused || rc=$?
  [[ $rc == "$1" && $GIT_READ_ROLE == "${2:-}" && $(<ticks) == "${3:-}" ]] || {
    echo "expected $*, got $rc $GIT_READ_ROLE $(<ticks)" >&2; exit 1; }
}
echo 'transport timeout' > head_fetch.err
git_read_note F
git_read_note F
check_reads 1
HEAD_FETCH_FAILED=1
merge_ref_allowed
git_read_note F head_fetch.err
rc=0; merge_ref_allowed || rc=$?
[[ $rc == 1 ]]
[[ $GIT_READS_PAUSED == 1 && ! -e reads.probe ]]
grep -qx gitreadreskip ticks

# A second review cannot claim the probe while the first holds its lock.
GIT_READS_PAUSED=0
exec 9>> reads.probe.lock
flock -n 9
check_reads 0
[[ ! -e reads.probe ]]
exec 9>&-
check_reads 1 probe gitreadprobe
[[ -e reads.probe ]]
merge_ref_allowed
touch -d "@$((clock - 89))" reads.probe
check_reads 0
touch -d "@$((clock - 90))" reads.probe
check_reads 1 probe gitreadprobe
check_reads 0

PR=20
check_reads 1 control gitreadcontrol
merge_ref_allowed
history=$(<reads)
git_read_note F head_fetch.err
[[ $(<reads) == "$history" ]]

PR=17 GIT_READ_ROLE=
for error in "couldn't find remote ref refs/pull/17/head" "not our ref"; do
  echo "fatal: $error" > head_fetch.err
  merge_ref_allowed
  git_read_note F head_fetch.err
  [[ $(<reads) == "$history" ]]
done
: > head_fetch.err
HEAD_FETCH_FAILED=0
merge_ref_allowed
HEAD_FETCH_FAILED=1
echo off > base/.github/merger-git-reads
merge_ref_allowed
echo auto > base/.github/merger-git-reads
git_read_note S
merge_ref_allowed
[[ $GIT_READS_PAUSED == 0 ]]
echo 'merge-ref recheck passed'
