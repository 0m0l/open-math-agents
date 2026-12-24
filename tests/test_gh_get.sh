#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d); trap 'rm -rf -- "$work"' EXIT
cd "$work"
source "$repo/tools/gh_get.sh"
export GH_GET_PAUSE=0

gh() {
  local next
  next=$(head -n 1 outcomes)
  tail -n +2 outcomes > outcomes.next; mv outcomes.next outcomes
  printf '%s\n' "$2" >> calls
  case $next in
    ok) printf '{"number":7,"state":"open"}\n' ;;
    wrong) printf '{"message":"please retry"}\n' ;;
    multiple) printf '{"state":"open"}\n{"state":"open"}\n' ;;
    truncated) printf '{"state":' ;;
    timeout) return 124 ;;
    *[0-9]*) printf 'gh: HTTP %s\n' "$next" >&2; return 1 ;;
    *) return 1 ;;
  esac
}
export -f gh

run() {
  local want=$1 attempts=$2 result=0
  shift 2
  printf '%s\n' "$@" > outcomes
  : > calls; rm -f -- out.json
  gh_get repos/o/r/pulls/7 out.json '.state == "open"' 2> err.txt || result=$?
  [[ $result == "$want" && $(awk 'END {print NR}' calls) == "$attempts" ]]
  if compgen -G 'out.json.part.*' >/dev/null; then echo 'partial response left behind' >&2; exit 1; fi
  if (( want == 0 )); then
    [[ $(jq -r .state out.json) == open ]]
  else
    [[ ! -e out.json && -s err.txt ]]
  fi
}

run 0 3 502 502 ok
run 0 2 truncated ok
run 0 2 wrong ok
run 0 2 multiple ok
run 0 2 timeout ok
run 0 2 408 ok
run 1 1 401 ok
run 1 1 403 ok
run 1 1 404 ok; grep -q 'HTTP 404' err.txt
run 1 1 429 ok
run 1 3 502 503 502 ok; grep -q 'HTTP 502' err.txt

# Exercise the actual worker's REST fallback and gone-PR checks.
mkdir artifact
echo 7 > artifact/pr.txt
export REPO=o/r OMA_GONE_DIR="$work/gone" OMA_GONE_AFTER=600
unset GITHUB_WORKSPACE
printf '%s\n' wrong wrong wrong > outcomes
retry_worker() {
  local rc=0
  : > calls
  { bash "$repo/tools/verdict_one.sh" || rc=$?; } > worker.log 2>&1
  [[ $rc == 1 ]] || { cat worker.log >&2; echo "expected retry, got exit $rc" >&2; exit 1; }
}
retry_worker
[[ $(awk 'END {print NR}' calls) == 3 ]]
grep -q 'unexpected JSON' worker.log

gh() {
  printf '%s\n' "$2" >> calls
  case $2 in
    repos/o/r) printf 'o/r\n' ;;
    repos/o/r/issues/7)
      if [[ -e transient-issue ]]; then echo 'gh: HTTP 502' >&2; return 1; fi
      echo 'gh: HTTP 404' >&2; return 1 ;;
    repos/o/r/pulls/7) echo 'gh: HTTP 404' >&2; return 1 ;;
    *) return 1 ;;
  esac
}
export -f gh
# a first 404 is only noted (tests/test_merger_gone.sh); one seen over OMA_GONE_AFTER ago is confirmed on issues
retry_worker
[[ -s gone/7 && $(awk 'END {print NR}' calls) == 1 ]]
echo $(( $(date -u +%s) - 700 )) > gone/7
: > calls
bash "$repo/tools/verdict_one.sh" > worker.log 2>&1
grep -q 'skip: pull request #7 not found' worker.log
[[ $(grep -c 'repos/o/r/pulls/7' calls) == 1 && $(grep -c 'repos/o/r/issues/7' calls) == 1 ]]
echo $(( $(date -u +%s) - 700 )) > gone/7
touch transient-issue
seen=$(cat gone/7)
retry_worker
[[ $(cat calls) == $'repos/o/r/pulls/7\nrepos/o/r\nrepos/o/r/issues/7' ]]
[[ $(cat gone/7) == "$seen" ]]
rc=0; grep -F 'skip: pull request' worker.log >/dev/null || rc=$?
[[ $rc == 1 ]]

# The pinned Contents endpoint supplies only metadata for a 1 MiB proof.
export REPO=o/r
revision=1111111111111111111111111111111111111111
python3 -I -c 'import sys; sys.stdout.buffer.write("-- ∀\r\n-- ".encode().ljust(1048576))' > exact
expected_oid=$(git hash-object exact)
gh() {
  case "$*" in
    "api repos/o/r/contents/proofs/demo.lean?ref=$revision --jq "*)
      if [[ $response == missing ]]; then
        printf '{"sha":"%s","encoding":"base64"}\n' "$(git hash-object --stdin </dev/null)" | jq -r "$4"
        return
      fi
      if [[ $response == inline_empty ]]; then
        git hash-object --stdin </dev/null
        printf 'base64\n\n'
        return
      fi
      echo "$expected_oid"
      if [[ $response == malformed ]]; then printf 'base64\n!!!!\n'; else echo none; fi ;;
    "api -H Accept: application/vnd.github.raw+json repos/o/r/git/blobs/$expected_oid")
      case $response in
        ok) cat exact ;;
        empty) : ;;
        short) head -c 1048575 exact ;;
        corrupt) tr ' ' 'x' < exact ;;
        failed) cat exact; return 1 ;;
        *) return 1 ;;
      esac ;;
    *) return 1 ;;
  esac
}
response=ok
gh_checked_file proofs/demo.lean "$revision" copy
cmp exact copy
response=inline_empty
gh_checked_file proofs/demo.lean "$revision" copy
[[ -f copy && ! -s copy ]]
for response in missing empty short corrupt failed malformed; do
  echo preserve > copy
  if gh_checked_file proofs/demo.lean "$revision" copy 2>err; then exit 1; fi
  [[ $(cat copy) == preserve ]]
done
response=ok
mkdir output-dir
if gh_checked_file proofs/demo.lean "$revision" output-dir; then exit 1; fi
[[ ! -e output-dir/data ]]
if compgen -G '.gh-read.*' >/dev/null; then exit 1; fi
# A throttling refusal is tried again in place, up to 6 tries, silently when one succeeds; any other failure is not.
for case in 'refused 5 6 0' 'refused 6 6 1' 'load 1 2 0' 'other 1 1 1'; do
  read -r kind fails want_calls want_rc <<< "$case"
  : > tries; : > metadata; rm -f copy; rc=0
  real_gh=$(declare -f gh); eval "ok_$real_gh"
  gh() {
    if [[ $* == *"/contents/"* ]]; then echo x >> metadata; fi
    if [[ $kind == load && $* == *"/git/blobs/"* || $kind != load && $* == *"/contents/"* ]]; then
      echo x >> tries
      if (( $(wc -l < tries) <= fails )); then
        if [[ $kind == refused ]]; then echo 'gh: gitmon refuses to schedule us: fail-fast:network (HTTP 429)' >&2
        elif [[ $kind == load ]]; then echo 'gh: heavy server load' >&2
        else echo 'gh: Not Found (HTTP 404)' >&2; fi
        return 1
      fi
    fi
    ok_gh "$@"
  }
  gh_checked_file proofs/demo.lean "$revision" copy 2>err || rc=$?
  [[ $rc == "$want_rc" && $(wc -l < tries) == "$want_calls" ]] || { echo "paced read: $case: rc $rc, $(wc -l < tries) calls" >&2; exit 1; }
  if (( rc )); then [[ -s err && ! -e copy ]]; else [[ ! -s err ]]; cmp exact copy; fi
  # A blob retry should reuse the metadata from the first request.
  if [[ $kind == load ]]; then [[ $(cat metadata) == x ]]; fi
  eval "$real_gh"
done
echo preserve > copy
# Even a matching digest is unusable if the hashing command failed.
git() { command git "$@"; return 1; }
if gh_checked_file proofs/demo.lean "$revision" copy 2>err; then exit 1; fi
[[ $(cat copy) == preserve ]]
echo 'Passed GitHub read retry, response validation, blob integrity and gone-PR checks.'
