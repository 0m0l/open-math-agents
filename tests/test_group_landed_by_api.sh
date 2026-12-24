#!/usr/bin/env bash
# tools/git_merge.sh landed_by_api: a failed group push is "not landed, and cannot land" only when GitHub's comparison
# lists every commit from the push's old main to the observed one and the chain's tip is not among them.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
eval "$(sed -n '/^landed_by_api() {/,/^}/p' "$here/tools/git_merge.sh")"
declare -F landed_by_api >/dev/null || { echo "landed_by_api not found" >&2; exit 1; }
unset GH_HOST
MAIN=$(printf 'a%.0s' {1..40}) TIP=$(printf 'b%.0s' {1..40}) last_observed_main=$(printf 'c%.0s' {1..40}) REPO=o/r
other=$(printf 'd%.0s' {1..40})
export want="repos/o/r/compare/$MAIN...$last_observed_main" ANSWER=""
gh() { [[ $1 == api && $2 == "$want" && $3 == --jq && -n $ANSWER ]] || return 1; jq -r "$4" <<< "$ANSWER"; }
export -f gh
answer() {  # $1 status, $2 behind_by, $3 base, $4 total_commits, then the commits listed
  local status=$1 behind=$2 base=$3 total=$4; shift 4
  jq -nc --arg s "$status" --argjson b "$behind" --arg m "$base" --argjson t "$total" \
    '{status: $s, behind_by: $b, base_commit: {sha: $m}, total_commits: $t, commits: [$ARGS.positional[] | {sha: .}]}' --args "$@"
}
check() {  # $1 expected status, $2 what
  local rc=0; landed_by_api || rc=$?
  [[ $rc == "$1" ]] || { echo "$2: $rc, expected $1" >&2; exit 1; }
}
ANSWER=$(answer ahead 0 "$MAIN" 2 "$other" "$last_observed_main"); check 1 "another writer's commits only"
ANSWER=$(answer ahead 0 "$MAIN" 2 "$TIP" "$last_observed_main"); check 0 "the tip under a newer main"
ANSWER=$(answer ahead 0 "$MAIN" 300 "$other" "$last_observed_main"); check 2 "a list cut short"
ANSWER=$(answer ahead 0 "$MAIN" 1 "$other"); check 2 "a list without the observed main"
ANSWER=$(answer ahead 0 "$other" 1 "$last_observed_main"); check 2 "another base"
ANSWER=$(answer behind 1 "$MAIN" 0); check 2 "a main read behind the old one"
ANSWER=$(answer diverged 1 "$MAIN" 1 "$last_observed_main"); check 2 "a rewritten main"
ANSWER='{"message":"Not Found"}'; check 2 "an error body"
ANSWER=""; check 2 "a refused read"
echo "test_group_landed_by_api: ok"
