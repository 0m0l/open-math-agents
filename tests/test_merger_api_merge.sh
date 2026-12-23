#!/usr/bin/env bash
# The merger's paced merge API (tools/merger_spacing.sh merger_api_merge_gap, api_merge_paced; .github/merger-api-merge):
# the switch, the gap between merges, the check of the live main, and a merge that landed behind a lost answer.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
export GITHUB_WORKSPACE=$T/ws REPO=o/r PR=7 HEAD_SHA=$(printf 'a%.0s' {1..40}) OMA_WRITER_SPACING=1 GH_GET_PAUSE=0
export OMA_WRITER_CLOCK=$T/clock OMA_MAIN_LOCK=$T/lock OMA_API_MERGE_WAIT=20 T
mkdir -p "$T/ws/base/.github" "$T/ws/base/tools" "$T/bin"; ctl=$T/ws/base/.github/merger-api-merge
far=4102444800 M=$(printf 'b%.0s' {1..40})
cat > "$T/bin/gh" <<'S'
#!/usr/bin/env bash
echo "$(date +%s) $*" >> "$T/calls"
case "$*" in
  "api -X PUT"*) a=$(head -1 "$T/answers"); sed -i 1d "$T/answers"
    case $a in
      ok) printf '{"sha":"%s","merged":true}\n' "$(printf 'c%.0s' {1..40})" ;;
      405) echo 'gh: Base branch was modified. Review and try the merge again. (HTTP 405)' >&2; exit 1 ;;
      429) echo 'gh: gitmon refuses to schedule us: fail-fast:network (HTTP 429)' >&2; exit 1 ;;
      502) echo 'gh: Bad Gateway (HTTP 502)' >&2; exit 1 ;;
    esac ;;
  "api repos/o/r/pulls/7 --jq [.merged, .head.sha, .merge_commit_sha] | @tsv")
    read -r s < "$T/state" || exit 1; sed -i 1d "$T/state"
    [[ $s != refused ]] || exit 1; printf '%b\n' "$s" ;;
  *) exit 1 ;;
esac
S
chmod +x "$T/bin/gh"; export PATH="$T/bin:$PATH"
source "$repo/tools/merger_spacing.sh"
reset() { : > "$T/calls"; printf '%s\n' "$1" > "$T/answers"; printf '%s\n' "${@:2}" > "$T/state"; echo 0 > "$T/clock"; }
merge() { rc=0; out=$(writer_api_merge api -X PUT repos/o/r/pulls/7/merge 2>&1) || rc=$?; }

for c in "off" "use" "use 5" "use 4 $far" "use 301 $far" "use 010 $far" "use 5 1600000000" "use 5 $far x" "shadow 5 $far"; do
  echo "$c" > "$ctl"; ! merger_api_merge_gap >/dev/null || fail "on with '$c'"
done
rm "$ctl"; ! merger_api_merge_gap >/dev/null || fail "on without the file"
echo "use 300 $far" > "$ctl"; [[ $(merger_api_merge_gap) == 300 ]] || fail "maximum gap"
printf 'use 5 %s' "$far" > "$ctl"; [[ $(merger_api_merge_gap) == 5 ]] || fail "off without a final newline"
touch "$T/ws/base/tools/merge_by_git"; echo "use $far" > "$T/ws/base/.github/merger-publisher"
! merger_api_merge_gap >/dev/null || fail "on under the sole publisher"; rm "$T/ws/base/.github/merger-publisher"
echo "ok 1 switch"

reset $'ok\nok\nok'; pids=()
for i in 1 2 3; do ( merge; [[ $rc == 0 && $out == *'"merged":true'* ]] || exit 1 ) & pids+=($!); done
for p in "${pids[@]}"; do wait "$p" || fail "three workers at once"; done
mapfile -t at < <(cut -d' ' -f1 "$T/calls")
(( ${#at[@]} == 3 && at[1] - at[0] >= 5 && at[2] - at[1] >= 5 )) || fail "gap: ${at[*]}"
echo "ok 2 one merge at a time, a gap apart, nobody turned away"

reset 405; merge; [[ $rc == 1 && $out == *"HTTP 405"* && $(wc -l < "$T/calls") == 1 ]] || fail "405: $rc $out"
# A failed merge is reconciled with bounded reads, never a second PUT.
timeout() {
  if [[ $* == *" --jq "* ]]; then [[ $1 == -k && $2 == 2 && $3 == 20 ]] || return 1; fi
  command timeout "$@"
}
no="false\t$HEAD_SHA\t"; yes="true\t$HEAD_SHA\t$M"
landed() {
  reset 502 "$@" "$yes"; merge
  [[ $rc == 0 && $(wc -l < "$T/calls") == $(( $# + 2 )) &&
     $(jq -r '[.merged, .sha] | @tsv' <<< "$out") == $'true\t'"$M" ]] || fail "lost 502 ($*): $rc $out"
}
landed
landed "$no"
landed refused "$no"
landed "false\t$M\t" "$no"
landed "false\t$HEAD_SHA\tbad" "$no"
reset 502 "true\t$M\t$M"; merge; [[ $rc == 75 ]] || fail "another head's merge taken for ours"
reset 429 "$no" refused "false\t$HEAD_SHA\t$M"; merge
[[ $rc == 1 && $out == *"HTTP 429"* && $(wc -l < "$T/calls") == 4 ]] || fail "429, not merged: $rc $out"
reset 429 refused; merge; [[ $rc == 75 ]] || fail "no answer: $rc"
reset 429 refused refused refused refused refused "$no"; merge
[[ $rc == 75 && $(wc -l < "$T/calls") == 7 ]] || fail "unknown outcome must be reviewed again: $rc"
unset -f timeout
echo "ok 3 a lost answer is settled by the pull request itself, never guessed"

eval "$(sed -n '/^      api_merge_precheck() {/,/^      }/p' "$repo/tools/verdict_one.sh")"
FPATH=proofs/N.lean; cd "$T"; echo old > old.lean; oid=$(git hash-object --no-filters old.lean)
gh() { case "$*" in "api repos/o/r/contents/proofs/N.lean?ref=main --jq .sha") echo x >> "$T/reads"; case $ON in 404) echo 'gh: Not Found (HTTP 404)' >&2; return 1 ;;
  busy) if (( $(wc -l < "$T/reads") < 4 )); then echo 'HTTP 429' >&2; return 1; fi; echo 'gh: Not Found (HTTP 404)' >&2; return 1 ;;
  dead) echo 'HTTP 429' >&2; return 1 ;; *) echo "$ON" ;; esac ;; *) command gh "$@" ;; esac; }
export -f gh; export ON
check() {
  MODE=$1 ON=$2; : > "$T/reads"; reset ok; merge
  [[ $rc == "$3" && $(grep -c 'X PUT' "$T/calls") == "$4" && $(wc -l < "$T/reads") == "${5:-1}" ]] ||
    fail "$1 $2: rc $rc, $(wc -l < "$T/reads") reads, $(cat "$T/calls")"
}
check new 404 0 1; check new busy 0 1 4; check new "$oid" 76 0; check new dead 75 0 6
check replace "$oid" 0 1; check replace "$M" 75 0; check replace 404 75 0; check replace dead 75 0 6
echo "ok 4 a file already on main, or a replaced proof that changed, is never merged again"
rm "$ctl"; echo "$(date +%s)" > "$T/clock"; : > "$T/calls"; printf ok > "$T/answers"; merge
[[ $rc == 75 && ! -s $T/calls ]] || fail "switch off: not the old pacing"
echo "ok 5 switched off: the old clock again"
echo "all passed"
