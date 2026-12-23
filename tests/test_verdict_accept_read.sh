#!/usr/bin/env bash
# One more read before check-proof's own accept counts (tools/verdict_one.sh accept_read): goes on, left to the checking
# server (proof-fault.flag, exit 0), or the row kept (exit 1). Batch verdicts, rejections, the switch off or on shadow: as before.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d); trap 'rm -rf -- "$work"' EXIT
export REPO=o/r GH_CALLS="$work/calls" ANSWER="$work/answer.json" GITHUB_WORKSPACE="$work/m"
mkdir -p "$GITHUB_WORKSPACE/base/.github" "$work/w"
switch="$GITHUB_WORKSPACE/base/.github/merger-accept-read"
gh() {
  printf '%s\n' "$2" >> "$GH_CALLS"
  [[ $2 == 'repos/o/r/actions/caches?ref=refs%2Fpull%2F7%2Fmerge&per_page=100' && $3 == --jq && -s $ANSWER ]] && jq -r "$4" "$ANSWER"
}
export -f gh
{ echo 'prepath_disarm() { :; }; tick() { echo "$1" >> ticks; }'
  sed -n '/^accept_read() {/,/^if .*then accept_read; fi$/p' "$repo/tools/verdict_one.sh"
  echo 'echo reviewed'; } > "$work/part.sh"
grep -q '^if .*then accept_read; fi$' "$work/part.sh"
keys() { printf '%s\n' "$@" | jq -Rn '[inputs | select(. != "") | {key: .}] | {total_count: length, actions_caches: .}' > "$ANSWER"; }
n=0
row() {  # $1 expected; $2 mode, $3 verdict; SAME=1: the head of the row before
  local rc=0 got out; [[ -n ${SAME:-} ]] || n=$((n + 1)); : > "$GH_CALLS"; rm -f "$work"/w/*
  out=$(cd "$work/w" && PR=7 HEAD_SHA=$(printf '%040x' "$n") VERDICT_MODE=${2:-} VERDICT=${3:-accepted} OMA_ORDER_TICKET="$work/w/t" \
    bash -euo pipefail "$work/part.sh" 2>/dev/null) || rc=$?
  if [[ $rc == 0 && $out == reviewed && ! -e $work/w/proof-fault.flag && ! -e $work/w/t.path ]]; then got=reviewed
  elif [[ $rc == 0 && $out != *reviewed* && -e $work/w/proof-fault.flag && $(cat "$work/w/t.path") == none ]]; then got=left
  elif [[ $rc == 1 && $out != *reviewed* && ! -e $work/w/proof-fault.flag && $(cat "$work/w/t.path") == none ]]; then got=kept
  else got="other ($rc $out)"; fi
  [[ $got == "$1" ]] || { echo "FAIL row $n: $got, expected $1" >&2; exit 1; }
}
asked() { [[ $(wc -l < "$GH_CALLS") == "$1" ]] || { echo "FAIL row $n: read $(wc -l < "$GH_CALLS") times, expected $1" >&2; exit 1; }; }
keys lean-mnt-v1-x
row reviewed; asked 0                                  # no switch
echo 'off (1 Jan)' > "$switch"; row reviewed; asked 0
echo shadow > "$switch"; row reviewed; asked 1; grep -qx acceptreadshadow1 "$work/w/ticks"
: > "$ANSWER"; row reviewed; asked 1; grep -qx acceptreadshadow2 "$work/w/ticks"
echo 'on since 1 Jan' > "$switch"
keys; row reviewed; asked 1; SAME=1 row reviewed; asked 0
keys node-cache-Linux-x64; row reviewed
keys lean-mnt-v1-x; row reviewed batch; asked 0
row reviewed "" rejected; asked 0
row left; asked 1; row left remerge
keys; SAME=1 row left; asked 0                         # the first answer stands
keys node-cache LEAN-MNT-v1-x; row left
keys check-tools-v1-x; row left
seq -f 'other-%g' 101 | jq -Rn '[inputs | {key: .}] | {total_count: length, actions_caches: .[:100]}' > "$ANSWER"; row left
: > "$ANSWER"; row kept; SAME=1 row kept; keys; SAME=1 row reviewed
echo '{}' > "$ANSWER"; row kept; for _ in 1 2 3; do SAME=1 row kept; done; SAME=1 row left
echo "Verified: one more read before check-proof's accept counts ($n heads)."
