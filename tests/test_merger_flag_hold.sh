#!/usr/bin/env bash
# merger_loop.sh verdict(): a proof that verdict_one.sh held for a flagged statement (content/open_review.json
# "flagged" on main, no proof on main yet) is held again at the same head from the id it saved, without running
# verdict_one.sh (no API call), and goes back to verdict_one.sh once the flag is resolved. Not marked done either way
# while held, like tools/merger_hold.txt.
set -eu -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
source "$root/tools/flagged_hold.sh"
eval "$(sed -n '/^tracked_credit_intent() {/,/^refresh   #/{ /^refresh   #/d; p; }' "$root/tools/merger_loop.sh")"
ROOT="$tmp"; B="$ROOT/base_1"
mkdir -p "$ROOT/done" "$B/tools" "$ROOT/base/content"
git -C "$ROOT/base" init -q -b main
review() { printf '{"flagged": {%s}}\n' "$1" > "$ROOT/base/content/open_review.json"
  git -C "$ROOT/base" add -A; git -C "$ROOT/base" -c user.email=t@e -c user.name=t commit -qm review; }
review '"mo-1": {"reason": "vacuous"}'
# the slot's verdict_one.sh: counts its runs and holds like the real one does for a flagged id
cat > "$B/tools/verdict_one.sh" <<'SH'
echo run >> "$MARK"
case ${HOLD_ID:-} in
  site) touch order_hold.flag; echo 'held: site receipt 42 has this path'; exit 0 ;;
  '') printf '%s\n' 'group commit: 1 merges fetch=1s build=2s push=3s' > git_merge.log; echo 'merged by git' ;;
  *) touch order_hold.flag; echo "held: statement $HOLD_ID is flagged (content/open_review.json on main)" ;;
esac
echo 'Tphases=pr=0 end=0'
SH
export MARK="$ROOT/runs"; : > "$MARK"
sha=$(printf '%040x' 7)
case_run() {  # $1 batch row id, optional $2 dispatch epoch
  mkdir -p "$ROOT/batch/$1"; echo 7 > "$ROOT/batch/$1/pr.txt"; echo '{"verdict":"accepted"}' > "$ROOT/batch/$1/verdict.json"
  touch "$ROOT/done/$1.3"
  verdict "$1" "$sha" 3 "https://example.invalid/run" 0 1 success "batch #7" batch "${@:2}" > "$ROOT/$1.stdout"
}
# first time: verdict_one.sh holds it; the id is saved for this head and the run is not marked done
dispatch_epoch=$(date +%s)
HOLD_ID=mo-1 OMA_ORDER_MODE=observe case_run r1 "$dispatch_epoch"
[[ $(wc -l < "$MARK") -eq 1 && $(cat "$ROOT/flaghold/7.$sha") == mo-1 ]]
[[ ! -e "$ROOT/done/r1.3" && ! -e "$ROOT/done/pr.7.$sha" ]]
grep -q '#7 run r1.3: held: statement mo-1 is flagged, no verdict yet' "$ROOT/vlog.txt"
held_summary=$(cat "$ROOT/r1.stdout")
[[ $held_summary == "#7 run r1.3: "*" head=$sha dispatched_at=$dispatch_epoch verdict_started_at="* ]]
[[ $held_summary =~ verdict_started_at=([0-9]+) && ${BASH_REMATCH[1]} -ge dispatch_epoch ]]
[[ $held_summary == *' order_mode=observe '* &&
   $held_summary == *'Tphases=pr=0 end=0exit 0 held: statement mo-1 is flagged, no verdict yet' ]]
grep -Fq "$held_summary" "$ROOT/vlog.txt"
# next scan: held from the saved id, verdict_one.sh not run
case_run r2
[[ $(wc -l < "$MARK") -eq 1 && ! -e "$ROOT/done/r2.3" ]]
grep -q '#7 run r2.3: held: statement mo-1 is flagged (content/open_review.json on main), no verdict yet' "$ROOT/vlog.txt"
[[ ! -s "$ROOT/r2.stdout" ]]
# a proof of mo-1 on main ends the hold: verdict_one.sh runs again and the head is marked done
mkdir -p "$ROOT/base/proofs"; echo proof > "$ROOT/base/proofs/mo-1.lean"
git -C "$ROOT/base" add -A; git -C "$ROOT/base" -c user.email=t@e -c user.name=t commit -qm proof
case_run r3
[[ $(wc -l < "$MARK") -eq 2 && ! -e "$ROOT/flaghold/7.$sha" && -e "$ROOT/done/pr.7.$sha" ]]
merged_summary=$(cat "$ROOT/r3.stdout")
[[ $merged_summary == *" head=$sha dispatched_at=unknown verdict_started_at="* ]]
[[ $merged_summary == *' order_mode=off group commit: 1 merges fetch=1s build=2s push=3s Tphases=pr=0 end=0exit 0 merged by git' ]]
# a resolved flag (the id left "flagged") ends a saved hold too
git -C "$ROOT/base" rm -q proofs/mo-1.lean; git -C "$ROOT/base" -c user.email=t@e -c user.name=t commit -qm undo
rm -f "$ROOT/done/pr.7.$sha"; echo mo-1 > "$ROOT/flaghold/7.$sha"
review '"mo-2": {}'
case_run r4
[[ $(wc -l < "$MARK") -eq 3 && ! -e "$ROOT/flaghold/7.$sha" && -e "$ROOT/done/pr.7.$sha" ]]
# a saved id that is not a plain id is cleaned to one, never used as a path or pattern
rm -f "$ROOT/done/pr.7.$sha"; printf '../mo-2;rm\n' > "$ROOT/flaghold/7.$sha"
case_run r5
[[ $(wc -l < "$MARK") -eq 4 ]]

# A flag that cleared during preflight must not label a new, unrelated hold.
rm -f "$ROOT/done/pr.7.$sha"; echo mo-1 > "$ROOT/flaghold/7.$sha"
HOLD_ID=site case_run r6
[[ $(wc -l < "$MARK") -eq 5 && ! -e "$ROOT/done/r6.3" && ! -e "$ROOT/done/pr.7.$sha" ]]
[[ ! -e "$ROOT/flaghold/7.$sha" ]]
grep -Eq '^#7 run r6\.3: [0-9]+s .*exit 0 $' "$ROOT/r6.stdout"
rc=0; grep -F 'is flagged' "$ROOT/r6.stdout" >/dev/null || rc=$?
[[ $rc == 1 ]]

(
  export RUNNER_TEMP="$ROOT/runner-temp"
  mkdir -p "$RUNNER_TEMP"
  printf '%s\n' '{"flagged":{"community-only":{}}}' > "$ROOT/base/content/community_review.json"
  review '"mo-2":{},"one\ntwo":{}'
  jq() { echo parse >> "$ROOT/flag-parses"; command jq "$@"; }
  [[ $(flagged_hold mo-2 "$ROOT/base") == *'content/open_review.json on main)' ]]
  [[ $(flagged_hold community-only "$ROOT/base") == *'content/community_review.json on main)' ]]
  git -C "$ROOT/base" -c user.email=t@e -c user.name=t commit --allow-empty -qm unrelated
  if flagged_hold two "$ROOT/base"; then echo "matched part of a multiline key"; exit 1; fi
  [[ $(flagged_hold community-only "$ROOT/base") == *'content/community_review.json on main)' ]]
  [[ $(wc -l < "$ROOT/flag-parses") -eq 2 ]]

  mkdir -p "$ROOT/base/proofs"
  echo proof > "$ROOT/base/proofs/community-only.lean"
  [[ $(flagged_hold community-only "$ROOT/base") == *'content/community_review.json on main)' ]]
  review '"new-flag":{}'
  if flagged_hold community-only "$ROOT/base"; then echo "held a committed proof"; exit 1; fi
  if flagged_hold mo-2 "$ROOT/base"; then echo "held a resolved flag"; exit 1; fi
  [[ $(flagged_hold new-flag "$ROOT/base") == *'content/open_review.json on main)' ]]
  touch "$ROOT/unavailable-temp"
  [[ $(RUNNER_TEMP="$ROOT/unavailable-temp" flagged_hold new-flag "$ROOT/base") == *'content/open_review.json on main)' ]]

  export RUNNER_TEMP="$ROOT/parallel-temp"
  flagged_hold new-flag "$ROOT/base" > "$ROOT/flag-a" & first=$!
  flagged_hold new-flag "$ROOT/base" > "$ROOT/flag-b" & second=$!
  wait "$first"; wait "$second"
  cmp "$ROOT/flag-a" "$ROOT/flag-b"
  grep -Fq 'held: statement new-flag' "$ROOT/flag-a"
)
echo 'Verified flagged-statement holds in the merger loop: saved, reused without verdict_one.sh, and released.'
