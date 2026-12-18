#!/usr/bin/env bash
# A merge may become visible after the trusted review worker timed out.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
unset GITHUB_WORKSPACE OMA_ORDER_MODE OMA_ORDER_TICKET
export REPO=o/r GH_GET_PAUSE=0
export HEAD_SHA=1111111111111111111111111111111111111111
export MERGE=2222222222222222222222222222222222222222
export PARENT=3333333333333333333333333333333333333333
export BLOB=4444444444444444444444444444444444444444
export FILE=proofs/example.lean
export CREDIT_RETRY_FILE="$work/credit_retry.txt"
export OMA_ORDER_ROW="$work/review-rows/99.1"
intent="$work/review-rows/.credit/99.1"
mkdir -p artifact review-rows/.credit
echo 7 > artifact/pr.txt
echo '{"verdict":"accepted"}' > artifact/verdict.json

gh() {
  printf '%s\n' "$2" >> "$GH_CALLS"
  case $2 in
    repos/o/r/pulls/7) cat pr ;;
    repos/o/r/commits/"$MERGE") [[ ! -e transient ]] && cat commit ;;
    *) echo unexpected request >&2; return 1 ;;
  esac
}
export -f gh
export GH_CALLS="$work/calls"
worker() {
  local rc=0
  : > calls
  bash "$repo/tools/verdict_one.sh" > worker.log 2>&1 || rc=$?
  [[ $rc == "$1" ]] || { cat worker.log; exit 1; }
}
ensure_no_credit() { [[ ! -s $CREDIT_RETRY_FILE ]] || { cat "$CREDIT_RETRY_FILE" >&2; exit 1; }; }
valid_pr() {
  jq -nc --arg h "$HEAD_SHA" --arg m "$MERGE" '{number:7,state:"closed",base:{ref:"main"},head:{sha:$h},
    merged:true,merged_by:{login:"github-actions[bot]"},merge_commit_sha:$m,changed_files:1}' > pr
}
valid_commit() {
  jq -nc --arg h "$HEAD_SHA" --arg p "$PARENT" --arg m "$MERGE" --arg b "$BLOB" --arg f "$FILE"     '{sha:$m,committer:{login:"github-actions[bot]"},parents:[{sha:$p},{sha:$h}],commit:{message:"proof (#7)"},
      files:[{filename:$f,status:"added",sha:$b}]}' > commit
}
valid_pr; valid_commit
worker 0   # ordinary closed PRs must not accrue extra reads or pending credit
[[ $(wc -l < calls) == 1 ]]; ensure_no_credit

# A separate publisher owning main never creates ordinary-writer evidence.
mkdir -p base/tools
printf 'merger_publisher_use() { return 0; }\n' > base/tools/merger_spacing.sh
rc=0
PR=7 FPATH="$FILE" MODE=new OMA_CREDIT_INTENT="$intent" bash "$repo/tools/git_merge.sh" > publisher.log 2>&1 || rc=$?
[[ $rc == 3 && ! -e $intent ]]
grep -q '^publisher owns main$' publisher.log
rm -rf base

# The old worker had authorized this exact merge before it timed out. The
# fresh worker sees GitHub's canonical response once the push actually lands.
printf '7\t%s\t%s\t%s\n' "$HEAD_SHA" "$FILE" "$BLOB" > "$intent"
jq '.state = "open" | .base.ref = "other" | .merged = false' pr > tmp; mv tmp pr
worker 0; [[ $(wc -l < calls) == 1 ]]; ensure_no_credit
valid_pr
worker 0
expected="7 $HEAD_SHA $MERGE"
[[ -s $CREDIT_RETRY_FILE && $(cat "$CREDIT_RETRY_FILE") == "$expected" ]] ||
  { echo 'late landing did not become an exact credit obligation' >&2; exit 1; }
[[ $(wc -l < calls) == 2 ]]

worker 0
[[ $(CREDIT_RETRY_FILE="$CREDIT_RETRY_FILE" python3 -I   "$repo/tools/credit_retries.py" snapshot "$work/tries.txt") == "$expected" ]]
rm -f -- "$CREDIT_RETRY_FILE"

for wrong in \
  '.parents[1].sha = .parents[0].sha' '.sha = .parents[0].sha' \
  '.committer.login = "not-our-merger"' '.commit.message = "someone else (#8)"' '.files[0].filename = "proofs/other.lean"' \
  '.files[0].sha = .parents[0].sha' '.files += .files'; do
  valid_commit
  jq "$wrong" commit > tmp; mv tmp commit
  worker 0; ensure_no_credit
done
valid_commit
for wrong in '.merged = false' '.head.sha = .merge_commit_sha' '.base.ref = "other"' \
  '.number = 8'; do
  valid_pr
  jq "$wrong" pr > tmp; mv tmp pr
  worker 0; [[ $(wc -l < calls) == 1 ]]; ensure_no_credit
done
valid_pr
# GitHub can attribute the close event to an observer other than the actual writer.
jq '.merged_by.login = "observing-maintainer"' pr > tmp; mv tmp pr
touch transient
worker 1
[[ -s $intent ]]; ensure_no_credit
rm transient
worker 0
[[ $(cat "$CREDIT_RETRY_FILE") == "$expected" ]]

# A partial but nominally successful GitHub response is not a terminal decision.
jq 'del(.merged)' pr > tmp; mv tmp pr
rm "$CREDIT_RETRY_FILE"
worker 1
[[ -s $intent ]]; ensure_no_credit
valid_pr
for missing in '.sha' '.committer.login' '.parents[1].sha' '.files[0].sha' '.files[0].filename' '.files[0].status'; do
  valid_commit
  jq "del($missing)" commit > tmp; mv tmp commit
  worker 1
  [[ -s $intent ]]; ensure_no_credit
done
valid_commit

# Carry only intents belonging to a saved/requeued review across a cold restart.
mkdir state
printf '99\t%s\t1\thttps://example.invalid/99\t0\tsuccess\tcheck-proof #7\n' "$HEAD_SHA" > "$OMA_ORDER_ROW"
printf '99.1\n' > state/done.list; : > state/queue.tsv
cp "$intent" "$work/review-rows/.credit/orphan.1"
python3 -I "$repo/tools/merger_turn.py" checkpoint "$work/review-rows" state
python3 -I "$repo/tools/merger_turn.py" restore-credit state/credit-intents.tsv cold/review-rows/.credit
cmp "$intent" cold/review-rows/.credit/99.1
[[ ! -e cold/review-rows/.credit/orphan.1 && ! -s state/done.list ]]
mkdir cold/state; cp state/queue.tsv cold/state/queue.tsv; : > cold/state/done.list
python3 -I "$repo/tools/merger_turn.py" checkpoint cold/review-rows cold/state
cmp state/credit-intents.tsv cold/state/credit-intents.tsv

# A cold runner may no longer be able to download the original batch verdict.
# Drive the actual dispatch function with the restored intent, absent artifact,
# and the same closed PR. The recovered path may only read GitHub and enqueue.
export ROOT="$work/cold" MERGER_V2=1 MERGER_V3=1
mkdir -p "$ROOT/base_1" "$ROOT/done"
ln -s "$repo/tools" "$ROOT/base_1/tools"
cp pr commit "$ROOT/base_1/"
export OMA_ORDER_ROW="$ROOT/review-rows/99.1"
# Source only the dispatch definitions; never start the production polling loop.
source <(sed -n '/^tracked_credit_intent() {/,/^refresh   #/p' "$repo/tools/merger_loop.sh" | sed '$d')
note_review_failure() { :; }
missing_batch_verdict() { echo 'unexpected missing verdict: exact closed intent was never reached' >&2; return 1; }
fixture="$work"
export fixture
gh() {
  printf '%s\n' "$2" >> "$GH_CALLS"
  case $2 in
    repos/o/r/pulls/7) cat "$fixture/pr" ;;
    repos/o/r/commits/"$MERGE") [[ ! -e $fixture/transient ]] && cat "$fixture/commit" ;;
    *) return 1 ;;
  esac
}
export -f gh
: > calls
ORDER_RETRY=0
verdict 99 "$HEAD_SHA" 1 https://example.invalid/99 0 1 success 'batch #7' batch
[[ $(cat "$CREDIT_RETRY_FILE") == "$expected" && $ORDER_RETRY == 0 && $(wc -l < calls) == 2 ]] ||
  { cat "$ROOT/work_1/late-credit.log" >&2; echo 'cold dispatcher missed exact pending credit without artifact' >&2; exit 1; }
rm "$CREDIT_RETRY_FILE"
touch transient
: > calls
ORDER_RETRY=0
verdict 99 "$HEAD_SHA" 1 https://example.invalid/99 0 1 success 'batch #7' batch
[[ -s "$ROOT/review-rows/.credit/99.1" && $ORDER_RETRY == 1 ]]
ensure_no_credit
rm transient

# The exact helper is also reached when the ordinary workflow artifact has
# expired. An existing settlement from another run is not proof of credit
# for a wire push already in flight from this row.
: > calls
ORDER_RETRY=0
verdict 99 "$HEAD_SHA" 1 https://example.invalid/99 0 1 failure 'old check' ''
[[ $(cat "$CREDIT_RETRY_FILE") == "$expected" && $ORDER_RETRY == 0 &&
   $(grep -c '^repos/' calls) == 2 ]]
rm "$CREDIT_RETRY_FILE"
mkdir -p "$ROOT/batch/99"
cp artifact/* "$ROOT/batch/99/"
touch "$ROOT/done/pr.7.$HEAD_SHA"
: > calls
ORDER_RETRY=0
verdict 99 "$HEAD_SHA" 1 https://example.invalid/99 0 1 success 'batch #7' batch
[[ $(cat "$CREDIT_RETRY_FILE") == "$expected" && $ORDER_RETRY == 0 && $(wc -l < calls) == 2 ]]
rm "$CREDIT_RETRY_FILE" "$ROOT/done/pr.7.$HEAD_SHA"

# An ordinary no-artifact row does not receive additional lookup traffic.
: > calls
ORDER_RETRY=0
OMA_ORDER_ROW="$ROOT/review-rows/100.1" verdict 100 "$HEAD_SHA" 1 https://example.invalid/100 0 1 failure 'old check' ''
[[ $(wc -l < calls) == 1 ]]; ensure_no_credit

# A refusal can queue a new review while the group is still landing. Drive
# the actual parent result handling with a synthetic worker result (no merge).
mkdir -p "$ROOT/base_2/tools" "$ROOT/remerge"
printf 'touch remerge.flag\n' > "$ROOT/base_2/tools/verdict_one.sh"
ORDER_RETRY=0
verdict 99 "$HEAD_SHA" 1 https://example.invalid/99 0 2 success 'batch #7' batch
[[ $ORDER_RETRY == 1 && -s "$ROOT/review-rows/.credit/99.1" &&
   $(cat "$ROOT/remerge/7") == 1 ]]; ensure_no_credit

# Overlapping retries can report the same exact obligation, but there is only one item to settle.
# Independent slot files exercise the real entrypoint rather than sharing its transient response file.
export OMA_ORDER_ROW="$work/cold/review-rows/99.1"
for slot in slot1 slot2; do mkdir "$slot"; cp -r pr commit artifact "$slot/"; done
(cd slot1; worker 0) & one=$!
(cd slot2; worker 0) & two=$!
wait "$one"; wait "$two"
[[ $(python3 -I "$repo/tools/credit_retries.py" snapshot) == "$expected" ]]

echo 'Verified late exact credit, transient retry, fail-closed checks, checkpoint, and concurrent deduplication.'
