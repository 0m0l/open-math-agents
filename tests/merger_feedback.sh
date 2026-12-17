#!/usr/bin/env bash
# Called by test_filed_early.py with a local PR, fake gh and real Git checkouts.
set -eo pipefail
[[ -n ${ROOT:-} && $ROOT -ef . && -f bin/gh && -d work_1/artifact && ${REPO:-} == example/test ]] || exit 2
mv work_1/base base_1
cp "$repo"/tools/{verdict_one,gh_get,merger_spacing}.sh base_1/tools/
echo 'exit 0' > base_1/tools/credit.sh
sed -i 's|/tmp/oma-comment-gate|$ROOT/gate|' base_1/tools/verdict_one.sh
mkdir batch
id=b7-${HEAD_SHA:0:12}
mv work_1/artifact "batch/$id"
source <(sed -n '/^verdict() {/,/^}/p; /^state_save() {/,/^LAST_STATE=0/p' "$repo/tools/merger_loop.sh")
gh() {
  if [[ $1 == run && $2 == download ]]; then
    mkdir -p "$W/artifact"
    echo 7 > "$W/artifact/pr.txt"
    echo '{"verdict":"rejected","reason":"proof failed"}' > "$W/artifact/verdict.json"
  else
    command gh "$@"
  fi
}
batch() { (set +e; verdict "$id" "$HEAD_SHA" 3 url 0 1 success 'batch #7' batch); }
individual() { (set +e; verdict 111 "$HEAD_SHA" 1 url 0 1 failure 'check-proof #7' ''); }
iso() { echo "$1"; }
END=$(( $(date +%s) + 600 ))
git init -q --bare remote
runner() {
  export ORDER_ROWS="$ROOT/review-rows" CREDIT_RETRY_FILE="$ROOT/credit_retry.txt"
  mkdir -p base/tools remerge done "$ORDER_ROWS"
  git -C base init -q
  git -C base remote add origin "file://$ROOT/remote"
  cp "$repo/tools/"{credit_retries,merger_turn}.py base/tools
  touch queue.tsv vlog.txt merger_out.txt "$CREDIT_RETRY_FILE" publications.tsv
}
cold() {
  rm -rf done base queue.tsv review-locks feedback.jsonl rejected.txt reasons.jsonl verdicts.log work_1
  runner
  state_load
  grep -q "$id" queue.tsv
}
runner
printf '%s\t%s\t3\thttps://github.com/example/test/actions/runs/900#pr-7-%.12s\t2026-11-28T00:00:00Z\tsuccess\tbatch #7\tbatch\n' "$id" "$HEAD_SHA" "$HEAD_SHA" > queue.tsv
state_save
receipt="done/pr.7.$HEAD_SHA"
# Stop the API fallback at its first merge attempt. It must not have
# announced acceptance before the endpoint confirms the merge.
mv bin/gh bin/gh.original
cat > bin/gh <<'MOCK'
#!/bin/sh
case "$*" in
  *"/merge "*) touch "$ROOT/attempt"; exit 75 ;;
  *) exec "$ROOT/bin/gh.original" "$@" ;;
esac
MOCK
chmod +x bin/gh
note_review_failure() { :; }
batch
[[ -e attempt && ! -e $receipt && $(grep -c /comments gh.log) == 0 ]]
mv bin/gh.original bin/gh
# A kill just before the atomic receipt cannot leave public feedback.
(
  mv() { if [[ ${!#} == "$ROOT/$receipt" ]]; then kill -KILL "$BASHPID"; fi; command mv "$@"; }
  individual
) && exit 1 || [[ $? == 137 ]]
[[ ! -e $receipt && ! -s rejected.txt ]]
[[ $(grep -c /comments gh.log) == 0 ]]
individual
[[ -s $receipt ]]
git -C base remote set-url --push origin "file://$ROOT/no-push"
state_save
deliver_notices
[[ ! -s rejected.txt && ! -s feedback.jsonl ]]
git -C base remote set-url --push origin "file://$ROOT/remote"
cold
[[ ! -e $receipt ]]
batch
grep -q '/merge ' gh.log
grep -q ACCEPTED "$receipt"
[[ $(grep -c /comments gh.log) == 0 ]]
# A successful merge visible before the checkpoint stops a later rejection.
cold
cp pr.json open.json
jq '.state="closed" | .merged=true' open.json > pr.json
individual
[[ ! -s $receipt && ! -s rejected.txt && $(grep -c /comments gh.log) == 0 ]]
mv open.json pr.json
# Independent open-PR control. Save a rejection, then kill the publisher
# after GitHub has observed it but before it acknowledges the notification.
cold
individual
state_save
(
  gh() { command gh "$@"; kill -KILL "$BASHPID"; }
  deliver_notices
) && exit 1 || [[ $? == 137 ]]
grep -q REJECTED gh.log
cold
grep -qx 7 rejected.txt
grep -q 'proof failed' reasons.jsonl
batch
[[ $(grep -c '/merge ' gh.log) == 1 ]]
[[ $(grep -c ACCEPTED gh.log) == 0 ]]
# A refused write retries only delivery. An opt-in on an old head cannot
# authorize closing its replacement when the checkpoint becomes visible.
jq -c '.action="close"' "$receipt" > update
mv update "$receipt"
state_save
( gh() { return 1; }; deliver_notices )
jq -e '.attempts==1' "$receipt" >/dev/null
state_save
# A comment followed by a failed PR read retries the close alone.
( gh() { [[ $2 != */pulls/7 ]] && command gh "$@"; }; deliver_notices )
jq -e '.posted and .attempts==2' "$receipt" >/dev/null
state_save
before=$(grep -c /comments gh.log)
jq '.body="close_if_rejected=true" | .head.sha=("b"*40)' pr.json > update
mv update pr.json
deliver_notices
[[ -e $receipt && ! -s $receipt && $(grep -c state=closed gh.log) == 0 ]]
[[ $(grep -c /comments gh.log) == "$before" ]]
state_save
cold
[[ -e $receipt && ! -s feedback.jsonl ]]
