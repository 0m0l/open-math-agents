#!/usr/bin/env bash
# PB4, the [batch] lane through the publisher (.github/publisher-lanes "use <expiry>" on main): tools/batch_pr.sh against
# a local origin, a stub checker, gh and credit (as tests/test_batch_pr.sh) and a stub of the decision store's CLI and
# the publisher (tests/publisher_stub.py). The landing commit is planned and offered as ONE row (lane batch, ref_key the
# pull request, parents [its head], the accepted files in phase order, checked_base); merged: the comment, credit and
# holds run on the publisher's commit; returned whole when one member fails at the publisher (another writer landed one
# of its files first): planned again without it and offered again; not decided in time, or the offer refused: left open
# as after a refused push; a group of the loop (--land-group): each member its own row; the control off: the batch
# pushes itself as before and the store is never asked. Run: bash tests/test_publisher_lanes_batch.sh
set -uo pipefail
# (each case changes the stubbed search: the list shared between jobs, tools/batch_lib.sh shared_open_batches, is
# tested in tests/test_open_share.sh)
export BATCH_LIST_SHARE=0
unset CHECK_MEM_ALONE CHECK_MEM
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
trap 'rm -rf "$fx"' EXIT
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE=http://127.0.0.1:9   # no site: tools/site_batch.sh (in the loop) finds it not live
export BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0   # the open-batch listing's pauses (tools/batch_lib.sh list_open_batches)

# stub gh: the pull request, the comment and the close are recorded
mkdir -p "$fx/bin"
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
args=" \$* "
if [[ \$args == *" -X POST "*"/comments "* ]]; then
  dest="$fx/comment.json"; [[ \$args == *"/issues/8/comments "* ]] && dest="$fx/comment.8.json"
  for (( i=1; i<=\$#; i++ )); do [[ \${!i} == --input ]] && { j=\$((i+1)); cp "\${!j}" "\$dest"; }; done; echo '{}'; exit 0
fi
if [[ \$args == *" -X PATCH "* ]]; then echo closed >> "$fx/closed"; echo '{}'; exit 0; fi
if [[ \$args == *"search/issues"* ]]; then cat "$fx/search.txt" 2>/dev/null || echo 7; exit 0; fi
if [[ \$args == *"repos/o/r/pulls/7 "* ]]; then cat "$fx/pr.json"; exit 0; fi
if [[ \$args == *"repos/o/r/pulls/8 "* ]]; then cat "$fx/pr8.json"; exit 0; fi
# (r7, r8: the comments, read by the report sweep, page by page: none)
if [[ \$args == *"repos/o/r/issues/"*"/comments?"* ]]; then echo '[]'; exit 0; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"
export PATH="$fx/bin:$PATH"
# remote_shim <dir>: git and gh on PATH there, each call that reaches a remote logged to $RC_LOG ("git fetch", "gh api"...)
# (git's own lazy fetches in a blob-less clone do NOT go through PATH: git runs its fetch from its exec path; PARTIAL=1
# setups count them at origin, $UP_LOG), then the real one run
remote_shim() {
  local d=$1 real_git real_gh
  real_git=$(command -v git); real_gh=$(command -v gh)
  mkdir -p "$d"
  cat > "$d/git" <<EOF
#!/usr/bin/env bash
a=("\$@"); i=0; sub=""
while (( i < \${#a[@]} )); do case \${a[i]} in -C|-c|--git-dir|--work-tree|--namespace) i=\$((i + 2)) ;; -*) i=\$((i + 1)) ;; *) sub=\${a[i]}; break ;; esac; done
case \$sub in fetch|ls-remote|push|pull|clone|fetch-pack|send-pack|archive) [[ -z \${RC_LOG:-} ]] || echo "git \$sub" >> "\$RC_LOG" ;; esac
exec "$real_git" "\$@"
EOF
  printf '#!/usr/bin/env bash\n[[ -z ${RC_LOG:-} ]] || echo "gh $1" >> "$RC_LOG"\nexec "%s" "$@"\n' "$real_gh" > "$d/gh"
  chmod +x "$d/git" "$d/gh"
}

# stub checker (tools/batch_check.sh commit <dir> <pr> <commit>): the file the commit adds is rejected if main ($WS's
# HEAD) has it, if it says sorry, or if it is a proof whose statement is not in the checked tree; else accepted. Its
# times line goes to standard error as tools/batch_check.sh's does; FAULT_ONCE: that file's first check is a fault.
cat > "$fx/check.sh" <<'EOF'
#!/usr/bin/env bash
c=$4; f=$(git -C "$WS" diff --name-only "$c^" "$c")
if [[ $f == "${FAULT_ONCE:-}" && ! -e $BC/fault-once ]]; then
  touch "$BC/fault-once"; echo 'check times: wall=9.00 total=8.90' >&2; echo '{"verdict":"fault","reason":"simulated"}'; exit 0
fi
echo 'check times: wall=0.50 cpu=0.40 maxrss_mb=12 lint=0.10 total=0.45' >&2
[[ -n ${DEFER_ON:-} && $f == "$DEFER_ON" ]] && { echo '{"verdict":"defer","reason":"could not read the proof on main"}'; exit 0; }
if [[ -n ${ACCEPT_ALL:-} ]]; then [[ -n ${MOVE_MAIN_ON:-} && $f == "$MOVE_MAIN_ON" ]] && bash "$MOVE_MAIN_SCRIPT"; echo '{"verdict":"accepted","reason":""}'; exit 0; fi
if git -C "$WS" cat-file -e "HEAD:$f" 2>/dev/null; then echo '{"verdict":"rejected","reason":"already on main"}'; exit 0; fi
if git -C "$WS" show "$c:$f" | grep -q sorry; then echo '{"verdict":"rejected","reason":"uses sorry"}'; exit 0; fi
id=$(basename "$f" .lean); pre=""
case "$f" in
  reductions/*) tgt=${id%.R*}; if [[ $tgt =~ ^(.+\.R[0-9]+)\.H[0-9]+$ ]]; then pre=reductions/${BASH_REMATCH[1]}.lean; else pre=statements/$tgt.lean; fi ;;
  proofs/*) if [[ $id =~ ^(.+\.R[0-9]+)\.H[0-9]+$ ]]; then pre=reductions/${BASH_REMATCH[1]}.lean; else pre=statements/$id.lean; fi ;;
esac
if [[ -n $pre && " ${FC_IDS:-} " != *" $id "* ]] && ! git -C "$WS" cat-file -e "$c:$pre" 2>/dev/null; then echo '{"verdict":"rejected","reason":"no statement"}'; exit 0; fi
[[ -n ${MOVE_MAIN_ON:-} && $f == "$MOVE_MAIN_ON" ]] && bash "$MOVE_MAIN_SCRIPT"
[[ -n ${MOVE_HEAD_ON:-} && $f == "$MOVE_HEAD_ON" ]] && jq '.head.sha = "0000000000000000000000000000000000000000"' "$PR_JSON" > "$PR_JSON.n" && mv "$PR_JSON.n" "$PR_JSON"
echo '{"verdict":"accepted","reason":""}'
EOF
export CHECK="$fx/check.sh" PR_JSON="$fx/pr.json"
# the site's list of open pull requests (filing order): none waiting, unless a test says otherwise
echo '{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}' > "$fx/order.json"; export BATCH_ORDER_FILE="$fx/order.json"
echo '{"earliest": {}}' > "$fx/receipts.json"; export BATCH_RECEIPTS_FILE="$fx/receipts.json"   # the site's queue: no receipts

# The blob-less partial clone of production (tools/batch_lib.sh publisher_lanes_on reads .github/publisher-lanes from main:
# a blob not in the clone is fetched from origin, one upload-pack, which a PATH shim never sees)
partial_origin() { git --git-dir="$1" config uploadpack.allowFilter true; git --git-dir="$1" config uploadpack.allowAnySHA1InWant true; }
printf '#!/usr/bin/env bash\n[[ -z ${UP_LOG:-} ]] || echo upload-pack >> "$UP_LOG"\nexec git-upload-pack "$@"\n' > "$fx/upload-pack"; chmod +x "$fx/upload-pack"
# workflow_sparse: the sparse set the batch job's "Main with history" step gives its clone (.github/workflows/batch-pr.yml)
workflow_sparse() {
  sed -nE 's/^ *git -C "\$WS" sparse-checkout set (.*)$/\1/p' "$here/.github/workflows/batch-pr.yml" | head -1
}
setup() {  # main: statements/old.lean, statements/s2.lean, a stub credit; PR 7 head: the batch
  rm -rf "$fx/origin.git" "$fx/seed" "$fx/ws" "$fx/bc" "$fx/comment.json" "$fx/closed" "$fx/credits.log" "$fx/pending"
  git init -q --bare -b main "$fx/origin.git"
  git init -q -b main "$fx/seed"
  mkdir -p "$fx/seed/tools" "$fx/seed/data" "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/reductions"
  cat > "$fx/seed/tools/credit.sh" <<EOF
#!/usr/bin/env bash
f=\$(jq -r ".[0].filename" "\$CREDIT_FILES")
echo "\$1 \$f \$(jq -r .html_url "\$CREDIT_PR") \$MERGE_SHA" >> $fx/credits.log
if [[ -e $fx/pending && \$f == proofs/new.lean ]]; then echo '{"error":"not_formalized_yet"}'; else echo '{"ok":true}'; fi
EOF
  echo '{}' > "$fx/seed/data/catalog.json"
  echo "old" > "$fx/seed/statements/old.lean"; echo "s2" > "$fx/seed/statements/s2.lean"
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" git -C "$fx/seed" commit -qm main   # statements long on main
  if [[ -n ${FRESH:-} ]]; then echo "fresh" > "$fx/seed/statements/fresh.lean"; git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm "a statement lands now"; fi
  git -C "$fx/seed" push -q "file://$fx/origin.git" main
  git -C "$fx/seed" checkout -q -b batch
  echo "new statement" > "$fx/seed/statements/new.lean"     # accepted
  echo "proof of new" > "$fx/seed/proofs/new.lean"          # accepted: its statement travels with it
  echo "proof of s2" > "$fx/seed/proofs/s2.lean"            # accepted (statement on main)
  echo "orphan" > "$fx/seed/proofs/orphan.lean"             # rejected: no statement
  echo "again" > "$fx/seed/statements/old.lean"             # rejected: already on main (modified statement)
  echo "sorry" > "$fx/seed/statements/bad.lean"             # rejected: sorry
  echo "notes" > "$fx/seed/README.md"                       # rejected: not a submission
  if [[ -n ${WITH_FC:-} ]]; then echo "fc proof" > "$fx/seed/proofs/Erdos1.lean"; fi
  if [[ -n ${FRESH:-} ]]; then echo "proof of fresh" > "$fx/seed/proofs/fresh.lean"; fi
  if [[ -n ${WITH_ODD:-} ]]; then echo "odd" > "$fx/seed/notes@x|y.md"; fi
  if [[ -n ${WITH_REDUCTION:-} ]]; then echo "r" > "$fx/seed/reductions/s2.R1.lean"; echo "step" > "$fx/seed/proofs/s2.R1.H1.lean"; fi
  git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm batch
  git -C "$fx/seed" push -q "file://$fx/origin.git" "HEAD:refs/pull/7/head"
  head=$(git -C "$fx/seed" rev-parse HEAD)
  jq -n --arg h "$head" --arg t "${TITLE:-[batch] seven files}" --arg u "${AUTHOR:-Alice}" \
    '{number: 7, state: "open", title: $t, user: {login: $u}, base: {ref: "main"}, head: {sha: $h}, html_url: "https://github.com/o/r/pull/7", created_at: "2026-12-01T00:00:00Z", body: ""}' > "$fx/pr.json"
  # (FULL_CLONE: no promisor, so no object is fetched lazily: what the lane reads, it must have fetched)
  local filter=(--filter=blob:none); [[ -z ${FULL_CLONE:-} ]] || filter=()
  # (PARTIAL=1: origin serves filters, so the clone is a real blob-less partial clone as in production (without
  # uploadpack.allowFilter git ignores --filter and clones everything), and every upload-pack origin runs for this clone,
  # its lazy fetches included (they do not go through PATH), is logged to $UP_LOG; the clone and checkout as batch-pr.yml
  # makes them (workflow_sparse))
  [[ -z ${PARTIAL:-} ]] || partial_origin "$fx/origin.git"
  git clone -q "${filter[@]}" --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
  git -C "$fx/ws" rev-list --objects --missing=print --all | grep -c '^?' > "$fx/missing-at-clone" || :
  # shellcheck disable=SC2046
  git -C "$fx/ws" sparse-checkout set $(workflow_sparse)
  [[ -z ${PARTIAL:-} ]] || git -C "$fx/ws" config remote.origin.uploadpack "$fx/upload-pack"
  git -C "$fx/ws" checkout -q main
  mkdir -p "$fx/repo/.github" "$fx/repo/tools"
  cp "$here/tools/batch_pr.sh" "$here/tools/batch_lib.sh" "$here/tools/gh_get.sh" "$here/tools/credit_retries.py" "$here/tools/writer_admission.py" "$fx/repo/tools/"
}
run() { WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err"; }
export PUB="$fx/pub" PUB_ORIGIN="$fx/origin.git" PUBLISHER_CLI="python3 -I $here/tests/publisher_stub.py" LANE_WAIT_SLICE=1
lanes() {  # <mode line>: .github/publisher-lanes on origin's main (a commit of its own); the stub's state emptied
  local d; d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/.github"
  printf '%s\n' "$1" > "$d/c/.github/publisher-lanes"; git -C "$d/c" add -A && git -C "$d/c" commit -qm lanes && git -C "$d/c" push -q origin main
  rm -rf "$d" "$PUB"; mkdir -p "$PUB"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
}
ON="use 4102444800"
offers() { jq -c "$1" "$PUB/offers.log"; }
body() { jq -r .body "$fx/comment.json" 2>/dev/null; }
# (a push gap that would hold a push of the batch's own for 15 minutes: never waited for through the publisher)
export BATCH_PUSH_GAP=900 BATCH_PUSH_STAMP="$fx/stamp"

# P1. One row, merged: the publisher's two-parent commit is the landing; credit and comment on it.
setup; lanes "$ON"; date +%s > "$fx/stamp"
echo publish > "$PUB/answers"
run || fail "P1: $(tail -5 "$fx/err")"
[[ $(wc -l < "$PUB/offers.log") == 1 ]] || fail "P1: one offer: $(cat "$PUB/offers.log" 2>/dev/null)"
offers 'select(.lane == "batch" and .key == "7" and .head == "'"$head"'" and .parents == ["'"$head"'"] and .checked_base == "'"$main0"'"
  and [.files[].path] == ["statements/new.lean", "proofs/new.lean", "proofs/s2.lean"] and (.files | all(.mode == "new" and (.blob | test("^[0-9a-f]{40}$"))))
  and .at == "2026-12-01T00:00:00Z" and .objects_ref == "refs/pull/7/head" and (.message | startswith("[batch] 3 files from @Alice (#7)")))' | grep -q . || fail "P1: the request: $(cat "$PUB/offers.log")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(awk '{ print $3 }' "$PUB/published.log") == "$tip" && $(git --git-dir="$fx/origin.git" log -1 --format=%P "$tip") == "$main0 $head" ]] || fail "P1: main is not the publisher's two-parent commit"
grep -qF "7 proofs/s2.lean https://github.com/o/r/pull/7#proofs/s2.lean $tip" "$fx/credits.log" || fail "P1: credit: $(cat "$fx/credits.log" 2>/dev/null)"
grep -qF '3 merged in' <<< "$(body)" && grep -qF '`proofs/s2.lean` | merged |' <<< "$(body)" || fail "P1: comment: $(body)"
! grep -q 'push gap\|merger.s turn' "$fx/err" || fail "P1: a push gap or the merger's turn waited for"
# (the lane credited the row's files itself: the store's credit of exactly those files is settled, by the commit, once;
# proofs/new.lean's credit is held (its statement is new): not settled until the sweep credits it)
[[ $(sort "$PUB/settles.log" 2>/dev/null | tr '\n' ' ') == "batch $tip proofs/s2.lean batch $tip statements/new.lean " ]] ||
  fail "P1: settle: $(cat "$PUB/settles.log" 2>/dev/null)"

# P1b. The publisher builds its commit in a clone of its own (as tools/writer_publish.py does): the lane fetches it
# before the credit and the holds read it and its first parent (a clone that fetches nothing lazily).
FULL_CLONE=1 setup; lanes "$ON"
echo "publish elsewhere" > "$PUB/answers"
run || fail "P1b: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(awk '{ print $3 }' "$PUB/published.log") == "$tip" ]] || fail "P1b: not the publisher's commit"
grep -qF "7 proofs/s2.lean https://github.com/o/r/pull/7#proofs/s2.lean $tip" "$fx/credits.log" || fail "P1b: credit: $(cat "$fx/credits.log" 2>/dev/null) $(tail -3 "$fx/err")"
grep -qF '3 merged in' <<< "$(body)" || fail "P1b: comment: $(body)"

# P2. Returned whole: another writer lands proofs/s2.lean first, so the publisher's re-validation fails one member and
# returns the row; the batch is planned again on the new main without that file and offered again: the rest lands.
setup; lanes "$ON"
printf '%s\n' "intrude proofs/s2.lean someone-elses-proof" check > "$PUB/answers"
run || fail "P2: $(tail -5 "$fx/err")"
[[ $(wc -l < "$PUB/offers.log") == 2 ]] || fail "P2: two offers: $(cat "$PUB/offers.log")"
[[ $(offers '[.files[].path] | join(" ")' | tr -d '"' | tr '\n' '|') == "statements/new.lean proofs/new.lean proofs/s2.lean|statements/new.lean proofs/new.lean|" ]] ||
  fail "P2: the second offer without the file: $(offers '[.files[].path]')"
grep -q '#7: returned whole by the publisher (inputs: proofs/s2.lean is on main): planned again on main' "$fx/err" || fail "P2: not logged: $(grep '#7' "$fx/err")"
# (round 3: checked_base is the main the files were checked on, START, in both offers, not the main the second was
# planned on after another writer moved it)
[[ $(offers '.checked_base' | sort -u | tr -d '"') == "$main0" ]] || fail "P2: checked_base: $(offers '.checked_base')"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(git --git-dir="$fx/origin.git" diff --name-only "$tip^1" "$tip" | sort | tr '\n' ' ') == "proofs/new.lean statements/new.lean " && $(git --git-dir="$fx/origin.git" rev-parse "$tip^2") == "$head" ]] || fail "P2: landed"
grep -qF '`proofs/s2.lean` | rejected | landed on main from another pull request while this batch was checked' <<< "$(body)" || fail "P2: comment: $(body)"

# P3. Not decided in time: left open as after a refused push (nothing merged, not closed); its row stays in the store.
setup; lanes "$ON"
rc=0; BATCH_LANE_WAIT=2 run || rc=$?
[[ $rc == 1 ]] || fail "P3: left open is exit 1, as a refused push: rc $rc"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "P3: merged or closed"
# (r7, Codex/Neon B2: the publisher may still land it: the report never says "nothing was merged")
grep -q '#7: offered, not merged within 2s: left open' "$fx/err" && grep -qF 'offered to the publisher, which has not decided yet' <<< "$(body)" &&
  ! grep -qF 'nothing was merged' <<< "$(body)" || fail "P3: $(grep '#7' "$fx/err") / $(body)"
[[ ! -s $fx/credits.log ]] || fail "P3: credited"
# P3b (r7, Codex/Neon B2; r8). The publisher lands the row after the run stopped waiting: the head is sealed as merged,
# and the run's report said nothing had landed. r8: nothing was written before the offer (no ref, no push: the
# obligation is the landing's own "Unlanded:" line, carried by the row's message); the sweep derives the report from
# the landing (the files merged, the others, "send again"), and a second sweep posts nothing.
[[ -z $(git --git-dir="$fx/origin.git" for-each-ref refs/tags/batch-credit/notify refs/tags/batch-credit/notified) ]] ||
  fail "P3b: a report record ref was written"
echo publish > "$PUB/answers"; WS="$fx/ws" $PUBLISHER_CLI wait batch 7 "$head" 5 > /dev/null || fail "P3b: the late landing"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(git --git-dir="$fx/origin.git" rev-parse "$tip^2") == "$head" ]] || fail "P3b: not landed by the publisher"
want=$(printf '%s\0' README.md proofs/orphan.lean statements/bad.lean statements/old.lean | (source "$here/tools/batch_lib.sh"; report_py digest))
# (r9: with the merge base the check listed the head's files from)
mb=$(git --git-dir="$fx/origin.git" merge-base "$tip^1" "$head")
git --git-dir="$fx/origin.git" log -1 --format=%B "$tip" | grep -qxF "Unlanded: #7 $head $want $mb" ||
  fail "P3b: the landing names the report it owes: $(git --git-dir="$fx/origin.git" log -1 --format=%B "$tip" | tail -3) / $want"
rm -f "$fx/comment.json"
WS="$fx/ws" BC="$fx/bc.sweep" BATCH_NOTIFY_GRACE=0 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "P3b: sweep: $(tail -5 "$fx/err")"
for want in "3 merged in $tip" '`proofs/s2.lean` | merged |' '`proofs/orphan.lean` | not merged | not in this landing' 'Files not merged can be sent again' \
            "<!-- batch-landed $head $tip "; do
  grep -qF -- "$want" <<< "$(body)" || fail "P3b: the sweep's report lacks $want: $(body) $(tail -3 "$fx/err")"
done
rm -f "$fx/comment.json"
WS="$fx/ws" BC="$fx/bc.sweep" BATCH_NOTIFY_GRACE=0 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "P3b: sweep 2"
[[ ! -e $fx/comment.json ]] || fail "P3b: the second sweep posted again: $(body)"

# P4. The offer refused (admission closed): not waited for, left open.
setup; lanes "$ON"; echo closed > "$PUB/offer_answer"
rc=0; run || rc=$?; [[ $rc == 1 ]] || fail "P4: rc $rc"
[[ ! -e $PUB/waits.log && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "P4: waited, merged or closed"
grep -q '#7: the publisher took no row (closed): left open' "$fx/err" || fail "P4: not logged"

# P5. The loop's group (--land-group): each checked member offered as its own row; merged, credited and reported as in a
# group push.
setup; lanes "$ON"
rc=0; WS="$fx/ws" BC="$fx/bc.7" BATCH_DEFER=1 LANES=2 bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err" || rc=$?
[[ $rc == 10 ]] || fail "P5: checked and saved: rc $rc $(tail -3 "$fx/err")"
echo publish > "$PUB/answers"
# (round 3: members run in parallel in one clone: each fetches main into a ref of its own, never refs/batch/main, which
# the others would race on; a git wrapper records any member's fetch into refs/batch/main)
real_git=$(command -v git); mkdir -p "$fx/gitshim"; rm -f "$fx/member-fetches"
printf '#!/bin/sh
if [ -n "$BATCH_LANE_ONE" ] && [ "$BATCH_LANE_ONE" != 0 ]; then case "$*" in *fetch*refs/batch/main*) echo "$*" >> "%s/member-fetches";; esac; fi
exec "%s" "$@"
' "$fx" "$real_git" > "$fx/gitshim/git"
chmod +x "$fx/gitshim/git"
PATH="$fx/gitshim:$PATH" WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --land-group 7 > "$fx/out" 2> "$fx/err" || fail "P5: $(tail -5 "$fx/err")"
[[ ! -e $fx/member-fetches ]] || fail "P5: a member fetched into refs/batch/main: $(cat "$fx/member-fetches")"
[[ -z $(git -C "$fx/ws" for-each-ref refs/batch/lane/) ]] || fail "P5: a member's own main ref was left behind"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(wc -l < "$PUB/offers.log") == 1 && $(git --git-dir="$fx/origin.git" log -1 --format=%P "$tip") == "$main0 $head" ]] || fail "P5: $(cat "$PUB/offers.log") $(tail -5 "$fx/err")"
grep -qx "MERGED=$tip" "$fx/bc.7/land.sh" && grep -q 'publisher lanes: 1 batches offered' "$fx/err" || fail "P5: land.sh: $(cat "$fx/bc.7/land.sh" 2>/dev/null)"
# (r8: the member's land.try.sh keeps PATHS, STATUS, KIND and N, which lane_landed_from sets from the landing: the resume
# sources them, so the STATUS the landing gave each file (r7's fix) survives into its credit and report)
for v in PATHS STATUS KIND; do grep -q "^declare -a $v=" "$fx/bc.7/land.sh" || fail "P5: land.sh lacks $v: $(cat "$fx/bc.7/land.sh")"; done
grep -qx 'N=7' "$fx/bc.7/land.sh" || fail "P5: land.sh N: $(grep '^N=' "$fx/bc.7/land.sh")"
(source "$fx/bc.7/land.sh"; [[ ${#PATHS[@]} == "$N" && ${#STATUS[@]} == "$N" && ${#KIND[@]} == "$N" ]]) || fail "P5: land.sh arrays"
grep -qF "7 proofs/s2.lean https://github.com/o/r/pull/7#proofs/s2.lean $tip" "$fx/credits.log" && grep -qF '3 merged in' <<< "$(body)" || fail "P5: credit / comment"
# a member the publisher does not decide in time: left open (PUSH_FAILED), nothing merged
setup; lanes "$ON"
WS="$fx/ws" BC="$fx/bc.7" BATCH_DEFER=1 LANES=2 bash "$fx/repo/tools/batch_pr.sh" 7 > /dev/null 2>&1
BATCH_LANE_WAIT=2 WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --land-group 7 > "$fx/out" 2> "$fx/err" || fail "P5b: $(tail -5 "$fx/err")"
grep -qx 'PUSH_FAILED=1' "$fx/bc.7/land.sh" && [[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "P5b: $(cat "$fx/bc.7/land.sh")"

# P7. The offer answered conflict (this head's row is in the store already, from an earlier offer with other files):
# the stored row is the one the publisher lands, so what is credited, settled and reported is that commit's files, not
# this run's plan.
setup; lanes "$ON"
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; git -C "$d/c" fetch -q origin "refs/pull/7/head"
git -C "$d/c" checkout -q origin/main 2>/dev/null || git -C "$d/c" checkout -q main
git -C "$d/c" checkout -q "$head" -- proofs/s2.lean
stored=$(git -C "$d/c" commit-tree "$(git -C "$d/c" write-tree)" -p "$main0" -p "$head" -m "[batch] 1 files from @Alice (#7)")
git -C "$d/c" push -q origin "$stored:refs/heads/side"; rm -rf "$d"   # (fetchable; the lane fetches it by its id)
echo conflict > "$PUB/offer_answer"; echo "merged $stored" > "$PUB/answers"
run || fail "P7: $(tail -5 "$fx/err")"
[[ $(awk '{ print $2 }' "$fx/credits.log" 2>/dev/null | tr '\n' ' ') == "proofs/s2.lean " ]] || fail "P7: credited: $(cat "$fx/credits.log" 2>/dev/null)"
[[ $(cat "$PUB/settles.log" 2>/dev/null) == "batch $stored proofs/s2.lean" ]] || fail "P7: settled: $(cat "$PUB/settles.log" 2>/dev/null)"
grep -qF '1 merged in' <<< "$(body)" && grep -qF '`statements/new.lean` | rejected | not in the row the publisher landed' <<< "$(body)" || fail "P7: comment: $(body)"

# P8. The loop's group, planned while the lanes were off: its push is refused (GitHub failing) and the lanes go on
# meanwhile. The next attempt reads the switch again and offers each member to the publisher; the group never pushes
# after the switch.
setup; lanes "off 4102444800"; rm -f "$fx/stamp"
rc=0; WS="$fx/ws" BC="$fx/bc.7" BATCH_DEFER=1 LANES=2 bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err" || rc=$?
[[ $rc == 10 ]] || fail "P8: checked and saved: rc $rc"
echo publish > "$PUB/answers"
touch "$fx/refuse-once"
# (the hook switches the lanes on itself, a push of its own from a clean environment, before it refuses: the switch is
# on main before the lane's next try, whatever the timing)
cat > "$fx/flip.sh" <<EOT
d=\$(mktemp -d); git clone -q "file://$fx/origin.git" "\$d/c"; printf '%s\\n' "$ON" > "\$d/c/.github/publisher-lanes"
git -C "\$d/c" -c user.name=t -c user.email=t@t commit -qam "lanes on" && git -C "\$d/c" push -q origin main; rm -rf "\$d"
EOT
printf '#!/bin/sh\nwhile read -r o n r; do\n  if [ "$r" = refs/heads/main ] && [ -e "%s/refuse-once" ]; then rm -f "%s/refuse-once"; env -i PATH="$PATH" HOME="$HOME" bash "%s/flip.sh" >&2; echo "simulated outage" >&2; exit 1; fi\ndone\n' "$fx" "$fx" "$fx" > "$fx/origin.git/hooks/pre-receive"
chmod +x "$fx/origin.git/hooks/pre-receive"
WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --land-group 7 > "$fx/out" 2> "$fx/err" || fail "P8: $(tail -5 "$fx/err")"
rm -f "$fx/origin.git/hooks/pre-receive"
grep -q 'group push 1 refused' "$fx/err" || fail "P8: the first push was not refused: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(wc -l < "$PUB/offers.log" 2>/dev/null) == 1 && $(awk '{ print $3 }' "$PUB/published.log" 2>/dev/null) == "$tip" ]] ||
  fail "P8: not offered to the publisher after the switch: $(grep -E 'publisher|push' "$fx/err" | tail -3)"
[[ $(git --git-dir="$fx/origin.git" log --format=%s "$main0..$tip" | grep -c '^\[batch\]') == 1 ]] || fail "P8: pushed by the group too"

# P9 (round 3). Returned for ONE file ("returned <reason> <path>"): that file is not merged from this batch (its reason
# reported) and the rest is offered again at once, without it; it lands.
setup; lanes "$ON"
printf '%s\n' "returned not-shorter proofs/s2.lean" publish > "$PUB/answers"
run || fail "P9: $(tail -5 "$fx/err")"
[[ $(offers '[.files[].path] | join(" ")' | tr -d '"' | tr '\n' '|') == "statements/new.lean proofs/new.lean proofs/s2.lean|statements/new.lean proofs/new.lean|" ]] ||
  fail "P9: the second offer still holds the returned file: $(offers '[.files[].path]')"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(git --git-dir="$fx/origin.git" diff --name-only "$tip^1" "$tip" | sort | tr '\n' ' ') == "proofs/new.lean statements/new.lean " ]] || fail "P9: landed"
grep -qF '`proofs/s2.lean` | rejected | the publisher could not land it on main as it is now (not-shorter)' <<< "$(body)" || fail "P9: comment: $(body)"

# (P9b, round 10: "returned crossed <path>" offered the whole batch again. Round 11: the store splits no row any more,
# and the publisher never answers crossed.)

# P10 (round 3). The lanes' switch goes off between two offers (the publisher returned the first): nothing more is
# offered; the landing goes back to pushing itself, on the new main, as with the switch off.
setup; lanes "$ON"
echo "switchoff returned publisher-off" > "$PUB/answers"
BATCH_PUSH_GAP=0 BATCH_LANE_WAIT=5 run || fail "P10: $(tail -5 "$fx/err")"
[[ $(wc -l < "$PUB/offers.log") == 1 ]] || fail "P10: offered again after the switch went off: $(wc -l < "$PUB/offers.log")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(git --git-dir="$fx/origin.git" log -1 --format=%s "$tip") == "[batch] 3 files from @Alice (#7)" &&
   $(git --git-dir="$fx/origin.git" rev-parse "$tip^2") == "$head" && ! -s $PUB/published.log.lane ]] || fail "P10: not pushed by the batch itself: $(tail -3 "$fx/err")"
grep -q "#7: the lanes' switch went off: not offered again" "$fx/err" || fail "P10: not logged"

# P11 (round 3; round 6; round 7). The sweeps with the lanes' switch never on, no PUBLISHER_CLI, and the store's secret
# set to a 028-only store (OMA_TEST_028_URL, when the test has one; else no secret at all): nothing is ever asked of the
# store and nothing is settled (7107831 asked it because the secret was set; a9a927c read the catalog once per sweep).
setup; lanes "off 4102444800"
BATCH_PUSH_GAP=0 run || fail "P11: the batch: $(tail -5 "$fx/err")"
real_python=$(command -v python3)
mkdir -p "$fx/shim"; printf '#!/bin/sh
case "$*" in *writer_admission.py*) echo "$*" >> "%s/store-calls";; esac
exec "%s" "$@"
' "$fx" "$real_python" > "$fx/shim/python3"
chmod +x "$fx/shim/python3"; rm -f "$fx/store-calls"
sweep() { PATH="$fx/shim:$PATH" PUBLISHER_CLI="" OMA_WRITER_PG_URL="${OMA_TEST_028_URL:-}" \
  ROOT="$fx/repo" WS="$fx/ws" BC="$fx/bc.sweep" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err"; }
# (its credit all paid: the "paid" marker, as a run whose held credit later went through writes it)
git --git-dir="$fx/origin.git" update-ref refs/tags/batch-credit/paid/7 "$(git --git-dir="$fx/origin.git" rev-parse main)"
sweep || fail "P11: sweep: $(tail -5 "$fx/err")"
git --git-dir="$fx/origin.git" for-each-ref --format='delete %(refname)' refs/tags/batch-credit/ | git --git-dir="$fx/origin.git" update-ref --stdin
sweep || fail "P11: credit-only sweep: $(tail -5 "$fx/err")"
grep -q "credit sent again" "$fx/out" || fail "P11: the credit-only run did not run: $(tail -5 "$fx/err")"
# (round 7: no landing here carries the publisher's line, so the store is never asked, secret or not: a9a927c made one
# catalog read per sweep with the secret set)
[[ ! -e $fx/store-calls ]] || fail "P11: the store was asked about lanes' own landings: $(cat "$fx/store-calls")"
! grep -q 'could not be settled\|not settled' "$fx/err" || fail "P11: a settle was tried"

# P12 (round 4; round 6; round 7). The publisher lands the row after the lanes' switch went off (a row still queued; the
# landing's own tree says off) and the run's settle fails: rows stranded with their store credit open. The sweeps settle
# them all the same, because the landing carries the publisher's "Published-by" line and the decision store names it
# the publisher's (its own record; no journal). 7695359 decided by the journal ref (a stale cache, a cold sweep's many
# fetches). A line-carrying landing the store does not name (not_in_store) is never settled by a sweep.
for store in yes no; do
  setup; lanes "$ON"; touch "$PUB/no_journal"; [[ $store == no ]] && touch "$PUB/not_in_store"
  echo "switchoff publish" > "$PUB/answers"; touch "$PUB/settle_fail"
  run || fail "P12 $store: $(tail -5 "$fx/err")"
  rm -f "$PUB/settle_fail"
  tip=$(git --git-dir="$fx/origin.git" rev-parse main)
  [[ $(tail -1 "$PUB/published.log" | awk '{ print $1, $3 }') == "batch $tip" ]] || fail "P12 $store: not landed by the publisher: $(tail -3 "$fx/err")"
  [[ $(git --git-dir="$fx/origin.git" show "$tip:.github/publisher-lanes") == "off 4102444800" ]] || fail "P12 $store: the switch is on in the landing's tree"
  git --git-dir="$fx/origin.git" log -1 --format=%B "$tip" | grep -qx 'Published-by: oma-sole-publisher' || fail "P12 $store: the landing does not carry the line"
  : > "$PUB/settles.log"; rm -f "$PUB/landings.log"
  git --git-dir="$fx/origin.git" update-ref refs/tags/batch-credit/paid/7 "$tip"
  ROOT="$fx/repo" WS="$fx/ws" BC="$fx/bc.sweep" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "P12 $store: sweep: $(tail -5 "$fx/err")"
  [[ $(grep -c . "$PUB/landings.log" 2>/dev/null) == 1 ]] || fail "P12 $store: not one question to the store: $(cat "$PUB/landings.log" 2>/dev/null)"
  if [[ $store == yes ]]; then
    [[ $(sort "$PUB/settles.log" | tr '\n' '|') == "batch $tip proofs/new.lean|batch $tip proofs/s2.lean|batch $tip statements/new.lean|" ]] ||
      fail "P12: the paid batch's landing not settled by the sweep: $(cat "$PUB/settles.log") $(tail -3 "$fx/err")"
  else
    [[ ! -s $PUB/settles.log ]] || fail "P12: a landing the store does not name was settled: $(cat "$PUB/settles.log")"
  fi
  git --git-dir="$fx/origin.git" for-each-ref --format='delete %(refname)' refs/tags/batch-credit/ | git --git-dir="$fx/origin.git" update-ref --stdin
  : > "$PUB/settles.log"; rm -f "$PUB/landings.log"
  ROOT="$fx/repo" WS="$fx/ws" BC="$fx/bc.sweep" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "P12 $store: credit-only sweep: $(tail -5 "$fx/err")"
  grep -q "credit sent again" "$fx/out" || fail "P12 $store: the credit-only run did not run: $(tail -5 "$fx/err")"
  # (the sweep asked once for the window; its CREDIT_ONLY child read that answer: no second question)
  [[ $(grep -c . "$PUB/landings.log" 2>/dev/null) == 1 ]] || fail "P12 $store: the child asked again: $(cat "$PUB/landings.log" 2>/dev/null)"
  if [[ $store == yes ]]; then
    # (proofs/new.lean is held: its statement is new; the files credited now are settled)
    [[ $(sort "$PUB/settles.log" | tr '\n' '|') == "batch $tip proofs/s2.lean|batch $tip statements/new.lean|" ]] || fail "P12: the credit-only run did not settle: $(cat "$PUB/settles.log") $(tail -3 "$fx/err")"
  else
    [[ ! -s $PUB/settles.log ]] || fail "P12: the credit-only run settled a landing the store does not name"
  fi
done

# P14 (round 6). Confirm lost after the push: the publisher's push landed and its confirm() did not run (the store's
# attempt still staged: publisher-landings answers staged, settle-items none). The run's settle and the paid sweep's
# settle answer none: not settled, logged, and the paid marker keeps the sweep coming back; once the recovery confirms,
# the next sweep settles it. 7695359 took "none" as done.
setup; lanes "$ON"; touch "$PUB/no_journal"
echo "publish" > "$PUB/answers"
: > "$PUB/unconfirmed"
# (the stub's publish, then its confirm lost: the commit listed staged before the lane settles)
real_cli=$PUBLISHER_CLI
cat > "$fx/lost-confirm.sh" <<EOT
#!/usr/bin/env bash
out=\$($real_cli "\$@"); rc=\$?
if [[ \$1 == wait && \$out == "merged "* ]]; then echo "\${out#merged }" >> "$PUB/unconfirmed"; fi
printf '%s\n' "\$out"; exit \$rc
EOT
chmod +x "$fx/lost-confirm.sh"
PUBLISHER_CLI="bash $fx/lost-confirm.sh" run || fail "P14: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(cat "$PUB/unconfirmed") == "$tip" && ! -s $PUB/settles.log ]] || fail "P14: setup: $(cat "$PUB/unconfirmed") / $(cat "$PUB/settles.log" 2>/dev/null)"
grep -q "#7: the store's credit of its files is not settled" "$fx/err" || fail "P14: the run took settle none as settled: $(grep '#7' "$fx/err" | tail -3)"
git --git-dir="$fx/origin.git" update-ref refs/tags/batch-credit/paid/7 "$tip"
ROOT="$fx/repo" WS="$fx/ws" BC="$fx/bc.sweep" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "P14: sweep: $(tail -5 "$fx/err")"
[[ ! -s $PUB/settles.log ]] && grep -q "paid batch landed in ${tip:0:12} is not settled" "$fx/err" || fail "P14: the staged landing: $(cat "$PUB/settles.log") $(tail -3 "$fx/err")"
: > "$PUB/unconfirmed"   # (the recovery confirmed it)
ROOT="$fx/repo" WS="$fx/ws" BC="$fx/bc.sweep" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "P14: sweep 2: $(tail -5 "$fx/err")"
[[ $(sort "$PUB/settles.log" | tr '\n' '|') == "batch $tip proofs/new.lean|batch $tip proofs/s2.lean|batch $tip statements/new.lean|" ]] ||
  fail "P14: not settled once confirmed: $(cat "$PUB/settles.log") $(tail -3 "$fx/err")"

# P15 (round 6). A cold sweep over many landings of the publisher's (12 paid [batch] landings in the window, each
# carrying the "Published-by" line, no journal): ONE question to the store for all of them, ONE settle call, every one
# settled, and no remote call but main's own (the fetch of main and the markers' ls-remote). 7695359 fetched the journal
# again for every older landing.
setup; lanes "off 4102444800"
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/proofs"; : > "$PUB/answered.log"
for n in $(seq 21 32); do
  echo "proof $n" > "$d/c/proofs/cold$n.lean"; git -C "$d/c" add -A
  git -C "$d/c" commit -qm "[batch] 1 files from @carol (#$n)" -m "Published-by: oma-sole-publisher"
  git -C "$d/c" rev-parse HEAD >> "$PUB/answered.log"   # (the store's record: these are the publisher's)
done
git -C "$d/c" push -q origin main; rm -rf "$d"
for n in $(seq 21 32); do git --git-dir="$fx/origin.git" update-ref "refs/tags/batch-credit/paid/$n" "$(git --git-dir="$fx/origin.git" rev-parse main)"; done
remote_shim "$fx/rc"; export RC_LOG="$fx/calls.cold"; : > "$RC_LOG"; : > "$PUB/settles.log"; rm -f "$PUB/landings.log"
PATH="$fx/rc:$PATH" ROOT="$fx/repo" WS="$fx/ws" BC="$fx/bc.sweep" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "P15: sweep: $(tail -5 "$fx/err")"
unset RC_LOG
[[ $(grep -c . "$PUB/landings.log" 2>/dev/null) == 1 && $(wc -w < "$PUB/landings.log") == 12 ]] || fail "P15: not one question for the 12 landings: $(cat "$PUB/landings.log" 2>/dev/null)"
[[ $(cut -d' ' -f3 "$PUB/settles.log" | sort | tr '\n' ' ') == "$(for n in $(seq 21 32); do echo "proofs/cold$n.lean"; done | sort | tr '\n' ' ')" ]] ||
  fail "P15: not every landing settled: $(cat "$PUB/settles.log")"
[[ $(sort "$fx/calls.cold" | uniq -c | tr -s ' ' | tr '\n' '|') == " 1 git fetch| 1 git ls-remote|" ]] || fail "P15: remote calls: $(sort "$fx/calls.cold" | uniq -c | tr '\n' ' ')"

# P16 (round 7). Whose landing is decided locally first, from the landing commit itself. (a) A lane's own [batch]
# landing (no "Published-by" line), its credit paid, with the secret set and the store DOWN: the sweep and its
# CREDIT_ONLY child ask the store nothing, settle nothing, and the credit goes through as on main (a9a927c asked the
# store about every landing whenever the secret was set: a store outage, a bad CA or a missing grant stopped the paid
# sweep's settle check and made every child log the store unreadable, with both switches off). (b) A landing carrying
# the line with NO secret (a job without the store's URL): unknown, never a lane's own: nothing settled, the paid sweep
# says so and comes back (a9a927c took no secret as "a lane's own": a publisher landing's credit went through for good
# with its store credit open). (c) the same with a store that does not name itself 035 rev >= 7 ("store unknown").
setup; lanes "off 4102444800"
BATCH_PUSH_GAP=0 run || fail "P16: the batch: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
! git --git-dir="$fx/origin.git" log -1 --format=%B "$tip" | grep -q '^Published-by:' || fail "P16: a lane's own landing carries the line"
touch "$PUB/store_down"; : > "$PUB/settles.log"; rm -f "$PUB/landings.log" "$PUB/store-calls.log"
git --git-dir="$fx/origin.git" update-ref refs/tags/batch-credit/paid/7 "$tip"
ROOT="$fx/repo" WS="$fx/ws" BC="$fx/bc.sweep" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "P16a: sweep: $(tail -5 "$fx/err")"
git --git-dir="$fx/origin.git" for-each-ref --format='delete %(refname)' refs/tags/batch-credit/ | git --git-dir="$fx/origin.git" update-ref --stdin
ROOT="$fx/repo" WS="$fx/ws" BC="$fx/bc.sweep" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2>> "$fx/err" || fail "P16a: credit-only sweep: $(tail -5 "$fx/err")"
grep -q "credit sent again" "$fx/out" || fail "P16a: the credit-only run did not run: $(tail -5 "$fx/err")"
[[ ! -e $PUB/store-calls.log && ! -s $PUB/settles.log ]] || fail "P16a: the store asked about a lane's own landing: $(cat "$PUB/store-calls.log" 2>/dev/null)"
! grep -q 'could not be read\|decision store' "$fx/err" || fail "P16a: the store's state reached a lane's own landing: $(grep 'decision store\|could not be read' "$fx/err" | head -3)"
rm -f "$PUB/store_down"
for v in nosecret unknown; do
  setup; lanes "$ON"; touch "$PUB/no_journal"
  echo "switchoff publish" > "$PUB/answers"; touch "$PUB/settle_fail"
  run || fail "P16 $v: $(tail -5 "$fx/err")"
  rm -f "$PUB/settle_fail"; : > "$PUB/settles.log"; rm -f "$PUB/landings.log"
  tip=$(git --git-dir="$fx/origin.git" rev-parse main)
  git --git-dir="$fx/origin.git" log -1 --format=%B "$tip" | grep -qx 'Published-by: oma-sole-publisher' || fail "P16 $v: the landing does not carry the line"
  git --git-dir="$fx/origin.git" update-ref refs/tags/batch-credit/paid/7 "$tip"
  if [[ $v == nosecret ]]; then cli=""; else cli=$PUBLISHER_CLI; touch "$PUB/store_unknown"; fi
  PUBLISHER_CLI=$cli OMA_WRITER_PG_URL="" ROOT="$fx/repo" WS="$fx/ws" BC="$fx/bc.sweep" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "P16 $v: sweep: $(tail -5 "$fx/err")"
  [[ ! -s $PUB/settles.log ]] || fail "P16 $v: settled: $(cat "$PUB/settles.log")"
  grep -q "could not be read (the decision store)" "$fx/err" || fail "P16 $v: an unknown owner not said: $(tail -3 "$fx/err")"
  if [[ $v == nosecret ]]; then [[ ! -e $PUB/landings.log ]] || fail "P16 nosecret: the store asked"
  else [[ $(grep -c . "$PUB/landings.log" 2>/dev/null) == 1 ]] || fail "P16 unknown: not one question: $(cat "$PUB/landings.log" 2>/dev/null)"; fi
  rm -f "$PUB/store_unknown"
  # (the store answers now: the next sweep settles it)
  : > "$PUB/settles.log"
  ROOT="$fx/repo" WS="$fx/ws" BC="$fx/bc.sweep" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "P16 $v: sweep 2: $(tail -5 "$fx/err")"
  [[ $(sort "$PUB/settles.log" | tr '\n' '|') == "batch $tip proofs/new.lean|batch $tip proofs/s2.lean|batch $tip statements/new.lean|" ]] ||
    fail "P16 $v: not settled once the store answers: $(cat "$PUB/settles.log") $(tail -3 "$fx/err")"
done

# P13 (round 5; round 8: the run too, in a real partial clone). Both switches off (.github/publisher-lanes present and
# "off", no .github/merger-publisher) and no publisher history (no journal, no landing of the publisher's): the batch's
# run (its own push), the paid sweep and a CREDIT_ONLY run of it make exactly the remote calls main's tools make: git
# (fetch, ls-remote, push...) and gh alike, counted by a PATH shim, AND every upload-pack origin runs for the clone, its
# lazy fetches included, which the shim never sees (round 8: before, origin did not serve filters, so the test clone was
# never partial and a lazy fetch could not show; the switch's own read is counted in tests/test_publisher_lanes.sh).
# (de36253's publisher_landing ran ls-remote, and fetched the whole journal, in the sweep and in every CREDIT_ONLY child.)
# Main's tools: OMA_MAIN_TOOLS_REF (default main, else origin/main); not there (a shallow CI checkout): skipped, said so.
main_ref=""
for r in ${OMA_MAIN_TOOLS_REF:-main origin/main}; do git -C "$here" rev-parse -q --verify "$r^{commit}" > /dev/null && { main_ref=$r; break; }; done
if [[ -z $main_ref ]]; then
  echo "P13: skipped (no main to compare with: set OMA_MAIN_TOOLS_REF)" >&2
else
  PARTIAL=1 setup; lanes "off 4102444800"
  git -C "$fx/ws" fetch -q origin   # (the job's main is the one with the switch: the clone came before the lanes() commit)
  git -C "$fx/ws" checkout -q --detach origin/main
  [[ $(cat "$fx/missing-at-clone") -gt 0 ]] || fail "P13: the clone is not a partial clone (every object fetched)"
  mkdir -p "$fx/main/tools"
  for f in batch_pr.sh batch_lib.sh gh_get.sh; do git -C "$here" show "$main_ref:tools/$f" > "$fx/main/tools/$f"; done
  rm -rf "$fx/snap"; mkdir -p "$fx/snap"; cp -a "$fx/origin.git" "$fx/ws" "$fx/snap/"
  remote_shim "$fx/rc"
  for v in repo main; do
    rm -rf "$fx/origin.git" "$fx/ws" "$fx/bc" "$fx/bc.sweep"*; cp -a "$fx/snap/origin.git" "$fx/snap/ws" "$fx/"
    export RC_LOG="$fx/calls.$v" UP_LOG="$fx/up.$v"; : > "$RC_LOG"; : > "$UP_LOG"
    PATH="$fx/rc:$PATH" PUBLISHER_CLI="" OMA_WRITER_PG_URL="${OMA_TEST_028_URL:-}" BATCH_PUSH_GAP=0 \
      WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/$v/tools/batch_pr.sh" 7 > "$fx/out.$v.run" 2> "$fx/err.$v.run" || fail "P13 $v run: $(tail -5 "$fx/err.$v.run")"
    tip=$(git --git-dir="$fx/origin.git" rev-parse main)
    [[ $tip != "$main0" ]] || fail "P13 $v: the batch did not land: $(tail -5 "$fx/err.$v.run")"
    git --git-dir="$fx/origin.git" update-ref refs/tags/batch-credit/paid/7 "$tip"
    for pass in paid credit-only; do
      PATH="$fx/rc:$PATH" PUBLISHER_CLI="" OMA_WRITER_PG_URL="${OMA_TEST_028_URL:-}" \
        ROOT="$fx/$v" WS="$fx/ws" BC="$fx/bc.sweep" LANES=2 bash "$fx/$v/tools/batch_pr.sh" --sweep > "$fx/out.$v.$pass" 2> "$fx/err.$v.$pass" ||
        fail "P13 $v $pass: $(tail -5 "$fx/err.$v.$pass")"
      git --git-dir="$fx/origin.git" for-each-ref --format='delete %(refname)' refs/tags/batch-credit/ | git --git-dir="$fx/origin.git" update-ref --stdin
    done
    grep -q "credit sent again" "$fx/out.$v.credit-only" || fail "P13 $v: the credit-only run did not run: $(tail -5 "$fx/err.$v.credit-only")"
    unset RC_LOG UP_LOG
  done
  grep -q . "$fx/calls.main" || fail "P13: no remote call counted for main's tools (the shim)"
  grep -q . "$fx/up.main" || fail "P13: no upload-pack counted for main's tools"
  [[ $(sort "$fx/calls.repo" | uniq -c) == "$(sort "$fx/calls.main" | uniq -c)" ]] ||
    fail "P13: remote calls with both switches off differ from main's: $(sort "$fx/calls.repo" | uniq -c | tr '\n' ' ')vs main $(sort "$fx/calls.main" | uniq -c | tr '\n' ' ')"
  [[ $(grep -c . "$fx/up.repo") == "$(grep -c . "$fx/up.main")" ]] ||
    fail "P13: upload-packs (fetches from origin, lazy ones included) with both switches off: $(grep -c . "$fx/up.repo") vs main's $(grep -c . "$fx/up.main")"
fi

# P6. The control off, or expired: the batch pushes itself (one commit, the head as second parent), the store never asked.
for mode in "off 4102444800" "use 1000"; do
  setup; lanes "$mode"
  BATCH_PUSH_GAP=0 run || fail "P6 $mode: $(tail -5 "$fx/err")"
  tip=$(git --git-dir="$fx/origin.git" rev-parse main)
  [[ ! -e $PUB/offers.log && ! -e $PUB/waits.log && ! -e $PUB/settles.log ]] || fail "P6 $mode: the store was asked"
  [[ $(git --git-dir="$fx/origin.git" log -1 --format=%P "$tip") == "$main0 $head" ]] || fail "P6 $mode: not pushed by the batch"
done

if (( FAILS )); then echo "$FAILS failure(s)" >&2; exit 1; fi
echo "test_publisher_lanes_batch: ok"
