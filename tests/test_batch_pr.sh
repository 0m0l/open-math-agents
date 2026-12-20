#!/usr/bin/env bash
# tools/batch_pr.sh against a local origin, a stub checker, a stub gh and a stub credit: who may send a batch, the
# order of the checks (a proof with its own statement), what lands (one commit, head as second parent, accepted files
# only), what is credited and reported, the dry run, and a prerequisite that changes on main while the batch is checked.
set -euo pipefail
# (each case changes the stubbed search: the list shared between jobs, tools/batch_lib.sh shared_open_batches, is
# tested in tests/test_open_share.sh)
export BATCH_LIST_SHARE=0
unset CHECK_MEM_ALONE CHECK_MEM
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
trap 'rm -rf "$fx"' EXIT
fail() { echo "FAIL: $*" >&2; exit 1; }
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
# (a close answers with the pull request; MOVE_ON_CLOSE: a push lands just before it; a reopen is recorded apart)
if [[ \$args == *" -X PATCH "*"state=open"* ]]; then echo reopened >> "$fx/reopened"; jq '.state = "open"' "$fx/pr.json"; exit 0; fi
if [[ \$args == *" -X PATCH "* ]]; then echo closed >> "$fx/closed"
  [[ ! -e "$fx/move-on-close" ]] || { jq '.head.sha = "2222222222222222222222222222222222222222"' "$fx/pr.json" > "$fx/pr.m" && mv "$fx/pr.m" "$fx/pr.json"; }
  jq '.state = "closed"' "$fx/pr.json" 2>/dev/null || echo '{}'; exit 0; fi
if [[ \$args == *"repos/o/r/issues/7/comments"* ]]; then cat "$fx/comments.json" 2>/dev/null || echo '[]'; exit 0; fi
if [[ \$args == *"search/issues"* ]]; then cat "$fx/search.txt" 2>/dev/null || echo 7; exit 0; fi
if [[ \$args == *"repos/o/r/pulls/7 "* ]]; then cat "$fx/pr.json"; exit 0; fi
if [[ \$args == *"repos/o/r/pulls/8 "* ]]; then cat "$fx/pr8.json"; exit 0; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"
export PATH="$fx/bin:$PATH"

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

setup() {  # main: statements/old.lean, statements/s2.lean, a stub credit; PR 7 head: the batch
  # Each setup creates an independent origin. Its last-push stamp lives beside
  # bc, so leaving it behind makes the next fixture wait for an unrelated push.
  rm -rf "$fx/origin.git" "$fx/seed" "$fx/ws" "$fx/bc" "$fx/bc.last-push" "$fx/comment.json" "$fx/closed" "$fx/reopened" "$fx/move-on-close" "$fx/credits.log" "$fx/credit-status.log" "$fx/pending"
  git init -q --bare -b main "$fx/origin.git"
  git init -q -b main "$fx/seed"
  mkdir -p "$fx/seed/tools" "$fx/seed/data" "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/reductions"
  cat > "$fx/seed/tools/credit.sh" <<EOF
#!/usr/bin/env bash
f=\$(jq -r ".[0].filename" "\$CREDIT_FILES")
echo "\$1 \$f \$(jq -r .html_url "\$CREDIT_PR") \$MERGE_SHA" >> $fx/credits.log
echo "\$f \$(jq -r ".[0].status" "\$CREDIT_FILES")" >> $fx/credit-status.log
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
  git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws"
  git -C "$fx/ws" sparse-checkout set tools data reductions statements
  git -C "$fx/ws" checkout -q main
  mkdir -p "$fx/repo/.github" "$fx/repo/tools"
  cp "$here/tools/batch_pr.sh" "$here/tools/batch_lib.sh" "$here/tools/gh_get.sh" "$here/tools/path_reserve.sh" "$here/tools/credit_retries.py" "$fx/repo/tools/"
}
run() { WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err"; }
due_now() {  # the held credit of batch 7 is due now: its ok marker says so (as 48 hours later)
  local r c
  for r in $(git --git-dir="$fx/origin.git" for-each-ref --format='%(refname)' refs/tags/batch-credit/ok/7/); do
    c=$(git --git-dir="$fx/origin.git" rev-parse "$r"); git --git-dir="$fx/origin.git" update-ref -d "$r"
    git --git-dir="$fx/origin.git" update-ref refs/tags/batch-credit/ok/7/1 "$c"
  done
}

# A failed POST may already have published the report. Only a clear refusal is safe to retry.
(
  mkdir "$fx/delivery"
  export PATH="$fx/delivery:$PATH" FX="$fx"
  printf '#!/bin/sh\nexit 0\n' > "$fx/delivery/sleep"
  cat > "$fx/delivery/gh" <<'STUB'
#!/usr/bin/env bash
case " $* " in
  *" -X POST "*"/comments "*)
    echo post >> "$FX/posts"
    if [[ $MODE == refused && $(wc -l < "$FX/posts") -eq 1 ]]; then
      printf 'HTTP/2.0 429 Too Many Requests\r\n\r\n{}'; exit 1
    fi
    [[ $MODE != refused ]] || exit 0
    if [[ $MODE == missing ]]; then printf 'HTTP/2.0 502 Bad Gateway\r\n\r\n{}'; exit 1; fi
    jq -c '. + {user:{login:"github-actions[bot]"},id:71}' "$BC/comment.json" >> "$FX/sent"
    exit 1 ;;
  *"/comments?"*)
    if [[ $MODE == unreadable ]]; then exit 1; fi
    if [[ $MODE == spoof ]]; then jq -s 'map(.user.login="other")' "$FX/sent"; exit 0; fi
    if [[ $MODE == older ]]; then jq -s 'map(.body |= sub("batch-report [0-9a-f]+";"batch-report earlier"))' "$FX/sent"; exit 0; fi
    jq -s . "$FX/sent" ;;   # (r8: one page, read page by page: no --paginate)
  *) exec "$FX/bin/gh" "$@" ;;
esac
STUB
  chmod +x "$fx/delivery/"*
  for MODE in lost unreadable spoof refused missing older; do
    export MODE
    setup
    : > "$fx/posts"; : > "$fx/sent"
    run || fail "report $MODE: $(tail -3 "$fx/err")"
    if [[ $MODE == refused ]]; then
      (( $(wc -l < "$fx/posts") == 2 )) || fail "refused report not retried"
    elif [[ $MODE == lost || $MODE == unreadable ]]; then
      (( $(wc -l < "$fx/posts") == 1 )) || fail "$MODE: repeated POST"
      if [[ $MODE == lost ]]; then grep -q 'found comment 71' "$fx/err" || fail "missing receipt"
      else grep -q 'delivery uncertain' "$fx/err" || fail "$MODE: unverified receipt"; fi
    else
      # (r7, Codex/Neon B5: a 5xx or a lost answer whose receipt is NOT among the bot's comments is posted again (4
      # tries), never given up after one; the record stays open for the sweep when none is confirmed)
      (( $(wc -l < "$fx/posts") == 4 )) || fail "$MODE: not posted again after the receipt check: $(wc -l < "$fx/posts")"
      grep -q 'delivery uncertain' "$fx/err" || fail "$MODE: unverified receipt"
    fi
  done
)

# 1. Not titled [batch]: nothing happens (anyone may send a batch; the title is the opt-in).
TITLE="seven files" setup; rc=0; run || rc=$?
[[ $rc == 3 ]] || fail "untitled batch: rc $rc"

# 2. Dry run: the report, nothing pushed, nothing commented.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
DRY_RUN=1 run || fail "dry run failed: $(tail -3 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/comment.json ]] || fail "dry run changed something"
grep -q '3 would be merged' "$fx/out" || fail "dry run report: $(head -2 "$fx/out")"

# 3. The batch: one commit, head as second parent, accepted files only, each credited, one report. Each check's times
# are logged next to its verdict (a fault checked again alone: both checks').
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
FAULT_ONCE=proofs/s2.lean run || fail "batch failed: $(tail -5 "$fx/err")"
[[ $(grep -E '^[0-9:]+ proofs/s2.lean[ :]' "$fx/err" | cut -d' ' -f2- | sed 's/ *$//') == "proofs/s2.lean times: wall=9.00 total=8.90
proofs/s2.lean: again, alone
proofs/s2.lean: accepted
proofs/s2.lean times: wall=0.50 cpu=0.40 maxrss_mb=12 lint=0.10 total=0.45" ]] || fail "times: $(grep 'proofs/s2.lean' "$fx/err")"
grep -qE ' proofs/orphan.lean: rejected no statement *$' "$fx/err" && grep -q ' proofs/orphan.lean times: wall=0.50 ' "$fx/err" &&
  ! grep -q 'README.md times' "$fx/err" || fail "times of the other files: $(cat "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(git --git-dir="$fx/origin.git" rev-parse "$tip^1") == "$main0" ]] || fail "first parent is not main"
[[ $(git --git-dir="$fx/origin.git" rev-parse "$tip^2") == "$head" ]] || fail "second parent is not the head"
changes=$(git --git-dir="$fx/origin.git" diff --name-only "$main0" "$tip" | sort | tr '\n' ' ')
[[ $changes == "proofs/new.lean proofs/s2.lean statements/new.lean " ]] || fail "landed: $changes"
# proofs/new.lean came with its own statement: held; the statement and proofs/s2.lean are credited now
(( $(wc -l < "$fx/credits.log") == 2 )) && grep -qF "7 proofs/s2.lean https://github.com/o/r/pull/7#proofs/s2.lean $tip" "$fx/credits.log" &&
  ! grep -q "proofs/new.lean" "$fx/credits.log" || fail "credits: $(cat "$fx/credits.log")"
body=$(jq -r .body "$fx/comment.json")
for want in '3 merged in' '`proofs/orphan.lean` | rejected | no statement' '`statements/old.lean` | rejected' \
            '`statements/bad.lean` | rejected | uses sorry' '`README.md` | rejected | not a submission' \
            '`proofs/new.lean` | merged, credit held until' '`proofs/s2.lean` | merged |' 'once the statement is 48 hours old'; do
  grep -qF -- "$want" <<< "$body" || fail "report lacks: $want"
done
[[ ! -e $fx/closed ]] || fail "a batch with merges was closed"
git --git-dir="$fx/origin.git" log -1 --format=%s "$tip" | grep -qx '\[batch\] 3 files from @Alice (#7)' || fail "commit subject"
[[ -n $(git --git-dir="$fx/origin.git" for-each-ref "refs/tags/batch-credit/ok/7/") ]] || fail "no ok marker after a batch with held credit"
! git --git-dir="$fx/origin.git" show-ref -q --verify refs/tags/batch-credit/paid/7 || fail "paid marker with credit still held"

# 3c. close_if_rejected=true closes a batch once every file has landed or been rejected. A deferred file stays open.
setup
jq '.body = "Agent: a\nclose_if_rejected=true\n"' "$fx/pr.json" > "$fx/pr2" && mv "$fx/pr2" "$fx/pr.json"
run || fail "flagged batch: $(tail -5 "$fx/err")"
[[ -e $fx/closed ]] || fail "a finished batch with close_if_rejected=true stayed open"
jq -r .body "$fx/comment.json" | grep -qF 'close_if_rejected=true' || fail "the report did not say why it closed"
setup
jq '.body = "Close_If_Rejected = TRUE"' "$fx/pr.json" > "$fx/pr2" && mv "$fx/pr2" "$fx/pr.json"
DEFER_ON=proofs/s2.lean run || true
unset DEFER_ON
[[ ! -e $fx/closed ]] || fail "a batch with a deferred file was closed for close_if_rejected"

# 3a. Memory caps (CHECK_MEM_ALONE): the checks that share the runner get CHECK_MEM, a check again alone gets
# CHECK_MEM_ALONE (default 13G; a malformed value is 13G); with no CHECK_MEM (no cap), or a malformed one (the checker
# runs it uncapped), the check alone gets none either.
printf '#!/usr/bin/env bash\nf=$(git -C "$WS" diff --name-only "$4^" "$4")\necho "$f mem=${CHECK_MEM-unset}" >> "$BC/mem.log"\nexec bash %q "$@"\n' \
  "$fx/check.sh" > "$fx/mem-check.sh"
for case in "6G||13G" "6G|9G|9G" "6G|lots|13G" "||" "|9G|" "6GB|9G|" "6291456K|13.5G|13.5G" "unset"; do
  IFS='|' read -r cap alone want <<< "$case"
  if [[ $case == unset ]]; then cap="" want=""
    setup; ( unset CHECK_MEM CHECK_MEM_ALONE; CHECK="$fx/mem-check.sh" FAULT_ONCE=proofs/s2.lean run ) || fail "memory caps ($case): $(tail -5 "$fx/err")"
  else
    setup; CHECK="$fx/mem-check.sh" CHECK_MEM=$cap CHECK_MEM_ALONE=$alone FAULT_ONCE=proofs/s2.lean run || fail "memory caps ($case): $(tail -5 "$fx/err")"
  fi
  [[ $(grep '^proofs/s2.lean ' "$fx/bc/mem.log" | tr '\n' ' ') == "proofs/s2.lean mem=$cap proofs/s2.lean mem=$want " ]] &&
    ! grep -v '^proofs/s2.lean ' "$fx/bc/mem.log" | grep -qv " mem=$cap\$" || fail "memory caps ($case): $(cat "$fx/bc/mem.log")"
done

# 3b. The batch's time for checks again alone is used (BATCH_ALONE_SECONDS=0): the fault is not checked again; it keeps
# its first verdict, said so in the report (not merged: it may be sent again), and the rest lands as before.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
BATCH_ALONE_SECONDS=0 FAULT_ONCE=proofs/s2.lean run || fail "alone budget: $(tail -5 "$fx/err")"
! grep -q 'proofs/s2.lean: again, alone' "$fx/err" && grep -q 'proofs/s2.lean: not checked again alone (this batch used its 0s for checks alone)' "$fx/err" ||
  fail "alone budget not kept: $(grep 'proofs/s2.lean' "$fx/err")"
changes=$(git --git-dir="$fx/origin.git" diff --name-only "$main0" "$(git --git-dir="$fx/origin.git" rev-parse main)" | sort | tr '\n' ' ')
[[ $changes == "proofs/new.lean statements/new.lean " ]] || fail "alone budget landed: $changes"
jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | fault | not checked again alone (this batch used its 0s for checks alone; send it again, on its own or in a smaller batch): simulated' ||
  fail "alone budget report: $(jq -r .body "$fx/comment.json" | grep s2)"

# (the budget counts what the checks alone took: two proofs fault at first, each check alone takes 2 s; with 1 s, the
# first is checked again alone and the second is not)
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
printf '#!/usr/bin/env bash\nf=$(git -C "$WS" diff --name-only "$4^" "$4")\nif [[ $f == proofs/new.lean || $f == proofs/s2.lean ]]; then m="$BC/f.${f//\\//_}"\n  if [[ ! -e $m ]]; then touch "$m"; echo "{\\"verdict\\":\\"fault\\",\\"reason\\":\\"simulated\\"}"; exit 0; fi; sleep 2; fi\nexec bash %q "$@"\n' \
  "$fx/check.sh" > "$fx/fault2-check.sh"
CHECK="$fx/fault2-check.sh" BATCH_ALONE_SECONDS=1 run || fail "alone budget, two faults: $(tail -5 "$fx/err")"
[[ $(grep -c ': again, alone$' "$fx/err") == 1 && $(grep -c 'not checked again alone (this batch used its 1s for checks alone)' "$fx/err") == 1 ]] ||
  fail "alone budget not counted: $(grep -E 'alone' "$fx/err")"
changes=$(git --git-dir="$fx/origin.git" diff --name-only "$main0" "$(git --git-dir="$fx/origin.git" rev-parse main)" | sort | tr '\n' ' ')
[[ $changes == "proofs/new.lean statements/new.lean " || $changes == "proofs/s2.lean statements/new.lean " ]] || fail "alone budget, two faults landed: $changes"

# 3c. The run's deadline (BATCH_PR_DEADLINE, from the loop) leaves no time for a check: nothing is started, nothing is
# accepted, so nothing lands, no comment, not closed: the batch is left open for a later run (exit 1).
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
rc=0; BATCH_PR_DEADLINE=$(( $(date +%s) + 600 )) run || rc=$?
[[ $rc == 1 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/comment.json && ! -e $fx/closed ]] ||
  fail "deadline: rc $rc, main moved, commented or closed"
grep -q "#7: the run reached its time limit before any file was accepted: left open" "$fx/err" && ! grep -q ' times: ' "$fx/err" ||
  fail "deadline log: $(tail -3 "$fx/err")"
# (the statements fit, then the clock passes the deadline: the proofs are not started; the accepted statement lands and
# the proofs are reported as not checked, to be sent again)
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
# (generous margins for a loaded runner: the statements start if setup took under 15 s; they end past deadline - 30)
dl=$(( $(date +%s) + 45 ))
printf '#!/usr/bin/env bash\nout=$(bash %q "$@")\n[[ $(git -C "$WS" diff --name-only "$4^" "$4") == statements/* ]] && while (( $(date +%%s) < %d )); do sleep 0.2; done\necho "$out"\n' \
  "$fx/check.sh" $(( dl - 29 )) > "$fx/late-check.sh"
CHECK="$fx/late-check.sh" BATCH_CHECK_MAX=30 BATCH_PR_DEADLINE=$dl run || fail "late proofs: $(tail -5 "$fx/err")"
grep -q ' statements/new.lean times: ' "$fx/err" && ! grep -q ' proofs/[^ ]* times: ' "$fx/err" || fail "late proofs were started: $(grep ' times: ' "$fx/err")"
changes=$(git --git-dir="$fx/origin.git" diff --name-only "$main0" "$(git --git-dir="$fx/origin.git" rev-parse main)" | tr '\n' ' ')
[[ $changes == "statements/new.lean " ]] || fail "late proofs landed: $changes"
jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | fault | not checked: the run reached its time limit first; send it again' ||
  fail "late proofs report: $(jq -r .body "$fx/comment.json" | grep proofs/)"
# (the deadline comes during a faulted proof's first check: not checked again alone; the rest lands)
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
dl=$(( $(date +%s) + 45 ))
printf '#!/usr/bin/env bash\nif [[ $(git -C "$WS" diff --name-only "$4^" "$4") == proofs/s2.lean ]]; then while (( $(date +%%s) < %d )); do sleep 0.2; done\n  echo "{\\"verdict\\":\\"fault\\",\\"reason\\":\\"simulated\\"}"; exit 0; fi\nexec bash %q "$@"\n' \
  $(( dl - 29 )) "$fx/check.sh" > "$fx/late-fault.sh"
CHECK="$fx/late-fault.sh" BATCH_CHECK_MAX=30 BATCH_PR_DEADLINE=$dl run || fail "late alone: $(tail -5 "$fx/err")"
grep -q 'proofs/s2.lean: not checked again alone (the run reached its time limit first)' "$fx/err" && ! grep -q 'proofs/s2.lean: again, alone' "$fx/err" ||
  fail "late alone: $(grep 'proofs/s2.lean' "$fx/err")"
changes=$(git --git-dir="$fx/origin.git" diff --name-only "$main0" "$(git --git-dir="$fx/origin.git" rev-parse main)" | sort | tr '\n' ' ')
[[ $changes == "proofs/new.lean statements/new.lean " ]] || fail "late alone landed: $changes"
# (a batch that had BATCH_FULL_WINDOW, started checks and still has nothing accepted: reported and closed, not taken
# again run after run. The statements are slow and rejected; the third statement and the proofs are not started.)
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
dl=$(( $(date +%s) + 45 ))
printf '#!/usr/bin/env bash\nif [[ $(git -C "$WS" diff --name-only "$4^" "$4") == statements/* ]]; then if [[ -n ${SLOW_MOVE_HEAD:-} ]]; then jq %q "$PR_JSON" > "$PR_JSON.$$" && mv "$PR_JSON.$$" "$PR_JSON"; fi\n  while (( $(date +%%s) < %d )); do sleep 0.2; done; echo "{\\"verdict\\":\\"rejected\\",\\"reason\\":\\"simulated\\"}"; exit 0; fi\nexec bash %q "$@"\n' \
  '.head.sha = "0000000000000000000000000000000000000000"' $(( dl - 29 )) "$fx/check.sh" > "$fx/slow-reject.sh"
CHECK="$fx/slow-reject.sh" BATCH_CHECK_MAX=30 BATCH_FULL_WINDOW=40 BATCH_PR_DEADLINE=$dl run || fail "too slow: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && -e $fx/closed ]] || fail "too slow: main moved or not closed"
grep -q '#7: no file accepted in [0-9]*s of checks before the run.s limit: reported and closed' "$fx/err" || fail "too slow log: $(tail -3 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF 'none merged: its checks need more time than a run allows, so it is closed' &&
  jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | fault | not checked: the run reached its time limit first' ||
  fail "too slow report: $(jq -r .body "$fx/comment.json" | head -5)"
# (the same, the pull request's head changed meanwhile: not closed unseen; left open, no comment)
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
dl=$(( $(date +%s) + 45 ))
sed -i "s/ < [0-9]* ));/ < $(( dl - 29 )) ));/" "$fx/slow-reject.sh"
rc=0; SLOW_MOVE_HEAD=1 CHECK="$fx/slow-reject.sh" BATCH_CHECK_MAX=30 BATCH_FULL_WINDOW=40 BATCH_PR_DEADLINE=$dl run || rc=$?
[[ $rc == 1 && ! -e $fx/comment.json && ! -e $fx/closed ]] && grep -q '#7: no file accepted before the run.s limit, and it changed while it was checked: left open' "$fx/err" ||
  fail "too slow, head moved: rc $rc: $(tail -3 "$fx/err")"
# (a full window but no check started: nothing learned about the files, so left open quietly, not closed)
setup
rc=0; BATCH_FULL_WINDOW=500 BATCH_PR_DEADLINE=$(( $(date +%s) + 600 )) run || rc=$?
[[ $rc == 1 && ! -e $fx/comment.json && ! -e $fx/closed ]] || fail "too slow, nothing started: rc $rc"
# (padded with zeros, the settings are decimal: 0599 is 599 s, so nothing fits in 590 s and the batch is left open
# quietly; read as octal, 0599 and 08 are errors)
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
rc=0; BATCH_ALONE_SECONDS=08 BATCH_FULL_WINDOW=0700 BATCH_CHECK_MAX=0599 BATCH_PR_DEADLINE=0$(( $(date +%s) + 590 )) run || rc=$?
[[ $rc == 1 && ! -e $fx/comment.json && ! -e $fx/closed ]] && ! grep -q 'value too great' "$fx/err" ||
  fail "padded settings: rc $rc: $(tail -3 "$fx/err")"
# far off, it changes nothing
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
BATCH_PR_DEADLINE=$(( $(date +%s) + 86400 )) run || fail "far deadline: $(tail -5 "$fx/err")"
changes=$(git --git-dir="$fx/origin.git" diff --name-only "$main0" "$(git --git-dir="$fx/origin.git" rev-parse main)" | sort | tr '\n' ' ')
[[ $changes == "proofs/new.lean proofs/s2.lean statements/new.lean " ]] || fail "far deadline landed: $changes"

# 4. A prerequisite that changes on main while the batch is checked: that proof is left out, the rest lands.
setup
cat > "$fx/move.sh" <<EOF
#!/usr/bin/env bash
d=\$(mktemp -d); git clone -q "file://$fx/origin.git" "\$d/c"; echo "s2 corrected" > "\$d/c/statements/s2.lean"
git -C "\$d/c" commit -qam "fix s2"; git -C "\$d/c" push -q origin main; rm -rf "\$d"
EOF
MOVE_MAIN_ON=proofs/s2.lean MOVE_MAIN_SCRIPT="$fx/move.sh" run || fail "moved main: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
changes=$(git --git-dir="$fx/origin.git" diff --name-only "$tip^1" "$tip" | sort | tr '\n' ' ')
[[ $changes == "proofs/new.lean statements/new.lean " ]] || fail "after a moved prerequisite landed: $changes"
jq -r .body "$fx/comment.json" | grep -qF 'statements/s2.lean changed on main' || fail "no reason for the left-out proof"

# 4b. The same, the prerequisite's blob not to be had (the job's blob-less clone, GitHub failing: a git that fails
# `cat-file -e` on it stands for that): whether it is on main is read from the trees, so the proof is still left out.
setup
realgit=$(command -v git); mkdir -p "$fx/gitwrap"
cat > "$fx/gitwrap/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" cat-file -e "* && " \$* " == *":statements/s2.lean "* ]]; then exit 128; fi
exec "$realgit" "\$@"
EOF
chmod +x "$fx/gitwrap/git"
PATH="$fx/gitwrap:$PATH" ACCEPT_ALL=1 MOVE_MAIN_ON=proofs/s2.lean MOVE_MAIN_SCRIPT="$fx/move.sh" run || fail "moved main, no blob: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
! git --git-dir="$fx/origin.git" diff --name-only "$tip^1" "$tip" | grep -qx proofs/s2.lean || fail "a proof landed although its prerequisite changed on main (read from a missing blob)"

# 5. Nothing accepted: a report and the pull request is closed.
setup
git -C "$fx/seed" checkout -q main && git -C "$fx/seed" checkout -q -b bad
mkdir -p "$fx/seed/proofs"; echo "orphan" > "$fx/seed/proofs/orphan.lean"; git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm bad
git -C "$fx/seed" push -q -f "file://$fx/origin.git" "HEAD:refs/pull/7/head"
jq --arg h "$(git -C "$fx/seed" rev-parse HEAD)" '.head.sha = $h' "$fx/pr.json" > "$fx/pr2" && mv "$fx/pr2" "$fx/pr.json"
main0=$(git --git-dir="$fx/origin.git" rev-parse main)
run || fail "empty batch: $(tail -3 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && -e $fx/closed ]] || fail "empty batch not closed or main moved"
jq -r .body "$fx/comment.json" | grep -qF 'none merged' || fail "empty batch report"
# 5b. Nothing accepted, but a file the checker could not read main for (defer, tools/batch_check.sh prepare): not
# closed, as for a fault (tried again).
setup
git -C "$fx/seed" checkout -q main && git -C "$fx/seed" checkout -q -b bad2
mkdir -p "$fx/seed/proofs"; echo "orphan" > "$fx/seed/proofs/orphan.lean"; echo "proof of s2" > "$fx/seed/proofs/s2.lean"
git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm bad2
git -C "$fx/seed" push -q -f "file://$fx/origin.git" "HEAD:refs/pull/7/head"
jq --arg h "$(git -C "$fx/seed" rev-parse HEAD)" '.head.sha = $h' "$fx/pr.json" > "$fx/pr2" && mv "$fx/pr2" "$fx/pr.json"
DEFER_ON=proofs/s2.lean run || true
[[ ! -e $fx/closed ]] || fail "a batch with a deferred file (the checker could not read main) was closed"

# 6. A reduction left out at landing takes the proofs of its steps with it.
WITH_REDUCTION=1 setup
MOVE_MAIN_ON=reductions/s2.R1.lean MOVE_MAIN_SCRIPT="$fx/move.sh" run || fail "reduction case: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
changes=$(git --git-dir="$fx/origin.git" diff --name-only "$tip^1" "$tip" | sort | tr '\n' ' ')
[[ $changes == "proofs/new.lean statements/new.lean " ]] || fail "reduction case landed: $changes"
body=$(jq -r .body "$fx/comment.json")
grep -qF '`reductions/s2.R1.lean` | rejected | statements/s2.lean changed on main' <<< "$body" || fail "reduction reason"
grep -qF '`proofs/s2.R1.H1.lean` | rejected | its prerequisite reductions/s2.R1.lean in this batch was not merged' <<< "$body" || fail "step proof reason"

# 7. Held credit: the sweep sends it once due (and comments nothing), unless the statement is flagged by then.
setup; run || fail "held: $(tail -5 "$fx/err")"
rm -f "$fx/comment.json"
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "early sweep: $(tail -5 "$fx/err")"
(( $(wc -l < "$fx/credits.log") == 2 )) || fail "the sweep paid held credit before its marker's due time"
due_now
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "sweep: $(tail -5 "$fx/err")"
grep -qF "7 proofs/new.lean https://github.com/o/r/pull/7#proofs/new.lean" "$fx/credits.log" || fail "sweep did not credit the held proof: $(cat "$fx/credits.log")"
(( $(wc -l < "$fx/credits.log") == 3 )) && [[ ! -e $fx/comment.json ]] || fail "sweep resent or commented: $(cat "$fx/credits.log")"
git --git-dir="$fx/origin.git" show-ref -q --verify refs/tags/batch-credit/paid/7 || fail "no paid marker once all credit went out"
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "sweep again: $(tail -5 "$fx/err")"
(( $(wc -l < "$fx/credits.log") == 3 )) || fail "a paid batch was swept again: $(cat "$fx/credits.log")"
# 7b. A proof of a statement that reached main less than 48 h earlier by another path (not this batch) is held too.
FRESH=1 setup; run || fail "fresh statement: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF '`proofs/fresh.lean` | merged, credit held until' || fail "a proof of a fresh statement was not held: $(jq -r .body "$fx/comment.json" | head -12)"
! grep -q "proofs/fresh.lean" "$fx/credits.log" || fail "a proof of a fresh statement was credited at once"
grep -q "proofs/s2.lean" "$fx/credits.log" || fail "a proof of an old statement was held"
# 7c. Odd file names are escaped in the report table.
WITH_ODD=1 setup; run || fail "odd name: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF '`notes&#64;x\|y.md` | rejected' || fail "odd name not escaped: $(jq -r .body "$fx/comment.json" | grep -i notes)"
setup; run || fail "flagged: $(tail -5 "$fx/err")"
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/content"
echo '{"flagged": {"new": {"why": "trivial"}}}' > "$d/c/content/open_review.json"
git -C "$d/c" add -A && git -C "$d/c" commit -qm flag && git -C "$d/c" push -q origin main; rm -rf "$d"
due_now
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "sweep flagged: $(tail -5 "$fx/err")"
! grep -q "proofs/new.lean" "$fx/credits.log" || fail "a proof of a flagged statement was credited"
grep -qF 'withheld: statements/new.lean is flagged' "$fx/out" || fail "flagged not reported in the sweep log"
CREDIT_ONLY=1 run || fail "credit-only: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF '| `proofs/new.lean` | held until' || fail "credit-only report"

# 8. The pull request changes while it is checked: nothing lands, it stays open for a retry.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main); rc=0
MOVE_HEAD_ON=proofs/s2.lean run || rc=$?
[[ $rc != 0 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "moved head: rc $rc"
jq -r .body "$fx/comment.json" | grep -qF 'changed while it was checked' || fail "moved head report"
# 8b. In the loop a moved head is tried again without a comment; the third time the batch is closed.
for k in 1 2 3; do
  setup; rm -f "$fx/comment.json"; rc=0
  BATCH_MOVED_DIR="$fx/moved" MOVE_HEAD_ON=proofs/s2.lean run || rc=$?
  if (( k < 3 )); then [[ $rc != 0 && ! -e $fx/comment.json && ! -e $fx/closed ]] || fail "moved head $k: commented or closed (rc $rc)"; fi
done
jq -r .body "$fx/comment.json" | grep -qF 'changed three times' && [[ -e $fx/closed ]] || fail "moved head 3: not closed"
rm -rf "$fx/moved"

# 9. GitHub refuses the push: nothing lands, it stays open for a retry.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
printf '#!/bin/sh\nexit 1\n' > "$fx/origin.git/hooks/pre-receive"; chmod +x "$fx/origin.git/hooks/pre-receive"
sleep() { :; }; export -f sleep; rc=0
run || rc=$?
unset -f sleep
[[ $rc != 0 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "refused push: rc $rc"
jq -r .body "$fx/comment.json" | grep -qF 'refused the push' || fail "refused push report"
# 10. A proof of a catalogue problem (statement imported from FormalConjectures, no statements/ file) lands.
WITH_FC=1 setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
FC_IDS=Erdos1 run || fail "catalogue proof: $(tail -5 "$fx/err")"
git --git-dir="$fx/origin.git" diff --name-only "$main0" main | grep -qx proofs/Erdos1.lean || fail "catalogue proof not landed"

# 11. GitHub unreachable when landing: nothing lands, the pull request stays open.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
printf '#!/usr/bin/env bash\nmv "%s/origin.git" "%s/origin.gone"\n' "$fx" "$fx" > "$fx/gone.sh"
sleep() { :; }; export -f sleep; rc=0
MOVE_MAIN_ON=proofs/s2.lean MOVE_MAIN_SCRIPT="$fx/gone.sh" run || rc=$?
unset -f sleep; mv "$fx/origin.gone" "$fx/origin.git"
[[ $rc != 0 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "unreachable: rc $rc"
jq -r .body "$fx/comment.json" | grep -qF 'could not be read' || fail "unreachable report"
# 12. --queue: every open [batch] pull request, each in its own run.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
WS="$fx/ws" BC="$fx/bc" bash "$fx/repo/tools/batch_pr.sh" --queue > "$fx/out" 2> "$fx/err" || fail "queue: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) != "$main0" ]] || fail "queue merged nothing"
# 12b. --loop: open batches as they come, each once (a batch left open waits BATCH_RETRY_MINUTES), the sweep first;
# it stops starting batches at its end; two landings are BATCH_PUSH_GAP apart.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main); rm -f "$fx/credits.log"
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=4 BATCH_IDLE_SLEEP=1 HOLD_HOURS=0 \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "loop: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) != "$main0" ]] || fail "loop merged nothing"
[[ $(git --git-dir="$fx/origin.git" rev-list --first-parent --count "$main0..main") == 1 ]] || fail "loop landed the batch more than once"
[[ -s $fx/bc.last-push ]] || fail "loop did not record its landing"
# the loop gives each batch its deadline (its end plus BATCH_DEADLINE_AFTER_LOOP): with none after it, no check starts
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ ! -e $fx/bc.last-push ]] || fail "new origin inherited the previous fixture's push stamp"
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=8 BATCH_IDLE_SLEEP=1 BATCH_DEADLINE_AFTER_LOOP=00 \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "loop deadline: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] && grep -q '#7: the run reached its time limit before any file was accepted' "$fx/err" ||
  fail "loop deadline not passed: $(tail -3 "$fx/err")"
# another shard's loop leaves batch 7 alone
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=2 BATCH_IDLE_SLEEP=1 BATCH_SHARDS=2 BATCH_SHARD=0 \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "loop shard: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "shard 0 of 2 took batch 7"
# BATCH_SWEEP_ALONE=1: shard 0 takes no batch (it sweeps); the others share them modulo BATCH_SHARDS - 1 (7 % 2 = 1:
# shard 2 of 3, never shard 1)
for sh in 0 1; do
  setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
  WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=2 BATCH_IDLE_SLEEP=1 BATCH_SHARDS=3 BATCH_SHARD=$sh BATCH_SWEEP_ALONE=1 \
    bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "sweep-alone shard $sh: $(tail -5 "$fx/err")"
  [[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "sweep-alone: shard $sh of 3 took batch 7"
done
grep -q 'shard 0: credit sweeps only' "$fx/err" && fail "sweep-alone: shard 1 says it only sweeps"
# shard 0 of 7 owns batch 7 (7 % 7 = 0) without it, and takes nothing with it (nor asks for blockers); shard 2 of 7 then
# owns it (7 % 6 = 1: shard 2); one shard alone takes everything, sweep-alone or not
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
echo '{"blockers": [{"pr": 7, "files": 2, "authors": 1}]}' > "$fx/blockers.json"   # (batch 7 holds receipts: a blocker)
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=2 BATCH_IDLE_SLEEP=1 BATCH_SHARDS=7 BATCH_SHARD=0 BATCH_SWEEP_ALONE=1 BATCH_BLOCKERS_FILE="$fx/blockers.json" \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "sweep-alone shard 0 of 7: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "sweep-alone: shard 0 of 7 took batch 7"
grep -q 'shard 0: credit sweeps only' "$fx/err" || fail "sweep-alone: shard 0 does not say it only sweeps"
! grep -q 'blockers first' "$fx/err" || fail "sweep-alone: shard 0 asked for blockers"
# (the same blockers view without sweep-alone: shard 0 of 7 reads it, so the check above is not empty)
setup
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=2 BATCH_IDLE_SLEEP=1 BATCH_SHARDS=7 BATCH_SHARD=0 BATCH_BLOCKERS_FILE="$fx/blockers.json" BATCH_DEADLINE_AFTER_LOOP=00 \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "blockers control: $(tail -5 "$fx/err")"
grep -q 'blockers first' "$fx/err" || fail "blockers control: shard 0 of 7 did not read the blockers view: $(tail -3 "$fx/err")"
for sh in "7 2" "1 0"; do
  set -- $sh; setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
  WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=4 BATCH_IDLE_SLEEP=1 BATCH_SHARDS=$1 BATCH_SHARD=$2 BATCH_SWEEP_ALONE=1 HOLD_HOURS=0 \
    bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "sweep-alone shard $2 of $1: $(tail -5 "$fx/err")"
  [[ $(git --git-dir="$fx/origin.git" rev-parse main) != "$main0" ]] || fail "sweep-alone: shard $2 of $1 left batch 7: $(tail -5 "$fx/err")"
done
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=4 BATCH_IDLE_SLEEP=1 BATCH_SHARDS=3 BATCH_SHARD=2 BATCH_SWEEP_ALONE=1 HOLD_HOURS=0 \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "sweep-alone shard 2: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) != "$main0" ]] || fail "sweep-alone: shard 2 of 3 left batch 7: $(tail -5 "$fx/err")"
# Hold the fixture clock until the actual gap sleep. Setup and pre-push work
# can otherwise consume the last two seconds and correctly skip the wait.
setup
(
  export GAP_CLOCK="$fx/gap-clock"
  t0=$(date +%s)
  echo "$t0" > "$GAP_CLOCK"
  echo $(( t0 - 10 )) > "$fx/bc.stamp"
  date() {
    if [[ $* == +%s ]]; then cat "$GAP_CLOCK"; else command date "$@"; fi
  }
  sleep() {
    command sleep "$@" || return 1
    if [[ $* == 2 ]]; then echo $(( $(cat "$GAP_CLOCK") + 2 )) > "$GAP_CLOCK"; fi
  }
  export -f date sleep
  WS="$fx/ws" BC="$fx/bc" BATCH_PUSH_GAP=12 BATCH_PUSH_STAMP="$fx/bc.stamp" bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err" ||
    fail "push gap: $(tail -5 "$fx/err")"
  (( $(command date +%s) - t0 >= 2 && $(cat "$GAP_CLOCK") == t0 + 2 )) &&
    grep -q 'push gap: landing in 2s' "$fx/err" || fail "the push gap was not kept"
  git --git-dir="$fx/origin.git" log -1 --format=%s main | grep -q '^\[batch\]' || fail "batch did not land after the gap"
)
# 12c. The loop lands the batches it checked together: ONE push, each batch's commit on the one before (its head as
# second parent); a file both carry lands from the first only; each is credited and reported as alone.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main); rm -f "$fx/comment.8.json"
git -C "$fx/seed" checkout -q -b batch8 main
mkdir -p "$fx/seed/proofs"; echo "eight" > "$fx/seed/statements/eight.lean"; echo "another proof of s2" > "$fx/seed/proofs/s2.lean"
git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm batch8 && git -C "$fx/seed" push -q "file://$fx/origin.git" "HEAD:refs/pull/8/head"
head8=$(git -C "$fx/seed" rev-parse HEAD)
jq -n --arg h "$head8" '{number: 8, state: "open", title: "[batch] eight", user: {login: "Bob"}, base: {ref: "main"}, head: {sha: $h}, html_url: "https://github.com/o/r/pull/8", created_at: "2026-12-01T00:00:00Z", body: ""}' > "$fx/pr8.json"
printf '7 Alice\n8 Bob\n' > "$fx/search.txt"
# counts the pushes that update main (the credit markers are pushes to refs/tags/batch-credit/*, not to main)
printf '#!/bin/sh\nwhile read -r o n r; do [ "$r" = refs/heads/main ] || continue; c=$(cat "%s/pushes" 2>/dev/null || echo 0); echo $((c + 1)) > "%s/pushes"; done\n' "$fx" "$fx" > "$fx/origin.git/hooks/pre-receive"
chmod +x "$fx/origin.git/hooks/pre-receive"; rm -f "$fx/pushes"
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=3 BATCH_IDLE_SLEEP=1 \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "group loop: $(tail -5 "$fx/err")"
rm -f "$fx/origin.git/hooks/pre-receive" "$fx/search.txt"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(cat "$fx/pushes" 2>/dev/null) == 1 ]] || fail "the group took $(cat "$fx/pushes" 2>/dev/null) pushes: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse "$tip^2") == "$head8" && $(git --git-dir="$fx/origin.git" rev-parse "$tip^1^2") == "$head" &&
   $(git --git-dir="$fx/origin.git" rev-parse "$tip^1^1") == "$main0" ]] || fail "group chain: $(git --git-dir="$fx/origin.git" log --format='%h %p %s' -3 main) // $(cat "$fx/bc.group.log" 2>/dev/null | tail -5)"
[[ $(git --git-dir="$fx/origin.git" show "$tip:proofs/s2.lean") == "proof of s2" ]] || fail "the second batch's copy of a file replaced the first's"
git --git-dir="$fx/origin.git" cat-file -e "$tip:statements/eight.lean" || fail "the second batch's own file did not land"
jq -r .body "$fx/comment.json" | grep -qF '3 merged in' || fail "group: report of #7"
jq -r .body "$fx/comment.8.json" | grep -qF '`proofs/s2.lean` | rejected | an earlier open batch from another author (#7) has this file' || fail "group: report of #8: $(jq -r .body "$fx/comment.8.json" 2>/dev/null | head -8)"
grep -qF "8 statements/eight.lean https://github.com/o/r/pull/8#statements/eight.lean $tip" "$fx/credits.log" || fail "group: credit of #8: $(cat "$fx/credits.log")"
git -C "$fx/seed" checkout -q batch
# 12d. The group's push fails every time: nothing lands, and neither pull request is closed (not even #8, whose shared
# file was left to #7's copy in the chain that never landed).
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main); rm -f "$fx/comment.8.json"
git -C "$fx/seed" checkout -q -b batch8b main
mkdir -p "$fx/seed/proofs"; echo "another proof of s2" > "$fx/seed/proofs/s2.lean"
git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm batch8b && git -C "$fx/seed" push -q "file://$fx/origin.git" "HEAD:refs/pull/8/head"
head8=$(git -C "$fx/seed" rev-parse HEAD)
jq -n --arg h "$head8" '{number: 8, state: "open", title: "[batch] eight", user: {login: "Alice"}, base: {ref: "main"}, head: {sha: $h}, html_url: "https://github.com/o/r/pull/8", created_at: "2026-12-01T00:00:00Z", body: ""}' > "$fx/pr8.json"
printf '7 Alice\n8 Alice\n' > "$fx/search.txt"
printf '#!/bin/sh\necho "remote: internal error" >&2; exit 1\n' > "$fx/origin.git/hooks/pre-receive"; chmod +x "$fx/origin.git/hooks/pre-receive"
sleep() { :; }; export -f sleep
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=2 BATCH_IDLE_SLEEP=1 \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "failed group loop: $(tail -5 "$fx/err")"
unset -f sleep; rm -f "$fx/origin.git/hooks/pre-receive" "$fx/search.txt"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "a failed group changed main"
[[ ! -e $fx/closed ]] || fail "a failed group closed a pull request: $(cat "$fx/closed")"
git -C "$fx/seed" checkout -q batch
# With the default reserve, only the first pass may start in a short loop. It must still land.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
printf '7 Alice\n9 Bob\n' > "$fx/search.txt"
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=12 BATCH_IDLE_SLEEP=1 BATCH_PUSH_GAP=0 BATCH_PASS_SECONDS=0 BATCH_PASS_MIN_LEFT="" \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "reserve: $(tail -5 "$fx/err")"
rm -f "$fx/search.txt"
grep -q 'under 900s of the loop left: no new pass' "$fx/err" || fail "reserve: $(tail -8 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-list --first-parent --count "$main0..main") == 1 ]] || fail "reserve: first pass lost"
if grep -q 'cannot read pull request #9' "$fx/err"; then fail "reserve: next pass started"; fi
# Use a two-second reserve in the two short loops that need multiple passes.
# 12d2. A pass ends after BATCH_PASS_MINUTES once it has taken a batch (here at once): its group lands, the queue is
# read again, and the author's second batch (#8, Alice) is taken in the next pass, before a later author's (#9, Bob)
# that the first pass would otherwise have reached first.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main); rm -f "$fx/comment.8.json"
git -C "$fx/seed" checkout -q -b batch8c main
echo "eight" > "$fx/seed/statements/eight.lean"
git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm batch8c && git -C "$fx/seed" push -q "file://$fx/origin.git" "HEAD:refs/pull/8/head"
head8=$(git -C "$fx/seed" rev-parse HEAD)
jq -n --arg h "$head8" '{number: 8, state: "open", title: "[batch] eight", user: {login: "Alice"}, base: {ref: "main"}, head: {sha: $h}, html_url: "https://github.com/o/r/pull/8", created_at: "2026-12-01T00:00:00Z", body: ""}' > "$fx/pr8.json"
printf '7 Alice\n8 Alice\n9 Bob\n' > "$fx/search.txt"
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=12 BATCH_PASS_MIN_LEFT=2 BATCH_IDLE_SLEEP=1 BATCH_PUSH_GAP=0 BATCH_PASS_SECONDS=0 \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "pass loop: $(tail -5 "$fx/err")"
rm -f "$fx/search.txt"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
git --git-dir="$fx/origin.git" cat-file -e "$tip:statements/eight.lean" || fail "pass: the author's second batch did not land: $(tail -8 "$fx/err")"
git --git-dir="$fx/origin.git" cat-file -e "$tip:statements/new.lean" || fail "pass: the first batch did not land"
grep -q 'pass ended after' "$fx/err" || fail "pass: no pass ended"
l7=$(grep -n '#7 checked' "$fx/err" | head -1 | cut -d: -f1); l8=$(grep -n '#8 checked' "$fx/err" | head -1 | cut -d: -f1)
l9=$(grep -n 'cannot read pull request #9' "$fx/err" | head -1 | cut -d: -f1)
[[ -n $l7 && -n $l8 && -n $l9 ]] && (( l7 < l8 && l8 < l9 )) || fail "pass: order of the batches taken: #7 ${l7:-none}, #8 ${l8:-none}, #9 ${l9:-none}"
# the first pass landed #7 before #8 was taken: two landings, #8's on top of #7's
[[ $(git --git-dir="$fx/origin.git" rev-list --first-parent --count "$main0..main") == 2 &&
   $(git --git-dir="$fx/origin.git" rev-parse "$tip^2") == "$head8" ]] || fail "pass: landings: $(git --git-dir="$fx/origin.git" log --format='%h %s' -3 main)"
git -C "$fx/seed" checkout -q batch
# 12d3. Blockers first (the site's blockers view): #8, which site receipts wait behind, is taken first, still one batch
# per author per pass (Alice's #7 waits for the next pass, after Bob's #9); a number not open is ignored.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
git -C "$fx/seed" checkout -q -b batch8d main
echo "eight" > "$fx/seed/statements/eight.lean"
git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm batch8d && git -C "$fx/seed" push -q "file://$fx/origin.git" "HEAD:refs/pull/8/head"
head8=$(git -C "$fx/seed" rev-parse HEAD)
jq -n --arg h "$head8" '{number: 8, state: "open", title: "[batch] eight", user: {login: "Alice"}, base: {ref: "main"}, head: {sha: $h}, html_url: "https://github.com/o/r/pull/8", created_at: "2026-12-01T00:00:00Z", body: ""}' > "$fx/pr8.json"
printf '7 Alice\n8 Alice\n9 Bob\n' > "$fx/search.txt"
echo '{"blockers": [{"pr": 8, "files": 12, "authors": 3}, {"pr": 4242, "files": 3, "authors": 1}, {"pr": "x", "files": 1}]}' > "$fx/blockers.json"
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=20 BATCH_PASS_MIN_LEFT=2 BATCH_IDLE_SLEEP=1 BATCH_PUSH_GAP=0 BATCH_PASS_SECONDS=600 BATCH_BLOCKERS_FILE="$fx/blockers.json" \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "blockers loop: $(tail -5 "$fx/err")"
grep -q 'blockers first: 1 open batches hold site receipts (2 listed by the site; at most 4 a pass)' "$fx/err" || fail "blockers: $(grep -m2 blockers "$fx/err")"
l7=$(grep -n '#7 checked' "$fx/err" | head -1 | cut -d: -f1); l8=$(grep -n '#8 checked' "$fx/err" | head -1 | cut -d: -f1)
l9=$(grep -n 'cannot read pull request #9' "$fx/err" | head -1 | cut -d: -f1)
[[ -n $l7 && -n $l8 && -n $l9 ]] && (( l8 < l9 && l9 < l7 )) || fail "blockers: order of the batches taken: #8 ${l8:-none}, #9 ${l9:-none}, #7 ${l7:-none}"
(( $(grep -c '#8 checked' "$fx/err") == 1 )) || fail "blockers: #8 taken again"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
git --git-dir="$fx/origin.git" cat-file -e "$tip:statements/eight.lean" && git --git-dir="$fx/origin.git" cat-file -e "$tip:statements/new.lean" ||
  fail "blockers: not both landed: $(tail -6 "$fx/err")"
# a blocker the pass's map found cannot land (#9: no head on GitHub, <map>.nohead) is not taken first, however many
# receipts the site says wait on it: it keeps its place in the order (after #8, the blocker that can land)
setup; git -C "$fx/seed" checkout -q -B batch8d main
echo "eight" > "$fx/seed/statements/eight.lean"
git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm batch8d && git -C "$fx/seed" push -q -f "file://$fx/origin.git" "HEAD:refs/pull/8/head"
jq -n --arg h "$(git -C "$fx/seed" rev-parse HEAD)" '{number: 8, state: "open", title: "[batch] eight", user: {login: "Alice"}, base: {ref: "main"}, head: {sha: $h}, html_url: "https://github.com/o/r/pull/8", created_at: "2026-12-01T00:00:00Z", body: ""}' > "$fx/pr8.json"
printf '7 Alice\n8 Alice\n9 Bob\n' > "$fx/search.txt"
echo '{"blockers": [{"pr": 9, "files": 40, "authors": 9}, {"pr": 8, "files": 12, "authors": 3}]}' > "$fx/blockers.dead.json"
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=20 BATCH_PASS_MIN_LEFT=2 BATCH_IDLE_SLEEP=1 BATCH_PUSH_GAP=0 BATCH_PASS_SECONDS=600 BATCH_BLOCKERS_FILE="$fx/blockers.dead.json" \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "dead blocker loop: $(tail -5 "$fx/err")"
grep -q 'blockers: 1 listed by the site cannot land (no head, or unrelated to main): not taken first' "$fx/err" || fail "dead blocker: not logged: $(grep -m3 blockers "$fx/err")"
grep -q 'blockers first: 1 open batches hold site receipts (1 listed by the site; at most 4 a pass)' "$fx/err" || fail "dead blocker: $(grep -m2 'blockers first' "$fx/err")"
l8=$(grep -n '#8 checked' "$fx/err" | head -1 | cut -d: -f1); l9=$(grep -n 'cannot read pull request #9' "$fx/err" | head -1 | cut -d: -f1)
[[ -n $l8 && -n $l9 ]] && (( l8 < l9 )) || fail "dead blocker: taken before the one that can land: #8 ${l8:-none}, #9 ${l9:-none}"
rm -f "$fx/blockers.dead.json"
# a blocker that runs past the whole pass does not end it before one batch in the order as before is taken (#9, Bob)
setup; git -C "$fx/seed" checkout -q -B batch8d main
echo "eight" > "$fx/seed/statements/eight.lean"
git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm batch8d && git -C "$fx/seed" push -q -f "file://$fx/origin.git" "HEAD:refs/pull/8/head"
jq -n --arg h "$(git -C "$fx/seed" rev-parse HEAD)" '{number: 8, state: "open", title: "[batch] eight", user: {login: "Alice"}, base: {ref: "main"}, head: {sha: $h}, html_url: "https://github.com/o/r/pull/8", created_at: "2026-12-01T00:00:00Z", body: ""}' > "$fx/pr8.json"
printf '7 Alice\n8 Alice\n9 Bob\n' > "$fx/search.txt"
printf '#!/usr/bin/env bash\n[[ $(git -C "$WS" diff --name-only "$4^" "$4") == statements/eight.lean ]] && sleep 4\nexec bash %q "$@"\n' "$fx/check.sh" > "$fx/slow8.sh"
CHECK="$fx/slow8.sh" WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=8 BATCH_IDLE_SLEEP=1 BATCH_PUSH_GAP=0 BATCH_PASS_SECONDS=2 BATCH_BLOCKERS_SHARE=100 \
  BATCH_BLOCKERS_FILE="$fx/blockers.json" bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "blockers overrun: $(tail -5 "$fx/err")"
l8=$(grep -n '#8 checked' "$fx/err" | head -1 | cut -d: -f1 || true); l9=$(grep -n 'cannot read pull request #9' "$fx/err" | head -1 | cut -d: -f1 || true)
le=$(grep -n 'pass ended after' "$fx/err" | head -1 | cut -d: -f1 || true)
[[ -n $l8 && -n $l9 ]] && (( l8 < l9 )) && { [[ -z $le ]] || (( l9 < le )); } ||
  fail "blockers overrun: #8 ${l8:-none}, #9 ${l9:-none}, pass end ${le:-none}"
# the cap (BATCH_BLOCKERS_PER_PASS=0), and no share of the pass (BATCH_BLOCKERS_SHARE=0): no blocker goes first, the
# order as before (#7 first)
for lim in BATCH_BLOCKERS_PER_PASS=0 BATCH_BLOCKERS_SHARE=0; do
setup; git -C "$fx/seed" checkout -q -B batch8d main
echo "eight" > "$fx/seed/statements/eight.lean"
git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm batch8d && git -C "$fx/seed" push -q -f "file://$fx/origin.git" "HEAD:refs/pull/8/head"
jq -n --arg h "$(git -C "$fx/seed" rev-parse HEAD)" '{number: 8, state: "open", title: "[batch] eight", user: {login: "Alice"}, base: {ref: "main"}, head: {sha: $h}, html_url: "https://github.com/o/r/pull/8", created_at: "2026-12-01T00:00:00Z", body: ""}' > "$fx/pr8.json"
printf '7 Alice\n8 Alice\n9 Bob\n' > "$fx/search.txt"
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=4 BATCH_IDLE_SLEEP=1 BATCH_PUSH_GAP=0 BATCH_BLOCKERS_FILE="$fx/blockers.json" \
  env "$lim" bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "blockers cap ($lim): $(tail -5 "$fx/err")"
l7=$(grep -n '#7 checked' "$fx/err" | head -1 | cut -d: -f1 || true); l8=$(grep -n '#8 checked' "$fx/err" | head -1 | cut -d: -f1 || true)
[[ -n $l7 ]] && { [[ -z $l8 ]] || (( l7 < l8 )); } || fail "blockers cap ($lim): #7 ${l7:-none}, #8 ${l8:-none}"
done
# unreadable view: the order as before
setup; printf '7 Alice\n' > "$fx/search.txt"; echo 'not json' > "$fx/blockers.json"
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=3 BATCH_IDLE_SLEEP=1 BATCH_PUSH_GAP=0 BATCH_BLOCKERS_FILE="$fx/blockers.json" \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "blockers unreadable: $(tail -5 "$fx/err")"
grep -q '#7 checked' "$fx/err" && ! grep -q 'blockers first' "$fx/err" || fail "blockers unreadable: $(grep -E 'blockers|#7' "$fx/err" | head -3)"
rm -f "$fx/search.txt" "$fx/blockers.json"
git -C "$fx/seed" checkout -q batch
# 12e. Filing order with single pull requests: an earlier open one from another author keeps its problem's file out of
# the batch; the same author's, or a later one, does not; without the site's list nothing is checked (tried later).
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
echo '{"asOf": "2099-01-01T00:00:00Z", "earliest": {"proofs/s2.lean": {"pr": 5, "by": "Carol"}, "proofs/orphan.lean": {"pr": 9, "by": "Dan"}}}' > "$fx/order.json"
run || fail "filing order: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | rejected | an earlier open pull request from another author (#5)' || fail "filing order: s2 not held back: $(jq -r .body "$fx/comment.json" | head -12)"
jq -r .body "$fx/comment.json" | grep -qF '`statements/new.lean` | merged' || fail "filing order: a file nobody else has was held back"
! git --git-dir="$fx/origin.git" cat-file -e "$(git --git-dir="$fx/origin.git" rev-parse main):proofs/s2.lean" 2>/dev/null || fail "filing order: s2 landed"
echo '{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}' > "$fx/order.json"
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main); rc=0
BATCH_ORDER_FILE="$fx/no-such-file" run || rc=$?
[[ $rc == 4 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/comment.json ]] || fail "filing order unreadable: rc $rc"
echo '{"asOf": "2026-11-30T00:00:00Z", "earliest": {}}' > "$fx/stale.json"; rc=0
BATCH_ORDER_FILE="$fx/stale.json" run || rc=$?
[[ $rc == 4 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "a list older than the batch was trusted: rc $rc"
# listedFrom: a list whose listing began after the batch was opened is enough (no 30-minute wait); one that began
# before it is not, however recent
echo '{"asOf": "2026-12-01T00:10:00Z", "listedFrom": "2026-12-01T00:05:00Z", "earliest": {}}' > "$fx/listed.json"; rc=0
BATCH_ORDER_FILE="$fx/listed.json" run || rc=$?
[[ $rc == 0 && $(git --git-dir="$fx/origin.git" rev-parse main) != "$main0" ]] || fail "a list whose listing began after the batch was refused: rc $rc"
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
for began in 2026-11-30T23:00:00Z 2026-12-01T00:00:00Z; do   # before the batch was opened, and the same second
  echo "{\"asOf\": \"2099-01-01T00:00:00Z\", \"listedFrom\": \"$began\", \"earliest\": {}}" > "$fx/listed.json"; rc=0
  BATCH_ORDER_FILE="$fx/listed.json" run || rc=$?
  [[ $rc == 4 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "a list whose listing began at $began was trusted: rc $rc"
done
# 12e2. An open batch whose head GitHub does not have (#9 here) is left out of the map; the others land.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
printf '7 Alice\n9 Bob\n' > "$fx/search.txt"
run || fail "a missing head blocked the map: $(tail -5 "$fx/err")"
rm -f "$fx/search.txt"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) != "$main0" ]] || fail "nothing landed with a missing open head"
grep -q 'open batches with no head on GitHub' "$fx/err" || fail "the missing head was not reported"
# 12e3. Filing order with the site's receipts: an earlier receipt from another author keeps its file out of the batch.
setup
echo '{"earliest": {"proofs/s2.lean": {"seq": 9, "handle": "zoe", "receivedAt": "2026-11-30T00:00:00.000Z"}, "statements/new.lean": {"seq": 10, "handle": "zoe", "receivedAt": "2026-12-02T00:00:00.000Z"}}}' > "$fx/receipts.json"
run || fail "receipt order: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | rejected | an earlier submission received by the site (receipt 9)' || fail "an earlier receipt did not go first"
jq -r .body "$fx/comment.json" | grep -qF '`statements/new.lean` | merged' || fail "a later receipt held a batch file back"
# 12e4. The site's live switch off (a rollback): its queued receipts hold nothing back.
setup
echo '{"enabled": true, "live": false, "earliest": {"proofs/s2.lean": {"seq": 9, "handle": "zoe", "receivedAt": "2026-11-30T00:00:00.000Z"}}}' > "$fx/receipts.json"
run || fail "receipts while not live: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | merged' || fail "a receipt held a batch file back while the site is not live"
# 12e5. A receipt credited at acceptance (accepted: final) is a path barrier whatever its author and time (r3 review
# P1-c): the batch author's own receipt, received after the batch was opened, still keeps the file out.
setup
echo '{"earliest": {"proofs/s2.lean": {"seq": 11, "handle": "alice", "receivedAt": "2099-01-01T00:00:00.000Z", "accepted": true}}}' > "$fx/receipts.json"
run || fail "an accepted receipt: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | rejected | already accepted and credited by the site (receipt 11)' || fail "an accepted receipt of the author's own, later, did not keep its file out"
jq -r .body "$fx/comment.json" | grep -qF '`statements/new.lean` | merged' || fail "an accepted receipt held another file back"
echo '{"earliest": {}}' > "$fx/receipts.json"
# 12e6. Julian's P1 (19 Dec 13:36Z), the cross-lane race: the filing order read no accepted receipt (12e5's check
# passes), then a site receipt of proofs/s2.lean is credited at acceptance while the batch is checked. With
# .github/path-reserve on on main, the final reservation right before the push is refused for that path: nothing is
# pushed (no second credit identity), the batch is left open (not closed, no file rejected for it), the report says so.
path_reserve_switch() {  # $1: the switch's line on origin main
  local d; d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/.github"
  echo "$1" > "$d/c/.github/path-reserve"
  git -C "$d/c" add -A && git -C "$d/c" commit -qm "path reserve $1" && git -C "$d/c" push -q origin main; rm -rf "$d"
}
setup; path_reserve_switch on
main0=$(git --git-dir="$fx/origin.git" rev-parse main)
echo '{"ok": true, "required": true, "reserved": true, "until": "2099-01-01T00:00:00.000Z", "results": {"statements/new.lean": {"ok": true}, "proofs/new.lean": {"ok": true}, "proofs/s2.lean": {"ok": false, "by": "receipt 11"}}}' > "$fx/reserve.json"
: > "$fx/reserve.log"; rc=0
OMA_PATH_RESERVE_ANSWER="$fx/reserve.json" OMA_PATH_RESERVE_LOG="$fx/reserve.log" run || rc=$?
[[ $rc != 0 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "reserved path: pushed or closed (rc $rc): $(tail -5 "$fx/err")"
grep -q 'proofs/s2.lean is reserved by the site.s receipt 11 (credited at acceptance): not pushed, held' "$fx/err" || fail "reserved path: no log: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF 'the site credited one of them at acceptance' || fail "reserved path: report"
! jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | rejected' || fail "reserved path: the file was rejected, not held"
jq -e '.holder == "batch:7" and ([.items[].path] | sort) == ["proofs/new.lean", "proofs/s2.lean", "statements/new.lean"]' "$fx/reserve.log" > /dev/null ||
  fail "reserved path: the reservation asked for $(cat "$fx/reserve.log")"
# (the next run: the filing order now sees the accepted receipt and turns that one file away; the rest lands, 12e5)
# 12e7. The reverse order: the batch's reservation answered ok first (the site then refuses the receipt's credit at
# acceptance, 'path_reserved': tests/pathreserve.test.mjs): the batch lands as before.
setup; path_reserve_switch on
echo '{"ok": true, "required": true, "reserved": true, "until": "2099-01-01T00:00:00.000Z", "results": {"statements/new.lean": {"ok": true}, "proofs/new.lean": {"ok": true}, "proofs/s2.lean": {"ok": true}}}' > "$fx/reserve.json"
OMA_PATH_RESERVE_ANSWER="$fx/reserve.json" run || fail "reserved first: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | merged' || fail "reserved first: not landed"
# 12e8. The switch on and no answer from the site: fail closed (nothing pushed, left open); the switch off (or no file):
# the site is never asked (every other case here).
setup; path_reserve_switch on; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
sleep() { :; }; export -f sleep; rc=0
OMA_PATH_RESERVE_ANSWER="$fx/no-such-answer" run || rc=$?
unset -f sleep
[[ $rc != 0 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "no reservation answer: pushed or closed (rc $rc)"
setup; path_reserve_switch off; : > "$fx/reserve.log"
OMA_PATH_RESERVE_ANSWER="$fx/no-such-answer" OMA_PATH_RESERVE_LOG="$fx/reserve.log" run || fail "switch off: $(tail -5 "$fx/err")"
[[ ! -s $fx/reserve.log ]] && jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | merged' || fail "switch off: the site was asked, or nothing landed"
# 12f. Review flags that cannot be read: nothing lands, nothing is closed (never read as "nothing flagged").
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/content"
echo '{"flagged": ' > "$d/c/content/open_review.json"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "broken flags" && git -C "$d/c" push -q origin main; rm -rf "$d"
main0=$(git --git-dir="$fx/origin.git" rev-parse main)
sleep() { :; }; export -f sleep; rc=0
run || rc=$?
unset -f sleep
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "unreadable flags: something landed or was closed (rc $rc)"
# 13. A proof of a statement already flagged on main is not merged (as the merger holds it).
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/content"
echo '{"flagged": {"s2": {"why": "mis-stated"}}}' > "$d/c/content/open_review.json"
git -C "$d/c" add -A && git -C "$d/c" commit -qm flag && git -C "$d/c" push -q origin main; rm -rf "$d"
run || fail "flagged on main: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
! git --git-dir="$fx/origin.git" diff --name-only "$tip^1" "$tip" | grep -qx proofs/s2.lean || fail "proof of a flagged statement merged"
jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | rejected | its statement is flagged' || fail "flagged reason"

# 14. A dry-run sweep sends no credit.
setup; run || fail "dry sweep setup: $(tail -5 "$fx/err")"
rm -f "$fx/credits.log"
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 DRY_RUN=1 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "dry sweep: $(tail -5 "$fx/err")"
[[ ! -e $fx/credits.log ]] || fail "a dry-run sweep sent credit: $(cat "$fx/credits.log")"
# 15. Another push lands first twice (main moves every minute or two in production): the batch lands on the third try.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
printf '#!/bin/sh\ngrep -q " refs/heads/main$" || exit 0   # only pushes to main race (not the credit markers)\nn=$(cat "%s/races" 2>/dev/null || echo 0); echo $((n + 1)) > "%s/races"\n[ "$n" -ge 2 ] && exit 0\necho "cannot lock ref refs/heads/main: is at 1111 but expected 2222" >&2; exit 1\n' "$fx" "$fx" > "$fx/origin.git/hooks/pre-receive"
chmod +x "$fx/origin.git/hooks/pre-receive"; rm -f "$fx/races"
sleep() { :; }; export -f sleep
run || fail "race: $(tail -5 "$fx/err")"
unset -f sleep; rm -f "$fx/origin.git/hooks/pre-receive"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) != "$main0" && $(cat "$fx/races") == 3 ]] || fail "race: races $(cat "$fx/races" 2>/dev/null)"
grep -q 'push 1 refused' "$fx/err" && grep -q 'push 2 refused' "$fx/err" || fail "race not logged"
# 16. The head moves between landing attempts: nothing lands and the pull request stays open.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
printf '#!/bin/sh\necho "cannot lock ref refs/heads/main: is at 1111 but expected 2222" >&2; exit 1\n' > "$fx/origin.git/hooks/pre-receive"
chmod +x "$fx/origin.git/hooks/pre-receive"
# The contributor pushes while the batch job waits between attempts (a hook may not move refs during a push).
eval "sleep() { git --git-dir='$fx/origin.git' update-ref refs/pull/7/head \$(git --git-dir='$fx/origin.git' rev-parse main); }"
export -f sleep; rc=0
run || rc=$?
unset -f sleep; rm -f "$fx/origin.git/hooks/pre-receive"
[[ $rc != 0 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "head moved between attempts: rc $rc"
jq -r .body "$fx/comment.json" | grep -qF 'changed while it was checked' || fail "moved-between-attempts report"
# 17. The loop and the site's queue: site_batch.sh gets a deadline after the loop's end (so it reports before the job is
# killed), and receipt numbers reused (its exit 5) are an error annotation on the run. The site's index of main
# (--main-sync, full loads) runs in the background: one that stalls never holds the claims (nor the loop's end).
setup
cat > "$fx/repo/tools/site_batch.sh" <<EOF
#!/usr/bin/env bash
[[ \${1:-} == --sweep ]] && exit 0
[[ \${1:-} == --main-sync ]] && { echo "\${SITE_DEADLINE:-none}" > "$fx/site-main-deadline"; echo \$\$ > "$fx/site-main-pid"; exec sleep 60; }
[[ -e $fx/site-claim-start ]] || date +%s > "$fx/site-claim-start"
echo "\${SITE_DEADLINE:-none}" > "$fx/site-deadline"
echo "\${BATCH_MAP_SECONDS:-none} \${BATCH_MAP_DIFF_SECONDS:-none}" > "$fx/site-map-budget"
echo "the site's receipt numbers are reused (its database restored?): receipt 3 landed on main as x; nothing lands until it is put right" >&2
exit 5
EOF
t0=$(date +%s); : > "$fx/search.txt"   # (no open batch: the loop goes straight to the site's queue)
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=3 BATCH_IDLE_SLEEP=1 bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "loop with a halted site queue: $(tail -5 "$fx/err")"
t1=$(date +%s)
rm -f "$fx/search.txt"
# (a --main-sync that stalls, sleep 60: the claim came at once, the loop ended on time; the stalled one still runs alone)
c=$(cat "$fx/site-claim-start" 2>/dev/null)
[[ $c =~ ^[0-9]+$ ]] && (( c - t0 <= 3 && t1 - t0 <= 15 )) || fail "a stalled --main-sync held the loop: claim at +$(( ${c:-0} - t0 ))s, loop $(( t1 - t0 ))s"
p=$(cat "$fx/site-main-pid" 2>/dev/null); [[ $p =~ ^[0-9]+$ ]] && kill -0 "$p" 2>/dev/null || fail "--main-sync was not run in the background"
[[ $p =~ ^[0-9]+$ ]] && kill "$p" 2>/dev/null
grep -q '^::error title=Site queue halted::site_batch.sh: .*receipt numbers are reused' "$fx/out" || fail "no error annotation for a halted site queue: $(cat "$fx/out")"
d=$(cat "$fx/site-deadline" 2>/dev/null)
[[ $d =~ ^[0-9]+$ ]] && (( d - t0 >= 4200 && d - t0 <= 4300 )) || fail "site_batch.sh's deadline: $d (loop started $t0)"
# (the site's index of main, full loads included, with the sweeps: within the loop, never past its end)
d=$(cat "$fx/site-main-deadline" 2>/dev/null)
[[ $d =~ ^[0-9]+$ ]] && (( d - t0 >= 0 && d - t0 <= 100 )) || fail "site_batch.sh --main-sync's deadline: $d (loop started $t0)"
# (the site claim's map of the open batches: a short budget, the pass's own map having just read what it could)
[[ $(cat "$fx/site-map-budget" 2>/dev/null) == "60 60" ]] || fail "site_batch.sh's map budget in the loop: $(cat "$fx/site-map-budget" 2>/dev/null)"
rm -f "$fx/repo/tools/site_batch.sh"
# 17b. The site's main observed (site_batch.sh --main-observe) every BATCH_MAIN_OBSERVE_SECONDS in shard 0, in the
# background: an interval after the start, then again; its own work dir and the loop's end for deadline; none begun after
# the loop's end, nor after the loop ended early; one that stalls never holds the loop; none in another shard, nor with
# BATCH_MAIN_OBSERVE_SECONDS=0.
setup
cat > "$fx/repo/tools/site_batch.sh" <<EOF
#!/usr/bin/env bash
if [[ \${1:-} == --main-observe ]]; then echo "\$(date +%s) \$BC \${SITE_DEADLINE:-none}" >> "$fx/observe.log"; echo \$\$ > "$fx/observe.pid"; exec sleep "\${OBS_SLEEP:-0}"; fi
exit 0
EOF
: > "$fx/search.txt"; rm -f "$fx/observe.log"
t0=$(date +%s)
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=5 BATCH_IDLE_SLEEP=1 BATCH_PASS_MIN_LEFT=0 BATCH_MAIN_OBSERVE_SECONDS=1 bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "loop, observe: $(tail -5 "$fx/err")"
sleep 3; t1=$(date +%s)
k=$(wc -l < "$fx/observe.log" 2> /dev/null || echo 0)
(( k >= 2 )) || fail "17b: main observed $k times in a 5 s loop every 1 s"
awk -v b="$fx/bc.site-observe" -v t0="$t0" '$2 != b || $3 < t0 + 4 || $3 > t0 + 7 || $1 < t0 + 1 || $1 > $3 { bad = 1 } END { exit bad }' "$fx/observe.log" ||
  fail "17b: an observation's work dir, deadline or time: $(cat "$fx/observe.log") (loop started $t0)"
sleep 2; [[ $(wc -l < "$fx/observe.log") == "$k" ]] || fail "17b: main observed after the loop's end: $(cat "$fx/observe.log")"
# (an observation that stalls: the loop still ends on time)
rm -f "$fx/observe.log" "$fx/observe.pid"; t0=$(date +%s)
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=3 BATCH_IDLE_SLEEP=1 BATCH_MAIN_OBSERVE_SECONDS=1 OBS_SLEEP=60 bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "loop, stalled observe: $(tail -5 "$fx/err")"
(( $(date +%s) - t0 <= 15 )) && [[ -s $fx/observe.log ]] || fail "17b: a stalled observation held the loop: $(( $(date +%s) - t0 ))s, $(cat "$fx/observe.log" 2> /dev/null)"
p=$(cat "$fx/observe.pid" 2> /dev/null); [[ $p =~ ^[0-9]+$ ]] && { kill "$p" 2> /dev/null || true; }   # (gone with the loop now: below)
# (and the loop gone, here before its time (no new pass): no observation after it)
sleep 2; rm -f "$fx/observe.log"; sleep 2; [[ ! -s $fx/observe.log ]] || fail "17b: main observed after the loop ended: $(cat "$fx/observe.log")"
# (20 Dec review) the loop's exit ends the observer, its sleep and the observation it runs: neither holds the loop's
# output pipe (batch-pr.yml's `| tee`) open after it. A stalled observation (60 s), then a loop gone before its time
# (no pass: under BATCH_PASS_MIN_LEFT) whose observer sleeps 20 s before its first observation
rm -f "$fx/observe.log" "$fx/observe.pid"; t0=$(date +%s)
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=3 BATCH_IDLE_SLEEP=1 BATCH_MAIN_OBSERVE_SECONDS=1 OBS_SLEEP=60 bash "$fx/repo/tools/batch_pr.sh" --loop 2>&1 | cat > "$fx/out"
(( $(date +%s) - t0 <= 15 )) && [[ -s $fx/observe.log ]] || fail "17b: a stalled observation held the loop's output pipe: $(( $(date +%s) - t0 ))s"
sleep 1; p=$(cat "$fx/observe.pid" 2> /dev/null); [[ $p =~ ^[0-9]+$ ]] && ! kill -0 "$p" 2> /dev/null || { kill "$p" 2> /dev/null; fail "17b: the observation outlived the loop"; }
t0=$(date +%s)
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=60 BATCH_IDLE_SLEEP=1 BATCH_MAIN_OBSERVE_SECONDS=20 bash "$fx/repo/tools/batch_pr.sh" --loop 2>&1 | cat > "$fx/out"
(( $(date +%s) - t0 <= 10 )) || fail "17b: the observer's sleep held the loop's output pipe: $(( $(date +%s) - t0 ))s"
# (wired in batch-pr.yml from the repository variable, the default kept in the script: unset or empty, 300)
grep -qF "BATCH_MAIN_OBSERVE_SECONDS: \${{ vars.BATCH_MAIN_OBSERVE_SECONDS || '' }}" "$here/.github/workflows/batch-pr.yml" ||
  fail "17b: batch-pr.yml does not pass BATCH_MAIN_OBSERVE_SECONDS"
grep -q 'obs_every=${BATCH_MAIN_OBSERVE_SECONDS:-300}' "$fx/repo/tools/batch_pr.sh" || fail "17b: the script's default is not 300"
# (another shard, or BATCH_MAIN_OBSERVE_SECONDS=0: never)
rm -f "$fx/observe.log"
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=3 BATCH_IDLE_SLEEP=1 BATCH_MAIN_OBSERVE_SECONDS=1 BATCH_SHARDS=2 BATCH_SHARD=1 bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || true
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=3 BATCH_IDLE_SLEEP=1 BATCH_MAIN_OBSERVE_SECONDS=0 bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || true
sleep 2; [[ ! -s $fx/observe.log ]] || fail "17b: main observed by shard 1 or with BATCH_MAIN_OBSERVE_SECONDS=0: $(cat "$fx/observe.log")"
rm -f "$fx/repo/tools/site_batch.sh" "$fx/search.txt"

# 18. SITE_NO_LOCAL_LEAN=1 (a rented runner: no pull request's Lean, ever): a pull request's run and --queue refuse
# (exit 9) before anything is read, checked, commented or landed; the loop checks no batch (its passes and sweeps go on);
# credit (CREDIT_ONLY) is not a check and still runs. The checker is never called.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
printf '%s\n' '#!/usr/bin/env bash' "echo called >> '$fx/nolocal-calls'" 'echo {\"verdict\":\"accepted\"}' > "$fx/check-nl.sh"
rc=0; CHECK="$fx/check-nl.sh" SITE_NO_LOCAL_LEAN=1 run || rc=$?
(( rc == 9 )) && grep -q "#7: SITE_NO_LOCAL_LEAN=1: \[batch\] pull requests are checked with Lean on the runner" "$fx/err" || fail "no local, a pull request: exit $rc: $(tail -2 "$fx/err")"
rc=0; WS="$fx/ws" BC="$fx/bc" CHECK="$fx/check-nl.sh" SITE_NO_LOCAL_LEAN=1 bash "$fx/repo/tools/batch_pr.sh" --queue > "$fx/out" 2> "$fx/err" || rc=$?
(( rc == 9 )) || fail "no local, --queue: exit $rc"
rc=0; WS="$fx/ws" BC="$fx/bc" CHECK="$fx/check-nl.sh" SITE_NO_LOCAL_LEAN=1 BATCH_LOOP_SECONDS=3 BATCH_IDLE_SLEEP=1 \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || rc=$?
(( rc == 0 )) && grep -q "no batch checked in this pass" "$fx/err" || fail "no local, the loop: exit $rc: $(tail -3 "$fx/err")"
[[ ! -e $fx/nolocal-calls && ! -e $fx/comment.json && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "no local: a batch was checked, commented or landed"
rc=0; CHECK="$fx/check-nl.sh" SITE_NO_LOCAL_LEAN=0 run || rc=$?
[[ -s $fx/nolocal-calls ]] || fail "SITE_NO_LOCAL_LEAN=0: the batch not checked (exit $rc)"
# 18b. OMA_NO_LOCAL_CHECKS=1 (the runner's own switch, from its environment) implies it, even with SITE_NO_LOCAL_LEAN=0
# or unset: the same refusals, the checker never called; 0: as before
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main); rm -f "$fx/nolocal-calls"
for v in "SITE_NO_LOCAL_LEAN=0" "-u SITE_NO_LOCAL_LEAN"; do
  rc=0
  # shellcheck disable=SC2086  # (word-split on purpose)
  env $v OMA_NO_LOCAL_CHECKS=1 CHECK="$fx/check-nl.sh" WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err" || rc=$?
  (( rc == 9 )) && grep -q "#7: SITE_NO_LOCAL_LEAN=1 (OMA_NO_LOCAL_CHECKS=1): \[batch\] pull requests are checked with Lean" "$fx/err" || fail "OMA_NO_LOCAL_CHECKS=1 ($v), a pull request: exit $rc: $(tail -2 "$fx/err")"
done
rc=0; WS="$fx/ws" BC="$fx/bc" CHECK="$fx/check-nl.sh" OMA_NO_LOCAL_CHECKS=1 bash "$fx/repo/tools/batch_pr.sh" --queue > "$fx/out" 2> "$fx/err" || rc=$?
(( rc == 9 )) || fail "OMA_NO_LOCAL_CHECKS=1, --queue: exit $rc"
rc=0; WS="$fx/ws" BC="$fx/bc" CHECK="$fx/check-nl.sh" OMA_NO_LOCAL_CHECKS=1 SITE_NO_LOCAL_LEAN=0 BATCH_LOOP_SECONDS=3 BATCH_IDLE_SLEEP=1 \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || rc=$?
(( rc == 0 )) && grep -q "no batch checked in this pass" "$fx/err" || fail "OMA_NO_LOCAL_CHECKS=1, the loop: exit $rc: $(tail -3 "$fx/err")"
[[ ! -e $fx/nolocal-calls && ! -e $fx/comment.json && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "OMA_NO_LOCAL_CHECKS=1: a batch was checked, commented or landed"
rc=0; CHECK="$fx/check-nl.sh" OMA_NO_LOCAL_CHECKS=0 run || rc=$?
[[ -s $fx/nolocal-calls ]] || fail "OMA_NO_LOCAL_CHECKS=0: the batch not checked (exit $rc)"
# 18c. Main's batch deadline (#217929: BATCH_PR_DEADLINE, as the loop passes it with BATCH_DEFER=1 to one batch, and the
# checks again alone in BATCH_ALONE_SECONDS) runs Lean only through check_one: under either switch that run refuses
# (exit 9) before any check, first or alone; the checker is never called, nothing commented or landed. The checker here
# faults on proofs/s2.lean's first check (FAULT_ONCE), so the run would reach the check again alone: the control, with
# both switches off, does (first check, then again alone), so the refusal is what stops it
printf '%s\n' '#!/usr/bin/env bash' "echo called >> '$fx/nolocal-calls'" 'f=$(git -C "$WS" diff --name-only "$4^" "$4")' \
  'if [[ $f == "${FAULT_ONCE:-}" && ! -e $BC/fault-once ]]; then touch "$BC/fault-once"; echo "{\"verdict\":\"fault\",\"reason\":\"simulated\"}"; exit 0; fi' \
  'echo {\"verdict\":\"accepted\"}' > "$fx/check-nl-fault.sh"
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main); rm -f "$fx/nolocal-calls"
for v in "SITE_NO_LOCAL_LEAN=1" "OMA_NO_LOCAL_CHECKS=1"; do
  rc=0
  # shellcheck disable=SC2086  # (word-split on purpose)
  env $v BATCH_DEFER=1 BATCH_PR_DEADLINE=$(( $(date +%s) + 86400 )) BATCH_ALONE_SECONDS=1800 FAULT_ONCE=proofs/s2.lean \
    CHECK="$fx/check-nl-fault.sh" WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err" || rc=$?
  (( rc == 9 )) && grep -q "#7: SITE_NO_LOCAL_LEAN=1.*: \[batch\] pull requests are checked with Lean" "$fx/err" || fail "deadline run, $v: exit $rc: $(tail -2 "$fx/err")"
done
[[ ! -e $fx/nolocal-calls && ! -e $fx/comment.json && ! -e $fx/bc/fault-once && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] ||
  fail "deadline run under the switch: a batch was checked, commented or landed"
rc=0; SITE_NO_LOCAL_LEAN=0 OMA_NO_LOCAL_CHECKS=0 BATCH_DEFER=1 BATCH_PR_DEADLINE=$(( $(date +%s) + 86400 )) BATCH_ALONE_SECONDS=1800 FAULT_ONCE=proofs/s2.lean \
  CHECK="$fx/check-nl-fault.sh" WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err" || rc=$?
[[ -e $fx/bc/fault-once ]] && grep -q 'proofs/s2.lean: again, alone' "$fx/err" && grep -qE ' proofs/s2.lean: accepted' "$fx/err" ||
  fail "deadline run, the control (switches off): the fault not checked again alone: exit $rc: $(grep 'proofs/s2.lean' "$fx/err" | tail -3)"

# Out of memory at every turn (BATCH_OOM_MAX, 3): every submission's check, alone too, ends at the memory cap. The
# report carries the head's mark; the third such report of the job's account (github-actions[bot]) for that head closes
# the batch. A mark of a contributor's, of another bot's or of another head does not count. OOM_MOVE_HEAD: the pull
# request's head moves during the checks (a new revision pushed meanwhile).
printf '#!/usr/bin/env bash\nf=$(git -C "$WS" diff --name-only "$4^" "$4")\n[[ -z ${OOM_MOVE_HEAD:-} ]] || { jq %q "$PR_JSON" > "$PR_JSON.$$" && mv "$PR_JSON.$$" "$PR_JSON"; }\ncase $f in statements/*|proofs/*) echo "{\\"verdict\\":\\"fault\\",\\"reason\\":\\"checker produced no verdict: out of memory (over 13G)\\"}"; exit 0 ;; esac\nexec bash %q "$@"\n' \
  '.head.sha = "1111111111111111111111111111111111111111"' "$fx/check.sh" > "$fx/oom-check.sh"
mark() {  # $1 login, $2 type, $3 head, $4 the report's receipt (none: a report from before receipts)
  jq -n --arg l "$1" --arg t "$2" --arg b "<!-- batch-oom head=$3 -->" --arg r "${4:-}" --argjson id "$((++mark_id))" \
    '{id: $id, user: {login: $l, type: $t}, body: ("**Batch #7**: 7 files, none merged.\n\n" + $b + (if $r == "" then "" else "\n<!-- batch-report " + $r + " -->" end))}'
}
mark_id=0
earlier() {  # the earlier comments, after setup (its head): Bot (the job's, its own receipt), Old (the job's, no receipt),
  # Dup (one report of the job's delivered twice: two comments, one receipt), User, App (another bot), Other (another head)
  local t; for t in "$@"; do case $t in
    Bot) mark 'github-actions[bot]' Bot "$head" "$(printf '%032x' "$((mark_id + 1))")" ;; Old) mark 'github-actions[bot]' Bot "$head" ;;
    Dup) mark 'github-actions[bot]' Bot "$head" d0d0; mark 'github-actions[bot]' Bot "$head" d0d0 ;;
    User) mark alice User "$head" ;; App) mark 'other-app[bot]' Bot "$head" ;;
    Other) mark 'github-actions[bot]' Bot 0000000000000000000000000000000000000000 ;; esac; done | jq -s . > "$fx/comments.json"
}
oom_case() {  # $@ the earlier comments (earlier): runs batch 7 with them
  setup; earlier "$@"; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
  CHECK="$fx/oom-check.sh" run || fail "out of memory: $(tail -5 "$fx/err")"
  [[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "out of memory: main moved"
  jq -r .body "$fx/comment.json" | grep -qF "<!-- batch-oom head=$head -->" || fail "out of memory: no mark: $(jq -r .body "$fx/comment.json" | tail -3)"
}
oom_case
[[ ! -e $fx/closed ]] || fail "out of memory once: closed"
oom_case Bot User App Other
[[ ! -e $fx/closed ]] || fail "out of memory, one earlier report of the job's: closed"
oom_case Bot Old
[[ -e $fx/closed && ! -e $fx/reopened ]] || fail "out of memory a third time: not closed"
jq -r .body "$fx/comment.json" | grep -qF 'ran out of memory in 3 checks at this commit, so it is closed' || fail "out of memory report: $(jq -r .body "$fx/comment.json" | head -2)"
# (the third time, but a new revision was pushed during the checks: not closed, no comment; left for a later run)
setup; earlier Bot Bot; rc=0
OOM_MOVE_HEAD=1 CHECK="$fx/oom-check.sh" run || rc=$?
[[ $rc == 1 && ! -e $fx/closed && ! -e $fx/comment.json ]] && grep -q '#7: out of memory alone at .*it changed while it was checked: left open' "$fx/err" ||
  fail "out of memory, head moved: rc $rc: $(tail -3 "$fx/err")"
# (one earlier report delivered twice is one report: with the new one, two of three, not closed)
oom_case Dup
[[ ! -e $fx/closed ]] || fail "out of memory, one report delivered twice: closed"
# (the third time, and a new revision is pushed between the last read of the head and the close: GitHub's answer to the
# close shows the new head, so it is opened again; no comment, left for a later run)
setup; earlier Bot Bot; touch "$fx/move-on-close"; rc=0
CHECK="$fx/oom-check.sh" run || rc=$?
[[ $rc == 1 && -e $fx/closed && -e $fx/reopened && ! -e $fx/comment.json ]] && grep -q 'closed as it changed: opened again' "$fx/err" ||
  fail "out of memory, push at the close: rc $rc: $(tail -3 "$fx/err")"
# (a file not checked again alone, its batch's time for that used: not counted, not closed)
setup; earlier Bot Bot
CHECK="$fx/oom-check.sh" BATCH_ALONE_SECONDS=0 run || fail "out of memory, not alone: $(tail -5 "$fx/err")"
[[ ! -e $fx/closed ]] && ! jq -r .body "$fx/comment.json" | grep -qF 'batch-oom' || fail "out of memory, not checked alone: counted"

# 15. (.github/landing-batch r3) One pull request, two [land] landings: file A in S1 at head h1, file B in S2 at a new
# head h2. S1's worker crashed before crediting: a credit-only run finds S2 (the newest) and pays B. Paying S2 never
# settles or skips S1: its markers are S2's own (paid/7@S2), and the sweep credits A at S1 (its own child) before S1 is
# settled. (e374ad8: the PR-wide paid/7 settled S1 with A unpaid and the sweep never credited it.)
setup
bot=41898282+github-actions[bot]@users.noreply.github.com
printf '%s\n' '#!/usr/bin/env bash' 'case $1 in' \
  '  publisher-landings) echo "store 035"; while read -r c; do echo "$c confirmed"; done ;;' \
  '  settle-items) while read -r c k p; do echo "$c $k $p" >> "$SETTLE_LOG"; echo "$c $k settled"; done ;;' \
  '  *) exit 1 ;;' 'esac' > "$fx/pubcli"
chmod +x "$fx/pubcli"; rm -f "$fx/settle.log"; export SETTLE_LOG="$fx/settle.log"
lb_land() {  # $1 path $2 head: a [land] commit of the bot on main adding $1 for pull request 7, then its seal (head $2)
  local d blob tree s seal
  d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; git -C "$d/c" fetch -q origin refs/pull/7/head
  echo "$1 text" > "$d/c/$1"; git -C "$d/c" add -A; blob=$(git -C "$d/c" rev-parse ":$1"); tree=$(git -C "$d/c" write-tree)
  s=$(GIT_AUTHOR_EMAIL=$bot GIT_COMMITTER_EMAIL=$bot git -C "$d/c" commit-tree "$tree" -p HEAD \
      -m "[land] 1 files (rows 1..1)" -m "File: 1 $1 $blob @Alice pr#7"$'\n'"Published-by: oma-sole-publisher")
  seal=$(GIT_AUTHOR_EMAIL=$bot GIT_COMMITTER_EMAIL=$bot git -C "$d/c" commit-tree "$tree" -p "$s" -p "$2" \
      -m "[seal] 1 pull requests landed in $s" -m "Sealed: #7 $2")
  git -C "$d/c" push -q origin "$seal:refs/heads/main"; rm -rf "$d"; echo "$s"
}
h1=$(git -C "$fx/seed" rev-parse HEAD)
s1=$(lb_land statements/lba.lean "$h1")
git -C "$fx/seed" commit -q --allow-empty -m "new head"; git -C "$fx/seed" push -q "file://$fx/origin.git" "HEAD:refs/pull/7/head"
h2=$(git -C "$fx/seed" rev-parse HEAD)
s2=$(lb_land statements/lbb.lean "$h2")
jq --arg h "$h2" '.head.sha = $h | .state = "closed"' "$fx/pr.json" > "$fx/pr.n" && mv "$fx/pr.n" "$fx/pr.json"
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 CREDIT_ONLY=1 PUBLISHER_CLI="$fx/pubcli" bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err" ||
  fail "landing r3: credit-only run: $(tail -5 "$fx/err")"
[[ $(cat "$fx/credits.log") == "7 statements/lbb.lean https://github.com/o/r/pull/7#statements/lbb.lean $s2" ]] ||
  fail "landing r3: the credit-only run credits S2's file only: $(cat "$fx/credits.log")"
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 PUBLISHER_CLI="$fx/pubcli" bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" ||
  fail "landing r3: sweep: $(tail -5 "$fx/err")"
grep -qxF "7 statements/lba.lean https://github.com/o/r/pull/7#statements/lba.lean $s1" "$fx/credits.log" ||
  fail "landing r3: the sweep never credited S1's file: $(cat "$fx/credits.log"; tail -5 "$fx/err")"
(( $(grep -c lbb "$fx/credits.log") == 1 )) || fail "landing r3: S2 paid twice: $(cat "$fx/credits.log")"
git --git-dir="$fx/origin.git" show-ref -q --verify "refs/tags/batch-credit/paid/7@$s1" || fail "landing r3: no paid marker for S1"
git --git-dir="$fx/origin.git" show-ref -q --verify "refs/tags/batch-credit/paid/7@$s2" &&
  ! git --git-dir="$fx/origin.git" show-ref -q --verify refs/tags/batch-credit/paid/7 ||
  fail "landing r3: S2's paid marker is not its own: $(git --git-dir="$fx/origin.git" for-each-ref refs/tags)"
# (S1 settled only by the child that credited its file, S2 by the paid sweep: never S1 before its credit)
[[ $(head -1 "$fx/settle.log") == "$s2 7 statements/lbb.lean" ]] && grep -qxF "$s1 7 statements/lba.lean" "$fx/settle.log" &&
  ! grep -q "^$s1 7 statements/lbb.lean" "$fx/settle.log" || fail "landing r3: settled: $(cat "$fx/settle.log")"
n_cred=$(wc -l < "$fx/credits.log")
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 PUBLISHER_CLI="$fx/pubcli" bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" ||
  fail "landing r3: sweep again: $(tail -5 "$fx/err")"
(( $(wc -l < "$fx/credits.log") == n_cred )) || fail "landing r3: a paid landing was swept again: $(cat "$fx/credits.log")"
# (r14, Codex/Neon r13 P2-2: the paid sweep's settle-items call ends by the sweep's deadline (pub_capped), and one cut
# short settles nothing: here it hangs for 120 s, with SWEEP_DEADLINE = t0 + 30. r13 waited for it: 120 s)
printf '%s\n' '#!/usr/bin/env bash' 'case $1 in' \
  '  publisher-landings) echo "store 035"; while read -r c; do echo "$c confirmed"; done ;;' \
  '  settle-items) exec /bin/sleep 120 ;;' '  *) exit 1 ;;' 'esac' > "$fx/pubcli.hang"
chmod +x "$fx/pubcli.hang"; : > "$fx/settle.log"; t0=$(date +%s)
SWEEP_DEADLINE=$(( t0 + 30 )) WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 PUBLISHER_CLI="$fx/pubcli.hang" bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || true
took=$(( $(date +%s) - t0 ))
(( took < 60 )) && grep -q "^the store's credit of the paid batch landed in .* is not settled" "$fx/err" && [[ ! -s $fx/settle.log ]] ||
  fail "landing r14: the paid sweep's settle-items outlived the sweep's deadline: $took s $(tail -3 "$fx/err")"
# (a body line that only looks like a [land] subject names no landing to the sweep)
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; echo x > "$d/c/statements/lbc.lean"; git -C "$d/c" add -A
GIT_AUTHOR_EMAIL=$bot GIT_COMMITTER_EMAIL=$bot git -C "$d/c" commit -qm "not a landing" \
  -m "[land] 1 files (rows 1..1)"$'\n'"File: 1 statements/lbc.lean $(git -C "$d/c" rev-parse :statements/lbc.lean) @Alice pr#7"
git -C "$d/c" push -q origin main; rm -rf "$d"
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 PUBLISHER_CLI="$fx/pubcli" bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" ||
  fail "landing r3: sweep, body line: $(tail -5 "$fx/err")"
! grep -q lbc "$fx/credits.log" "$fx/settle.log" || fail "landing r3: a [land] line in a body was taken as a landing"

# 16. (.github/landing-batch r4) A [land] commit S3 whose first parent cannot be read here (mocked: ls-tree of S3^1
# fails) lands #7's lbd and another pull request's lbe: nothing is credited, settled or marked, and no other landing
# stands in for it; once readable, #7 is credited lbd only. (f737ea6: status 1, "not a [land] commit": the credit-only
# run credited S2 again, and the paid sweep settled S3's whole diff, lbe too, as #7's.)
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; git -C "$d/c" fetch -q origin refs/pull/7/head
git -C "$fx/seed" commit -q --allow-empty -m "head 3"; git -C "$fx/seed" push -q "file://$fx/origin.git" "HEAD:refs/pull/7/head"
h3=$(git -C "$fx/seed" rev-parse HEAD); git -C "$d/c" fetch -q origin refs/pull/7/head
echo lbd > "$d/c/statements/lbd.lean"; echo lbe > "$d/c/statements/lbe.lean"; git -C "$d/c" add -A; tree=$(git -C "$d/c" write-tree)
s3=$(GIT_AUTHOR_EMAIL=$bot GIT_COMMITTER_EMAIL=$bot git -C "$d/c" commit-tree "$tree" -p HEAD -m "[land] 2 files (rows 1..2)" \
     -m "File: 1 statements/lbd.lean $(git -C "$d/c" rev-parse :statements/lbd.lean) @Alice pr#7"$'\n'"File: 2 statements/lbe.lean $(git -C "$d/c" rev-parse :statements/lbe.lean) - pr#8"$'\n'"Published-by: oma-sole-publisher")
seal=$(GIT_AUTHOR_EMAIL=$bot GIT_COMMITTER_EMAIL=$bot git -C "$d/c" commit-tree "$tree" -p "$s3" -p "$h3" \
       -m "[seal] 1 pull requests landed in $s3" -m "Sealed: #7 $h3")
git -C "$d/c" push -q origin "$seal:refs/heads/main"; rm -rf "$d"
jq --arg h "$h3" '.head.sha = $h' "$fx/pr.json" > "$fx/pr.n" && mv "$fx/pr.n" "$fx/pr.json"
mkdir -p "$fx/unread"; realgit=$(command -v git)
printf '%s\n' '#!/usr/bin/env bash' "[[ \" \$* \" == *\" ls-tree $s3^1 \"* ]] && exit 128" "exec $realgit \"\$@\"" > "$fx/unread/git"
chmod +x "$fx/unread/git"
marks() { git --git-dir="$fx/origin.git" for-each-ref --format='%(refname)' refs/tags/batch-credit | sort; }
m0=$(marks); n_cred=$(wc -l < "$fx/credits.log"); : > "$fx/settle.log"
rc=0; PATH="$fx/unread:$PATH" WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 CREDIT_ONLY=1 PUBLISHER_CLI="$fx/pubcli" bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err" || rc=$?
(( rc == 3 && $(wc -l < "$fx/credits.log") == n_cred )) && [[ $(marks) == "$m0" ]] ||
  fail "landing r4: an unreadable S3: the credit-only run credits nothing (rc $rc): $(tail -n +$(( n_cred + 1 )) "$fx/credits.log"; marks; tail -3 "$fx/err")"
PATH="$fx/unread:$PATH" WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 PUBLISHER_CLI="$fx/pubcli" bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" ||
  fail "landing r4: sweep, S3 unreadable: $(tail -5 "$fx/err")"
(( $(wc -l < "$fx/credits.log") == n_cred )) && [[ $(marks) == "$m0" ]] && ! grep -q "^$s3 " "$fx/settle.log" ||
  fail "landing r4: an unreadable S3: the sweep credits, settles or marks nothing: $(tail -n +$(( n_cred + 1 )) "$fx/credits.log"; marks; cat "$fx/settle.log")"
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 PUBLISHER_CLI="$fx/pubcli" bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" ||
  fail "landing r4: sweep, S3 readable: $(tail -5 "$fx/err")"
[[ $(tail -n +$(( n_cred + 1 )) "$fx/credits.log") == "7 statements/lbd.lean https://github.com/o/r/pull/7#statements/lbd.lean $s3" ]] &&
  git --git-dir="$fx/origin.git" show-ref -q --verify "refs/tags/batch-credit/paid/7@$s3" ||
  fail "landing r4: S3 readable: #7 credited lbd only, at S3: $(tail -n +$(( n_cred + 1 )) "$fx/credits.log"; marks)"
: > "$fx/settle.log"
PATH="$fx/unread:$PATH" WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 PUBLISHER_CLI="$fx/pubcli" bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" ||
  fail "landing r4: paid sweep, S3 unreadable: $(tail -5 "$fx/err")"
! grep -q "^$s3 " "$fx/settle.log" || fail "landing r4: the paid sweep settled an unreadable S3 by its diff: $(cat "$fx/settle.log")"
unset SETTLE_LOG

# 17. (.github/landing-batch r6, Codex/Neon 1 and 5) The credit-only fallback finds S through THIS head's own seal: a
# bot [seal] on main's first parents with the head as a non-first parent, down its first-parent chain of seals to S
# (r5 took the newest [land] commit naming the pull request once the head was anywhere in main's history: an earlier
# head was credited a later landing's file, and a seal only committed by the bot was believed). And a landed file is
# credited with the status the landing gave it (A), not the one the pull request's current head shows (M).
setup; export SETTLE_LOG="$fx/settle.log"; : > "$SETTLE_LOG"
bot=41898282+github-actions[bot]@users.noreply.github.com
lb6_land() {  # $1 path, then the heads: a [land] commit of the bot on main adding $1 for #7, then one seal per head,
  # chained (each the next one's first parent); SEAL_AE: the seals' author email (the bot's by default)
  local d p blob tree s prev h
  p=$1; shift
  d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; git -C "$d/c" fetch -q origin refs/pull/7/head 'refs/heads/*:refs/remotes/origin/*'
  echo "$p text" > "$d/c/$p"; git -C "$d/c" add -A; blob=$(git -C "$d/c" rev-parse ":$p"); tree=$(git -C "$d/c" write-tree)
  s=$(GIT_AUTHOR_EMAIL=$bot GIT_COMMITTER_EMAIL=$bot git -C "$d/c" commit-tree "$tree" -p HEAD \
      -m "[land] 1 files (rows 1..1)" -m "File: 1 $p $blob @Alice pr#7"$'\n'"Published-by: oma-sole-publisher")
  prev=$s
  for h; do
    prev=$(GIT_AUTHOR_EMAIL=${SEAL_AE:-$bot} GIT_COMMITTER_EMAIL=$bot git -C "$d/c" commit-tree "$tree" -p "$prev" -p "$h" \
           -m "[seal] 1 pull requests landed in $s" -m "Sealed: #7 $h")
  done
  git -C "$d/c" push -q origin "$prev:refs/heads/main"; rm -rf "$d"; echo "$s"
}
lb6_head() {  # $1 file, $2 text: a new head of #7 (main merged in, $1 written), pushed; prints it
  git -C "$fx/seed" fetch -q "file://$fx/origin.git" main && git -C "$fx/seed" merge -q --no-edit FETCH_HEAD > /dev/null &&
    echo "$2" > "$fx/seed/$1" && git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm "head: $2" &&
    git -C "$fx/seed" push -q -f "file://$fx/origin.git" "HEAD:refs/pull/7/head" "HEAD:refs/heads/h-$2" && git -C "$fx/seed" rev-parse HEAD
}
pr_head() { git -C "$fx/seed" push -q -f "file://$fx/origin.git" "$1:refs/pull/7/head"; jq --arg h "$1" '.head.sha = $h | .state = "closed"' "$fx/pr.json" > "$fx/pr.n" && mv "$fx/pr.n" "$fx/pr.json"; }
credit_only() { : > "$fx/credits.log"; : > "$fx/credit-status.log"; WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 CREDIT_ONLY=1 PUBLISHER_CLI="$fx/pubcli" bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err"; }
h1=$(git -C "$fx/seed" rev-parse HEAD)
s1=$(lb6_land statements/lbm.lean "$h1")
h2=$(lb6_head statements/lbm.lean lbm-again) || fail "landing r6: a new head"
hx=$(git -C "$fx/seed" commit-tree "$(git -C "$fx/seed" rev-parse 'HEAD^{tree}')" -p "$h1" -m "another pull request's head")
git -C "$fx/seed" push -q "file://$fx/origin.git" "$hx:refs/heads/hx"
s2=$(lb6_land statements/lbn.lean "$hx" "$h2")   # (two seals: [S2, hx], then [that seal, h2])
# (h1: sealed with S1, though S2 is the newest landing naming #7)
pr_head "$h1"; credit_only || fail "landing r6: credit-only at h1: $(tail -5 "$fx/err")"
[[ $(cat "$fx/credits.log") == "7 statements/lbm.lean https://github.com/o/r/pull/7#statements/lbm.lean $s1" ]] ||
  fail "landing r6: the credit-only run at h1 credits S1 (its own seal's), not S2: $(cat "$fx/credits.log")"
# (h2: sealed by the second seal of S2's chain: followed to S2)
pr_head "$h2"; credit_only || fail "landing r6: credit-only at h2: $(tail -5 "$fx/err")"
[[ $(cat "$fx/credits.log") == "7 statements/lbn.lean https://github.com/o/r/pull/7#statements/lbn.lean $s2" ]] ||
  fail "landing r6: the credit-only run at h2 credits S2 through its seal chain: $(cat "$fx/credits.log")"
# (h3 changes lbm again, after S1 added it: S1's child credits lbm as added, not as the head's diff shows it, modified)
git -C "$fx/seed" push -q -f "file://$fx/origin.git" "$h2:refs/pull/7/head"
h3=$(lb6_head statements/lbm.lean lbm-third) || fail "landing r6: head 3"
pr_head "$h3"; : > "$fx/credits.log"; : > "$fx/credit-status.log"
LAND_COMMIT=$s1 WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 CREDIT_ONLY=1 PUBLISHER_CLI="$fx/pubcli" bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err" ||
  fail "landing r6: S1's child: $(tail -5 "$fx/err")"
[[ $(cat "$fx/credits.log") == "7 statements/lbm.lean https://github.com/o/r/pull/7#statements/lbm.lean $s1" &&
   $(cat "$fx/credit-status.log") == "statements/lbm.lean added" ]] ||
  fail "landing r6: S1's lbm credited as the landing added it: $(cat "$fx/credits.log" "$fx/credit-status.log")"
# (h4: a landing whose seal the bot only committed (another author): no landing of h4, nothing credited)
h4=$(lb6_head statements/lbo-head.lean h4) || fail "landing r6: head 4"
s4=$(SEAL_AE=x@example.com lb6_land statements/lbo.lean "$h4")
pr_head "$h4"; rc=0; credit_only || rc=$?
(( rc == 3 )) && [[ ! -s $fx/credits.log ]] ||
  fail "landing r6: a seal not authored by the bot names no landing (rc $rc): $(cat "$fx/credits.log"; tail -3 "$fx/err")"
unset SETTLE_LOG

# 18. (.github/landing-batch r7, r8; Codex/Neon B) The report of a landing is always posted. r8: the obligation is the
# landing itself: its [batch] commit names the head's files that did not land ("Unlanded: #<PR> <head> <count>
# <sha256>"); nothing is written or pushed before the landing (no ref at all: r7's notify/notified tags are gone). The
# report carries its part manifest in each part (<!-- batch-landed <head> <landing> <M> part k/n <hash> -->); the sweep
# derives the report a recent landing owes from main, and confirms it by those markers on the pull request, never by
# an older report's words; whatever it cannot read is deferred. GitHub calls are budgeted (cap, deadline, cooldown).
realgit=$(command -v git)
lib() { (source "$here/tools/batch_lib.sh"; "$@"); }
notifyrefs() { git --git-dir="$fx/origin.git" for-each-ref --format='%(refname)' refs/tags/batch-credit/notify refs/tags/batch-credit/notified; }
sweep() { WS="$fx/ws" BC="$fx/bc.sweep" BATCH_NOTIFY_GRACE=0 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out.sweep" 2> "$fx/err.sweep"; }
mkdir -p "$fx/r7bin"; printf '#!/bin/sh\nexit 0\n' > "$fx/r7bin/sleep"; chmod +x "$fx/r7bin/sleep"
# (r8gh: GitHub's comments as GitHub keeps them: a POST stores the comment (the bot's, an id), a read answers the pull
# request's stored comments (page 1; later pages empty); R8_POST_FAIL=<status> after R8_POST_OK posts (r9: only for the
# pull requests R8_POST_FAIL_PRS, when set; with the header R8_POST_HDR and the message R8_POST_MSG), R8_COMMENTS_FAIL
# the pull requests whose comments cannot be read; every call logged to gh.calls)
mkdir -p "$fx/r8gh"; cat > "$fx/r8gh/gh" <<EOF
#!/usr/bin/env bash
a=" \$* "; echo "\$*" >> "$fx/gh.calls"
if [[ \$a =~ " -X POST repos/o/r/issues/"([0-9]+)"/comments " ]]; then
  n=\${BASH_REMATCH[1]}; k=\$(( \$(cat "$fx/gh.posts" 2>/dev/null || echo 0) + 1 )); echo \$k > "$fx/gh.posts"
  if [[ -n \${R8_POST_FAIL:-} ]] && (( k > \${R8_POST_OK:-0} )) && [[ -z \${R8_POST_FAIL_PRS:-} || " \$R8_POST_FAIL_PRS " == *" \$n "* ]]; then
    printf 'HTTP/2.0 %s Error\r\n' "\$R8_POST_FAIL"; [[ -z \${R8_POST_HDR:-} ]] || printf '%s\r\n' "\$R8_POST_HDR"
    printf '\r\n{"message":"%s"}' "\${R8_POST_MSG:-}"; echo "gh: \${R8_POST_MSG:+\$R8_POST_MSG }(HTTP \$R8_POST_FAIL)" >&2; exit 1
  fi
  for (( i=1; i<=\$#; i++ )); do [[ \${!i} == --input ]] && { j=\$((i+1)); f=\${!j}; }; done
  jq -c --argjson id "\$k" --arg n "\$n" '. + {id: \$id, pr: \$n, user: {login: "github-actions[bot]"}}' "\$f" >> "$fx/gh.comments"
  printf 'HTTP/2.0 201 Created\r\n\r\n{}'; exit 0
fi
if [[ \$a =~ " repos/o/r/issues/"([0-9]+)"/comments?" ]]; then
  n=\${BASH_REMATCH[1]}
  [[ " \${R8_COMMENTS_FAIL:-} " != *" \$n "* ]] || { echo "gh: HTTP 502" >&2; exit 1; }
  # (r10: as gh does, the status line and headers only with --include; R8_COMMENTS_429: a rate limit, R8_COMMENTS_HDR)
  if [[ -n \${R8_COMMENTS_429:-} ]]; then
    [[ \$a != *" --include "* ]] || { printf 'HTTP/2.0 429 Too Many Requests\r\n'; [[ -z \${R8_COMMENTS_HDR:-} ]] || printf '%s\r\n' "\$R8_COMMENTS_HDR"; printf '\r\n'; }
    printf '{"message":"API rate limit exceeded"}'; echo "gh: API rate limit exceeded (HTTP 429)" >&2; exit 1
  fi
  [[ \$a != *" --include "* ]] || printf 'HTTP/2.0 200 OK\r\nContent-Type: application/json\r\n\r\n'
  [[ \$a == *"page=1"* ]] || { echo '[]'; exit 0; }
  jq -s --arg n "\$n" '[.[] | select(.pr == \$n)]' "$fx/gh.comments"; exit 0
fi
exec "$fx/bin/gh" "\$@"
EOF
chmod +x "$fx/r8gh/gh"
sweep8() { PATH="$fx/r8gh:$fx/r7bin:$PATH" WS="$fx/ws" BC="$fx/bc.sweep" BATCH_NOTIFY_GRACE=0 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out.sweep" 2> "$fx/err.sweep"; }
gh8_reset() { : > "$fx/gh.calls"; : > "$fx/gh.comments"; rm -f "$fx/gh.posts"; rm -rf "$fx/ws/.git/batch-notify" "$fx/ws/.git/batch-sweep-gh"; }
posted() { jq -s --arg n "$1" '[.[] | select(.pr == $n)]' "$fx/gh.comments" > "$fx/posted.$1.json"; lib report_py posted "$fx/posted.$1.json" "$2" "$3" 'github-actions[bot]'; }
# mk_landing <pr> <files> <landed> [<Unlanded: line: "" ours, "-" none, else that line, @HEAD@ its head>]: a bot [batch] landing of pull
# request <pr> on origin's main (as tools/batch_pr.sh batch_commit makes it), its head <files> new proofs (long names),
# the first <landed> of them landed, its credit marked paid (no credit child); a minute apart each. Sets LC (the
# landing) and LH (the head).
mk_age=3000
mk_landing() {
  local pr=$1 nf=$2 nl=$3 line=${4:-} w=$fx/mk.$1 base i p un
  local -a files=()
  rm -rf "$w"; git clone -q "file://$fx/origin.git" "$w"; base=$(git -C "$w" rev-parse HEAD)
  git -C "$w" checkout -q -b "h$pr"; mkdir -p "$w/proofs"
  for (( i = 1; i <= nf; i++ )); do p=proofs/P${pr}_$(printf '%03d' "$i")_with_a_rather_long_name_for_a_report_line.lean; echo "p $pr $i" > "$w/$p"; files+=("$p"); done
  git -C "$w" add -A && git -C "$w" commit -qm "head $pr" && LH=$(git -C "$w" rev-parse HEAD)
  git -C "$w" push -q origin "HEAD:refs/pull/$pr/head"
  git -C "$w" checkout -q "$base"; git -C "$w" checkout -q "$LH" -- "${files[@]:0:nl}"
  un=$(printf '%s\0' "${files[@]:nl}" | lib report_py digest)
  [[ -n $line ]] || line="Unlanded: #$pr $LH $un"
  line=${line//@HEAD@/$LH}
  [[ $line != - ]] || line=""
  LC=$(GIT_COMMITTER_DATE="@$(( $(date +%s) - mk_age )) +0000" git -C "$w" -c user.name="github-actions[bot]" -c user.email="41898282+github-actions[bot]@users.noreply.github.com" \
       commit-tree "$(git -C "$w" write-tree)" -p "$base" -p "$LH" -m "$(printf '[batch] %d files from @Alice (#%s)\n\n' "$nl" "$pr"; printf '%s\n' "${files[@]:0:nl}"; [[ -z $line ]] || printf '\n%s\n' "$line")")
  git -C "$w" push -q origin "$LC:refs/heads/main"
  git --git-dir="$fx/origin.git" update-ref "refs/tags/batch-credit/paid/$pr" "$LC"
  mk_age=$(( mk_age - 60 ))
}
# (18a) the landing names the report it owes; no ref is written and nothing is pushed before the landing; the report's
# manifest confirms it
setup
printf '#!/bin/sh\nwhile read o n r; do echo "$r" >> "%s/pushed.refs"; done\n' "$fx" > "$fx/origin.git/hooks/pre-receive"
chmod +x "$fx/origin.git/hooks/pre-receive"; rm -f "$fx/pushed.refs"
run || fail "r8 a: $(tail -5 "$fx/err")"
rm -f "$fx/origin.git/hooks/pre-receive"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
want=$(printf '%s\0' README.md proofs/orphan.lean statements/bad.lean statements/old.lean | lib report_py digest)
# (r9: and the merge base the head's files were listed from, its 5th field)
mb=$(git --git-dir="$fx/origin.git" merge-base "$tip^1" "$head")
git --git-dir="$fx/origin.git" log -1 --format=%B "$tip" | grep -qxF "Unlanded: #7 $head $want $mb" && [[ ${want%% *} == 4 ]] ||
  fail "r8 a: the landing's Unlanded: line: $(git --git-dir="$fx/origin.git" log -1 --format=%B "$tip" | tail -2) / $want"
[[ $(head -1 "$fx/pushed.refs") == refs/heads/main && -z $(notifyrefs) ]] && ! grep -q 'notify' "$fx/pushed.refs" ||
  fail "r8 a: a push or a ref before the landing: $(cat "$fx/pushed.refs") $(notifyrefs)"
jq -c '. + {id: 1, user: {login: "github-actions[bot]"}}' "$fx/comment.json" | jq -s . > "$fx/r8a.json"
[[ $(lib report_py posted "$fx/r8a.json" "$head" "$tip" 'github-actions[bot]' | grep -c '^complete ') == 1 ]] ||
  fail "r8 a: the run's report does not confirm its landing: $(jq -r .body "$fx/comment.json" | tail -3)"
# (a body edited after it was posted no longer hashes to its marker: not counted)
jq '.[0].body |= sub("merged"; "merged!")' "$fx/r8a.json" > "$fx/r8a2.json"
[[ -z $(lib report_py posted "$fx/r8a2.json" "$head" "$tip" 'github-actions[bot]') ]] || fail "r8 a: an edited part counted"
# (18c) a long report: in parts under the limit, each with its receipt and its manifest marker; every file once
mkdir -p "$fx/r7posts"; cat > "$fx/r7posts/gh" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" -X POST "*"/comments "* ]]; then
  for (( i=1; i<=\$#; i++ )); do [[ \${!i} == --input ]] && { j=\$((i+1)); jq -c . "\${!j}" >> "$fx/posted.jsonl"; }; done
fi
exec "$fx/bin/gh" "\$@"
EOF
chmod +x "$fx/r7posts/gh"
setup; : > "$fx/posted.jsonl"
PATH="$fx/r7posts:$PATH" BATCH_REPORT_PART=900 run || fail "r8 c: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
n=$(wc -l < "$fx/posted.jsonl")
(( n > 1 )) && jq -e -s --arg h "$head" --arg c "$tip" --argjson n "$n" 'all(.[]; (.body | length) < 900)
    and ([.[] | .body | capture("batch-landed " + $h + " " + $c + " [0-9a-f]{64} part (?<k>[0-9]+)/(?<n>[0-9]+) [0-9a-f]{64} -->") | "\(.k)/\(.n)"] == [range(1; $n + 1) | "\(.)/\($n)"])
    and ([.[] | .body | capture("batch-report (?<r>[0-9a-f]+)").r] | unique | length) == $n' "$fx/posted.jsonl" > /dev/null ||
  fail "r8 c: parts: $(cat "$fx/posted.jsonl")"
for f in statements/new.lean proofs/new.lean proofs/s2.lean proofs/orphan.lean statements/old.lean statements/bad.lean README.md; do
  (( $(jq -r .body "$fx/posted.jsonl" | grep -cF "| \`$f\` |") == 1 )) || fail "r8 c: $f not listed once"
done
jq -c '. + {id: 1, user: {login: "github-actions[bot]"}}' "$fx/posted.jsonl" | jq -s . > "$fx/r8c.json"
lib report_py posted "$fx/r8c.json" "$head" "$tip" 'github-actions[bot]' | grep -q '^complete ' || fail "r8 c: not confirmed"
# (one part missing, or a manifest of n-1 parts: never complete)
jq '.[1:]' "$fx/r8c.json" > "$fx/r8c2.json"
! lib report_py posted "$fx/r8c2.json" "$head" "$tip" 'github-actions[bot]' | grep -q '^complete ' || fail "r8 c: a partial report confirmed"
# (18d) the run stops before its report is posted (every POST answered 502): nothing confirms the landing; the sweep
# derives the report from the landing (merged files, the rest, "send again"), posts it, and confirms it; a second sweep
# posts nothing (confirmed in this clone), nor does a sweep in a fresh clone, which finds the manifest on GitHub
mkdir -p "$fx/r7down"; cat > "$fx/r7down/gh" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" -X POST "*"/comments "* ]]; then printf 'HTTP/2.0 502 Bad Gateway\r\n\r\n{}'; exit 1; fi
exec "$fx/bin/gh" "\$@"
EOF
chmod +x "$fx/r7down/gh"
setup; PATH="$fx/r7down:$fx/r7bin:$PATH" run || fail "r8 d: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(git --git-dir="$fx/origin.git" rev-parse "$tip^2") == "$head" && ! -e $fx/comment.json ]] || fail "r8 d: landed or reported: $(tail -3 "$fx/err")"
grep -q 'its report was not posted whole: the sweep posts it from its landing' "$fx/err" || fail "r8 d: not said: $(tail -3 "$fx/err")"
gh8_reset; sweep8 || fail "r8 d: sweep: $(tail -5 "$fx/err.sweep")"
body=$(jq -r 'select(.pr == "7") | .body' "$fx/gh.comments")
for want in "3 merged in $tip" '`proofs/s2.lean` | merged |' '`proofs/orphan.lean` | not merged | not in this landing' \
            '`README.md` | not merged |' 'Files not merged can be sent again' 'Reported by the sweep' "<!-- batch-landed $head $tip "; do
  grep -qF -- "$want" <<< "$body" || fail "r8 d: the sweep's report lacks $want: $body $(tail -3 "$fx/err.sweep")"
done
posted 7 "$head" "$tip" | grep -q '^complete ' || fail "r8 d: the sweep's report does not confirm the landing"
c0=$(wc -l < "$fx/gh.comments"); sweep8; [[ $(wc -l < "$fx/gh.comments") == "$c0" ]] || fail "r8 d: the second sweep posted again"
rm -rf "$fx/ws/.git/batch-notify"; : > "$fx/gh.calls"; sweep8
[[ $(wc -l < "$fx/gh.comments") == "$c0" ]] && grep -q 'issues/7/comments?' "$fx/gh.calls" || fail "r8 d: a fresh sweep did not confirm it on GitHub"
# (18e) never confirmed by anything but a whole manifest: an older report's words ("**Batch #7**: ... merged in <S>"),
# the placeholder a run posts when it cannot read which files landed, a part alone, a marker whose body does not match:
# the sweep posts the whole report
setup; mk_landing 41 5 3
gh8_reset
{ jq -nc --arg b "**Batch #41**: 5 files, 3 merged in $LC, 2 not merged." '{body: $b}'
  jq -nc --arg b "**Batch #41**: 5 files, merged in $LC, but which of them landed could not be read here yet." '{body: $b}'
  jq -nc --arg b "x
<!-- batch-report 00 -->
<!-- batch-landed $LH $LC $(printf '%064d' 1) part 1/1 $(printf '%064d' 2) -->" '{body: $b}'
} | jq -c '. + {id: 900, pr: "41", user: {login: "github-actions[bot]"}}' >> "$fx/gh.comments"
sweep8 || fail "r8 e: $(tail -5 "$fx/err.sweep")"
grep -q "the report of its landing in ${LC:0:12} posted by the sweep" "$fx/err.sweep" && posted 41 "$LH" "$LC" | grep -q '^complete ' ||
  fail "r8 e: an older report, the placeholder or a forged part stood in: $(tail -5 "$fx/err.sweep")"
jq -r 'select(.pr == "41" and .id != 900) | .body' "$fx/gh.comments" | grep -qF '**Batch #41**: 5 files, 3 merged in' || fail "r8 e: the report"
# (18e2) unknown is deferred, never done: a landing whose files cannot be read here (a git read fails), or whose
# derived files are not the ones its Unlanded: line names: nothing posted, not confirmed, said; read again later: posted
setup; mk_landing 42 4 2; c42=$LC; h42=$LH
mk_landing 43 4 2 "Unlanded: #43 $(printf '%040d' 0) 2 $(printf '%064d' 0)"   # (another head: not this landing's line)
mk_landing 44 4 2 "Unlanded: #44 @HEAD@ 2 $(printf 'f%.0s' {1..64})"          # (its own head and count, a wrong hash)
mkdir -p "$fx/r8mb"; printf '#!/usr/bin/env bash\n[[ " $* " == *" merge-base --is-ancestor "* ]] && exit 128\nexec "%s" "$@"\n' "$realgit" > "$fx/r8mb/git"; chmod +x "$fx/r8mb/git"
gh8_reset; PATH="$fx/r8mb:$PATH" sweep8
[[ ! -s $fx/gh.comments ]] && grep -q "#42: the landing ${c42:0:12} of head ${h42:0:12} cannot be read or checked here" "$fx/err.sweep" &&
  [[ ! -s $fx/ws/.git/batch-notify/confirmed ]] || fail "r8 e2: a read error: $(tail -5 "$fx/err.sweep")"
gh8_reset; sweep8
[[ $(jq -r .pr "$fx/gh.comments" | sort -u | tr '\n' ' ') == "42 43 " ]] && grep -q "#44: the landing ${LC:0:12}" "$fx/err.sweep" ||
  fail "r8 e2: a mismatched Unlanded: line: $(jq -r .pr "$fx/gh.comments" | sort -u) $(tail -5 "$fx/err.sweep")"
# (#43's own line names another head: not its line, so it is a landing from before r8, reported from its head's diff)
# (18e3) a landing from before r8 (no Unlanded: line) is reported only from BATCH_NOTIFY_SINCE on
setup; mk_landing 45 3 1 -
gh8_reset; BATCH_NOTIFY_SINCE=$(( $(date +%s) + 60 )) sweep8; [[ ! -s $fx/gh.comments ]] || fail "r8 e3: before BATCH_NOTIFY_SINCE"
gh8_reset; BATCH_NOTIFY_SINCE=1 sweep8; posted 45 "$LH" "$LC" | grep -q '^complete ' || fail "r8 e3: $(tail -3 "$fx/err.sweep")"
# (18i) a 200-file report in parts, its posting stopped after two parts: the parts go in order and stop at the first
# that fails; the next sweep with another split (another manifest) posts its whole report, every file in it once, the
# two old parts never counted; with the same split, only the missing parts are posted
setup; mk_landing 46 200 120; c46=$LC; h46=$LH
gh8_reset; R8_POST_FAIL=502 R8_POST_OK=2 BATCH_REPORT_PART=3000 sweep8
(( $(wc -l < "$fx/gh.comments") == 2 )) && jq -s -e '[.[] | .body | capture("part (?<k>[0-9]+)/(?<n>[0-9]+) ").k] == ["1", "2"]' "$fx/gh.comments" > /dev/null &&
  ! posted 46 "$h46" "$c46" | grep -q '^complete ' || fail "r8 i: the first two parts: $(jq -r .body "$fx/gh.comments" | grep batch-landed)"
rm -f "$fx/gh.posts"; BATCH_REPORT_PART=5000 sweep8
m=$(posted 46 "$h46" "$c46" | sed -n 's/^complete //p')
[[ -n $m ]] || fail "r8 i: no whole manifest after the replay: $(tail -5 "$fx/err.sweep")"
jq -r --arg m "$m" 'select(.body | contains(" " + $m + " part ")) | .body' "$fx/gh.comments" > "$fx/r8i.md"
for (( i = 1; i <= 200; i++ )); do
  p=proofs/P46_$(printf '%03d' "$i")_with_a_rather_long_name_for_a_report_line.lean
  v="not merged"; (( i <= 120 )) && v=merged
  (( $(grep -cF "| \`$p\` | $v |" "$fx/r8i.md") == 1 )) || fail "r8 i: $p not listed once as $v in manifest $m"
done
mk_landing 47 200 120; c47=$LC; h47=$LH   # (#46 is confirmed in this clone: not read again)
rm -f "$fx/gh.posts"; R8_POST_FAIL=502 R8_POST_OK=2 BATCH_REPORT_PART=3000 sweep8; rm -f "$fx/gh.posts"
: > "$fx/gh.calls"; BATCH_REPORT_PART=3000 sweep8
m=$(posted 47 "$h47" "$c47" | sed -n 's/^complete //p'); np=$(posted 47 "$h47" "$c47" | awk -v m="$m" '$1 == "part" && $2 == m' | wc -l)
(( np > 2 )) && [[ $(grep -c -- '-X POST repos/o/r/issues/47/comments' "$fx/gh.calls") == $(( np - 2 )) ]] ||
  fail "r8 i: same split: $np parts, $(grep -c -- '-X POST repos/o/r/issues/47/comments' "$fx/gh.calls") posted again"
# (18j) the sweep's budget. A rotating cursor: a pull request whose comments can never be read does not hold up the
# others (one a sweep here); an HTTP 429 starts the shared cooldown and stops the sweep at once (no next pull request,
# no credit child, the next sweep sends nothing); the call cap and the deadline are checked before every call
setup; mk_landing 51 2 1; mk_landing 52 2 1; mk_landing 53 2 1
gh8_reset; mkdir -p "$fx/ws/.git/batch-notify"; echo '0 0 0' > "$fx/ws/.git/batch-notify/cursor"
order=""
for s in 1 2 3 4 5; do
  : > "$fx/gh.calls"; R8_COMMENTS_FAIL=51 BATCH_NOTIFY_MAX=1 sweep8
  order+="$(sed -nE 's#^api (--include )?repos/o/r/issues/([0-9]+)/comments\?.*#\2#p' "$fx/gh.calls" | sort -u | tr '\n' ' ')/"
done
# (r10: BATCH_NOTIFY_MAX caps the reports posted, not the ones read: #51, never readable, holds up no other, and the
# first sweep reads on until its one post is made and the next one would be a second. r11 (Neon f): #51's comments
# that cannot be read back it off (an hour, doubled each time): r10 read them again every sweep, forever ("51 53 /51 /")
[[ $order == "51 52 53 /53 ////" ]] || fail "r8 j: rotation: $order"
awk -v now="$(date +%s)" '$3 == 51 && $8 > now + 3000 && $8 <= now + 3700 && $9 == 1 { f = 1 } END { exit !f }' "$fx/ws/.git/batch-notify/unresolved" ||
  fail "r11 j: #51 not backed off: $(cat "$fx/ws/.git/batch-notify/unresolved")"
setup; mk_landing 61 2 1; mk_landing 62 2 1
gh8_reset; mkdir -p "$fx/ws/.git/batch-notify"; echo '0 0 0' > "$fx/ws/.git/batch-notify/cursor"
R8_POST_FAIL=429 sweep8
[[ $(grep -c -- '-X POST' "$fx/gh.calls") == 1 ]] && ! grep -q 'issues/62/' "$fx/gh.calls" && [[ -s $fx/ws/.git/batch-sweep-gh/cooldown ]] &&
  grep -q 'the report sweep stops at #61' "$fx/err.sweep" || fail "r8 j: 429: $(cat "$fx/gh.calls") $(tail -3 "$fx/err.sweep")"
git --git-dir="$fx/origin.git" update-ref -d refs/tags/batch-credit/paid/62   # (a credit child owed now)
: > "$fx/gh.calls"; sweep8
[[ ! -s $fx/gh.calls ]] && grep -q 'the credit of #62 and the rest wait for the next sweep' "$fx/err.sweep" ||
  fail "r8 j: calls sent in the cooldown: $(cat "$fx/gh.calls") $(tail -3 "$fx/err.sweep")"
rm -f "$fx/ws/.git/batch-sweep-gh/cooldown"; git --git-dir="$fx/origin.git" update-ref refs/tags/batch-credit/paid/62 "$LC"
: > "$fx/gh.calls"; BATCH_NOTIFY_CALLS=1 sweep8
[[ $(wc -l < "$fx/gh.calls") == 1 ]] && grep -q 'stops at #6' "$fx/err.sweep" || fail "r8 j: the call cap: $(cat "$fx/gh.calls")"
: > "$fx/gh.calls"; BATCH_NOTIFY_SECONDS=1 sweep8
[[ ! -s $fx/gh.calls ]] && grep -q 'the report sweep stops at' "$fx/err.sweep" || fail "r8 j: the deadline: $(cat "$fx/gh.calls")"
: > "$fx/gh.calls"; BATCH_SWEEP_CALLS=3 BATCH_NOTIFY_CALLS=50 sweep8
(( $(wc -l < "$fx/gh.calls") <= 3 )) || fail "r8 j: the sweep's cap: $(wc -l < "$fx/gh.calls") calls"
# (18k) r9 (Codex/Neon 1): the reports still owed are a set kept across jobs (BATCH_NOTIFY_STATE, batch-pr.yml's cache),
# with a checkpoint of the landings read. One whose report could not be confirmed is sent by a later job, in a fresh
# clone, even when it is out of the window (BATCH_NOTIFY_DEPTH=1: the window bounds discovery only); without the kept
# state it is never sent (r8). Landings after the checkpoint are read oldest first, BATCH_NOTIFY_DEPTH a sweep.
fresh_ws() { rm -rf "$fx/ws"; git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws"
  git -C "$fx/ws" sparse-checkout set tools data reductions statements; git -C "$fx/ws" checkout -q main; }
setup; mk_landing 71 2 1; c71=$LC; h71=$LH
ns=$fx/notify-state; rm -rf "$ns" "$fx/notify-none"
gh8_reset; R8_COMMENTS_FAIL=71 BATCH_NOTIFY_STATE=$ns sweep8
grep -q "^[0-9]* $c71 71 $h71 " "$ns/unresolved" && [[ $(cat "$ns/checkpoint") == "$c71" && ! -s $fx/gh.comments ]] ||
  fail "r9 k: not kept as owed: $(cat "$ns/unresolved" "$ns/checkpoint") $(tail -3 "$fx/err.sweep")"
mk_landing 72 2 1; c72=$LC; h72=$LH; mk_landing 73 2 1; c73=$LC; h73=$LH
# (r10, item 1: without its state too, a catch-up from main's history sends #71: r8/r9 never sent it. r11, item a: the
# catch-up reads back from main's tip, a chunk a sweep (BATCH_NOTIFY_DEPTH=1 here): #73, then #72, then #71, then main's
# first commit, where it is done; the checkpoint is the tip from the first sweep on)
for s in 1 2 3 4; do
  fresh_ws; : > "$fx/gh.calls"; BATCH_NOTIFY_DEPTH=1 BATCH_NOTIFY_STATE=$fx/notify-none sweep8
  got=""; for n in 71 72 73; do ! grep -q -- "-X POST repos/o/r/issues/$n/comments" "$fx/gh.calls" || got+="$n "; done
  case $s in 1) want="73 " bf=$c72;; 2) want="72 " bf=$c71;; 3) want="71 " bf=$(git --git-dir="$fx/origin.git" rev-parse "$c71^1");; 4) want="" bf="";; esac
  [[ $got == "$want" && $(cat "$fx/notify-none/checkpoint") == "$c73" && $(cat "$fx/notify-none/backfill" 2>/dev/null) == "$bf" ]] ||
    fail "r11 k: catch-up sweep $s: posted '$got', checkpoint $(cat "$fx/notify-none/checkpoint" 2>/dev/null), backfill $(cat "$fx/notify-none/backfill" 2>/dev/null) $(tail -3 "$fx/err.sweep")"
done
posted 71 "$h71" "$c71" | grep -q '^complete ' || fail "r10 k: #71 not sent without its state (a catch-up)"
: > "$fx/gh.comments"
# (#71's comments could not be read: r11, Neon f, it is backed off; its backoff over)
sed -i -E "s/^([0-9]+ $c71 71 .*) [0-9]+ [0-9]+\$/\1 0 0/" "$ns/unresolved"
# (r12, Codex 3: a gap over BATCH_NOTIFY_DEPTH after the checkpoint is read back from main's tip, to the checkpoint:
# #73 first, then #72, and the catch-up stops at c71; r11 read it oldest first, #72 then #73)
fresh_ws; : > "$fx/gh.calls"; BATCH_NOTIFY_DEPTH=1 BATCH_NOTIFY_STATE=$ns sweep8
posted 71 "$h71" "$c71" | grep -q '^complete ' && posted 73 "$h73" "$c73" | grep -q '^complete ' && ! grep -q 'issues/72/' "$fx/gh.calls" &&
  [[ $(cat "$ns/checkpoint") == "$c73" && $(cat "$ns/backfill") == "$c72 $c71" ]] && ! grep -qE " ($c71|$c73) " "$ns/unresolved" ||
  fail "r9 k: the kept report not sent, or not the tip's landing: $(cat "$ns/checkpoint" "$ns/backfill") $(cat "$ns/unresolved") $(tail -3 "$fx/err.sweep")"
fresh_ws; BATCH_NOTIFY_DEPTH=1 BATCH_NOTIFY_STATE=$ns sweep8
[[ $(cat "$ns/checkpoint") == "$c73" && ! -s $ns/unresolved && ! -e $ns/backfill ]] && posted 72 "$h72" "$c72" | grep -q '^complete ' ||
  fail "r9 k: #72: $(cat "$ns/checkpoint") $(cat "$ns/unresolved") $(cat "$ns/backfill" 2>/dev/null)"
# (r10, Codex/Neon 2: an entry owed past BATCH_NOTIFY_KEEP_DAYS stays in the set, said as an error every sweep, and is
# still sent once it can be; r9 dropped it: its report was never sent)
: > "$fx/gh.comments"
echo "1000 $c71 71 $h71 - - - 0 0" > "$ns/unresolved"
for s in 1 2; do
  R8_COMMENTS_FAIL=71 BATCH_NOTIFY_STATE=$ns sweep8
  grep -q "^1000 $c71 71 $h71 " "$ns/unresolved" && grep -q '::error title=Batch report not sent::#71' "$fx/err.sweep" ||
    fail "r10 k: an old entry dropped (sweep $s): $(cat "$ns/unresolved") $(grep error "$fx/err.sweep")"
done
grep -q "^1000 $c71 71 $h71 - - - [1-9][0-9]* 1\$" "$ns/unresolved" || fail "r11 k: not backed off: $(cat "$ns/unresolved")"
echo "1000 $c71 71 $h71 - - - 0 0" > "$ns/unresolved"   # (its backoff over)
BATCH_NOTIFY_STATE=$ns sweep8
[[ ! -s $ns/unresolved ]] && posted 71 "$h71" "$c71" | grep -q '^complete ' || fail "r10 k: the old entry not sent: $(cat "$ns/unresolved")"
# (18l) r9 (Codex/Neon 2, reproduced): a commit of the head lands on main between the check and the landing, so the
# merge base of the landing's first parent and the head is no longer the check's. The Unlanded: line's 5th field (the
# check's merge base) gives the same files: reported. A 4-field line (r8) in the same case stays deferred, as before.
mk_drift() {  # mk_drift <pr> <5|4>: head = A (proofs/A<pr>) then B, C; A lands on main first; the landing lands B
  local pr=$1 w=$fx/mk.$1 base a un line
  rm -rf "$w"; git clone -q "file://$fx/origin.git" "$w"; base=$(git -C "$w" rev-parse HEAD)
  git -C "$w" checkout -q -b "h$pr"; mkdir -p "$w/proofs"
  echo a > "$w/proofs/A$pr.lean"; git -C "$w" add -A; git -C "$w" commit -qm a; a=$(git -C "$w" rev-parse HEAD)
  echo b > "$w/proofs/B$pr.lean"; echo c > "$w/proofs/C$pr.lean"; git -C "$w" add -A; git -C "$w" commit -qm h; LH=$(git -C "$w" rev-parse HEAD)
  git -C "$w" push -q origin "HEAD:refs/pull/$pr/head"
  un=$(printf '%s\0' "proofs/A$pr.lean" "proofs/C$pr.lean" | lib report_py digest)   # (as checked on $base)
  line="Unlanded: #$pr $LH $un"; [[ $2 == 4 ]] || line+=" $base"
  git -C "$w" checkout -q "$base"; git -C "$w" merge -q --no-ff -m "another pull request" "$a"
  git -C "$w" checkout -q "$LH" -- "proofs/B$pr.lean"
  LC=$(GIT_COMMITTER_DATE="@$(( $(date +%s) - mk_age )) +0000" git -C "$w" -c user.name="github-actions[bot]" -c user.email="41898282+github-actions[bot]@users.noreply.github.com" \
       commit-tree "$(git -C "$w" write-tree)" -p HEAD -p "$LH" -m "$(printf '[batch] 1 files from @Alice (#%s)\n\nproofs/B%s.lean\n\n%s\n' "$pr" "$pr" "$line")")
  git -C "$w" push -q origin "$LC:refs/heads/main"
  git --git-dir="$fx/origin.git" update-ref "refs/tags/batch-credit/paid/$pr" "$LC"; mk_age=$(( mk_age - 60 ))
}
setup; mk_drift 74 5; c74=$LC; h74=$LH; mk_drift 75 4; c75=$LC; h75=$LH
[[ $(git --git-dir="$fx/origin.git" merge-base "$c74^1" "$h74") != $(git --git-dir="$fx/origin.git" rev-parse "$c74^1^1") ]] || fail "r9 l: no drift"
gh8_reset; sweep8
body=$(jq -r 'select(.pr == "74") | .body' "$fx/gh.comments")
posted 74 "$h74" "$c74" | grep -q '^complete ' && grep -qF '`proofs/A74.lean` | not merged |' <<< "$body" &&
  grep -qF '`proofs/B74.lean` | merged |' <<< "$body" && grep -qF '`proofs/C74.lean` | not merged |' <<< "$body" ||
  fail "r9 l: the drifted landing not reported: $body $(tail -3 "$fx/err.sweep")"
! jq -r .pr "$fx/gh.comments" | grep -qx 75 && grep -q "#75: the landing ${c75:0:12} of head ${h75:0:12} cannot be read or checked" "$fx/err.sweep" ||
  fail "r9 l: (r8 line) $(tail -3 "$fx/err.sweep")"
# (18m) r9 (Codex/Neon 3): a 403 on one pull request (a locked conversation) is permanent for it: one POST, never
# retried, no cooldown; the sweep goes on to the next; the one refused is backed off in the set (not tried by the next
# sweep). A 403 that says it is a rate limit starts the cooldown and stops the sweep.
setup; mk_landing 76 2 1; c76=$LC; mk_landing 77 2 1; c77=$LC; h77=$LH
gh8_reset; ns=$fx/notify-state; rm -rf "$ns"; mkdir -p "$ns"; echo '0 0 0' > "$ns/cursor"
R8_POST_FAIL=403 R8_POST_FAIL_PRS=76 R8_POST_MSG='Unable to create comment because issue is locked.' BATCH_NOTIFY_STATE=$ns sweep8
[[ $(grep -c -- '-X POST repos/o/r/issues/76/comments' "$fx/gh.calls") == 1 && ! -s $fx/ws/.git/batch-sweep-gh/cooldown ]] &&
  posted 77 "$h77" "$c77" | grep -q '^complete ' && awk -v c="$c76" -v now="$(date +%s)" '$2 == c && $8 > now + 3000 && $9 == 1 { f = 1 } END { exit !f }' "$ns/unresolved" ||
  fail "r9 m: a locked pull request: $(cat "$fx/gh.calls") / $(cat "$ns/unresolved") $(tail -3 "$fx/err.sweep")"
: > "$fx/gh.calls"; BATCH_NOTIFY_STATE=$ns sweep8; ! grep -q 'issues/76/' "$fx/gh.calls" || fail "r9 m: not backed off: $(cat "$fx/gh.calls")"
setup; mk_landing 78 2 1; mk_landing 79 2 1
gh8_reset; mkdir -p "$fx/ws/.git/batch-notify"; echo '0 0 0' > "$fx/ws/.git/batch-notify/cursor"
R8_POST_FAIL=403 R8_POST_MSG='You have exceeded a secondary rate limit.' sweep8
[[ -s $fx/ws/.git/batch-sweep-gh/cooldown ]] && ! grep -q 'issues/79/' "$fx/gh.calls" && [[ $(grep -c -- '-X POST' "$fx/gh.calls") == 1 ]] ||
  fail "r9 m: a secondary rate limit: $(cat "$fx/gh.calls")"
# (18n) r9 (Codex/Neon 6): a 429's Retry-After is the cooldown (7 s, not 300); post_part's waits end by the deadline:
# with 15 s left only the 10 s wait; with no deadline 10, 20, 30; a rate limit outside the sweep waits its Retry-After
setup; mk_landing 80 2 1
gh8_reset; t0=$(date +%s); R8_POST_FAIL=429 R8_POST_HDR='Retry-After: 7' sweep8
cool=$(cat "$fx/ws/.git/batch-sweep-gh/cooldown"); (( cool >= t0 + 7 && cool <= $(date +%s) + 7 )) || fail "r9 n: cooldown $cool (from $t0)"
mkdir -p "$fx/r9sleep" "$fx/r9w"; printf '#!/bin/sh\necho "$1" >> "%s/sleeps"\n' "$fx" > "$fx/r9sleep/sleep"; chmod +x "$fx/r9sleep/sleep"
echo '{"body":"x"}' > "$fx/r9w/c.json"
for c in "15|502||10 " "|502||10 20 30 " "|429|Retry-After: 3|3 3 3 "; do
  IFS='|' read -r left st hdr want <<< "$c"
  gh8_reset; rm -f "$fx/sleeps"; rc=0
  PATH="$fx/r8gh:$fx/r9sleep:$PATH" R8_POST_FAIL=$st R8_POST_HDR=$hdr GH_BUDGET_UNTIL=${left:+$(( $(date +%s) + left ))} \
    lib post_part o/r 88 "$fx/r9w/c.json" 00 "$fx/r9w" 2026-01-01T00:00:00Z 2> /dev/null || rc=$?
  [[ $rc == 1 && $(tr '\n' ' ' < "$fx/sleeps" 2>/dev/null) == "$want" ]] || fail "r9 n: $c: rc $rc, sleeps $(cat "$fx/sleeps" 2>/dev/null)"
done
# (and a plain 4xx: status 4 at once, no wait, one POST)
gh8_reset; rm -f "$fx/sleeps"; rc=0
PATH="$fx/r8gh:$fx/r9sleep:$PATH" R8_POST_FAIL=422 lib post_part o/r 88 "$fx/r9w/c.json" 00 "$fx/r9w" 2026-01-01T00:00:00Z 2> /dev/null || rc=$?
[[ $rc == 4 && ! -e $fx/sleeps && $(grep -c -- '-X POST' "$fx/gh.calls") == 1 ]] || fail "r9 n: 422: rc $rc"
# (18o) r9 (Codex 4): the reports go before the credit markers' listing: a listing that fails holds up the credit only
setup; mk_landing 81 2 1; c81=$LC; h81=$LH
mkdir -p "$fx/r9ls"; printf '#!/usr/bin/env bash\n[[ " $* " == *" ls-remote origin refs/tags/batch-credit/"* ]] && exit 128\nexec "%s" "$@"\n' "$realgit" > "$fx/r9ls/git"; chmod +x "$fx/r9ls/git"
gh8_reset; rc=0; PATH="$fx/r9ls:$PATH" sweep8 || rc=$?
(( rc == 1 )) && grep -q 'cannot read the credit markers' "$fx/err.sweep" && posted 81 "$h81" "$c81" | grep -q '^complete ' ||
  fail "r9 o: rc $rc $(tail -3 "$fx/err.sweep")"
# (18p) r9 (Codex/Neon 5): a credit child ends by the sweep's deadline, whatever it waits for (here its fetch of the
# head hangs): cut at the time left, the sweep returns by its deadline (r8: the child ran on for 300 s)
setup; mk_landing 82 2 1; git --git-dir="$fx/origin.git" update-ref -d refs/tags/batch-credit/paid/82
mkdir -p "$fx/r9hang"; printf '#!/usr/bin/env bash\n[[ ${CREDIT_ONLY:-0} == 1 && " $* " == *" fetch "* ]] && { echo hung >> "%s/hung"; exec /bin/sleep 300; }\nexec "%s" "$@"\n' "$fx" "$realgit" > "$fx/r9hang/git"
chmod +x "$fx/r9hang/git"; mv "$fx/bin/gh" "$fx/bin/gh.r9"   # (#82 as GitHub shows it, merged)
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
[[ " \$* " == *" repos/o/r/pulls/82 "* ]] && { jq --arg h "$LH" '.number = 82 | .state = "closed" | .head.sha = \$h' "$fx/pr.json"; exit 0; }
exec "$fx/bin/gh.r9" "\$@"
EOF
chmod +x "$fx/bin/gh"; rm -f "$fx/hung"
gh8_reset; t0=$(date +%s); PATH="$fx/r9hang:$PATH" SWEEP_DEADLINE=$(( t0 + 40 )) sweep8 || true
mv -f "$fx/bin/gh.r9" "$fx/bin/gh"
[[ -s $fx/hung ]] && (( $(date +%s) - t0 < 60 )) || fail "r9 p: the sweep outlived its deadline: $(( $(date +%s) - t0 )) s, $(cat "$fx/hung" 2>/dev/null) $(tail -3 "$fx/err.sweep")"
# (18q) r10 (Codex/Neon 1): the kept state is saved only after a restore that succeeded (a failed or timed-out one would
# overwrite the durable state); a state that is missing catches up from main's history, resumably: landings older than
# r9's 72-hour window are found (r9 never read them). r11: back from main's tip, BATCH_NOTIFY_DEPTH a sweep, to
# BATCH_NOTIFY_SINCE (1 here) or main's first commit (then <state>/backfill is gone)
yml=$here/.github/workflows/batch-pr.yml
# (the notify state's own save step, the one whose path is /mnt/oma/batch-notify: main has other cache saves before it)
awk 'function done() { if (s && b ~ /batch-notify/) { print i; s = 0; exit } s = 0 }
     /^ *- / { done() } /^ *- uses: actions\/cache\/save@v4/ { s = 1; b = ""; i = ""; next }
     s { b = b $0 "\n"; if (i == "" && /^ *if:/) i = $0 } END { done() }' "$yml" | grep -qF "steps.notify_restore.outcome == 'success'" ||
  fail "r10 q: the notify state is saved after a failed restore: $(grep -n 'notify_restore.outcome' "$yml")"
setup; mk_age=$(( 5 * 86400 )); mk_landing 91 2 1; c91=$LC; h91=$LH; mk_landing 92 2 1; c92=$LC; h92=$LH; mk_age=3000
ns=$fx/notify-q; rm -rf "$ns"
gh8_reset; BATCH_NOTIFY_SINCE=1 BATCH_NOTIFY_DEPTH=1 BATCH_NOTIFY_STATE=$ns sweep8
posted 92 "$h92" "$c92" | grep -q '^complete ' && ! grep -q 'issues/91/' "$fx/gh.calls" && [[ $(cat "$ns/checkpoint") == "$c92" && $(cat "$ns/backfill") == "$c91" ]] ||
  fail "r11 q: the catch-up's first sweep: $(cat "$ns/checkpoint" "$ns/backfill" 2>/dev/null) $(tail -3 "$fx/err.sweep")"
BATCH_NOTIFY_SINCE=1 BATCH_NOTIFY_DEPTH=1 BATCH_NOTIFY_STATE=$ns sweep8
posted 91 "$h91" "$c91" | grep -q '^complete ' && [[ $(cat "$ns/checkpoint") == "$c92" && ! -s $ns/unresolved && -s $ns/backfill ]] ||
  fail "r11 q: the catch-up's second sweep: $(cat "$ns/checkpoint") $(cat "$ns/unresolved")"
BATCH_NOTIFY_SINCE=1 BATCH_NOTIFY_DEPTH=1 BATCH_NOTIFY_STATE=$ns sweep8
[[ ! -e $ns/backfill ]] && grep -q "the report sweep's catch-up is done" "$fx/err.sweep" || fail "r11 q: the catch-up not done at main's first commit"
# (r11, Codex/Neon c: a FIXED floor for landings before r8, on every job (r10: unset in the workflow, "now - 72 h" at
# each catch-up), the same date as tools/batch_lib.sh's default)
since=$(sed -nE "s/^ *BATCH_NOTIFY_SINCE: \\$\{\{ vars\.BATCH_NOTIFY_SINCE \|\| '([0-9]+)' \}\}$/\1/p" "$yml")
[[ -n $since && $since == "$(lib eval 'echo "$NOTIFY_SINCE_DEFAULT"')" ]] ||
  fail "r11 q: no fixed BATCH_NOTIFY_SINCE in the workflow: '$since'"
# (18r) r10 (Codex/Neon 3): BATCH_NOTIFY_MAX caps the reports POSTED a sweep, not the ones looked at: confirmed ones
# leave the set within BATCH_NOTIFY_CALLS (r9 looked at BATCH_NOTIFY_MAX only, confirmed included: the set grew)
setup; for n in 101 102 103 104; do mk_landing $n 2 1; done
gh8_reset; sweep8   # (all four posted)
[[ $(jq -r .pr "$fx/gh.comments" | sort -u | wc -l) == 4 ]] || fail "r10 r: setup: $(jq -r .pr "$fx/gh.comments" | sort -u)"
ns=$fx/notify-r; rm -rf "$ns"; mkdir -p "$ns"; echo '0 0 0' > "$ns/cursor"; : > "$fx/gh.calls"
BATCH_NOTIFY_MAX=2 BATCH_NOTIFY_STATE=$ns sweep8   # (a fresh state: all four confirmed by their comments)
[[ ! -s $ns/unresolved && $(grep -c -- '-X POST' "$fx/gh.calls") == 0 ]] ||
  fail "r10 r: confirmed ones held back by the cap: $(cat "$ns/unresolved") $(tail -3 "$fx/err.sweep")"
: > "$fx/gh.comments"; : > "$fx/gh.calls"; rm -rf "$ns"; mkdir -p "$ns"; echo '0 0 0' > "$ns/cursor"
BATCH_NOTIFY_MAX=2 BATCH_NOTIFY_STATE=$ns sweep8   # (none confirmed: two posted, two wait)
[[ $(grep -c -- '-X POST' "$fx/gh.calls") == 2 && $(wc -l < "$ns/unresolved") == 2 ]] && grep -q 'posted 2 reports (BATCH_NOTIFY_MAX)' "$fx/err.sweep" ||
  fail "r10 r: the posting cap: $(grep -c -- '-X POST' "$fx/gh.calls") $(cat "$ns/unresolved")"
# (18s) r10 (Codex 5, reproduced): a [land] commit without an Unlanded: line (before r8) and its seal, BATCH_NOTIFY_DEPTH=1:
# its report is sent (r9: the chunk ended between them, both checkpoints moved on, and the obligation was never
# emitted). r11 (Codex/Neon b): the chunk never ends between them (it goes on over the seals), so nothing is carried, and
# nothing is dropped for its age: here the [land] commit is 8 days old (r10 carried it and dropped it after 7 days).
# The same from a catch-up (no state), which reads back from the seal: its chunk goes on to the [land] commit.
setup; ns=$fx/notify-s; rm -rf "$ns"; gh8_reset; BATCH_NOTIFY_STATE=$ns sweep8   # (the checkpoint: main's tip)
w=$fx/mk.95; rm -rf "$w"; git clone -q "file://$fx/origin.git" "$w"; base=$(git -C "$w" rev-parse HEAD)
git -C "$w" checkout -q -b h95; mkdir -p "$w/proofs"; echo x > "$w/proofs/X95.lean"; echo y > "$w/proofs/Y95.lean"
git -C "$w" add -A; git -C "$w" commit -qm "head 95"; h95=$(git -C "$w" rev-parse HEAD); git -C "$w" push -q origin "HEAD:refs/pull/95/head"
git -C "$w" checkout -q "$base"; git -C "$w" checkout -q "$h95" -- proofs/X95.lean; bx=$(git -C "$w" rev-parse "$h95:proofs/X95.lean")
bot=(env GIT_AUTHOR_NAME="github-actions[bot]" GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com"
     GIT_COMMITTER_NAME="github-actions[bot]" GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com")
s95=$("${bot[@]}" GIT_COMMITTER_DATE="@$(( $(date +%s) - 8 * 86400 )) +0000" git -C "$w" commit-tree "$(git -C "$w" write-tree)" -p "$base" -m "$(printf '[land] 1 files (rows 1..1)\n\nFile: 1 proofs/X95.lean %s @Alice pr#95\n' "$bx")")
seal95=$("${bot[@]}" git -C "$w" commit-tree "$s95^{tree}" -p "$s95" -p "$h95" -m "$(printf '[seal] 1 pull requests landed in %s\n\nSealed: #95 %s\n' "$s95" "$h95")")
git -C "$w" push -q origin "$seal95:refs/heads/main"
git --git-dir="$fx/origin.git" update-ref "refs/tags/batch-credit/paid/95@$s95" "$s95"
for s in 1 2; do BATCH_NOTIFY_SINCE=1 BATCH_NOTIFY_DEPTH=1 BATCH_NOTIFY_STATE=$ns sweep8; done
body=$(jq -r 'select(.pr == "95") | .body' "$fx/gh.comments")
[[ $(cat "$ns/checkpoint") == "$seal95" ]] && posted 95 "$h95" "$s95" | grep -q '^complete ' && grep -qF '`proofs/X95.lean` | merged |' <<< "$body" &&
  grep -qF '`proofs/Y95.lean` | not merged |' <<< "$body" ||
  fail "r10 s: the split [land]/[seal] pair: $(cat "$ns/checkpoint") $(tail -3 "$fx/err.sweep")"
rm -rf "$ns"; : > "$fx/gh.comments"; BATCH_NOTIFY_SINCE=1 BATCH_NOTIFY_DEPTH=1 BATCH_NOTIFY_STATE=$ns sweep8
# (r12, Codex 6: the chunk is the seal alone, and the [land] commit it names is read with it by its id: r11 went on over
# the seals to S instead, at most SEAL_CHAIN_MAX)
posted 95 "$h95" "$s95" | grep -q '^complete ' && [[ $(cat "$ns/backfill") == "$s95" ]] ||
  fail "r11 s: the catch-up's chunk ended at the seal: $(cat "$ns/backfill" 2>/dev/null) $(tail -3 "$fx/err.sweep")"
# (18t) r10 (Codex/Neon 4): each credit child of the sweep has BATCH_SWEEP_CHILD_SECONDS at most (r9: the whole budget,
# so one hung child held up the rest), and is stopped WHOLE at its time: here its fetch hangs under a nested GNU timeout
# (a process group of its own, which r9's timeout missed: it ran on after the sweep)
setup; mk_landing 83 2 1; h83=$LH; mk_landing 84 2 1; h84=$LH
git --git-dir="$fx/origin.git" update-ref -d refs/tags/batch-credit/paid/83; git --git-dir="$fx/origin.git" update-ref -d refs/tags/batch-credit/paid/84
mkdir -p "$fx/r10hang"; rm -f "$fx/hung10"
printf '#!/usr/bin/env bash\n[[ ${CREDIT_ONLY:-0} == 1 && " $* " == *" fetch "* ]] && { echo $$ >> "%s/hung10"; exec timeout 300 /bin/sleep 300; }\nexec "%s" "$@"\n' "$fx" "$realgit" > "$fx/r10hang/git"
chmod +x "$fx/r10hang/git"; mv "$fx/bin/gh" "$fx/bin/gh.r10"
printf '#!/usr/bin/env bash\n[[ " $* " == *" repos/o/r/pulls/83 "* ]] && { jq --arg h "%s" %s "%s"; exit 0; }\n[[ " $* " == *" repos/o/r/pulls/84 "* ]] && { jq --arg h "%s" %s "%s"; exit 0; }\nexec "%s" "$@"\n' \
  "$h83" "'.number = 83 | .state = \"closed\" | .head.sha = \$h'" "$fx/pr.json" "$h84" "'.number = 84 | .state = \"closed\" | .head.sha = \$h'" "$fx/pr.json" "$fx/bin/gh.r10" > "$fx/bin/gh"
chmod +x "$fx/bin/gh"
gh8_reset; t0=$(date +%s); PATH="$fx/r10hang:$PATH" BATCH_SWEEP_CHILD_SECONDS=4 SWEEP_DEADLINE=$(( t0 + 70 )) sweep8 || true
took=$(( $(date +%s) - t0 )); mv -f "$fx/bin/gh.r10" "$fx/bin/gh"; /bin/sleep 1
alive=""; for p in $(cat "$fx/hung10" 2>/dev/null); do st=$(ps -o stat= -p "$p" 2> /dev/null || true); [[ -z $st || $st == Z* ]] || alive+=" $p"; done   # (a zombie is not running)
for p in $alive; do pkill -9 -P "$p" 2> /dev/null || true; kill -9 "$p" 2> /dev/null || true; done
[[ $(wc -l < "$fx/hung10" 2>/dev/null) == 2 && -z $alive ]] && (( took < 50 )) ||
  fail "r10 t: children: $(cat "$fx/hung10" 2>/dev/null | wc -l) started, alive:${alive:- none}, ${took} s $(tail -3 "$fx/err.sweep")"
# (18u) r10 (Codex/Neon, r8's 6): a comment read refused with a rate limit shows its Retry-After (--include) and it is
# the cooldown (r9 read it without the headers: 300 s); a Retry-After over an hour is kept (r9 cut it to 3600)
setup; mk_landing 86 2 1
gh8_reset; t0=$(date +%s); R8_COMMENTS_429=1 R8_COMMENTS_HDR='Retry-After: 5000' sweep8
cool=$(cat "$fx/ws/.git/batch-sweep-gh/cooldown" 2>/dev/null || echo 0)
(( cool >= t0 + 5000 && cool <= $(date +%s) + 5000 )) || fail "r10 u: the GET's Retry-After: cooldown $cool (from $t0)"
gh8_reset; t0=$(date +%s); R8_POST_FAIL=429 R8_POST_HDR='Retry-After: 5000' sweep8
cool=$(cat "$fx/ws/.git/batch-sweep-gh/cooldown" 2>/dev/null || echo 0)
(( cool >= t0 + 5000 && cool <= $(date +%s) + 5000 )) || fail "r10 u: the POST's Retry-After over an hour: cooldown $cool (from $t0)"
# (18v) r11 (Codex/Neon a): a lost state's catch-up is bounded, resumable and never holds up a new landing. 240 commits
# of history (an old landing #120 at the bottom, 5 days old), then a new landing #121 at main's tip; no state,
# BATCH_NOTIFY_DEPTH=50, BATCH_NOTIFY_MAX=1: the first sweep reads 50 commits back from the tip and posts #121's report
# (r10 read from the oldest end, posted #120, and listed main's whole first-parent history every sweep: rev-list of the
# range); no discovery git command lists more than a chunk; the catch-up reaches #120 a few sweeps later. And the
# report sweep reads nothing once its deadline is near (r10's discovery ran on past it).
setup; mk_age=$(( 5 * 86400 )); mk_landing 120 2 1; c120=$LC; h120=$LH; mk_age=3000
w=$fx/mk.v; rm -rf "$w"; git clone -q "file://$fx/origin.git" "$w"; x=$(git -C "$w" rev-parse HEAD); t=$(git -C "$w" rev-parse "HEAD^{tree}")
for (( i = 0; i < 240; i++ )); do x=$(GIT_COMMITTER_DATE="@$(( $(date +%s) - 4 * 86400 + i )) +0000" git -C "$w" commit-tree "$t" -p "$x" -m "another pull request $i"); done
git -C "$w" push -q origin "$x:refs/heads/main"
mk_landing 121 2 1; c121=$LC; h121=$LH
mkdir -p "$fx/r11count"; cat > "$fx/r11count/git" <<EOF2
#!/usr/bin/env bash
case " \$* " in
  *" rev-list "*"--first-parent"*|*" log "*"--first-parent"*"%x1f"*|*" log "*"--first-parent"*"%x09%P%x09%s"*)
    o=\$("$realgit" "\$@"); rc=\$?; [[ -z \$o ]] || printf '%s\n' "\$o"; echo "\$(grep -c . <<< "\$o") \$*" >> "$fx/r11lines"; exit \$rc ;;
esac
exec "$realgit" "\$@"
EOF2
chmod +x "$fx/r11count/git"; rm -f "$fx/r11lines"
ns=$fx/notify-v; rm -rf "$ns"
gh8_reset; PATH="$fx/r11count:$PATH" BATCH_NOTIFY_SINCE=1 BATCH_NOTIFY_DEPTH=50 BATCH_NOTIFY_MAX=1 BATCH_NOTIFY_STATE=$ns sweep8
most=$(sort -n "$fx/r11lines" 2>/dev/null | tail -1 | cut -d' ' -f1)
posted 121 "$h121" "$c121" | grep -q '^complete ' && ! grep -q 'issues/120/' "$fx/gh.calls" && (( ${most:-0} <= 50 )) &&
  [[ $(cat "$ns/checkpoint") == "$c121" && -s $ns/backfill ]] ||
  fail "r11 v: the new landing first, a chunk a sweep: posted $(jq -r .pr "$fx/gh.comments" | sort -u | tr '\n' ' '), most $most lines ($(sort -n "$fx/r11lines" | tail -1)) $(tail -3 "$fx/err.sweep")"
for s in 1 2 3 4 5 6; do BATCH_NOTIFY_SINCE=1 BATCH_NOTIFY_DEPTH=50 BATCH_NOTIFY_MAX=1 BATCH_NOTIFY_STATE=$ns sweep8; done
posted 120 "$h120" "$c120" | grep -q '^complete ' && [[ ! -e $ns/backfill && ! -s $ns/unresolved ]] ||
  fail "r11 v: the catch-up did not reach #120: $(cat "$ns/backfill" 2>/dev/null) $(cat "$ns/unresolved")"
# (the deadline: under 5 s left, no git read is started and no cursor moves; said)
rm -rf "$ns"; rc=0
WS="$fx/ws" BC="$fx/bc.v" REPO=o/r GH_BUDGET_UNTIL=$(( $(date +%s) + 3 )) BATCH_NOTIFY_STATE=$ns lib notify_sweep 2> "$fx/err.v" || rc=$?
[[ $rc == 0 && ! -e $ns/checkpoint && ! -e $ns/backfill ]] && grep -q 'could not be read whole by the deadline' "$fx/err.v" ||
  fail "r11 v: discovery past the deadline: rc $rc $(cat "$ns/checkpoint" 2>/dev/null) $(tail -3 "$fx/err.v")"
# (18w) r11 (Codex/Neon d): the parser of the landings (landing_obligations) fails: its status is seen, the checkpoint
# stays, and the next sweep finds the landing and posts its report (r10 read it through a process substitution: the
# checkpoint moved past the landing, whose report was never sent)
setup; ns=$fx/notify-w; rm -rf "$ns"; gh8_reset; BATCH_NOTIFY_STATE=$ns sweep8; cp0=$(cat "$ns/checkpoint")
mk_landing 122 2 1; c122=$LC; h122=$LH
mkdir -p "$fx/r11awk"; printf '#!/usr/bin/env bash\n[[ " $* " == *"bpr["* ]] && exit 2\nexec %s "$@"\n' "$(command -v awk)" > "$fx/r11awk/awk"; chmod +x "$fx/r11awk/awk"
PATH="$fx/r11awk:$PATH" BATCH_NOTIFY_STATE=$ns sweep8
[[ $(cat "$ns/checkpoint") == "$cp0" && ! -s $fx/gh.comments ]] || fail "r11 w: the checkpoint moved past a failed parse: $(cat "$ns/checkpoint") ($cp0)"
BATCH_NOTIFY_STATE=$ns sweep8
posted 122 "$h122" "$c122" | grep -q '^complete ' && [[ $(cat "$ns/checkpoint") == "$c122" ]] || fail "r11 w: not found after the failed parse: $(tail -3 "$fx/err.sweep")"
# (18x) r11 (Codex/Neon e): one report sweep at a time per state: while another holds <state>/lock, a sweep leaves the
# state alone (r10 had no lock: two direct --sweep runs loaded the same state and the last save overwrote the other's)
setup; ns=$fx/notify-x; rm -rf "$ns"; gh8_reset; BATCH_NOTIFY_STATE=$ns sweep8
mk_landing 123 2 1; c123=$LC; h123=$LH; before=$(cat "$ns/checkpoint" "$ns/unresolved" | md5sum)
( exec 8>> "$ns/lock"; flock 8; exec sleep 20 ) & holder=$!; sleep 1
BATCH_NOTIFY_STATE=$ns sweep8; kill "$holder" 2> /dev/null || true; wait "$holder" 2> /dev/null || true
[[ $(cat "$ns/checkpoint" "$ns/unresolved" | md5sum) == "$before" && ! -s $fx/gh.comments ]] && grep -q 'another report sweep holds' "$fx/err.sweep" ||
  fail "r11 x: the state changed under another sweep's lock: $(cat "$ns/checkpoint") $(tail -3 "$fx/err.sweep")"
BATCH_NOTIFY_STATE=$ns sweep8; posted 123 "$h123" "$c123" | grep -q '^complete ' || fail "r11 x: not sent once the lock is free"
# (18y) r11 (r10 review, partly closed): the sweep's own fetch of main ends by its deadline (r10: no limit)
setup; mkdir -p "$fx/r11fetch"
printf '#!/usr/bin/env bash\n[[ ${CREDIT_ONLY:-0} != 1 && " $* " == *" fetch "*"refs/heads/main:refs/batch/main"* ]] && exec /bin/sleep 120\nexec "%s" "$@"\n' "$realgit" > "$fx/r11fetch/git"
chmod +x "$fx/r11fetch/git"; t0=$(date +%s); rc=0
PATH="$fx/r11fetch:$PATH" SWEEP_DEADLINE=$(( t0 + 15 )) sweep8 || rc=$?
(( rc == 1 && $(date +%s) - t0 < 45 )) && grep -q 'cannot fetch main' "$fx/err.sweep" || fail "r11 y: the fetch outlived the deadline: rc $rc, $(( $(date +%s) - t0 )) s"
# (18z) r11 (r10 review, partly closed): every GET of the sweep shows its Retry-After to the counter (it adds --include
# and cuts the headers off again: r10 saw them only on the comment reads, the others fell back to 300 s); an HTTP-date
# is read; "Retry-After: 0" is no cooldown of 0 s (the fallback)
mkdir -p "$fx/r11gh"; cat > "$fx/r11gh/gh" <<'EOF2'
#!/usr/bin/env bash
inc=0; for a in "$@"; do [[ $a == --include ]] && inc=1; done
if [[ " $* " == *" repos/o/r/pulls/5 "* ]]; then
  (( inc )) && printf 'HTTP/2.0 429 Too Many Requests\r\nRetry-After: %s\r\n\r\n' "$R11_RA"
  printf '{"message":"rate limit"}'; echo "gh: rate limit (HTTP 429)" >&2; exit 1
fi
(( inc )) && printf 'HTTP/2.0 200 OK\r\nContent-Type: application/json\r\n\r\n'
printf '{"n":6}\n'
EOF2
chmod +x "$fx/r11gh/gh"
r11cool() {  # <Retry-After> [<gh args>]: the cooldown a refused GET starts, less now
  local d=$fx/r11budget ra=$1; shift; rm -rf "$d"
  (source "$here/tools/batch_lib.sh"; PATH="$fx/r11gh:$PATH"; gh_budget_install "$d" && R11_RA=$ra gh api "$@" repos/o/r/pulls/5 > /dev/null 2>&1
   echo $(( $(cat "$d/cooldown" 2>/dev/null || echo 0) - $(date +%s) )))
}
c=$(r11cool 5000); (( c >= 4995 && c <= 5000 )) || fail "r11 z: a GET without --include: cooldown $c s, not Retry-After's 5000"
c=$(r11cool 0 --include); (( c >= 295 && c <= 300 )) || fail "r11 z: Retry-After: 0 gave a cooldown of $c s"
c=$(r11cool "$(LC_ALL=C date -u -d "@$(( $(date +%s) + 4000 ))" '+%a, %d %b %Y %H:%M:%S GMT')"); (( c >= 3990 && c <= 4000 )) || fail "r11 z: an HTTP-date: $c s"
out=$(source "$here/tools/batch_lib.sh"; PATH="$fx/r11gh:$PATH"; rm -rf "$fx/r11budget"; gh_budget_install "$fx/r11budget" && gh api repos/o/r/pulls/6)
[[ $out == '{"n":6}' ]] || fail "r11 z: the headers the counter asked for reached the caller: $out"
# (18aa) r12 (Codex 1): the kept state's cache key is v2, restored and saved alike: no r10 (v1) state is ever restored
# (r10 kept joins in <state>/pending that r11 no longer reads; r11 restored v1)
yml=$here/.github/workflows/batch-pr.yml
[[ $(grep -c 'oma-batch-notify-v2-' "$yml") == 3 ]] && ! grep -q 'oma-batch-notify-v1' "$yml" ||
  fail "r12 aa: the notify cache key: $(grep -n 'oma-batch-notify-' "$yml")"
# (18ab) r12 (Codex 2): BATCH_NOTIFY_SINCE bounds the reports owed by landings from before r8 only: set later than
# NOTIFY_SINCE_DEFAULT, a catch-up still reads back to that date and finds a landing with an Unlanded: line below the
# tip (r11 ended the catch-up at the variable's date: #130 was never read)
setup; mk_landing 130 2 1; c130=$LC; h130=$LH; mk_landing 131 2 1
ns=$fx/notify-ab; rm -rf "$ns"; gh8_reset
for s in 1 2 3; do BATCH_NOTIFY_SINCE=$(( $(date +%s) + 3 * 86400 )) BATCH_NOTIFY_DEPTH=1 BATCH_NOTIFY_STATE=$ns sweep8; done
posted 130 "$h130" "$c130" | grep -q '^complete ' || fail "r12 ab: the floor capped an Unlanded: line: $(cat "$ns/backfill" 2>/dev/null) $(tail -3 "$fx/err.sweep")"
# (18ac) r12 (Codex 3): a checkpoint far behind main (a stale cache) lists at most BATCH_NOTIFY_DEPTH + 1 commits, and
# the landing at main's tip is reported first; the gap is read back to the old checkpoint, never past it (#134, before
# it and confirmed, is not read again). r11 listed the whole gap (log --reverse cp..tip) every sweep, and read it
# oldest first: #132 first, #133 after the gap.
setup; mk_landing 134 2 1; ns=$fx/notify-ac; rm -rf "$ns"; gh8_reset; BATCH_NOTIFY_STATE=$ns sweep8
posted 134 "$LH" "$LC" | grep -q '^complete ' || fail "r12 ac: setup"
cp0=$(cat "$ns/checkpoint"); mk_landing 132 2 1; c132=$LC; h132=$LH
w=$fx/mk.ac; rm -rf "$w"; git clone -q "file://$fx/origin.git" "$w"; x=$(git -C "$w" rev-parse HEAD); t=$(git -C "$w" rev-parse "HEAD^{tree}")
for (( i = 0; i < 120; i++ )); do x=$(git -C "$w" commit-tree "$t" -p "$x" -m "another pull request $i"); done
git -C "$w" push -q origin "$x:refs/heads/main"; mk_landing 133 2 1; c133=$LC; h133=$LH
mkdir -p "$fx/r12count"; cat > "$fx/r12count/git" <<EOF2
#!/usr/bin/env bash
case " \$* " in
  *" --since="*) ;;
  *" rev-list "*"--first-parent"*|*" log "*"--first-parent"*)
    o=\$("$realgit" "\$@"); rc=\$?; [[ -z \$o ]] || printf '%s\n' "\$o"; echo "\$(grep -c . <<< "\$o") \$*" >> "$fx/r12lines"; exit \$rc ;;
esac
exec "$realgit" "\$@"
EOF2
chmod +x "$fx/r12count/git"; rm -f "$fx/r12lines"; : > "$fx/gh.calls"; : > "$fx/gh.comments"
PATH="$fx/r12count:$PATH" BATCH_NOTIFY_DEPTH=50 BATCH_NOTIFY_MAX=1 BATCH_NOTIFY_STATE=$ns sweep8
most=$(sort -n "$fx/r12lines" 2>/dev/null | tail -1 | cut -d' ' -f1)
posted 133 "$h133" "$c133" | grep -q '^complete ' && ! grep -q 'issues/132/' "$fx/gh.calls" && (( ${most:-999} <= 51 )) &&
  [[ $(cat "$ns/checkpoint") == "$c133" && $(cut -d' ' -f2 "$ns/backfill") == "$cp0" ]] ||
  fail "r12 ac: the tip first, DEPTH + 1 listed: posted $(jq -r .pr "$fx/gh.comments" | sort -u | tr '\n' ' '), most $most lines, $(cat "$ns/checkpoint" "$ns/backfill" 2>/dev/null) $(tail -3 "$fx/err.sweep")"
for s in 1 2 3 4; do PATH="$fx/r12count:$PATH" BATCH_NOTIFY_DEPTH=50 BATCH_NOTIFY_MAX=1 BATCH_NOTIFY_STATE=$ns sweep8; done
most=$(sort -n "$fx/r12lines" | tail -1 | cut -d' ' -f1)
posted 132 "$h132" "$c132" | grep -q '^complete ' && [[ ! -e $ns/backfill && ! -s $ns/unresolved ]] && ! grep -q 'issues/134/' "$fx/gh.calls" && (( most <= 51 )) ||
  fail "r12 ac: the gap's catch-up: $(cat "$ns/backfill" 2>/dev/null) $(cat "$ns/unresolved") most $most $(grep -c 'issues/134/' "$fx/gh.calls")"
# (18ad) r12 (Codex 4): the sweep ends by its deadline. A report's reconstruction (notify_report) ends by the report
# sweep's (here its head's diff hangs: r11 waited for it, 120 s); with the deadline spent after the fetch, no git read of
# the credit part is started (r11 started its listings of main's week anyway)
setup; mk_landing 135 2 1; mkdir -p "$fx/r12hang"
printf '#!/usr/bin/env bash\n[[ " $* " == *" diff --name-only --no-renames -z "* ]] && exec /bin/sleep 120\nexec "%s" "$@"\n' "$realgit" > "$fx/r12hang/git"
chmod +x "$fx/r12hang/git"; gh8_reset; t0=$(date +%s)
PATH="$fx/r12hang:$PATH" BATCH_NOTIFY_SECONDS=12 sweep8 || true
(( $(date +%s) - t0 < 60 )) || fail "r12 ad: notify_report outlived the report sweep's deadline: $(( $(date +%s) - t0 )) s"
printf '#!/usr/bin/env bash\necho "$*" >> "%s/r12git"\n[[ " $* " == *" fetch "*"refs/heads/main:refs/batch/main"* ]] && /bin/sleep 9\nexec "%s" "$@"\n' "$fx" "$realgit" > "$fx/r12hang/git"
rm -f "$fx/r12git"; gh8_reset; t0=$(date +%s)
PATH="$fx/r12hang:$PATH" SWEEP_DEADLINE=$(( t0 + 18 )) sweep8 || true
! grep -qE -- '--since=| ls-remote ' "$fx/r12git" || fail "r12 ad: git started past the sweep's deadline: $(grep -E -- '--since=| ls-remote ' "$fx/r12git" | cut -c1-80)"
rc=0; lib capped $(( $(date +%s) + 4 )) 60 touch "$fx/r12ran" || rc=$?
[[ $rc == 124 && ! -e $fx/r12ran ]] || fail "r12 ad: capped started a command with under 5 s left: rc $rc"
# (18ae) r12 (Codex 5): the counter cuts EVERY leading header block (a 100 Continue's, a redirect's) and reads the
# Retry-After of the last one, trimmed; it adds --include right after `api`; and a cooldown is never shortened by a
# call answered later (r11: the first block only, untrimmed, --include last, and the last write won)
mkdir -p "$fx/r12gh"; cat > "$fx/r12gh/gh" <<'EOF2'
#!/usr/bin/env bash
echo "$2" > "${R12_ARGS:-/dev/null}"
[[ -z ${R12_SLEEP:-} ]] || /bin/sleep "$R12_SLEEP"
inc=0; for a in "$@"; do [[ $a == --include ]] && inc=1; done
(( inc )) && [[ -n ${R12_PRE:-} ]] && printf "$R12_PRE"
(( inc )) && [[ -n ${R13_TRUNC:-} ]] && { printf 'HTTP/2.0 200 OK\r\nContent-Type: application/json\r\n'; exit 0; }
if [[ " $* " == *" repos/o/r/pulls/5 "* ]]; then
  (( inc )) && printf 'HTTP/2.0 429 Too Many Requests\r\n%s\r\n' "$R12_RA"
  printf '{"message":"rate limit"}'; echo "gh: rate limit (HTTP 429)" >&2; exit 1
fi
(( inc )) && printf 'HTTP/2.0 200 OK\r\nContent-Type: application/json\r\n\r\n'
printf '%s\n' "${R12_BODY:-{\"n\":6\}}"
EOF2
chmod +x "$fx/r12gh/gh"
r12gh() { (source "$here/tools/batch_lib.sh"; PATH="$fx/r12gh:$PATH"; rm -rf "$fx/r12budget"; gh_budget_install "$fx/r12budget" && gh api "$@"); }
r12cool() { echo $(( $(cat "$fx/r12budget/cooldown" 2>/dev/null || echo 0) - $(date +%s) )); }
cont='HTTP/1.1 100 Continue\r\n\r\n'
out=$(R12_PRE=$cont r12gh repos/o/r/pulls/6); [[ $out == '{"n":6}' ]] || fail "r12 ae: a 100 Continue block reached the caller: $out"
out=$(R12_PRE='HTTP/1.1 301 Moved Permanently\r\nLocation: x\r\n\r\n' r12gh repos/o/r/pulls/6); [[ $out == '{"n":6}' ]] || fail "r12 ae: a redirect's block reached the caller: $out"
out=$(R12_BODY='HTTP/1.1 is a body here' r12gh repos/o/r/pulls/6); [[ $out == 'HTTP/1.1 is a body here' ]] || fail "r12 ae: a body cut: $out"
R12_PRE=$cont R12_RA=$'Retry-After: 5000\r\n' r12gh repos/o/r/pulls/5 > /dev/null 2>&1 || true
c=$(r12cool); (( c >= 4995 && c <= 5000 )) || fail "r12 ae: the last block's Retry-After: cooldown $c s"
R12_RA=$'Retry-After: 5000 \t\r\n' r12gh repos/o/r/pulls/5 > /dev/null 2>&1 || true
c=$(r12cool); (( c >= 4995 && c <= 5000 )) || fail "r12 ae: Retry-After with trailing white space: cooldown $c s"
R12_ARGS=$fx/r12args r12gh repos/o/r/pulls/6 -f x=1 > /dev/null; [[ $(cat "$fx/r12args") == --include ]] || fail "r12 ae: --include not right after api: $(cat "$fx/r12args")"
( source "$here/tools/batch_lib.sh"; PATH="$fx/r12gh:$PATH"; rm -rf "$fx/r12budget"; gh_budget_install "$fx/r12budget"
  R12_SLEEP=3 R12_RA="" gh api repos/o/r/pulls/5 > /dev/null 2>&1 & /bin/sleep 1
  R12_RA=$'Retry-After: 5000\r\n' gh api repos/o/r/pulls/5 > /dev/null 2>&1; wait ) || true
c=$(r12cool); (( c >= 4990 && c <= 5000 )) || fail "r12 ae: a later answer shortened the cooldown: $c s"
# (18af) r12 (Codex 6): a [land] commit without an Unlanded: line is joined with its seal wherever a chunk ends: here a
# commit lands between S and its seal (live, BATCH_NOTIFY_DEPTH=1, a sweep after each push); and a catch-up whose
# chunk ends in a chain of more than SEAL_CHAIN_MAX seals (the seal that names #96's head is the newest). r11 lost both.
bot=(env GIT_AUTHOR_NAME="github-actions[bot]" GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com"
     GIT_COMMITTER_NAME="github-actions[bot]" GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com")
r12_land() {  # <pr>: a head of <pr> (two files) and a bot [land] commit S on main's tip landing its first; sets RH, RS
  local pr=$1 w=$fx/mk.$1 base bx
  rm -rf "$w"; git clone -q "file://$fx/origin.git" "$w"; base=$(git -C "$w" rev-parse HEAD)
  git -C "$w" checkout -q -b "h$pr"; mkdir -p "$w/proofs"; echo x > "$w/proofs/X$pr.lean"; echo y > "$w/proofs/Y$pr.lean"
  git -C "$w" add -A; git -C "$w" commit -qm "head $pr"; RH=$(git -C "$w" rev-parse HEAD); git -C "$w" push -q origin "HEAD:refs/pull/$pr/head"
  git -C "$w" checkout -q "$base"; git -C "$w" checkout -q "$RH" -- "proofs/X$pr.lean"; bx=$(git -C "$w" rev-parse "$RH:proofs/X$pr.lean")
  RS=$("${bot[@]}" git -C "$w" commit-tree "$(git -C "$w" write-tree)" -p "$base" -m "$(printf '[land] 1 files (rows 1..1)\n\nFile: 1 proofs/X%s.lean %s @Alice pr#%s\n' "$pr" "$bx" "$pr")")
  git -C "$w" push -q origin "$RS:refs/heads/main"; git --git-dir="$fx/origin.git" update-ref "refs/tags/batch-credit/paid/$pr@$RS" "$RS"
}
setup; ns=$fx/notify-af; rm -rf "$ns"; gh8_reset; BATCH_NOTIFY_STATE=$ns sweep8
r12_land 97; h97=$RH; s97=$RS; BATCH_NOTIFY_SINCE=1 BATCH_NOTIFY_DEPTH=1 BATCH_NOTIFY_STATE=$ns sweep8
w=$fx/mk.97; x=$(git -C "$w" commit-tree "$s97^{tree}" -p "$s97" -m "another pull request"); git -C "$w" push -q origin "$x:refs/heads/main"
BATCH_NOTIFY_SINCE=1 BATCH_NOTIFY_DEPTH=1 BATCH_NOTIFY_STATE=$ns sweep8
x=$("${bot[@]}" git -C "$w" commit-tree "$s97^{tree}" -p "$x" -p "$h97" -m "$(printf '[seal] 1 pull requests landed in %s\n\nSealed: #97 %s\n' "$s97" "$h97")")
git -C "$w" push -q origin "$x:refs/heads/main"; BATCH_NOTIFY_SINCE=1 BATCH_NOTIFY_DEPTH=1 BATCH_NOTIFY_STATE=$ns sweep8
[[ $(cat "$ns/checkpoint") == "$x" ]] && posted 97 "$h97" "$s97" | grep -q '^complete ' ||
  fail "r12 af: a commit between S and its seal: $(cat "$ns/checkpoint") $(cat "$ns/unresolved") $(tail -3 "$fx/err.sweep")"
setup; r12_land 96; h96=$RH; s96=$RS; w=$fx/mk.96; x=$s96
for (( i = 0; i < 300; i++ )); do x=$("${bot[@]}" git -C "$w" commit-tree "$s96^{tree}" -p "$x" -p "$h96" -m "[seal] 1 pull requests landed in $s96"); done
x=$("${bot[@]}" git -C "$w" commit-tree "$s96^{tree}" -p "$x" -p "$h96" -m "$(printf '[seal] 1 pull requests landed in %s\n\nSealed: #96 %s\n' "$s96" "$h96")")
git -C "$w" push -q origin "$x:refs/heads/main"
ns=$fx/notify-af2; rm -rf "$ns"; gh8_reset
for s in 1 2 3; do BATCH_NOTIFY_SINCE=1 BATCH_NOTIFY_DEPTH=1 BATCH_NOTIFY_STATE=$ns sweep8; done
posted 96 "$h96" "$s96" | grep -q '^complete ' || fail "r12 af: over SEAL_CHAIN_MAX seals in a catch-up: $(cat "$ns/backfill" "$ns/unresolved" 2>/dev/null) $(tail -3 "$fx/err.sweep")"
# (18ag) r13 (Codex r12 P2-1): the catch-up of a live gap (a checkpoint over DEPTH commits behind main) ends at its
# stop, the old checkpoint, never at the floor: here the first chunk's last commit is backdated (2023), and #141, a
# landing with an Unlanded: line below it (now: newer than the floor), is still read and reported. r12 ended the
# catch-up at that commit (0 found, the checkpoint at the tip, the backfill dropped): #141 was never read.
setup; mk_landing 140 2 1; ns=$fx/notify-ag; rm -rf "$ns"; gh8_reset; BATCH_NOTIFY_STATE=$ns sweep8
posted 140 "$LH" "$LC" | grep -q '^complete ' || fail "r13 ag: setup"
mk_landing 141 2 1; c141=$LC; h141=$LH
w=$fx/mk.ag; rm -rf "$w"; git clone -q "file://$fx/origin.git" "$w"; x=$(git -C "$w" rev-parse HEAD); t=$(git -C "$w" rev-parse "HEAD^{tree}")
x=$(git -C "$w" commit-tree "$t" -p "$x" -m "another pull request 1")
x=$(GIT_COMMITTER_DATE="@1700000000 +0000" git -C "$w" commit-tree "$t" -p "$x" -m "a backdated commit")
for i in 2 3; do x=$(git -C "$w" commit-tree "$t" -p "$x" -m "another pull request $i"); done
git -C "$w" push -q origin "$x:refs/heads/main"
for s in 1 2 3; do BATCH_NOTIFY_DEPTH=3 BATCH_NOTIFY_STATE=$ns sweep8; done
posted 141 "$h141" "$c141" | grep -q '^complete ' && [[ $(cat "$ns/checkpoint") == "$x" && ! -e $ns/backfill && ! -s $ns/unresolved ]] ||
  fail "r13 ag: a backdated commit ended a live gap's catch-up before its stop: $(cat "$ns/checkpoint" "$ns/backfill" "$ns/unresolved" 2>/dev/null) $(tail -3 "$fx/err.sweep")"
# (18ah) r13 (Codex r12 P2-2): the parent's publisher-history reads (publisher_landings_load: the window's commit
# messages) end by the sweep's deadline too; one cut short is unknown (settled by the next sweep), never "a lane's
# own". Here that read hangs for 120 s: r12 waited for it.
setup; mk_landing 142 2 1; mkdir -p "$fx/r13hang"
printf '#!/usr/bin/env bash\n[[ " $* " == *" log --no-walk=unsorted --format=%%x01%%H%%n%%B "* ]] && exec /bin/sleep 120\nexec "%s" "$@"\n' "$realgit" > "$fx/r13hang/git"
chmod +x "$fx/r13hang/git"; gh8_reset; t0=$(date +%s)
PATH="$fx/r13hang:$PATH" SWEEP_DEADLINE=$(( t0 + 30 )) sweep8 || true
took=$(( $(date +%s) - t0 ))
(( took < 60 )) && grep -q "whose landings some of the window's batches are could not be read" "$fx/err.sweep" ||
  fail "r13 ah: the publisher-history reads outlived the sweep's deadline: $took s $(tail -3 "$fx/err.sweep")"
# (r13, r12 review P3: a header block cut short, no blank line and no body, never reaches the caller)
out=$(R13_TRUNC=1 r12gh repos/o/r/pulls/6); [[ -z $out ]] || fail "r13: a truncated header block reached the caller: $out"
# (18ai) r14 (Codex/Neon r13 P2-1): a second large live gap, folded into the catch-up of the first, keeps that
# catch-up's stop (the older one), never the floor. Sweep 1 (DEPTH=3) leaves 2 commits of the first gap behind its
# stop, #144 (an Unlanded: line, dated now) among them; 4 more commits arrive, the first chunk's last one backdated
# (2023). r13 folded the gap with no stop and ended it at that commit (the floor): #144 was never read.
ag_commits() {  # <n> <backdated index or 0>: n commits on origin's main, the <index>th (from 1, oldest first) backdated
  local w=$fx/mk.ai i
  rm -rf "$w"; git clone -q "file://$fx/origin.git" "$w"; x=$(git -C "$w" rev-parse HEAD); t=$(git -C "$w" rev-parse "HEAD^{tree}")
  for (( i = 1; i <= $1; i++ )); do
    if (( i == $2 )); then x=$(GIT_COMMITTER_DATE="@1700000000 +0000" git -C "$w" commit-tree "$t" -p "$x" -m "a backdated commit")
    else x=$(git -C "$w" commit-tree "$t" -p "$x" -m "another pull request $i"); fi
  done
  git -C "$w" push -q origin "$x:refs/heads/main"; rm -rf "$w"
}
setup; mk_landing 143 2 1; ns=$fx/notify-ai; rm -rf "$ns"; gh8_reset; BATCH_NOTIFY_STATE=$ns sweep8
posted 143 "$LH" "$LC" | grep -q '^complete ' || fail "r14 ai: setup"
cp0=$(cat "$ns/checkpoint"); mk_landing 144 2 1; c144=$LC; h144=$LH; ag_commits 4 0
BATCH_NOTIFY_DEPTH=3 BATCH_NOTIFY_STATE=$ns sweep8
[[ $(cut -d' ' -f2 "$ns/backfill" 2>/dev/null) == "$cp0" ]] && ! grep -q 'issues/144/' "$fx/gh.calls" ||
  fail "r14 ai: the first gap's first sweep: $(cat "$ns/checkpoint" "$ns/backfill" 2>/dev/null) $(tail -3 "$fx/err.sweep")"
ag_commits 4 2
for s in 1 2 3 4 5; do BATCH_NOTIFY_DEPTH=3 BATCH_NOTIFY_STATE=$ns sweep8; done
posted 144 "$h144" "$c144" | grep -q '^complete ' && [[ $(cat "$ns/checkpoint") == "$x" && ! -e $ns/backfill && ! -s $ns/unresolved ]] ||
  fail "r14 ai: a gap folded into a running catch-up dropped its stop: $(cat "$ns/checkpoint" "$ns/backfill" "$ns/unresolved" 2>/dev/null) $(tail -3 "$fx/err.sweep")"
# (18aj) r14 (Codex/Neon r13 P2-1): an empty-cache recovery (no checkpoint) ends at main's first commit, never at the
# floor: #145 (an Unlanded: line, dated now) is below a commit backdated to 2023 that ends the first chunk (DEPTH=3).
# r13 ended the catch-up there: #145 was never read.
setup; mk_landing 145 2 1; c145=$LC; h145=$LH; ag_commits 3 1
ns=$fx/notify-aj; rm -rf "$ns"; gh8_reset; : > "$fx/err.aj"
for s in 1 2 3 4 5 6; do BATCH_NOTIFY_DEPTH=3 BATCH_NOTIFY_STATE=$ns sweep8; cat "$fx/err.sweep" >> "$fx/err.aj"; done
posted 145 "$h145" "$c145" | grep -q '^complete ' && [[ $(cat "$ns/checkpoint") == "$x" && ! -e $ns/backfill && ! -s $ns/unresolved ]] &&
  grep -q "back to main's first commit" "$fx/err.aj" && grep -q "the report sweep's catch-up is done" "$fx/err.aj" ||
  fail "r14 aj: an empty-cache recovery ended at a backdated commit: $(cat "$ns/checkpoint" "$ns/backfill" "$ns/unresolved" 2>/dev/null) $(tail -3 "$fx/err.sweep")"
# (18f) a push whose answer is lost (B4): the 10th attempt lands but GitHub's answer and the next read of main's tip are
# lost, and GitHub shows the pull request merged; the 11th looks for its own push before the head (r6: head_still_checked
# first, which took the merged pull request for a closed one: "changed while it was checked"). And the 20th, the last:
# found after the loop.
for at in 10 20; do
  mkdir -p "$fx/r7lost"; cat > "$fx/r7lost/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" push "*":refs/heads/main "* ]]; then
  n=\$(( \$(cat "$fx/lost.n" 2>/dev/null || echo 0) + 1 )); echo \$n > "$fx/lost.n"
  if (( n < $at )); then echo ' ! [rejected]        main -> main (fetch first)' >&2; exit 1; fi
  if (( n == $at )); then "$realgit" "\$@" > /dev/null 2>&1
    jq '.state = "closed"' "$fx/pr.json" > "$fx/pr.n" && mv "$fx/pr.n" "$fx/pr.json"; echo 'fatal: the remote end hung up unexpectedly' >&2; exit 128; fi
fi
[[ " \$* " == *" ls-remote --refs --heads "* ]] && exit 1
exec "$realgit" "\$@"
EOF
  chmod +x "$fx/r7lost/git"; rm -f "$fx/lost.n"
  setup; rc=0; PATH="$fx/r7lost:$fx/r7bin:$PATH" run || rc=$?
  tip=$(git --git-dir="$fx/origin.git" rev-parse main)
  (( rc == 0 )) && [[ $(git --git-dir="$fx/origin.git" rev-parse "$tip^2") == "$head" ]] && grep -qF "3 merged in $tip" <<< "$(jq -r .body "$fx/comment.json")" &&
    [[ ! -e $fx/closed ]] && jq -r .body "$fx/comment.json" | grep -qF "<!-- batch-landed $head $tip " ||
    fail "r7 f ($at): rc $rc: $(jq -r .body "$fx/comment.json" | head -2) $(tail -3 "$fx/err")"
done
# (18g) the head's inventory cut short (B6): nothing checked, landed, recorded or reported
mkdir -p "$fx/r7inv"; cat > "$fx/r7inv/git" <<EOF
#!/usr/bin/env bash
[[ " \$* " == *" diff --name-status --no-renames -z "* ]] && { "$realgit" "\$@" | head -c 20; exit 141; }
exec "$realgit" "\$@"
EOF
chmod +x "$fx/r7inv/git"
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main); rc=0; PATH="$fx/r7inv:$PATH" run || rc=$?
(( rc != 0 )) && [[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/comment.json && -z $(notifyrefs) ]] &&
  grep -q "list of the pull request's files could not be read whole" "$fx/err" || fail "r7 g: rc $rc $(tail -3 "$fx/err")"
# (18h) a resume with no landing record (B7): said where the owner sees it, not swallowed
setup; rc=0; WS="$fx/ws" BC="$fx/bc" BATCH_DEFER=1 bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err" || rc=$?
(( rc == 10 )) || fail "r7 h: deferred: rc $rc $(tail -3 "$fx/err")"
rc=0; WS="$fx/ws" BC="$fx/bc" BATCH_RESUME=1 bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err" || rc=$?
(( rc != 0 )) && grep -q '::warning::#7: no landing record to resume from' "$fx/err" || fail "r7 h: rc $rc $(tail -3 "$fx/err")"

echo "batch pull requests: all checks passed"
