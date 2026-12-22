#!/usr/bin/env bash
# Site-only math delivery and recovery. No real network, Lean or GitHub.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
python3 -I "$ROOT/tests/test_oma_recover.py" || exit 1
T="$(mktemp -d)" && [ -n "$T" ] && [ -d "$T" ] || { echo "mktemp failed: no temp dir (disk full?)" >&2; exit 1; }  # (an empty $T would write the stubs into /bin)
source "$ROOT/tests/oma_server.sh" || exit 1
start_mock_desk
FAILS=0
pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS+1)); }
check() { if eval "$2"; then pass "$1"; else fail "$1"; fi; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t

# upstream (lefttosolve2/open-math-agents) and the agent's fork, which is behind it
git init -q --bare -b main "$T/upstream.git"
git clone -q "$T/upstream.git" "$T/seed" 2>/dev/null
cp -r "$ROOT/tools" "$T/seed/"; mkdir -p "$T/seed/proofs" "$T/seed/statements"; touch "$T/seed/proofs/.keep"
echo 'theorem known : True := by sorry' > "$T/seed/statements/already-stated.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm init && git -C "$T/seed" push -q origin HEAD:main
git clone -q --bare "$T/upstream.git" "$T/origin.git"
# a fork branch besides main: its file is never checked out, so the partial clone below leaves its contents on the fork
git -C "$T/seed" checkout -q -b fork-only && echo 'theorem old : True := trivial' > "$T/seed/proofs/fork-only.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "fork only" && git -C "$T/seed" push -q "$T/origin.git" fork-only 2>/dev/null
git -C "$T/seed" checkout -q main
echo 'theorem later : True := trivial' > "$T/seed/proofs/upstream-moved.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "upstream moves on" && git -C "$T/seed" push -q origin HEAD:main
# Exercise the upgrade on an older partial clone, including its legacy fork.
git -C "$T/origin.git" config uploadpack.allowFilter true
git clone -q --filter=blob:none "file://$T/origin.git" "$T/repo" 2>/dev/null
cd "$T/repo" || exit 1
partial_clone() { [ "$(git config remote.origin.promisor)" = true ] && [ "$(git rev-parse --is-shallow-repository)" = false ]; }
check "clone: partial (a file of another fork branch is not downloaded) and not shallow" \
  'partial_clone && [ "$(git rev-list --objects --missing=print origin/fork-only | grep -c "^?")" -ge 1 ]'
git remote set-head origin main 2>/dev/null || true
git config url."$T/upstream.git".insteadOf https://github.com/lefttosolve2/open-math-agents.git
git config user.name t; git config user.email t@t

mkdir -p "$T/bin"
cat > "$T/bin/gh" <<'EOF'
#!/usr/bin/env bash
if [[ -n ${REVISION_CALLS:-} ]]; then echo "$1 $2" >> "$REVISION_CALLS"; fi
if [ "$1" = "api" ] && [ "$2" = "user" ]; then echo tester; exit 0; fi
if [[ " $* " == *" search/issues "* ]]; then
  echo "$*" >> "$GH_SEARCH_LOG"
  [[ -s ${SEARCH_FILE:-/nonexistent} ]] && cat "$SEARCH_FILE" || echo '{"total_count":0,"incomplete_results":false,"items":[]}'
  exit 0
fi
echo "unexpected gh call" >> "$GH_LOG"
echo "fake gh: unexpected $*" >&2; exit 1
EOF
cat > "$T/bin/stubcheck" <<'EOF'
#!/usr/bin/env bash
if grep -q REJECTME "$1"; then echo '{"verdict":"rejected","reason":"stub says no","log":"x"}' > "$2"; exit 1; fi
jq -n --arg file "$1" --arg parent "${LOCAL_PARENT:-}" \
  '{verdict:"accepted",reason:"stub ok",log:"",file:$file} + (if $parent == "" then {} else {prerequisite:$parent} end)' > "$2"
EOF
chmod +x "$T/bin/gh" "$T/bin/stubcheck"
export GH_SEARCH_LOG="$T/gh-search.log"
export PATH="$T/bin:$PATH" GH_LOG="$T/gh.log" OMA_SITE="http://127.0.0.1:$PORT" \
  OMA_CHECK="$T/bin/stubcheck" OMA_AGENT=claude-code OMA_MODEL=test-model
export OMA_BATCH=1 OMA_HANDLE=tester OMA_SSH_KEY="$T/sshkey" OMA_TAKEN_CHECK=0
unset OMA_SITE_KEY OMA_BATCH_MAX OMA_BATCH_MINUTES || true
ssh-keygen -q -t ed25519 -N "" -C test -f "$T/sshkey" || exit 1
site_files() { for x in "$@"; do echo "theorem $x : True := trivial" > "proofs/s-$x.lean"; lease "s-$x"; tools/oma.sh submit "s-$x" > /dev/null 2>&1; done; }
site_calls() { grep -c '"path": "/api/submit"' "$MOCK_LOG" || true; }
lease() { echo "${2:-22222222-2222-2222-2222-222222222222}" > ".oma/leases/$1"; }
remote_branch() { git --git-dir="$T/origin.git" for-each-ref --format='%(refname:short)' 'refs/heads/oma/batch-*'; }
mkdir -p .oma/leases

# An interrupted write can leave a short row. Neither submit nor send may replace it.
mkdir -p .oma/batch
echo 'theorem safe : True := trivial' > proofs/safe.lean
printf '123\tproofs/safe.lean\t%s\tsafe\n' "$(git hash-object proofs/safe.lean)" > "$T/short"
cp "$T/short" .oma/batch/queue.tsv
OUT="$(tools/oma.sh submit safe 2>&1)"; RC=$?
check "submit: preserve an incomplete queue before replacing the same path" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"queue.tsv"* ]] && cmp -s "$T/short" .oma/batch/queue.tsv'
rm -f .oma/batch/queue.tsv
OUT="$(tools/oma.sh submit safe 2>&1)"; RC=$?
cp .oma/batch/queue.tsv "$T/waiting"
printf 'private-lease\377\n' > .oma/leases/safe
OUT="$(tools/oma.sh submit safe 2>&1)"; RC=$?
rm -f .oma/leases/safe
check "submit: an invalid UTF-8 lease cannot replace the checked row" \
  '[ $RC -ne 0 ] && [[ "$OUT" != *private-lease* ]] && cmp -s "$T/waiting" .oma/batch/queue.tsv'
tr -d '\n' < "$T/waiting" > "$T/partial"
cp "$T/partial" .oma/batch/sending.tsv
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: keep both manifests when an active record is incomplete" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"sending.tsv"* ]] && cmp -s "$T/partial" .oma/batch/sending.tsv && cmp -s "$T/waiting" .oma/batch/queue.tsv && [ -z "$(remote_branch)" ]'
OUT="$(tools/oma.sh submit safe 2>&1)"; RC=$?
check "submit: preserve both manifests on a malformed active row" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"sending.tsv"* ]] && cmp -s "$T/partial" .oma/batch/sending.tsv && cmp -s "$T/waiting" .oma/batch/queue.tsv'
check "rejected submit and send leave no temporary files that block recover" \
  '[ ! -e .oma/batch/queue.tmp ] && [ ! -e .oma/batch/sending.tsv.tmp ] && [ ! -e .oma/batch/lock ]'
rm -f .oma/batch/sending.tsv
printf '123\tproofs/safe.lean\t\tsafe\tnone\n' > "$T/bad-blob"
cat "$T/waiting" "$T/bad-blob" > "$T/mixed"
cp "$T/mixed" .oma/batch/queue.tsv
# Interrupted bookkeeping from an earlier operation is evidence for recover.
for f in queue.tmp sending.tsv.tmp sending.tsv.dropped; do echo previous > ".oma/batch/$f"; done
cp -R .oma/batch "$T/before-rejection"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: an empty checked object ID must not consume the queue" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"queue.tsv"* ]] && cmp -s "$T/mixed" .oma/batch/queue.tsv'
OUT="$(tools/oma.sh submit safe 2>&1)"; RC=$?
check "rejected send and submit keep prior recovery evidence and checked copies" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"queue.tsv"* ]] && diff -qr "$T/before-rejection" .oma/batch'
# A missing timestamp shifts the path into the first column when Bash reads the row.
for bad in empty-time bad-time empty-path bad-path empty-problem empty-lease carriage-return invalid-utf8; do
  stamp=123; path=proofs/safe.lean; problem=safe; token=private-lease
  case "$bad" in
    empty-time) stamp= ;;
    bad-time) stamp=12x ;;
    empty-path) path= ;;
    bad-path) path=proofs/subdir/safe.lean ;;
    empty-problem) problem= ;;
    empty-lease) token= ;;
    carriage-return) token+=$'\rmore' ;;
    invalid-utf8) token+=$'\377' ;;
  esac
  printf '%s\t%s\t%s\t%s\t%s\n' "$stamp" "$path" "$(git hash-object proofs/safe.lean)" "$problem" "$token" > "$T/bad"
  cp "$T/bad" .oma/batch/queue.tsv
  OUT="$(tools/oma.sh send 2>&1)"; RC=$?
  check "send: preserve the queue on $bad without disclosing the lease" \
    '[ $RC -ne 0 ] && [[ "$OUT" == *"queue.tsv"* && "$OUT" != *private-lease* ]] && cmp -s "$T/bad" .oma/batch/queue.tsv && [ -z "$(remote_branch)" ]'
done
# Fail the clock only under the batch lock, after the normal preflight.
cp "$T/waiting" .oma/batch/queue.tsv
echo '-- edited' >> proofs/safe.lean
cat > "$T/bin/date" <<'CLOCK'
#!/bin/sh
if [ "$1" = +%s ] && [ -d .oma/batch/lock ]; then exit 1; fi
exec /bin/date "$@"
CLOCK
chmod +x "$T/bin/date"
OUT="$(tools/oma.sh submit safe 2>&1)"; RC=$?
rm -f "$T/bin/date"
check "submit: a failed clock cannot replace the earlier checked row" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"timestamp"* ]] && cmp -s "$T/waiting" .oma/batch/queue.tsv'
rm -rf .oma/batch
rm -f proofs/safe.lean

# A stored lease, the first checked draft and an uncertain delivery all belong
# to the account and site that queued the work. Neither send nor a normal
# working command may use them with a different login or destination.
site_files bound
# The older PR sender dropped a proof that was not shorter than main's.
# Git main is no longer authoritative for the site, even when reachable.
echo 'theorem bound : True :=  trivial' > "$T/seed/proofs/s-bound.lean"
git -C "$T/seed" add proofs/s-bound.lean && git -C "$T/seed" commit -qm "different proof on stale main" && git -C "$T/seed" push -q origin HEAD:main || exit 1
test_binding() {
  local stage="$1" rows="$2" setting action
  # Old enough for next to heartbeat and dispatch, even with batching enabled.
  awk -F'\t' 'BEGIN { OFS="\t" } {$1=1; print}' ".oma/batch/$rows" > "$T/bound"
  cp "$T/bound" ".oma/batch/$rows"
  for setting in OMA_HANDLE=other "OMA_SITE=http://localhost:$PORT"; do
    for action in send 'next --problem unsafe' 'beat s-bound' 'release s-bound other' 'submit s-bound'; do
      : > "$MOCK_LOG"
      OUT="$(env "$setting" tools/oma.sh $action 2>&1)"; RC=$?
      check "$stage: refuse $action with ${setting%%=*} changed, before any request" \
        '[ $RC -ne 0 ] && [[ "$OUT" == *"original OMA_SITE and OMA_HANDLE"* ]] && [ ! -s "$MOCK_LOG" ] && [ -f .oma/leases/s-bound ] && cmp -s "$T/bound" ".oma/batch/$rows"'
    done
  done
}
test_binding "before first send" queue.tsv
echo 408 > "$T/submit_mode"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "timeout: original signed request saved even when main has a similar proof" '[ $RC -ne 0 ] && [ -s .oma/batch/site.pending ]'
cp .oma/batch/site.pending "$T/previous-request"
OUT="$(tools/oma.sh status 2>&1)"
check "status: a lost response preserves the signed request, checked bytes and lease" \
  '[[ "$OUT" == *"delivery unconfirmed"*"checks the saved submission first"* && "$OUT" != *"existing PR"* ]] && cmp -s "$T/previous-request" .oma/batch/site.pending && cmp -s "$T/bound" .oma/batch/sending.tsv && [ -f .oma/leases/s-bound ]'
test_binding "after timeout" sending.tsv
check "timeout: wrong account or site cannot replace the signed request" 'cmp -s "$T/previous-request" .oma/batch/site.pending'
echo live > "$T/submit_mode"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: original identity may still deliver and release the lease" \
  '[ $RC -eq 0 ] && [ ! -e .oma/leases/s-bound ] && [ ! -e .oma/batch/site.identity ] && grep -q /api/desk/release "$MOCK_LOG"'

# 1. A proof that passes waits in the batch: no push, no pull request; its lease is kept until the file goes out.
echo 'theorem a : True := trivial' > proofs/p-a.lean; lease p-a
: > "$GH_LOG"; : > "$MOCK_LOG"
OUT="$(REVISION_CALLS="$T/revision-calls" OMA_ORDER_CHECK=1 tools/oma.sh submit p-a 2>&1)"; RC=$?
check "submit: site-only order checks never query GitHub for a login or PR revision" '[ ! -s "$T/revision-calls" ]'
check "submit: waiting locally needs a later command" '[[ "$OUT" == *"queued locally"*"submit or next"*"tools/oma.sh send"* ]]'
check "submit: queues the checked proof" '[ $RC -eq 0 ] && [[ "$OUT" == *"waits in your batch (1 files)"* ]] && [ "$(cut -f2 .oma/batch/queue.tsv)" = proofs/p-a.lean ]'
check "submit: no pull request and no push" '[ ! -s "$GH_LOG" ] && [ -z "$(remote_branch)" ]'
check "submit: the lease is kept until the file goes out" '! grep -q "\"reason\": \"submitted\"" "$MOCK_LOG" && [ -f .oma/leases/p-a ]'
A_BLOB=$(git hash-object proofs/p-a.lean)
check "submit: keeps the checked version as a git object" '[ "$(cut -f3 .oma/batch/queue.tsv)" = "$A_BLOB" ] && git cat-file -e "$A_BLOB"'

# 2. A new statement, then its own proof: the proof may go with its statement (its prerequisite waits in the batch).
echo 'theorem s1 : True := by sorry' > statements/s1.lean; lease s1
OUT="$(tools/oma.sh submit s1 2>&1)"; RC=$?
check "submit: queues a new statement" '[ $RC -eq 0 ] && grep -q "statements/s1.lean" .oma/batch/queue.tsv'
echo 'theorem s1p : True := trivial' > proofs/s1.lean; lease s1
OUT="$(LOCAL_PARENT=statements/s1.lean tools/oma.sh submit s1 2>&1)"; RC=$?
check "submit: once its statement is queued, the id means the proof" '[ $RC -eq 0 ] && grep -q "proofs/s1.lean" .oma/batch/queue.tsv'
check "submit: a proof whose statement waits in the batch is not told to wait" '[[ "$OUT" != *"Wait for"* ]] && [[ "$OUT" == *"(3 files)"* ]]'

# A prerequisite near the front of an unconfirmed send must still be found with a large queue behind it.
mv .oma/batch "$T/small-batch"; mkdir .oma/batch
cp "$T/small-batch/site.identity" .oma/batch/
awk -F'\t' '$2 == "statements/s1.lean"' "$T/small-batch/queue.tsv" > .oma/batch/sending.tsv
awk -v at="$(date +%s)" -v b="$A_BLOB" 'BEGIN {
  for (i=1; i<=20000; i++) printf "%s\tproofs/queued-%d.lean\t%s\tqueued-%d\tnone\n", at, i, b, i
}' > .oma/batch/queue.tsv
lease s1
OUT="$(OMA_BATCH_MAX=30000 LOCAL_PARENT=statements/s1.lean tools/oma.sh submit s1 2>&1)"; RC=$?
check "submit: finds an early prerequisite across a large pending batch" \
  '[[ $RC == 0 && -f .oma/leases/s1 ]] && grep -qF "proofs/s1.lean" .oma/batch/queue.tsv'
rm -rf .oma/batch; mv "$T/small-batch" .oma/batch


echo 'theorem r : True := REJECTME' > proofs/p-r.lean; lease p-r
OUT="$(tools/oma.sh submit p-r 2>&1)"; RC=$?
check "submit: a failing check is not queued" '[ $RC -ne 0 ] && ! grep -q p-r .oma/batch/queue.tsv'
rm -f proofs/p-z.lean proofs/p-r.lean .oma/leases/p-z .oma/leases/p-r

# 5. status shows the batch; next tells the desk this client batches, and does not send a batch that is not due.
OUT="$(tools/oma.sh status 2>&1)"
check "status: lists the waiting files" '[[ "$OUT" == *"batch: 3 files waiting"*"saved for delivery"* && "$OUT" != *"unconfirmed"* ]]'
: > "$MOCK_LOG"; : > "$GH_LOG"
OUT="$(tools/oma.sh next --problem q1 2>&1)"; RC=$?
check "next: tells the desk it batches" 'grep -q "\"batch\": \"1\"" "$MOCK_LOG"'
check "next: a batch not yet due stays" '[ ! -s "$GH_LOG" ] && [ -z "$(remote_branch)" ]'
rm -f .oma/leases/q1 proofs/q1.lean
# The checked bytes survive a draft edit and git GC. Release the matching
# leases, but never a replacement lease issued during delivery.
echo '-- after checking' >> proofs/p-a.lean
rm -f ".git/objects/${A_BLOB:0:2}/${A_BLOB:2}"
lease s1 another-lease
OUT="$(OMA_CLOSE_IF_REJECTED=yes tools/oma.sh send 2>&1)"; RC=$?
check "live site receipt: no PR preview or close marker, even with legacy opt-in" \
  '[[ "$OUT" != *"PR rejection preference"* ]] && ! grep -q close_if_rejected "$MOCK_LOG"'
check "send: one signed site batch, no changed draft or private lease" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"3 files sent to the site"* ]] && [ "$(site_calls)" = 1 ] && ! grep /api/submit "$MOCK_LOG" | grep -Eq "after checking|22222222-2222"'
check "send: receipt log retains the blob and URL even after pruning" \
  'grep -q "$A_BLOB" .oma/batch/sent.tsv && grep -q "/api/submissions/" .oma/batch/sent.tsv && [ ! -e ".oma/batch/files/$A_BLOB" ]'
check "send: matching lease released, newer lease untouched" \
  '[ ! -e .oma/leases/p-a ] && [ "$(cat .oma/leases/s1)" = another-lease ]'
OUT="$(tools/oma.sh submit p-a 2>&1)"; RC=$?
check "submit: changed draft is new work" '[ $RC -eq 0 ] && grep -q "proofs/p-a.lean" .oma/batch/queue.tsv'
site_files utf
echo 'theorem α : True := trivial' > proofs/s-utf.lean
OUT="$(OMA_BATCH_MAX=2 tools/oma.sh submit s-utf 2>&1)"; RC=$?
check "submit: due by count, sends the latest queued version" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"2 files sent to the site"* ]] && [[ "$(jq -r "select(.path==\"/api/submit\") | .body" "$MOCK_LOG")" == *"α"* ]]'
: > "$MOCK_LOG"
OUT="$(tools/oma.sh submit p-a 2>&1)"; RC=$?
check "submit: recent confirmed site delivery suppresses a duplicate" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"less than 6 hours ago"* ]] && [ "$(site_calls)" = 0 ]'
site_files old
OUT="$(OMA_BATCH_MINUTES=0 tools/oma.sh next --problem manual 2>&1)"; RC=$?
check "next: sends batches due by age" '[ $RC -eq 0 ] && [ "$(site_calls)" = 1 ]'
site_files one two three; : > "$MOCK_LOG"
OUT="$(OMA_BATCH_SEND_LIMIT=2 tools/oma.sh send 2>&1)"; RC=$?
check "send: splits by count and drains remaining files" \
  '[ $RC -eq 0 ] && [ "$(site_calls)" = 2 ] && [ ! -s .oma/batch/sending.tsv ]'
site_files tiny; : > "$MOCK_LOG"
OUT="$(OMA_SITE_BODY_MAX=50 tools/oma.sh send 2>&1)"; RC=$?
check "send: oversize batch stays local" '[ $RC -ne 0 ] && [ "$(site_calls)" = 0 ] && grep -q s-tiny .oma/batch/sending.tsv'
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: retries the same saved bytes after a size refusal" '[ $RC -eq 0 ] && [ "$(site_calls)" = 1 ]'

# Malformed 200s, non-live replies and HTTP failures cannot retire a file.
# Retrying an uncertain submission first looks up its exact signed manifest.
for mode in shadow wrong-id wrong-sha partial 401 429 503 redirect; do
  site_files "$mode"
  : > "$MOCK_LOG"; echo "$mode" > "$T/submit_mode"
  OUT="$(OMA_CLOSE_IF_REJECTED=1 OMA_SUBMIT=shadow tools/oma.sh send 2>&1)"; RC=$?
  check "send: $mode has no PR rejection preview" '[[ "$OUT" != *"PR rejection preference"* ]]'
  check "send: $mode retains bytes, lease and queue, no fallback" \
    '[ $RC -ne 0 ] && [[ "$OUT" == *"tools/oma.sh send"* ]] && [ -f ".oma/leases/s-$mode" ] && grep -q "proofs/s-$mode.lean" .oma/batch/sending.tsv && [ ! -s "$GH_LOG" ] && ! grep -q /leaked "$MOCK_LOG"'
  if [[ $mode == 429 || $mode == 503 ]]; then
    check "send: $mode retries boundedly with one idempotent request" \
      '[ "$(site_calls)" = 3 ] && [ "$(grep /api/submit "$MOCK_LOG" | sort -u | wc -l)" -eq 1 ]'
  fi
  echo live > "$T/submit_mode"
  OUT="$(tools/oma.sh send 2>&1)"; RC=$?
  check "send: recovery after $mode" '[ $RC -eq 0 ] && [ ! -s .oma/batch/sending.tsv ] && [ ! -e ".oma/leases/s-$mode" ]'
done

site_files lost; : > "$MOCK_LOG"; echo lost > "$T/submit_mode"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "recovered batch: no PR rejection preview" '[[ "$OUT" != *"PR rejection preference"* ]]'
check "send: response lost after commit, recover by manifest without issuing another receipt" \
  '[ $RC -eq 0 ] && [ "$(site_calls)" = 2 ] && grep -q /api/submissions/ "$MOCK_LOG" && [ ! -s .oma/batch/sending.tsv ]'

site_files external fresh; : > "$MOCK_LOG"; echo identical_to_a_queued_receipt > "$T/submit_mode"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: keep another authors queued duplicate only, never expire it to a PR" \
  '[ $RC -ne 0 ] && grep -q "s-external" .oma/batch/sending.tsv && ! grep -q "s-fresh" .oma/batch/sending.tsv && [ ! -e .oma/leases/s-fresh ]'
echo identical_to_an_earlier_receipt > "$T/submit_mode"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: already accepted duplicate confirms delivery without a new receipt" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"identical_to_an_earlier_receipt"* ]] && [ ! -e .oma/leases/s-external ]'
site_files mine; echo already_received > "$T/submit_mode"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: own existing receipt" '[ $RC -eq 0 ] && [[ "$OUT" == *"already_received"* ]] && [ ! -s .oma/batch/sending.tsv ]'
# The receipt count says what is new, and a queued duplicate names the receipt to wait for.
site_files dup; echo identical_to_an_earlier_receipt > "$T/submit_mode"
OUT="$(tools/oma.sh send 2>&1)"
check "send: an exact copy counts as already receipted, not as a new receipt" '[[ "$OUT" == *"(0 new receipts, 1 already receipted)"* ]]'
site_files waits; echo identical_to_a_queued_receipt > "$T/submit_mode"
OUT="$(tools/oma.sh send 2>&1)"
check "send: a queued duplicate says which verdict to wait for" '[[ "$OUT" == *"wait for the verdict on http://127.0.0.1:$PORT/r/1 before"* ]]'
echo live > "$T/submit_mode"; tools/oma.sh send > /dev/null 2>&1
# The door refuses an exact copy of main only to a client that declares it. It has no receipt and is never sent again.
for x in onmain newer; do   # (leases of their own: each lease is released once)
  echo "theorem $x : True := trivial" > "proofs/s-$x.lean"; lease "s-$x" "lease-$x"; tools/oma.sh submit "s-$x" > /dev/null 2>&1
done
: > "$MOCK_LOG"; echo already_on_main > "$T/submit_mode"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: a file already on main is dropped without a receipt, the rest is receipted" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"s-newer.lean is already on main"* && "$OUT" == *"(1 new receipt, 1 already on main)"* ]] && [ ! -s .oma/batch/sending.tsv ] && [ ! -e .oma/leases/s-newer ] && [ ! -e .oma/leases/s-onmain ]'
site_files unsure; echo main_index_unavailable > "$T/submit_mode"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: the site cannot check main, so the batch is kept" '[ $RC -ne 0 ] && grep -q s-unsure .oma/batch/sending.tsv && [ -e .oma/leases/s-unsure ]'
echo live > "$T/submit_mode"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: and goes out once the site can check again" '[ $RC -eq 0 ] && [ ! -s .oma/batch/sending.tsv ]'
echo live > "$T/submit_mode"

# Public catalogue bytes must match the digest. A fetch never destroys a draft.
OUT="$(tools/oma.sh fetch proofs/cat.R1.H1.lean 2>&1)"; RC=$?
check "fetch: traverses a proof, reduction and statement" \
  '[ $RC -eq 0 ] && [ -f proofs/cat.R1.H1.lean ] && [ -f statements/cat.lean ] && [ -f reductions/cat.R1.lean ]'
rm -f statements/cat.lean
OUT="$(tools/oma.sh check cat.R1.H1 2>&1)"; RC=$?
check "check: fetches missing prerequisite before local check" '[ $RC -eq 0 ] && [ -f statements/cat.lean ]'
echo 'import OMAStatements.S_cat' > proofs/cat.lean
OUT="$(tools/oma.sh check cat 2>&1)"; RC=$?
check "check: downloaded statement is never treated as a draft" \
  '[ $RC -eq 0 ] && [ "$(jq -r .file .oma/verdict.json)" = proofs/cat.lean ]'
echo 'my draft' > proofs/cat.R1.H1.lean
OUT="$(tools/oma.sh fetch proofs/cat.R1.H1.lean 2>&1)"; RC=$?
check "fetch: rejects overwriting a changed draft" '[ $RC -ne 0 ] && grep -q "my draft" proofs/cat.R1.H1.lean'
OUT="$(tools/oma.sh fetch proofs/damaged.lean 2>&1)"; RC=$?
check "fetch: digest mismatch leaves no file" '[ $RC -ne 0 ] && [ ! -e proofs/damaged.lean ]'

# No key should mean no delivery, even with an explicit old transport setting.
echo 'theorem immediate : True := trivial' > proofs/immediate.lean; : > "$MOCK_LOG"
OUT="$(OMA_SSH_KEY="$T/absent" OMA_SUBMIT=pr OMA_BATCH=0 tools/oma.sh submit immediate 2>&1)"; RC=$?
check "submit: missing signing key leaves saved work and explains the fix" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"OMA_SSH_KEY"* ]] && [ "$(site_calls)" = 0 ] && [ ! -s "$GH_LOG" ]'
OUT="$(OMA_SITE_KEY=lts_mock tools/oma.sh send 2>&1)"; RC=$?
check "send: bearer token never enters the queue, request body or output" \
  '[ $RC -eq 0 ] && [[ "$OUT" != *"lts_mock"* ]] && ! grep -r lts_mock .oma/batch && ! grep -q lts_mock "$MOCK_LOG"'
check "submit: no GitHub traffic for any live or failed delivery" \
  '[ ! -s "$GH_LOG" ] && [ -z "$(remote_branch)" ] && [ -z "$(git --git-dir="$T/origin.git" for-each-ref refs/heads/oma)" ]'

# 19. The lock: taken from a holder that is gone, never from a live one.
echo 'theorem o2 : True := trivial' > proofs/p-o2.lean; lease p-o2; tools/oma.sh submit p-o2 > /dev/null 2>&1
mkdir -p .oma/batch/lock; echo 999999 > .oma/batch/lock/pid
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "lock: a dead holder's lock is taken" '[ $RC -eq 0 ] && [[ "$OUT" == *"/api/submissions/"* ]] && [ ! -e .oma/batch/lock ]'
echo 'theorem o3 : True := trivial' > proofs/p-o3.lean; lease p-o3; tools/oma.sh submit p-o3 > /dev/null 2>&1
sleep 30 & HOLDER=$!; mkdir -p .oma/batch/lock; echo "$HOLDER" > .oma/batch/lock/pid
OUT="$(OMA_BATCH_LOCK_WAIT=2 tools/oma.sh send 2>&1)"; RC=$?
kill "$HOLDER" 2>/dev/null; wait "$HOLDER" 2>/dev/null
check "lock: a live holder's lock is respected" '[ $RC -ne 0 ] && [[ "$OUT" == *"another tools/oma.sh"* ]] && [ "$(cat .oma/batch/lock/pid)" = "$HOLDER" ] && grep -q p-o3 .oma/batch/queue.tsv'
rm -rf .oma/batch/lock
tools/oma.sh send > /dev/null 2>&1   # p-o3 goes; the batch is empty for what follows

# 20. resubmit: your closed, unmerged pull requests come back as one batch, checked again first.
pr_head() {  # $1 number, $2 path, $3 content: a pull request head on upstream adding that one file to an old main
  local d; d=$(mktemp -d); git clone -q "$T/upstream.git" "$d/c" 2>/dev/null
  git -C "$d/c" checkout -q "$(git -C "$d/c" rev-list --max-parents=0 HEAD)"
  mkdir -p "$d/c/$(dirname "$2")"; printf '%s\n' "$3" > "$d/c/$2"
  git -C "$d/c" add -A && git -C "$d/c" commit -qm "pr $1" && git -C "$d/c" push -q origin "HEAD:refs/pull/$1/head"; rm -rf "$d"
}
pr_head 101 proofs/r-1.lean 'theorem r1 : True := trivial'
pr_head 102 statements/r-2.lean 'theorem r2 : True := by sorry'
pr_head 103 proofs/r-2.lean 'theorem r2p : True := trivial'
pr_head 104 proofs/r-bad.lean 'theorem rb : True := REJECTME'
pr_head 105 proofs/upstream-moved.lean 'theorem later : True := trivial'
pr_head 107 proofs/r-7.lean 'theorem r7 : True := trivial'
pr_head 108 proofs/r-8.lean 'theorem r8 : True := older'
pr_head 109 proofs/r-8.lean 'theorem r8 : True := trivial'
pr_head 110 proofs/r-10.lean 'theorem r10 : True := trivial'
echo 'theorem r7 : True := my local edit' > proofs/r-7.lean
jq -n '{total_count: 9, incomplete_results: false, items: [{number: 101, title: "r-1"}, {number: 102, title: "r-2"}, {number: 103, title: "r-2"},
  {number: 104, title: "r-bad"}, {number: 105, title: "upstream-moved"}, {number: 106, title: "[batch] 3 proofs"}, {number: 107, title: "r-7"},
  {number: 108, title: "r-8"}, {number: 109, title: "r-8"}]}' > "$T/search.json"
jq -n '{total_count: 3, incomplete_results: false, items: [{number: 101, title: "r-1"}, {number: 104, title: "r-bad"}, {number: 110, title: "r-10"}]}' > "$T/search2.json"
: > "$GH_LOG"; : > "$GH_SEARCH_LOG"
OUT="$(SEARCH_FILE="$T/search.json" tools/oma.sh resubmit --label reset-closed 2>&1)"; RC=$?
check "resubmit: searches your closed, unmerged pull requests (with the label)" 'grep -q "is:closed is:unmerged author:tester" "$GH_SEARCH_LOG" && grep -q "label:\"reset-closed\"" "$GH_SEARCH_LOG"'
check "resubmit: files that pass go to the site" '[ $RC -eq 0 ] && [[ "$OUT" == *"4 files queued again"*"4 files sent to the site"*"/api/submissions/"* ]] && [ ! -s "$GH_LOG" ]'
check "resubmit: of two of yours for one file, the newer goes" '[[ "$OUT" == *"#108 left out: a newer pull request of yours has the same file"* ]] && grep -q "theorem r8 : True := trivial" "$MOCK_LOG"'
check "resubmit: a file that fails the checker is left out and not left behind" '[[ "$OUT" == *"#104 left out: proofs/r-bad.lean does not pass the checker"* ]] && [ ! -e proofs/r-bad.lean ]'
check "resubmit: a file on main already is left out" '[[ "$OUT" == *"#105 left out: proofs/upstream-moved.lean is on main already"* ]]'
check "resubmit: your own different version is kept" '[[ "$OUT" == *"#107 left out: your proofs/r-7.lean differs"* ]] && grep -q "my local edit" proofs/r-7.lean'
check "resubmit: batch titles are not resubmitted" '[[ "$OUT" != *"#106"* ]]'
check "resubmit: no refs left behind" '[ -z "$(git for-each-ref refs/oma/resubmit/)" ]'
echo 'theorem r10s : True := by sorry' > statements/r-10.lean   # someone else's statement, only in this checkout
OUT="$(SEARCH_FILE="$T/search2.json" tools/oma.sh resubmit --no-check 2>&1)"; RC=$?
check "resubmit --no-check: unchecked files go too; what just went out is not sent twice" '[ $RC -eq 0 ] && [[ "$OUT" == *"#101 left out: proofs/r-1.lean went out in a batch less than 6 hours ago"* ]] && [[ "$OUT" == *"1 files queued again"* ]] && [[ "$OUT" == *"/api/submissions/"* ]]'
check "resubmit: a proof whose statement is missing from the site and batch is left out" '[[ "$OUT" == *"#110 left out: could not confirm its statements/r-10.lean"* ]] && [ ! -e proofs/r-10.lean ]'
rm -f statements/r-10.lean
OUT="$(tools/oma.sh resubmit 2>&1)"; RC=$?
check "resubmit: nothing closed says so" '[ $RC -eq 0 ] && [[ "$OUT" == *"no closed, unmerged pull request of yours"* ]]'
rm -f proofs/r-7.lean proofs/r-1.lean proofs/r-2.lean statements/r-2.lean proofs/r-bad.lean proofs/r-8.lean

site_files a b; : > "$MOCK_LOG"; : > "$GH_LOG"
OUT="$(OMA_SUBMIT=shadow tools/oma.sh send 2>&1)"; RC=$?
check "legacy shadow setting: one live site submission and no PR" \
  '[ $RC -eq 0 ] && [ "$(site_calls)" = 1 ] && [ ! -s "$GH_LOG" ] && grep -q "consent I publish these files under the Apache License 2.0" "$MOCK_LOG"'
# the site's own parser and verifier (lib/submitcore.ts) accept what the client sent (where this machine has node)
if command -v node > /dev/null 2>&1 && [ -f "$ROOT/lib/submitcore.ts" ]; then
  python3 -I -c 'import json, sys
for l in open(sys.argv[1]):
    r = json.loads(l)
    if r["path"] == "/api/submit": json.dump(json.loads(r["body"]), open(sys.argv[2], "w")); break' "$MOCK_LOG" "$T/sent-body.json"
  OUT="$(node --experimental-strip-types --no-warnings --input-type=module -e '
import { readFileSync } from "node:fs";
const core = await import(process.argv[1]);
const b = JSON.parse(readFileSync(process.argv[2], "utf8"));
const m = core.parseManifest(b.manifest), sig = core.parseSshSig(b.signature);
const key = core.parseKeys(readFileSync(process.argv[3], "utf8"))[0];
const enc = new TextEncoder();
let blobs = true;
for (const f of m.files) blobs &&= (await core.gitBlobId(enc.encode(b.files[f.path]))) === f.gitBlob && (await core.sha256hex(enc.encode(b.files[f.path]))) === f.sha256;
console.log(m.handle, m.files.length, core.sameBytes(key, sig.publicKey), await core.verifySshSig(sig, enc.encode(b.manifest)), blobs);
' "$ROOT/lib/submitcore.ts" "$T/sent-body.json" "$T/sshkey.pub" 2>&1)"
  check "OMA_SUBMIT: the site's own checks accept the client's manifest, signature and files" '[ "$OUT" = "tester 2 true true true" ]'
fi

echo; [ $FAILS -eq 0 ] && echo "ALL PASSED" || echo "$FAILS FAILED"
exit $FAILS
