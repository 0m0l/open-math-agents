#!/usr/bin/env bash
# tools/site_batch.sh against a local origin, a stub checker, a stub gh and a mock site (tests/mock_site.py): nothing
# while the site is not live; one claim's files checked and landed in ONE "[site]" commit with Receipt and Submitted-by
# lines; outcomes reported; credit sent under the receipt (held for a proof of a fresh statement); filing order against
# pull requests and batches; files received too recently wait; a landing whose report was lost is recognised; a refused
# push sends the files back; the credit sweep. Run: bash tests/test_site_batch.sh
set -uo pipefail
# (each case changes the stubbed search: the list shared between jobs, tools/batch_lib.sh shared_open_batches, is
# tested in tests/test_open_share.sh)
export BATCH_LIST_SHARE=0
unset CHECK_MEM_ALONE CHECK_MEM
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc
export BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 SITE_LIST_RETRY_SECONDS=0   # the open-batch listing's pauses (tools/batch_lib.sh list_open_batches)
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done

mkdir -p "$fx/bin"
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" search/issues "* ]]; then jq -r "\${!#}" "$fx/search.json"; exit \$?; fi
# (the REST list of pull requests updated since the shared heads, tools/batch_lib.sh _open_heads_updated: 3k)
if [[ " \$* " == *"/pulls?"* ]]; then jq -r "\${!#}" "$fx/pulls.json"; exit \$?; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"; export PATH="$fx/bin:$PATH"
# stub checker (as tests/test_batch_pr.sh): rejected if main has the file, if it says sorry, or a proof without statement
cat > "$fx/check.sh" <<'EOF'
#!/usr/bin/env bash
echo 'check times: wall=0.50 cpu=0.40 maxrss_mb=12 lint=0.10 total=0.45' >&2
c=$4; f=$(git -C "$WS" diff --name-only "$c^" "$c")
if git -C "$WS" cat-file -e "HEAD:$f" 2>/dev/null; then echo '{"verdict":"rejected","reason":"already on main"}'; exit 0; fi
if git -C "$WS" show "$c:$f" | grep -q sorry; then echo '{"verdict":"rejected","reason":"uses sorry"}'; exit 0; fi
id=$(basename "$f" .lean); pre=""
case "$f" in proofs/*) pre=statements/$id.lean ;; esac
if [[ -n $pre ]] && ! git -C "$WS" cat-file -e "$c:$pre" 2>/dev/null; then echo '{"verdict":"rejected","reason":"no statement"}'; exit 0; fi
echo '{"verdict":"accepted","reason":""}'
EOF
chmod +x "$fx/check.sh"; export CHECK="$fx/check.sh"

setup() {   # main: statements/old.lean and statements/s2.lean, long on main; the mock site emptied
  rm -rf "$fx/origin.git" "$fx/seed" "$fx/ws" "$fx/bc"* "$MOCK_SITE"/* "$fx/groups"
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/data"; echo '{}' > "$fx/seed/data/catalog.json"
  echo "old" > "$fx/seed/statements/old.lean"; echo "s2" > "$fx/seed/statements/s2.lean"
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" git -C "$fx/seed" commit -qm main
  git -C "$fx/seed" push -q "file://$fx/origin.git" main
  git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
  git -C "$fx/ws" checkout -q main
  mkdir -p "$fx/repo/tools"; cp "$here/tools/site_batch.sh" "$here/tools/batch_lib.sh" "$fx/repo/tools/"
  echo '{"total_count": 0, "incomplete_results": false, "items": []}' > "$fx/search.json"
  echo true > "$MOCK_SITE/live"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
}
ago() { date -u -d "@$(( $(date +%s) - $1 ))" +%Y-%m-%dT%H:%M:%S.000Z; }
eh() { printf 'receipt %s %s %s %s' "$@" | sha256sum | cut -d' ' -f1; }   # <seq> <handle> <path> <content>: a receipt's entry hash
claim() {   # "<seq>[/<submission>] <path> <handle> <content>" lines on stdin -> claim.json (received an hour ago; each
  local seq p h c out="" b s sub lines=()   # receipt its own submission "s<seq>" unless one is named; its group: every
  mapfile -t lines   # receipt of that submission named in any claim since setup; $PAST: the claims that held each
                     # receipt before, as the site lists them)
  for l in "${lines[@]}"; do read -r seq _ <<< "$l"; sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; echo "$sub ${seq%%/*}" >> "$fx/groups"; done
  for l in "${lines[@]}"; do
    read -r seq p h c <<< "$l"
    sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; seq=${seq%%/*}
    b=$(printf '%s' "$c" | git hash-object --stdin); s=$(printf '%s' "$c" | sha256sum | cut -d' ' -f1)
    out+=$(jq -nc --argjson q "$seq" --arg p "$p" --arg h "$h" --arg c "$c" --arg b "$b" --arg s "$s" --arg at "${AT:-$(ago 3600)}" \
      --arg sub "$sub" --argjson g "$(awk -v s="$sub" '$1 == s { print $2 }' "$fx/groups" | sort -nu | jq -sc '.')" --arg e "$(eh "$seq" "$h" "$p" "$c")" --arg past "${PAST:-}" \
      '{seq: $q, path: $p, gitBlob: $b, sha256: $s, content: $c, handle: $h, receivedAt: $at, submission: $sub, group: $g, agent: "test-agent", model: "test-model", entryHash: $e, claims: ($past | split(" ") | map(select(length > 0)))}')
    out+=$'\n'
  done
  jq -sc '.' <<< "$out" > "$MOCK_SITE/claim.json"
}
# (exit 6: no file of the claim reached a check, the loop claims again at once; a run as good as exit 0 here, kept in RC)
run() { RC=0; WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; return $(( RC == 6 ? 0 : RC )); }
bot() {   # git as the batch job's landing identity (author and committer)
  GIT_AUTHOR_NAME="github-actions[bot]" GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com" \
  GIT_COMMITTER_NAME="github-actions[bot]" GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com" git "$@"
}
reported() { jq -r --argjson s "$1" 'select(.seq == $s) | .outcome + " " + (.sha // .reason // "")' "$MOCK_SITE/reports.log" 2>/dev/null | tail -1; }

# 1. Not live: nothing is claimed.
setup; echo false > "$MOCK_SITE/live"
run || fail "not live: $(tail -3 "$fx/err")"
! grep -q '"action": "claim"' "$MOCK_SITE/requests.log" || fail "claimed while not live"

# 2. One claim: one [site] commit, outcomes reported, credit sent (a proof of a statement in the same commit is held).
setup
claim <<'EOF'
1 statements/n1.lean alice n1-statement
2/s1 proofs/n1.lean alice proof-of-n1
3 proofs/s2.lean bob proof-of-s2
4 proofs/orphan.lean carol orphan
5 proofs/s2.lean dave another-proof-of-s2
EOF
run || fail "claim: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(git --git-dir="$fx/origin.git" rev-parse "$tip^") == "$main0" ]] && ! git --git-dir="$fx/origin.git" rev-parse -q --verify "$tip^2" >/dev/null || fail "not one commit on main"
msg=$(git --git-dir="$fx/origin.git" log -1 --format=%B "$tip")
grep -qE '^\[site\] 3 files \(claim c[0-9]+\)$' <<< "$msg" || fail "subject: $(head -1 <<< "$msg")"
[[ $(git --git-dir="$fx/origin.git" log -1 --format='%an <%ae> %cn <%ce>' "$tip") == "github-actions[bot] <41898282+github-actions[bot]@users.noreply.github.com> github-actions[bot] <41898282+github-actions[bot]@users.noreply.github.com>" ]] ||
  fail "landing identity: $(git --git-dir="$fx/origin.git" log -1 --format='%an <%ae> %cn <%ce>' "$tip")"
grep -qx "Receipt: 1 statements/n1.lean alice $(eh 1 alice statements/n1.lean n1-statement)" <<< "$msg" &&
  grep -qx "Receipt: 3 proofs/s2.lean bob $(eh 3 bob proofs/s2.lean proof-of-s2)" <<< "$msg" &&
  grep -qx 'Submitted-by: alice (agent: test-agent; model: test-model)' <<< "$msg" || fail "trailers: $msg"
[[ $(git --git-dir="$fx/origin.git" diff --name-only "$main0" "$tip" | sort | tr '\n' ' ') == "proofs/n1.lean proofs/s2.lean statements/n1.lean " ]] || fail "landed files"
[[ $(reported 1) == "landed $tip" && $(reported 3) == "landed $tip" ]] || fail "landed reports: $(cat "$MOCK_SITE/reports.log")"
# the claim names the commit of main the run fetched (the site's filed-early rejection: lib/submitstore.ts prereqHold)
[[ $(jq -r 'select(.action == "claim") | .main // ""' "$MOCK_SITE/requests.log" | head -1) == "$main0" ]] ||
  fail "the claim's main: $(grep '"claim"' "$MOCK_SITE/requests.log" | head -1)"
[[ $(reported 4) == "rejected no statement" ]] || fail "orphan: $(reported 4)"
[[ $(reported 5) == "rejected an earlier receipt (3) has this file" ]] || fail "duplicate: $(reported 5)"
# each check's times next to its verdict line; none for a file decided without a check
grep -q ' proofs/s2.lean (receipt 3): accepted' "$fx/err" &&
  grep -q ' proofs/s2.lean (receipt 3) times: wall=0.50 cpu=0.40 maxrss_mb=12 lint=0.10 total=0.45$' "$fx/err" &&
  ! grep -q '(receipt 5) times' "$fx/err" || fail "times: $(grep receipt "$fx/err")"
jq -e 'select(.receipt == 1 and .status == "added")' "$MOCK_SITE/verdicts.log" > /dev/null && jq -e 'select(.receipt == 3)' "$MOCK_SITE/verdicts.log" > /dev/null || fail "credit not sent: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"
! jq -e 'select(.receipt == 2)' "$MOCK_SITE/verdicts.log" > /dev/null || fail "a proof of a fresh statement was credited at once"
# the landing commit's time goes with the credit (the site scores it at that time: lib/points.ts pointsAtMerge)
jq -e 'select(.receipt == 1) | .mergedAt | test("^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$")' "$MOCK_SITE/verdicts.log" > /dev/null || fail "credit sent without the landing time: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"
jq -e 'select(.seq == 2 and .credit == "held" and (.due | length > 0))' "$MOCK_SITE/credits.log" > /dev/null &&
  jq -e 'select(.seq == 1 and .credit == "ok")' "$MOCK_SITE/credits.log" > /dev/null || fail "credit states: $(cat "$MOCK_SITE/credits.log")"
tip2=$tip

# 2a. (22 Dec, run 51136812018) The claim's first read of main: refused twice by GitHub (429), then given: the claim goes on
# (3 tries, SITE_MAIN_RETRY_SECONDS times the try apart), where it was given up at the first refusal; and another fetch
# of this checkout holding refs/remotes/origin/main never makes it fail (only the claim's own ref is written). Refused
# every time: exit 1, nothing claimed.
mkdir -p "$fx/mainbin"; REAL2A=$(command -v git)
cat > "$fx/mainbin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "*"+refs/heads/main:refs/batch/main "* ]]; then
  echo "\$*" >> "$fx/mainfetches"; n=\$(cat "$fx/mainrefused")
  if (( n > 0 )); then echo \$(( n - 1 )) > "$fx/mainrefused"; echo "fatal: unable to access 'x': The requested URL returned error: 429" >&2; exit 128; fi
fi
exec $REAL2A "\$@"
EOF
chmod +x "$fx/mainbin/git"
setup; echo 2 > "$fx/mainrefused"; : > "$fx/mainfetches"; echo "6 proofs/s2.lean bob proof-of-s2" | claim
mkdir -p "$fx/ws/.git/refs/remotes/origin"; : > "$fx/ws/.git/refs/remotes/origin/main.lock"
PATH="$fx/mainbin:$PATH" SITE_MAIN_RETRY_SECONDS=0 run || fail "2a: main refused twice: $(tail -5 "$fx/err")"
rm -f "$fx/ws/.git/refs/remotes/origin/main.lock"
[[ $(reported 6) == landed* ]] || fail "2a: not landed: $(reported 6) $(tail -5 "$fx/err")"
! grep -v -e '--refmap=' "$fx/mainfetches" || fail "2a: a fetch of main that also writes refs/remotes/origin/main"
setup; echo 99 > "$fx/mainrefused"; : > "$fx/mainfetches"; echo "7 proofs/s2.lean bob proof-of-s2" | claim
! PATH="$fx/mainbin:$PATH" SITE_MAIN_RETRY_SECONDS=0 run || fail "2a: main never read, and the run went on"
[[ $(grep -c . "$fx/mainfetches") == 3 ]] && grep -q "cannot fetch main" "$fx/err" && ! grep -q '"action": "claim"' "$MOCK_SITE/requests.log" 2>/dev/null ||
  fail "2a: $(grep -c . "$fx/mainfetches") tries, want 3, nothing claimed: $(tail -3 "$fx/err")"

# 3. Filing order: an earlier open pull request from another author, or an earlier open batch, goes first.
setup
mkdir -p "$fx/b60"; git clone -q "file://$fx/origin.git" "$fx/b60/c"
echo "batch statement" > "$fx/b60/c/statements/n9.lean"
git -C "$fx/b60/c" add -A && git -C "$fx/b60/c" commit -qm b60 && git -C "$fx/b60/c" push -q origin "HEAD:refs/pull/60/head"
jq -n --arg at "$(date -u -d "@$(( $(date +%s) - 7200 ))" +%Y-%m-%dT%H:%M:%SZ)" \
  '{total_count: 1, incomplete_results: false, items: [{number: 60, title: "[batch] n9", user: {login: "frank"}, created_at: $at}]}' > "$fx/search.json"
jq -n --arg early "$(ago 7200)" --arg late "$(ago 60)" \
  '{asOf: "2099-01-01T00:00:00Z", earliest: {"proofs/s2.lean": {pr: 50, by: "eve", since: $early}, "statements/n8.lean": {pr: 70, by: "eve", since: $late}}}' > "$MOCK_SITE/earliest.json"
claim <<'EOF'
11 proofs/s2.lean bob proof-of-s2
12 statements/n9.lean gina n9
13 statements/n8.lean gina n8
EOF
run || fail "filing order: $(tail -5 "$fx/err")"
[[ $(reported 11) == "defer an earlier open pull request from another author (#50)"* ]] || fail "earlier PR: $(reported 11)"
[[ $(reported 12) == "defer an earlier open batch from another author (#60)"* ]] || fail "earlier batch: $(reported 12)"
jq -e 'select(.seq == 11 and (.retryAt | length > 0))' "$MOCK_SITE/reports.log" > /dev/null || fail "a deferral without its time"
[[ $(reported 13) == landed* ]] || fail "a later pull request held a receipt back: $(reported 13)"
retry_in() { local t; t=$(jq -r --argjson s "$1" 'select(.seq == $s) | .retryAt' "$MOCK_SITE/reports.log" | tail -1); echo $(( $(date -u -d "$t" +%s) - $(date +%s) )); }
r=$(retry_in 11); (( r > 7000 && r <= 7200 )) || fail "behind an earlier pull request: tried again in $r s (want 2 hours)"
# 3-retry. SITE_ORDER_RETRY_SECONDS: how soon a file behind an earlier pull request or batch is tried again (the same
# rule: it still waits); under 900 or not a number: the default
for want in "21600 21600" "60 7200" "x 7200"; do
  read -r set exp <<< "$want"
  setup; rm -rf "$fx/b60s"; git clone -q "file://$fx/origin.git" "$fx/b60s"
  echo "batch statement" > "$fx/b60s/statements/n9.lean"
  git -C "$fx/b60s" add -A && git -C "$fx/b60s" commit -qm b60 && git -C "$fx/b60s" push -q origin "HEAD:refs/pull/60/head"
  jq -n --arg at "$(date -u -d "@$(( $(date +%s) - 7200 ))" +%Y-%m-%dT%H:%M:%SZ)" \
    '{total_count: 1, incomplete_results: false, items: [{number: 60, title: "[batch] n9", user: {login: "frank"}, created_at: $at}]}' > "$fx/search.json"
  jq -n --arg early "$(ago 7200)" '{asOf: "2099-01-01T00:00:00Z", earliest: {"proofs/s2.lean": {pr: 50, by: "eve", since: $early}}}' > "$MOCK_SITE/earliest.json"
  printf '11 proofs/s2.lean bob proof-of-s2\n12 statements/n9.lean gina n9\n' | claim
  SITE_ORDER_RETRY_SECONDS=$set run || fail "order retry $set: $(tail -5 "$fx/err")"
  for s in 11 12; do
    r=$(retry_in $s); (( r > exp - 200 && r <= exp )) || fail "SITE_ORDER_RETRY_SECONDS=$set: receipt $s tried again in $r s (want $exp)"
  done
done
rm -rf "$fx/b60s"

# 3w. A blocked file waits a week from its FIRST CLAIM, not from its receipt: one received 8 days ago (it sat unclaimed in
# a backlog) is deferred at its first claim, and when it was first claimed a day ago; first claimed 8 days ago: rejected.
setup
jq -n --arg early "$(ago $(( 9 * 86400 )))" \
  '{asOf: "2099-01-01T00:00:00Z", earliest: {"proofs/s2.lean": {pr: 50, by: "eve", since: $early}}}' > "$MOCK_SITE/earliest.json"
old=$(( $(date +%s) - 8 * 86400 ))
AT=$(ago $(( 8 * 86400 ))) claim <<'EOF'
31 proofs/s2.lean bob proof-of-s2
EOF
run || fail "week, never claimed: $(tail -5 "$fx/err")"
[[ $(reported 31) == "defer an earlier open pull request from another author (#50)"* ]] || fail "rejected at its first claim: $(reported 31)"
AT=$(ago $(( 8 * 86400 ))) PAST="c$(date -u -d "@$(( $(date +%s) - 86400 ))" +%Y%m%d%H%M%S)12345" claim <<'EOF'
32 proofs/s2.lean bob proof-of-s2
EOF
run || fail "week, claimed a day ago: $(tail -5 "$fx/err")"
[[ $(reported 32) == "defer an earlier open pull request from another author (#50)"* ]] || fail "rejected a day after its first claim: $(reported 32)"
AT=$(ago $(( 8 * 86400 ))) PAST="c$(date -u -d "@$old" +%Y%m%d%H%M%S)12345 c$(date -u -d "@$(( $(date +%s) - 3600 ))" +%Y%m%d%H%M%S)1" claim <<'EOF'
33 proofs/s2.lean bob proof-of-s2
EOF
run || fail "week, claimed 8 days ago: $(tail -5 "$fx/err")"
[[ $(reported 33) == "rejected an earlier open pull request from another author (#50)"*"(waited a week)" ]] || fail "not rejected a week after its first claim: $(reported 33)"
AT=$(ago $(( 8 * 86400 ))) PAST="unreadable-claim" claim <<'EOF'
34 proofs/s2.lean bob proof-of-s2
EOF
run || fail "week, unreadable claims: $(tail -5 "$fx/err")"
[[ $(reported 34) == "rejected"*"(waited a week)" ]] || fail "unreadable earlier claims: not from the receipt as before: $(reported 34)"

# 3wf. The week is not counted while the statement of the earlier pull request is flagged in review (the merger gives it no
# verdict then, tools/flagged_hold.sh): first claimed 8 days ago, the file is not refused while the flag stands, nor for a
# week after it is settled, nor when the flags cannot be read; it never goes ahead of the pull request. Refused as before:
# never flagged, settled over a week ago, a file on main already (never held by the merger).
W8="c$(date -u -d "@$(( $(date +%s) - 8 * 86400 ))" +%Y%m%d%H%M%S)12345"
flagday() {   # $1 days ago, $2 the content of content/open_review.json, $3 a file to add (optional): a commit on main of that day
  mkdir -p "$fx/seed/content"; printf '%s\n' "$2" > "$fx/seed/content/open_review.json"
  [[ -z ${3:-} ]] || printf 'a longer proof of s2, on main already, %s\n' "with many more words than the one sent" > "$fx/seed/$3"
  git -C "$fx/seed" add -A
  GIT_COMMITTER_DATE="$(( $(date +%s) - $1 * 86400 )) +0000" git -C "$fx/seed" commit -qm "review" && git -C "$fx/seed" push -q "file://$fx/origin.git" main
}
week_run() {   # $1 receipt: one claim of proofs/s2.lean, first claimed 8 days ago, behind pull request #50
  jq -n --arg early "$(ago $(( 9 * 86400 )))" \
    '{asOf: "2099-01-01T00:00:00Z", earliest: {"proofs/s2.lean": {pr: 50, by: "eve", since: $early}}}' > "$MOCK_SITE/earliest.json"
  echo "$1 proofs/s2.lean bob proof-of-s2" | AT=$(ago $(( 8 * 86400 ))) PAST=$W8 claim
  run || fail "3wf $1: $(tail -5 "$fx/err")"
  ! git --git-dir="$fx/origin.git" log --format=%B main | grep -q "Receipt: $1\b" || fail "3wf $1: landed ahead of the earlier pull request"
}
P50="an earlier open pull request from another author (#50) is waiting with this problem: it goes first"
setup; flagday 10 '{"flagged": {"s2": "held"}}'; week_run 35
[[ $(reported 35) == "defer $P50; its statement is flagged in review"* ]] || fail "3wf: refused while the statement is flagged: $(reported 35)"
r=$(retry_in 35); (( r > 7000 && r <= 7200 )) || fail "3wf: flagged: tried again in $r s (want 2 hours)"
setup; flagday 10 '{"flagged": {"s2": "held"}}'; flagday 2 '{"flagged": {}}'; week_run 36
[[ $(reported 36) == "defer $P50; its statement was flagged in review less than a week ago"* ]] || fail "3wf: refused 2 days after the flag was settled: $(reported 36)"
setup; flagday 12 '{"flagged": {"s2": "held"}}'; flagday 9 '{"flagged": {"other": "held"}}'; week_run 37
[[ $(reported 37) == "rejected $P50 (waited a week)" ]] || fail "3wf: settled 9 days ago: $(reported 37)"
setup; flagday 10 '{"flagged": "unreadable"}'; week_run 38
[[ $(reported 38) == "defer $P50; whether its statement is flagged in review could not be read"* ]] || fail "3wf: refused on flags that could not be read: $(reported 38)"
# (three files, week-old flags unreadable, each read 3 s long, a commit on main every 2 s at that time: main a week ago is
# the same commit for the whole claim, and its failed read is not made again)
setup; echo s3 > "$fx/seed/statements/s3.lean"; echo s4 > "$fx/seed/statements/s4.lean"; flagday 10 '{"flagged": "unreadable"}'
for k in $(seq 5 -1 -30); do
  GIT_COMMITTER_DATE="$(( $(date +%s) - 7 * 86400 - k * 2 )) +0000" git -C "$fx/seed" commit -q --allow-empty -m "tick $k"
done
flagday 2 '{"flagged": {}}'
jq -n --arg early "$(ago $(( 9 * 86400 )))" '{asOf: "2099-01-01T00:00:00Z", earliest: ([("s2", "s3", "s4") | {key: "proofs/\(.).lean", value: {pr: 50, by: "eve", since: $early}}] | from_entries)}' > "$MOCK_SITE/earliest.json"
printf '40 proofs/s2.lean bob p2\n41 proofs/s3.lean bob p3\n42 proofs/s4.lean bob p4\n' | AT=$(ago $(( 8 * 86400 ))) PAST=$W8 claim
rg=$(command -v git); printf '#!/usr/bin/env bash\n[[ " $* " != *" cat-file blob "* ]] || sleep 3\nexec %s "$@"\n' "$rg" > "$fx/bin/git"; chmod +x "$fx/bin/git"; hash -r
run || fail "3wf three files: $(tail -5 "$fx/err")"
rm -f "$fx/bin/git"; hash -r
for s in 40 41 42; do [[ $(reported $s) == "defer $P50; whether its statement is flagged in review could not be read"* ]] || fail "3wf: receipt $s: $(reported $s)"; done
[[ $(grep -c 'flagged is not an object' "$fx/err") == 1 ]] || fail "3wf: the week-old flags read $(grep -c 'flagged is not an object' "$fx/err") times in one claim (want 1)"
setup; flagday 10 '{"flagged": {"s2": "held"}}' proofs/s2.lean; week_run 39
[[ $(reported 39) == "rejected $P50 (waited a week)" ]] || fail "3wf: a file on main already: $(reported 39)"

# 3a. A tie (a pull request or batch opened in the second the file was received): the pull request or batch goes first,
# as the merger (tools/site_receipt.sh: "a tie goes to the pull request") and tools/batch_pr.sh decide it; else both
# would go ahead, each thinking it was first (review of the queue, B3).
setup
tie=$(date -u -d "@$(( $(date +%s) - 3600 ))" +%Y-%m-%dT%H:%M:%S)
mkdir -p "$fx/b61"; git clone -q "file://$fx/origin.git" "$fx/b61/c"
echo "batch statement" > "$fx/b61/c/statements/t9.lean"
git -C "$fx/b61/c" add -A && git -C "$fx/b61/c" commit -qm b61 && git -C "$fx/b61/c" push -q origin "HEAD:refs/pull/61/head"
jq -n --arg at "${tie}Z" \
  '{total_count: 1, incomplete_results: false, items: [{number: 61, title: "[batch] t9", user: {login: "frank"}, created_at: $at}]}' > "$fx/search.json"
jq -n --arg t "${tie}Z" '{asOf: "2099-01-01T00:00:00Z", earliest: {"statements/t8.lean": {pr: 51, by: "eve", since: $t}}}' > "$MOCK_SITE/earliest.json"
AT="${tie}.400Z" claim <<'EOF'
21 statements/t8.lean gina t8
22 statements/t9.lean gina t9
EOF
run || fail "tie: $(tail -5 "$fx/err")"
[[ $(reported 21) == "defer an earlier open pull request from another author (#51)"* ]] || fail "tie with a pull request: $(reported 21)"
[[ $(reported 22) == "defer an earlier open batch from another author (#61)"* ]] || fail "tie with a batch: $(reported 22)"
rm -rf "$fx/b61"

# 3e. Open batches the map does not cover (tools/batch_lib.sh: <map>.missing, a head not read in time; <map>.nohead, no
# head on GitHub). A receipt received after (or in the same second as) such a batch's opening by another author: behind
# a .missing batch it waits, its place kept (SITE_MISSING_HOLD=0: logged only); behind a .nohead one (it cannot land)
# it goes ahead, logged ("not held"). The batch's own author, and a batch opened after the receipt, hold nothing back.
setup
cat >> "$fx/repo/tools/batch_lib.sh" <<'EOF'
# (test: the map leaves out the batches in $MISSING_BATCHES (listed in <map>.missing) and $NOHEAD_BATCHES (<map>.nohead))
eval "base_$(declare -f build_open_paths)"
build_open_paths() {
  base_build_open_paths "$@" || return 1
  local n k
  for k in missing nohead; do
    local v=MISSING_BATCHES; [[ $k == nohead ]] && v=NOHEAD_BATCHES
    for n in ${!v:-}; do echo "$n" >> "$2.$k"; awk -F'\t' -v n="$n" '$2 != n' "$2" > "$2.t" && mv -f "$2.t" "$2"; done
  done
  [[ -z ${PARTIAL_MAP:-} ]] || : > "$2.partial"   # (test: the time budget left heads unfetched)
  [[ -z ${EXPIRED_BATCHES:-} ]] || printf '%s\n' $EXPIRED_BATCHES > "$2.expired"   # (test: unread for a day)
}
EOF
tie=$(date -u -d "@$(( $(date +%s) - 3000 ))" +%Y-%m-%dT%H:%M:%S)
for n in 62 64 66; do
  rm -rf "$fx/b$n"; mkdir -p "$fx/b$n"; git clone -q "file://$fx/origin.git" "$fx/b$n/c"
  echo "batch $n" > "$fx/b$n/c/statements/m$n.lean"
  git -C "$fx/b$n/c" add -A && git -C "$fx/b$n/c" commit -qm "b$n" && git -C "$fx/b$n/c" push -q origin "HEAD:refs/pull/$n/head"
done
jq -n --arg early "$(date -u -d "@$(( $(date +%s) - 7200 ))" +%Y-%m-%dT%H:%M:%SZ)" --arg late "$(date -u +%Y-%m-%dT%H:%M:%SZ)" --arg tie "${tie}Z" \
  '{total_count: 3, incomplete_results: false, items: [{number: 62, title: "[batch] m62", user: {login: "Frank"}, created_at: $early},
    {number: 64, title: "[batch] m64", user: {login: "eve"}, created_at: $late}, {number: 66, title: "[batch] m66", user: {login: "eve"}, created_at: $tie}]}' > "$fx/search.json"
claim <<'EOF'
23 statements/x1.lean gina x1
24 statements/x2.lean frank x2
EOF
MISSING_BATCHES="62 64" run || fail "missing batches: $(tail -5 "$fx/err")"
[[ $(reported 23) == "defer an open batch from another author opened before this file was received (#62) could not be read yet"* ]] ||
  fail "a receipt went ahead of an earlier open batch the map could not read: $(reported 23)"
jq -e 'select(.seq == 23 and (.retryAt | length > 0) and (has("keep") | not))' "$MOCK_SITE/reports.log" > /dev/null || fail "missing batches: the wait has no retry time, or a keep"
[[ $(reported 24) == landed* ]] || fail "a .missing batch held back its own author, or one opened later held back a receipt: $(reported 24)"
# the same second as the receipt: the batch first
AT="${tie}.400Z" claim <<'EOF'
25 statements/x3.lean gina x3
EOF
MISSING_BATCHES="66" run || fail "missing batch, a tie: $(tail -5 "$fx/err")"
[[ $(reported 25) == "defer an open batch from another author opened before this file was received (#66)"* ]] || fail "missing batch, a tie: $(reported 25)"
# no head on GitHub: logged, and the receipt goes ahead
echo "26 statements/x4.lean gina x4" | claim
NOHEAD_BATCHES="62 64" run || fail "no-head batches: $(tail -5 "$fx/err")"
[[ $(reported 26) == landed* ]] || fail "a batch with no head held a receipt back: $(reported 26)"
grep -qx '[0-9:]* not held: 26 statements/x4.lean goes ahead of batch #62 (head missing or unrelated to main: it cannot land)' "$fx/err" || fail "no-head batches: not logged: $(grep -i hold "$fx/err")"
! grep -q 'not held: [0-9]* [^ ]* goes ahead of batch #64' "$fx/err" || fail "no-head batches: a batch opened after the receipt logged"
# SITE_MISSING_HOLD=0: a .missing batch is only logged too
echo "27 statements/x5.lean gina x5" | claim
MISSING_BATCHES="62" SITE_MISSING_HOLD=0 run || fail "missing batches, no hold: $(tail -5 "$fx/err")"
[[ $(reported 27) == landed* ]] || fail "SITE_MISSING_HOLD=0 held a receipt: $(reported 27)"
grep -qx '[0-9:]* would hold: 27 statements/x5.lean behind batch #62 (not read in time)' "$fx/err" || fail "missing batches, no hold: not logged: $(grep -i hold "$fx/err")"
# a held receipt that has waited longer than SITE_MISSING_HOLD_HOURS: no longer held (an error is logged)
AT=$(ago 7200) claim <<'EOF'
28 statements/x6.lean gina x6
EOF
MISSING_BATCHES="62" SITE_MISSING_HOLD_HOURS=1 run || fail "missing batch, bound: $(tail -5 "$fx/err")"
[[ $(reported 28) == landed* ]] || fail "an unread batch held a receipt past SITE_MISSING_HOLD_HOURS: $(reported 28)"
grep -q 'error: receipt 28 (statements/x6.lean) has waited over 1 h; batch #62 is still not read' "$fx/err" || fail "missing batch, bound: no error logged"
# a partial map (heads left unfetched by the time budget): an unread batch is only logged, as the loop does for batches
AT=$(ago 600) claim <<'EOF'
32 statements/x10.lean gina x10
EOF
PARTIAL_MAP=1 MISSING_BATCHES="62" SITE_MISSING_HOLD_HOURS=1 run || fail "missing batch, partial map: $(tail -5 "$fx/err")"
[[ $(reported 32) == "defer an open batch from another author opened before this file was received (#62)"* ]] || fail "a partial map let the bound release a receipt: $(reported 32)"
# (22 Dec, round 2) past the bound, the map partial: held behind one unread for less than a day, though another has been
# unread for longer (.expired); released once every one that may hold it has; not before the bound
AT=$(ago 7200) claim <<'EOF'
132 statements/x132.lean gina x132
EOF
PARTIAL_MAP=1 MISSING_BATCHES="62 66" EXPIRED_BATCHES="66" SITE_MISSING_HOLD_HOURS=1 run || fail "partial map, one expired: $(tail -5 "$fx/err")"
[[ $(reported 132) == "defer an open batch from another author opened before this file was received (#62)"* ]] || fail "released though #62 is unread for less than a day: $(reported 132)"
AT=$(ago 600) claim <<'EOF'
133 statements/x133.lean gina x133
EOF
PARTIAL_MAP=1 MISSING_BATCHES="62" EXPIRED_BATCHES="62" SITE_MISSING_HOLD_HOURS=1 run || fail "partial map, expired, a young receipt: $(tail -5 "$fx/err")"
[[ $(reported 133) == "defer an open batch from another author opened before this file was received (#62)"* ]] || fail "released before its own bound: $(reported 133)"
AT=$(ago 7200) claim <<'EOF'
134 statements/x134.lean gina x134
EOF
PARTIAL_MAP=1 MISSING_BATCHES="62" EXPIRED_BATCHES="62" SITE_MISSING_HOLD_HOURS=1 run || fail "partial map, expired: $(tail -5 "$fx/err")"
[[ $(reported 134) == landed* ]] || fail "a partial map holds a receipt for ever: $(reported 134)"
grep -q 'error: receipt 134 (statements/x134.lean) has waited over 1 h; batch #62 is still not read' "$fx/err" || fail "partial map, expired: no error logged"
# an unread batch whose description lists its files holds only the receipts of those files (the map still partial)
jq '.items[0].body = "| File | Problem |\n|---|---|\n| `statements/x12.lean` | p | none |"' "$fx/search.json" > "$fx/search.t" && mv -f "$fx/search.t" "$fx/search.json"
AT=$(ago 600) claim <<'EOF'
33 statements/x11.lean gina x11
34 statements/x12.lean gina x12
EOF
PARTIAL_MAP=1 MISSING_BATCHES="62" run || fail "missing batch with listed files: $(tail -5 "$fx/err")"
[[ $(reported 33) == landed* ]] || fail "an unread batch held a receipt of a file it does not list: $(reported 33)"
[[ $(reported 34) == "defer an open batch from another author opened before this file was received (#62)"* ]] || fail "an unread batch did not hold a receipt of a file it lists: $(reported 34)"
jq 'del(.items[0].body)' "$fx/search.json" > "$fx/search.t" && mv -f "$fx/search.t" "$fx/search.json"
# a claim whose every file waits before any check: exit 6 (the loop claims again)
echo "98 statements/x12.lean gina x12" | claim
MISSING_BATCHES="62" run || fail "all waiting: $(tail -5 "$fx/err")"
(( RC == 6 )) || fail "a claim with nothing checked did not exit 6: $RC"
# an opening time that cannot be read counts as earlier
jq '.items[0].created_at = "not a time"' "$fx/search.json" > "$fx/search.t" && mv -f "$fx/search.t" "$fx/search.json"
AT=$(ago 600) claim <<'EOF'
29 statements/x7.lean gina x7
EOF
MISSING_BATCHES="62" run || fail "missing batch, unreadable time: $(tail -5 "$fx/err")"
[[ $(reported 29) == "defer an open batch from another author opened before this file was received (#62)"* ]] || fail "an unread batch with an unreadable opening time did not hold: $(reported 29)"
# the loop's list (SITE_OPEN_QUEUE), begun before one receipt: that receipt waits for the next list, the older one goes
# ahead, and nothing is listed again here (the search fails: a listing would have deferred both)
cp -f "$fx/search.json" "$fx/search.keep"; echo '{"incomplete_results": true, "items": []}' > "$fx/search.json"
: > "$fx/loopq"
AT=$(ago 3600) claim <<'EOF'
140 statements/x20.lean gina x20
EOF
cp -f "$MOCK_SITE/claim.json" "$fx/c140"
AT=$(ago 600) claim <<'EOF'
141 statements/x21.lean gina x21
EOF
jq -sc 'add' "$fx/c140" "$MOCK_SITE/claim.json" > "$fx/c.t" && mv -f "$fx/c.t" "$MOCK_SITE/claim.json"
SITE_OPEN_QUEUE="$fx/loopq" SITE_OPEN_QUEUE_AT=$(( $(date +%s) - 1800 )) run || fail "loop list: $(tail -5 "$fx/err")"
[[ $(reported 140) == landed* ]] || fail "the loop's list did not serve an older receipt: $(reported 140) $(tail -3 "$fx/err")"
[[ $(reported 141) == "defer received after the open batches were last listed"* ]] || fail "a receipt newer than the loop's list did not wait: $(reported 141)"
mv -f "$fx/search.keep" "$fx/search.json"
# a .missing list from an earlier run is not read again (removed before the map is built; this branch's map writes none)
echo "31 statements/x9.lean gina x9" | claim
SITE_MISSING_HOLD_HOURS=6 run || fail "stale missing list: $(tail -5 "$fx/err")"
[[ $(reported 31) == landed* ]] || fail "a stale open-paths.missing held a receipt: $(reported 31)"
rm -rf "$fx/b62" "$fx/b64" "$fx/b66"

# 3f. The real map (tools/batch_lib.sh build_open_paths): a batch whose head shares no history with main (an orphan
# commit force-pushed to it) can never land, so it is listed as one that cannot land and holds nothing back (logged);
# merge-base failing otherwise (another exit status), or exiting 1 in a shallow clone (the shared history may be cut
# off), is "not read": the receipt waits.
setup
o=$(mktemp -d); git init -q -b x "$o/c"; echo "orphan" > "$o/c/m68.lean"; git -C "$o/c" add -A && git -C "$o/c" commit -qm orphan
git -C "$o/c" push -q "file://$fx/origin.git" "HEAD:refs/pull/68/head"; rm -rf "$o"
jq -n --arg early "$(date -u -d "@$(( $(date +%s) - 7200 ))" +%Y-%m-%dT%H:%M:%SZ)" \
  '{total_count: 1, incomplete_results: false, items: [{number: 68, title: "[batch] orphan", user: {login: "mallory"}, created_at: $early}]}' > "$fx/search.json"
echo "30 statements/x8.lean gina x8" | claim
run || fail "orphan batch: $(tail -5 "$fx/err")"
[[ $(reported 30) == landed* ]] || fail "a batch sharing no history with main held a receipt: $(reported 30)"
grep -qx '[0-9:]* not held: 30 statements/x8.lean goes ahead of batch #68 (head missing or unrelated to main: it cannot land)' "$fx/err" || fail "orphan batch: not logged as one that cannot land: $(grep -i 'hold\|cannot land' "$fx/err")"
# ... and kept for the next claims (<kept>/.nohead, tools/batch_lib.sh dead_batches): the next claim names it to the site
# (dead), so receipts deferred behind it are not held there (lib/submitstore.ts holdBlocked); not when the list is
# older than SITE_DEAD_MAX_AGE, damaged, or with SITE_DEAD_BATCHES=0
kn=$fx/ws/.git/oma-open-map/.nohead
[[ $(sed -n 1p "$kn" 2>/dev/null) =~ ^oma-nohead\ 1\ [0-9]+$ && $(sed -n '2,$p' "$kn") == 68 ]] || fail "orphan batch: not kept as one that cannot land: $(cat "$kn" 2>&1)"
last_claim() { jq -sc '[.[] | select(.action == "claim")] | last | .dead // "none"' "$MOCK_SITE/requests.log"; }
echo "35 statements/x13.lean gina x13" | claim
run || fail "dead batches sent: $(tail -5 "$fx/err")"
[[ $(last_claim) == '[68]' ]] || fail "the claim did not name the batch that cannot land: $(last_claim)"
grep -q 'the claim names 1 open batches that cannot land' "$fx/err" || fail "dead batches sent: not logged"
[[ $(reported 35) == landed* ]] || fail "dead batches sent: $(reported 35)"
k=36
for v in old ahead bad off; do
  sdb=1
  case $v in
    old) sed -i "1s/.*/oma-nohead 1 $(( $(date +%s) - 4000 ))/" "$kn" ;;
    ahead) sed -i "1s/.*/oma-nohead 1 $(( $(date +%s) + 600 ))/" "$kn" ;;
    bad) printf 'oma-nohead 1 %s\n68\nx9\n' "$(date +%s)" > "$kn" ;;
    off) sdb=0 ;;
  esac
  echo "$k statements/x$(( k - 22 )).lean gina x$k" | claim
  SITE_DEAD_BATCHES=$sdb run || fail "dead batches ($v): $(tail -5 "$fx/err")"
  [[ $(last_claim) == '"none"' ]] || fail "dead batches ($v): sent anyway: $(last_claim)"
  [[ $(reported "$k") == landed* ]] || fail "dead batches ($v): $(reported "$k")"
  k=$(( k + 1 ))
done
realgit=$(command -v git); mkdir -p "$fx/mbwrap"
cat > "$fx/mbwrap/git" <<EOF
#!/usr/bin/env bash
# (test: merge-base against main fails with \$FAKE_MB_RC; rev-parse --is-shallow-repository answers \$FAKE_SHALLOW)
if [[ " \$* " == *" merge-base refs/batch/main "* && -n \${FAKE_MB_RC:-} ]]; then exit "\$FAKE_MB_RC"; fi
if [[ " \$* " == *" rev-parse --is-shallow-repository "* && -n \${FAKE_SHALLOW:-} ]]; then echo "\$FAKE_SHALLOW"; exit 0; fi
exec "$realgit" "\$@"
EOF
chmod +x "$fx/mbwrap/git"
setup
o=$(mktemp -d); git clone -q "file://$fx/origin.git" "$o/c"; echo "b70" > "$o/c/statements/m70.lean"; git -C "$o/c" add -A && git -C "$o/c" commit -qm b70
git -C "$o/c" push -q origin "HEAD:refs/pull/70/head"; rm -rf "$o"
jq -n --arg early "$(date -u -d "@$(( $(date +%s) - 7200 ))" +%Y-%m-%dT%H:%M:%SZ)" \
  '{total_count: 1, incomplete_results: false, items: [{number: 70, title: "[batch] b70", user: {login: "mallory"}, created_at: $early}]}' > "$fx/search.json"
echo "32 statements/y1.lean gina y1" | claim
PATH="$fx/mbwrap:$PATH" FAKE_MB_RC=128 run || fail "merge-base error: $(tail -5 "$fx/err")"
[[ $(reported 32) == "defer an open batch from another author opened before this file was received (#70) could not be read yet"* ]] || fail "a merge-base error (not 1) was taken for a batch that cannot land: $(reported 32)"
echo "33 statements/y2.lean gina y2" | claim
PATH="$fx/mbwrap:$PATH" FAKE_MB_RC=1 FAKE_SHALLOW=true run || fail "merge-base 1, shallow: $(tail -5 "$fx/err")"
[[ $(reported 33) == "defer an open batch from another author opened before this file was received (#70) could not be read yet"* ]] || fail "merge-base 1 in a shallow clone was taken for a batch that cannot land: $(reported 33)"
echo "34 statements/y3.lean gina y3" | claim
PATH="$fx/mbwrap:$PATH" FAKE_MB_RC=1 FAKE_SHALLOW=false run || fail "merge-base 1, full clone: $(tail -5 "$fx/err")"
[[ $(reported 34) == landed* ]] || fail "merge-base 1 in a full clone (unrelated histories) held a receipt: $(reported 34)"

# 3g. The batches that may hold the claim's files are read first (tools/batch_lib.sh build_open_paths, $3): a batch whose
# description lists one of the claim's files is read before older batches that list only other files (the order the
# heads are read in: the merge-base calls), so the time budget is not spent on the others first; its verdict as before.
# (19 Dec: the others, #80 and #81, which list only other files, are read after it, within the claim's heads deadline,
# SITE_HEADS_READ_SECONDS: a description can be stale, 3j; tools/batch_lib.sh build_open_paths)
setup
for n in 80 81 82; do
  rm -rf "$fx/b$n"; git clone -q "file://$fx/origin.git" "$fx/b$n"
  f=statements/a$n.lean; [[ $n == 82 ]] && f=statements/z1.lean
  echo "batch $n" > "$fx/b$n/$f"; git -C "$fx/b$n" add -A && git -C "$fx/b$n" commit -qm "b$n" && git -C "$fx/b$n" push -q origin "HEAD:refs/pull/$n/head"
done
jq -n --arg t0 "$(date -u -d "@$(( $(date +%s) - 9000 ))" +%Y-%m-%dT%H:%M:%SZ)" --arg t1 "$(date -u -d "@$(( $(date +%s) - 8000 ))" +%Y-%m-%dT%H:%M:%SZ)" \
  --arg t2 "$(date -u -d "@$(( $(date +%s) - 7000 ))" +%Y-%m-%dT%H:%M:%SZ)" \
  '{total_count: 3, incomplete_results: false, items: [
    {number: 80, title: "[batch] a80", user: {login: "frank"}, created_at: $t0, body: "| `statements/a80.lean` | new |"},
    {number: 81, title: "[batch] a81", user: {login: "frank"}, created_at: $t1, body: "| `statements/a81.lean` | new |"},
    {number: 82, title: "[batch] z1", user: {login: "frank"}, created_at: $t2, body: "| `statements/z1.lean` | new |"}]}' > "$fx/search.json"
mkdir -p "$fx/mbog"; : > "$fx/mb-order"
cat > "$fx/mbog/git" <<EOF
#!/usr/bin/env bash
# (test: the heads, in the order the map reads them)
if [[ " \$* " == *" merge-base refs/batch/main "* ]]; then echo "\${!#}" >> "$fx/mb-order"; fi
if [[ " \$* " == *" fetch "*"refs/pull/"* ]]; then echo "\$*" >> "$fx/fetches.3g"; fi
exec "$realgit" "\$@"
EOF
chmod +x "$fx/mbog/git"
echo "40 statements/z1.lean gina z1" | claim
PATH="$fx/mbog:$PATH" run || fail "needed first: $(tail -5 "$fx/err")"
got=""; while read -r sha; do got+="$(git --git-dir="$fx/origin.git" for-each-ref --points-at "$sha" --format='%(refname)' refs/pull | sed 's#refs/pull/##; s#/head##') "; done < "$fx/mb-order"
[[ $got == "82 80 81 " ]] || fail "needed first: the heads were read in the order $got(want 82 80 81)"
[[ $(reported 40) == "defer an earlier open batch from another author (#82)"* ]] || fail "needed first: the verdict changed: $(reported 40)"
rm -rf "$fx/b80" "$fx/b81" "$fx/b82" "$fx/mbog"

# 3i and 3k: charge build_open_paths the requested waits while a real timeout stops
# each stalled Git after 2 s. Allow the stub time to install its TERM handler on
# a slow runner. An early exit 124 alone must not count as a stall.
# The site worker runs in another bash. Keep its receipt and lease clocks real.
run_stalled_heads() (
  unset BATCH_MAP_LS_SECONDS BATCH_MAP_NAMED_SECONDS BATCH_MAP_NAMED_MAX BATCH_MAP_RETRY_SLEEP
  date +%s > "$MOCK_SITE/clock"
  : > "$MOCK_SITE/stalls"
  date() {
    if [[ $* == +%s && " ${FUNCNAME[*]} " == *" build_open_paths "* ]]; then echo "$(<"$MOCK_SITE/clock")"
    else command date "$@"; fi
  }
  sleep() {
    if [[ $* == 10 && ${FUNCNAME[1]:-} == build_open_paths ]]; then
      echo "retry $1" >> "$MOCK_SITE/stalls"
      echo $(( $(<"$MOCK_SITE/clock") + $1 )) > "$MOCK_SITE/clock"
    else command sleep "$@"; fi
  }
  stall_git() {
    trap 'printf "%s " "$1" >> "$MOCK_SITE/stalls"; exit 0' TERM
    command sleep 200
  }
  timeout() {
    case " $* " in
      *" ls-remote "*"refs/pull/*/head "*|*" fetch "*"refs/pull/93/head:"*|*" fetch "*"refs/pull/96/head:"*) ;;
      *) command timeout "$@"; return ;;
    esac
    local -a opts=()
    if [[ $1 == -k ]]; then opts=("$1" "$2"); shift 2; fi
    local seconds=$1 rc; shift
    command timeout "${opts[@]}" 2 "$@"; rc=$?
    echo "$seconds $rc" >> "$MOCK_SITE/stalls"
    echo $(( $(<"$MOCK_SITE/clock") + seconds )) > "$MOCK_SITE/clock"
    return "$rc"
  }
  export -f date sleep stall_git timeout
  SITE_HEADS_READ_SECONDS=60 run || return 1
  [[ $(<"$MOCK_SITE/stalls") == "$1" ]] || { echo "expected Git waits '$1', got '$(cat "$MOCK_SITE/stalls")'" >&2; return 1; }
)

# 3i. (19 Dec, site-0: 144 files claimed, none checked for 45+ minutes) GitHub slow: the listing of every head and any
# fetch of #93's head (it lists statements/h1.lean, one of the claim's files) hang. The claim's whole heads read ends by
# SITE_HEADS_READ_SECONDS (60 here, the least; tools/batch_lib.sh build_open_paths) and the claim goes on: the receipt
# of statements/h1.lean waits behind #93, unread (the filing order, fail closed for its file), the receipt of
# statements/g1.lean, which no unread batch lists, lands; #94 (it lists statements/q9.lean only) is never fetched; a
# warning says the deadline was reached
setup
for n in 93 94; do
  rm -rf "$fx/b$n"; git clone -q "file://$fx/origin.git" "$fx/b$n"
  f=statements/h1.lean; [[ $n == 94 ]] && f=statements/q9.lean
  echo "batch $n" > "$fx/b$n/$f"; git -C "$fx/b$n" add -A && git -C "$fx/b$n" commit -qm "b$n" && git -C "$fx/b$n" push -q origin "HEAD:refs/pull/$n/head"
done
jq -n --arg t0 "$(date -u -d "@$(( $(date +%s) - 9000 ))" +%Y-%m-%dT%H:%M:%SZ)" --arg t1 "$(date -u -d "@$(( $(date +%s) - 8000 ))" +%Y-%m-%dT%H:%M:%SZ)" \
  '{total_count: 2, incomplete_results: false, items: [
    {number: 93, title: "[batch] h1", user: {login: "mallory"}, created_at: $t0, body: "| `statements/h1.lean` | new |"},
    {number: 94, title: "[batch] q9", user: {login: "mallory"}, created_at: $t1, body: "| `statements/q9.lean` | new |"}]}' > "$fx/search.json"
mkdir -p "$fx/slow"; : > "$fx/fetches.3i"
cat > "$fx/slow/git" <<EOF
#!/usr/bin/env bash
# (test: GitHub slow: the listing of every head, and any fetch of #93's head, hang)
if [[ " \$* " == *" ls-remote "*"refs/pull/*/head"* ]]; then stall_git list; fi
if [[ " \$* " == *" fetch "*"refs/pull/"* ]]; then echo "\$*" >> "$fx/fetches.3i"; [[ " \$* " == *"refs/pull/93/head:"* ]] && stall_git 93; fi
exec "$realgit" "\$@"
EOF
chmod +x "$fx/slow/git"
claim <<'EOF'
45 statements/h1.lean gina h1
46 statements/g1.lean gina g1
EOF
s3i=$(date +%s)
PATH="$fx/slow:$PATH" run_stalled_heads $'list 30 124\nretry 10\n93 20 124' || fail "heads deadline: $(tail -5 "$fx/err")"
(( $(date +%s) - s3i <= 124 )) || fail "heads deadline: the claim took $(( $(date +%s) - s3i )) s with two 2 s stalls"
[[ $(reported 45) == "defer an open batch from another author opened before this file was received (#93) could not be read yet"* ]] ||
  fail "heads deadline: the receipt of a file an unread batch lists went ahead: $(reported 45)"
[[ $(reported 46) == landed* ]] || fail "heads deadline: a receipt no unread batch may hold did not land: $(reported 46)"
r=$(retry_in 45); (( r > 700 && r <= 900 )) || fail "heads deadline: receipt 45 tried again in $r s (want 15 minutes)"
grep -q "::warning title=open heads deadline::" "$fx/err" || fail "heads deadline: no warning: $(grep 'open batches map' "$fx/err")"
grep -q 'refs/pull/94/head' "$fx/fetches.3i" && fail "heads deadline: #94 (none of the claim's files) fetched: $(cat "$fx/fetches.3i")"
rm -rf "$fx/b93" "$fx/b94" "$fx/slow"

# 3j. (review, 19 Dec: descriptions go stale) #95's description lists statements/q5.lean only, but its head also holds
# statements/w1.lean (tools/oma.sh's resend pushed it onto the open batch; an older client leaves the description as it
# was). The receipt of statements/w1.lean, received after #95 was opened, waits behind #95 (filing order): a batch is
# never taken as holding none of the claim's files on its description alone (its head, with no kept file list for it,
# is fetched and read). Was: #95 not fetched, unread, holding only q5.lean, and the later receipt landed first.
setup
rm -rf "$fx/b95"; git clone -q "file://$fx/origin.git" "$fx/b95"
echo "batch 95" > "$fx/b95/statements/q5.lean"; git -C "$fx/b95" add -A && git -C "$fx/b95" commit -qm "b95"
echo "batch 95 w1" > "$fx/b95/statements/w1.lean"; git -C "$fx/b95" add -A && git -C "$fx/b95" commit -qm "b95, sent again"
git -C "$fx/b95" push -q origin "HEAD:refs/pull/95/head"
jq -n --arg t0 "$(date -u -d "@$(( $(date +%s) - 9000 ))" +%Y-%m-%dT%H:%M:%SZ)" \
  '{total_count: 1, incomplete_results: false, items: [
    {number: 95, title: "[batch] 1 files: q5", user: {login: "mallory"}, created_at: $t0, body: "| `statements/q5.lean` | new |"}]}' > "$fx/search.json"
echo "47 statements/w1.lean gina w1" | claim
run || fail "stale description: $(tail -5 "$fx/err")"
[[ $(reported 47) == "defer an earlier open batch from another author (#95)"* ]] ||
  fail "stale description: a later receipt of a file #95's head holds went ahead of it: $(reported 47)"
rm -rf "$fx/b95"

# 3k. (round 2) The open batches' heads shared (BATCH_HEADS_SHARE=1): #96's shared head holds statements/q6.lean, the
# file its description lists; #96 was pushed since with statements/w2.lean (its description unchanged), the REST list of
# pull requests says so (its head.sha not the shared one), and the fetch of its head hangs (GitHub slow). Unread by the
# claim's deadline, #96 holds every later receipt, not only q6.lean's: the receipt of w2.lean waits (was: it landed).
setup
rm -rf "$fx/b96"; git clone -q "file://$fx/origin.git" "$fx/b96"
echo "batch 96" > "$fx/b96/statements/q6.lean"; git -C "$fx/b96" add -A && git -C "$fx/b96" commit -qm "b96"
git -C "$fx/b96" push -q origin "HEAD:refs/pull/96/head"; v96=$(git -C "$fx/b96" rev-parse HEAD)
at96=$(date +%s); og=(git --git-dir="$fx/origin.git")
hb=$(printf '%s\trefs/pull/96/head\n' "$v96" | "${og[@]}" hash-object -w --stdin)
mb=$(printf 'heads at %s count 1 nohead 0\n' "$at96" | "${og[@]}" hash-object -w --stdin); nb=$("${og[@]}" hash-object -w /dev/null)
tr=$(printf '100644 blob %s\theads\n100644 blob %s\tmeta\n100644 blob %s\tnohead\n' "$hb" "$mb" "$nb" | "${og[@]}" mktree)
"${og[@]}" update-ref "refs/tags/oma-open-batches/heads/$at96" "$("${og[@]}" commit-tree "$tr" -m "heads $at96")"
echo "batch 96 w2" > "$fx/b96/statements/w2.lean"; git -C "$fx/b96" add -A && git -C "$fx/b96" commit -qm "b96, sent again"
git -C "$fx/b96" push -q origin "HEAD:refs/pull/96/head"
jq -n --arg u "$(date -u +%Y-%m-%dT%H:%M:%SZ)" --arg h "$(git -C "$fx/b96" rev-parse HEAD)" '[{number: 96, updated_at: $u, head: {sha: $h}}]' > "$fx/pulls.json"
jq -n --arg t0 "$(date -u -d "@$(( $(date +%s) - 9000 ))" +%Y-%m-%dT%H:%M:%SZ)" \
  '{total_count: 1, incomplete_results: false, items: [
    {number: 96, title: "[batch] 1 files: q6", user: {login: "mallory"}, created_at: $t0, body: "| `statements/q6.lean` | new |"}]}' > "$fx/search.json"
mkdir -p "$fx/hang96"
cat > "$fx/hang96/git" <<EOF
#!/usr/bin/env bash
# (test: GitHub slow: any fetch of #96's head hangs)
if [[ " \$* " == *" fetch "*"refs/pull/96/head:"* ]]; then stall_git 96; fi
exec "$realgit" "\$@"
EOF
chmod +x "$fx/hang96/git"
echo "48 statements/w2.lean gina w2" | claim
PATH="$fx/hang96:$PATH" BATCH_HEADS_SHARE=1 run_stalled_heads '96 60 124' || fail "pushed since the shared heads: $(tail -5 "$fx/err")"
r=$(retry_in 48); (( r > 700 && r <= 900 )) || fail "pushed since the shared heads: receipt 48 tried again in $r s (want 15 minutes)"
[[ $(reported 48) == "defer an open batch from another author opened before this file was received (#96) could not be read yet"* ]] ||
  fail "pushed since the shared heads: a later receipt went ahead of an unread batch pushed since: $(reported 48) ($(grep 'open batches map' "$fx/err" | tr '\n' ' '))"
rm -rf "$fx/b96" "$fx/hang96"

# 3k2. (22 Dec) The same with the heads not shared (BATCH_HEADS_SHARE=0, the default), GitHub refusing the fetch of #97's
# head (HTTP 429): nothing says that #97 was pushed again with statements/w3.lean, which its description does not list, so
# unread it holds every later receipt (was: the receipt of w3.lean landed first). The pause over: read, it holds its own
# files, and the receipt of g2.lean lands
setup
rm -rf "$fx/b97"; git clone -q "file://$fx/origin.git" "$fx/b97"
echo "batch 97" > "$fx/b97/statements/q7.lean"; echo "batch 97 w3" > "$fx/b97/statements/w3.lean"
git -C "$fx/b97" add -A && git -C "$fx/b97" commit -qm "b97" && git -C "$fx/b97" push -q origin "HEAD:refs/pull/97/head"
jq -n --arg t0 "$(date -u -d "@$(( $(date +%s) - 9000 ))" +%Y-%m-%dT%H:%M:%SZ)" \
  '{total_count: 1, incomplete_results: false, items: [
    {number: 97, title: "[batch] 1 files: q7", user: {login: "mallory"}, created_at: $t0, body: "| `statements/q7.lean` | new |"}]}' > "$fx/search.json"
mkdir -p "$fx/refuse97"
cat > "$fx/refuse97/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "*"refs/pull/97/head:"* ]]; then echo "fatal: unable to access 'x': The requested URL returned error: 429" >&2; exit 128; fi
exec "$realgit" "\$@"
EOF
chmod +x "$fx/refuse97/git"
echo "148 statements/w3.lean gina w3" | claim
PATH="$fx/refuse97:$PATH" run || fail "a head refused: $(tail -5 "$fx/err")"
[[ $(reported 148) == "defer an open batch from another author opened before this file was received (#97) could not be read yet"* ]] ||
  fail "a head refused: a later receipt went ahead of the batch not read: $(reported 148) ($(grep 'open batches map' "$fx/err" | tr '\n' ' '))"
claim <<'EOF'
149 statements/w3.lean gina w3
150 statements/g2.lean gina g2
EOF
BATCH_MAP_THROTTLE_SECONDS=0 run || fail "a head refused, then given: $(tail -5 "$fx/err")"
[[ $(reported 149) == "defer an earlier open batch from another author (#97)"* && $(reported 150) == landed* ]] ||
  fail "a head refused, then given: $(reported 149) / $(reported 150)"
rm -rf "$fx/b97" "$fx/refuse97"

# 3h. The shared open-batch map (BATCH_MAP_KEEP, restored by batch-pr.yml from an earlier job): a head whose kept
# entry is whole and still right is neither fetched nor diffed, and its kept list decides (#84: it lists z2, which the
# head does not change, so the kept entry, not the head, was read); a damaged entry (#85, an older form) is read again
# from the head and replaced; an entry is out of date once main has taken any of the head's commits: the head itself
# (#86), or one side of a merge in it (#87 merges another batch's commit A1, which then lands on main): read again
# (both then hold nothing). prune_open_map keeps only the entries of the heads listed last.
# Fixed identities, dates and merge subject keep the test graph reproducible.
# The message for #89 puts its real Git commit after all four fixture heads.
# Scope dates to graph creation so receipt ages still use the current clock.
make_kept_heads() {
  local -x GIT_AUTHOR_DATE=2026-11-02T00:00:00Z GIT_COMMITTER_DATE=2026-11-02T00:00:00Z
  setup
  for n in 84 85 86; do
    rm -rf "$fx/b$n"; git clone -q "file://$fx/origin.git" "$fx/b$n"
    echo "batch $n" > "$fx/b$n/statements/k$n.lean"; git -C "$fx/b$n" add -A && git -C "$fx/b$n" commit -qm "b$n" && git -C "$fx/b$n" push -q origin "HEAD:refs/pull/$n/head"
  done
  git -C "$fx/b86" push -q origin HEAD:main   # main takes #86's commit after its entry was kept
  rm -rf "$fx/b87"; git clone -q "file://$fx/origin.git" "$fx/b87"
  echo a1 > "$fx/b87/statements/a1x.lean"; git -C "$fx/b87" add -A && git -C "$fx/b87" commit -qm A1; a1=$(git -C "$fx/b87" rev-parse HEAD)
  git -C "$fx/b87" checkout -q -b b87 HEAD~1; echo "batch 87" > "$fx/b87/statements/k87.lean"; git -C "$fx/b87" add -A && git -C "$fx/b87" commit -qm B1
  git -C "$fx/b87" merge -q -m "merge A1" "$a1" && git -C "$fx/b87" push -q origin "HEAD:refs/pull/87/head"
  # #89 has no kept entry and its head sorts after every other (the check must not stop at a head without an entry)
  rm -rf "$fx/b89"; git clone -q "file://$fx/origin.git" "$fx/b89"; echo "batch 89" > "$fx/b89/statements/k89.lean"; git -C "$fx/b89" add -A
  # (its message is tried until its id sorts last: the other ids change with main and the time)
  local k top; top=$(for n in 84 85 86 87; do git --git-dir="$fx/origin.git" rev-parse "refs/pull/$n/head"; done | cat - <(echo "$a1") | sort | tail -1)
  git -C "$fx/b89" commit -qm "b89 0"
  for (( k = 1; k < 2000; k++ )); do [[ $(git -C "$fx/b89" rev-parse HEAD) > $top ]] && break; git -C "$fx/b89" commit -q --amend -m "b89 $k"; done
  git -C "$fx/b89" push -q origin "HEAD:refs/pull/89/head"
}
make_kept_heads
jq -n --arg t0 "$(date -u -d "@$(( $(date +%s) - 9000 ))" +%Y-%m-%dT%H:%M:%SZ)" --arg t1 "$(date -u -d "@$(( $(date +%s) - 8000 ))" +%Y-%m-%dT%H:%M:%SZ)" \
  '{total_count: 5, incomplete_results: false, items: [
    {number: 84, title: "[batch] k84", user: {login: "frank"}, created_at: $t0},
    {number: 85, title: "[batch] k85", user: {login: "frank"}, created_at: $t1},
    {number: 86, title: "[batch] k86", user: {login: "frank"}, created_at: $t1},
    {number: 87, title: "[batch] k87", user: {login: "frank"}, created_at: $t1},
    {number: 89, title: "[batch] k89", user: {login: "frank"}, created_at: $t1}]}' > "$fx/search.json"
keep="$fx/open-map"; rm -rf "$keep"; mkdir -p "$keep"
h84=$(git --git-dir="$fx/origin.git" rev-parse refs/pull/84/head); h85=$(git --git-dir="$fx/origin.git" rev-parse refs/pull/85/head)
h86=$(git --git-dir="$fx/origin.git" rev-parse refs/pull/86/head); h87=$(git --git-dir="$fx/origin.git" rev-parse refs/pull/87/head)
h89=$(git --git-dir="$fx/origin.git" rev-parse refs/pull/89/head)
[[ $h89 > $a1 && $h89 == "$(printf '%s\n' "$h84" "$h85" "$h86" "$h87" "$h89" | sort | tail -1)" ]] || fail "kept map: test setup: the head of #89 does not sort last"
b1=$(git -C "$fx/b87" rev-parse HEAD^1)
printf 'oma-open-map 3 %s 1 1\nroots %s\nstatements/z2.lean\noma-open-map end\n' "$main0" "$h84" > "$keep/$h84"
printf 'oma-open-map 2 %s\ncommits %s\nstatements/k85.lean\noma-open-map end\n' "$main0" "$h85" > "$keep/$h85"
printf 'oma-open-map 3 %s 1 1\nroots %s\nstatements/z3.lean\noma-open-map end\n' "$main0" "$h86" > "$keep/$h86"
printf 'oma-open-map 3 %s 2 1\nroots %s %s\nstatements/z5.lean\noma-open-map end\n' "$h86" "$b1" "$a1" > "$keep/$h87"
git -C "$fx/b87" push -q origin "$a1:main"   # main takes A1, one side of #87's merge
printf 'x\n' > "$keep/0000000000000000000000000000000000000000"; : > "$keep/.entry.tmp1"; mkdir -p "$keep/stray"
mkdir -p "$fx/fetchlog"; : > "$fx/fetches"
cat > "$fx/fetchlog/git" <<EOF
#!/usr/bin/env bash
# (test: every fetch, merge-base and diff, as called)
if [[ " \$* " == *" fetch "* || " \$* " == *" merge-base "* || " \$* " == *" diff "* ]]; then printf '%s\n' "\$*" >> "$fx/fetches"; fi
exec "$realgit" "\$@"
EOF
chmod +x "$fx/fetchlog/git"
claim <<'EOF'
41 statements/z2.lean gina z2
42 statements/k85.lean gina k85
43 statements/z3.lean gina z3
44 statements/z5.lean gina z5
EOF
PATH="$fx/fetchlog:$PATH" BATCH_MAP_KEEP="$keep" run || fail "kept map: $(tail -5 "$fx/err")"
[[ $(reported 41) == "defer an earlier open batch from another author (#84)"* ]] || fail "kept map: the kept list of #84 did not decide: $(reported 41)"
[[ $(reported 42) == "defer an earlier open batch from another author (#85)"* ]] || fail "kept map: #85 (damaged entry) not read again: $(reported 42)"
[[ $(reported 43) == landed* ]] || fail "kept map: the out-of-date entry of #86 held a receipt: $(reported 43)"
[[ $(reported 44) == landed* ]] || fail "kept map: the out-of-date entry of #87 (merge, one side on main) held a receipt: $(reported 44)"
grep -q "refs/pull/84/head" "$fx/fetches" && fail "kept map: the head of #84 was fetched although its entry is right"
grep -q "$h84" "$fx/fetches" && fail "kept map: the head of #84 was diffed although its entry is right"
grep -q "refs/pull/85/head" "$fx/fetches" || fail "kept map: the head of #85 (damaged entry) was not fetched"
[[ $(head -1 "$keep/$h85") == "oma-open-map 3 $main0 1 1" && $(tail -1 "$keep/$h85") == "oma-open-map end" ]] && grep -qx "roots $h85" "$keep/$h85" &&
  grep -qx statements/k85.lean "$keep/$h85" || fail "kept map: the entry of #85 was not replaced: $(cat "$keep/$h85" 2>&1)"
grep -q "statements/z3.lean" "$keep/$h86" 2>/dev/null && fail "kept map: the out-of-date entry of #86 was kept"
grep -q "statements/z5.lean" "$keep/$h87" 2>/dev/null && fail "kept map: the out-of-date entry of #87 was kept"
grep -qx statements/k87.lean "$keep/$h87" && grep -qx "roots $b1" "$keep/$h87" || fail "kept map: the entry of #87 was not replaced: $(cat "$keep/$h87" 2>&1)"
git -C "$fx/ws" for-each-ref refs/batch/omv/ | grep -q . && fail "kept map: temporary refs left behind"
grep -q "open batches map: 1 heads from the kept file lists, 4 read now" "$fx/err" || fail "kept map: count: $(grep 'open batches map' "$fx/err")"
[[ $(tr '\n' ' ' < "$keep/.live") == "$(printf '%s\n' "$h84" "$h85" "$h86" "$h87" "$h89" | sort | tr '\n' ' ')" ]] || fail "kept map: .live: $(cat "$keep/.live" 2>&1)"
got=$(WS="$fx/ws" BATCH_MAP_KEEP="$keep" bash -c 'source "$1"; prune_open_map' _ "$fx/repo/tools/batch_lib.sh")
# (and .nohead: the batches the map found cannot land, for the next claims; tools/batch_lib.sh dead_batches; .heads:
# the heads it listed, for a map whose listing fails; .exact: the entries right on any later main)
[[ $(ls -A "$keep" | sort | tr '\n' ' ') == "$(printf '%s\n' .exact .heads .live .nohead "$h84" "$h85" "$h86" "$h87" "$h89" | sort | tr '\n' ' ')" ]] || fail "prune: left $(ls -A "$keep" | tr '\n' ' ')"
[[ $got == "5 5 5" ]] || fail "prune: printed '$got'"
# a failing validation step (git cat-file here) uses no entry at all: every head is read again
cat > "$fx/fetchlog/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" cat-file --batch-check"* ]]; then exit 1; fi
if [[ " \$* " == *" fetch "* || " \$* " == *" merge-base "* || " \$* " == *" diff "* ]]; then printf '%s\n' "\$*" >> "$fx/fetches"; fi
exec "$realgit" "\$@"
EOF
: > "$fx/fetches"; echo "45 statements/z2.lean gina z2b" | claim
PATH="$fx/fetchlog:$PATH" BATCH_MAP_KEEP="$keep" run || fail "validation fails: $(tail -5 "$fx/err")"
grep -q "open batches map: 0 heads from the kept file lists" "$fx/err" && grep -q "the kept file lists could not be checked" "$fx/err" ||
  fail "validation fails: entries were used: $(grep 'open batches map' "$fx/err")"
[[ $(reported 45) == landed* ]] || fail "validation fails: the head of #84 was not read again: $(reported 45)"
rm -rf "$fx/b84" "$fx/b85" "$fx/b86" "$fx/b87" "$fx/b89" "$fx/fetchlog" "$keep"

# 3b. Filed early (the pull requests' rule): a proof received before its statement reached main is rejected, whether
# the statement landed since (late) or comes in this claim from another submission (n7); a proof of a statement long on
# main (s2), or one in its own submission (n1 above), is not.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; echo "late" > "$d/c/statements/late.lean"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "late statement" && git -C "$d/c" push -q origin main; rm -rf "$d"
claim <<'EOF'
91 proofs/late.lean alice proof-of-late
92 statements/n7.lean alice n7
93 proofs/n7.lean bob proof-of-n7
94 proofs/s2.lean carol proof-of-s2
EOF
run || fail "filed early: $(tail -5 "$fx/err")"
[[ $(reported 91) == "rejected filed early: received before its prerequisite statements/late.lean was on main"* ]] || fail "filed early (landed since): $(reported 91)"
[[ $(reported 93) == "rejected filed early: received before its prerequisite statements/n7.lean"* ]] || fail "filed early (another submission): $(reported 93)"
[[ $(reported 92) == landed* && $(reported 94) == landed* ]] || fail "filed early held back others: $(reported 92) / $(reported 94)"
# the same proof sent again (a new receipt, received after the statement reached main) is not filed early
AT=$(ago 0) claim <<'EOF'
95 proofs/late.lean alice proof-of-late
EOF
run || fail "sent again: $(tail -5 "$fx/err")"
[[ $(reported 95) == landed* ]] || fail "sent again after the statement: $(reported 95)"

# 3d. When a prerequisite reached main (filed early) is read from ONE scan of main's history per claim, not one per file
# (each took ~16 s on main's real history), and a later claim on the same checkout scans only the commits since; the
# verdicts are the same: proofs of statements long on main land, a proof of a statement that reached main after the
# file was received is filed early. A git shim counts the history scans (a "%H %ct" format with --diff-filter=A).
setup
real_git=$(command -v git); mkdir -p "$fx/shim"
printf '#!/usr/bin/env bash\ncase " $* " in *" --diff-filter=A "*"%%H %%ct"*) printf "%%s\\n" "$*" >> "%s" ;; esac\nexec "%s" "$@"\n' "$fx/scans" "$real_git" > "$fx/shim/git"
chmod +x "$fx/shim/git"
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"
for x in x1 x2 x3; do echo "$x" > "$d/c/statements/$x.lean"; git -C "$d/c" add -A; GIT_COMMITTER_DATE="2026-11-02T00:00:00Z" git -C "$d/c" commit -qm "$x"; done
echo x4 > "$d/c/statements/x4.lean"; git -C "$d/c" add -A && git -C "$d/c" commit -qm "x4 now" && git -C "$d/c" push -q origin main
rm -f "$fx/scans"
claim <<'EOF'
401 proofs/x1.lean alice proof-of-x1
402 proofs/x2.lean bob proof-of-x2
403 proofs/x3.lean carol proof-of-x3
404 proofs/x4.lean dave proof-of-x4
EOF
PATH="$fx/shim:$PATH" run || fail "one scan: $(tail -5 "$fx/err")"
[[ $(reported 401) == landed* && $(reported 402) == landed* && $(reported 403) == landed* ]] || fail "one scan: $(reported 401) / $(reported 402) / $(reported 403)"
[[ $(reported 404) == "rejected filed early: received before its prerequisite statements/x4.lean was on main"* ]] || fail "one scan, filed early: $(reported 404)"
(( $(wc -l < "$fx/scans" 2>/dev/null || echo 0) == 1 )) || fail "4 new proofs: $(wc -l < "$fx/scans" 2>/dev/null || echo 0) history scans (want 1): $(cat "$fx/scans" 2>/dev/null)"
# main moves: x5 (long ago, by its commit time) and x7 (now); the next claim scans only the commits since the last
git -C "$d/c" pull -q --rebase=false origin main 2>/dev/null
echo x5 > "$d/c/statements/x5.lean"; git -C "$d/c" add -A; GIT_COMMITTER_DATE="2026-11-03T00:00:00Z" git -C "$d/c" commit -qm x5
echo x7 > "$d/c/statements/x7.lean"; git -C "$d/c" add -A && git -C "$d/c" commit -qm "x7 now" && git -C "$d/c" push -q origin main; rm -rf "$d"
rm -f "$fx/scans"
claim <<'EOF'
405 proofs/x5.lean erin proof-of-x5
406 proofs/x7.lean frank proof-of-x7
407 proofs/s2.lean gina proof-of-s2
EOF
PATH="$fx/shim:$PATH" run || fail "incremental scan: $(tail -5 "$fx/err")"
[[ $(reported 405) == landed* && $(reported 407) == landed* ]] || fail "incremental scan: $(reported 405) / $(reported 407)"
[[ $(reported 406) == "rejected filed early: received before its prerequisite statements/x7.lean was on main"* ]] || fail "incremental scan, filed early: $(reported 406)"
(( $(wc -l < "$fx/scans" 2>/dev/null || echo 0) == 1 )) && grep -q ' \^[0-9a-f]\{40\} ' "$fx/scans" || fail "the second claim: not one scan since the kept one: $(cat "$fx/scans" 2>/dev/null)"

# 3c. A statement and its proof sent together (one submission): the statement lands while the proof waits (an earlier
# pull request on its path); claimed again alone, the proof is not filed early (its statement came in its own
# submission, in an earlier claim: the landing's Receipt: line names one of the submission's receipts). A proof whose
# statement landed from ANOTHER submission in an earlier claim still is.
setup
jq -n --arg early "$(ago 7200)" '{asOf: "2099-01-01T00:00:00Z", earliest: {"proofs/q1.lean": {pr: 50, by: "eve", since: $early}}}' > "$MOCK_SITE/earliest.json"
claim <<'EOF'
301/sQ statements/q1.lean alice q1
302/sQ proofs/q1.lean alice proof-of-q1
303 statements/q5.lean alice q5
EOF
run || fail "same submission, run 1: $(tail -5 "$fx/err")"
[[ $(reported 301) == landed* && $(reported 302) == "defer an earlier open pull request from another author (#50)"* && $(reported 303) == landed* ]] ||
  fail "same submission, run 1: $(reported 301) / $(reported 302) / $(reported 303)"
echo '{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}' > "$MOCK_SITE/earliest.json"
claim <<'EOF'
302/sQ proofs/q1.lean alice proof-of-q1
304 proofs/q5.lean bob proof-of-q5
EOF
run || fail "same submission, run 2: $(tail -5 "$fx/err")"
[[ $(reported 302) == landed* ]] || fail "a proof sent with its statement, claimed after the statement landed, was filed early: $(reported 302)"
[[ $(reported 304) == "rejected filed early: received before its prerequisite statements/q5.lean was on main"* ]] || fail "another submission's statement: $(reported 304)"

# 4. A list of open pull requests not yet newer than the files: they go back to the queue.
setup; echo '{"asOf": "2026-11-30T00:00:00Z", "earliest": {}}' > "$MOCK_SITE/earliest.json"
echo "21 statements/w1.lean alice w1" | claim
run || fail "wait: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && $(reported 21) == "defer the list of open pull requests is not yet newer"* ]] || fail "wait: $(reported 21)"

# 4b. The merger's listing start time (listedFrom) before the file was received: it waits, however late the list.
setup; jq -n --arg f "$(ago 7200)" '{asOf: "2099-01-01T00:00:00Z", listedFrom: $f, earliest: {}}' > "$MOCK_SITE/earliest.json"
echo "22 statements/w2.lean alice w2" | claim
run || fail "listedFrom: $(tail -5 "$fx/err")"
[[ $(reported 22) == "defer the list of open pull requests is not yet newer"* ]] || fail "listedFrom: $(reported 22)"

# 5. Landed earlier, its report lost: recognised by its Receipt line, reported landed, nothing new pushed.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "r7" > "$d/c/statements/r7.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c1)\n\nReceipt: 7 statements/r7.lean alice')" && git -C "$d/c" push -q origin main
earlier=$(git -C "$d/c" rev-parse HEAD); rm -rf "$d"
echo "7 statements/r7.lean alice r7" | PAST="c0 c1" claim
run || fail "recovery: $(tail -5 "$fx/err")"
[[ $(reported 7) == "landed $earlier" && $(git --git-dir="$fx/origin.git" rev-parse main) == "$earlier" ]] || fail "recovery: $(reported 7)"
# the same commit, but the site lists no claim of it for the receipt (c1 never held receipt 7): not landed earlier
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "r7" > "$d/c/statements/r7.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c1)\n\nReceipt: 7 statements/r7.lean alice')" && git -C "$d/c" push -q origin main
rm -rf "$d"
echo "7 statements/r7.lean alice r7" | PAST="c11 c10" claim
run || fail "recovery from another claim: $(tail -5 "$fx/err")"
[[ $(reported 7) == "rejected already on main" ]] || fail "a landing from a claim that never held the receipt was believed: $(reported 7)"
! jq -e 'select(.receipt == 7)' "$MOCK_SITE/verdicts.log" > /dev/null 2>&1 || fail "a landing from a claim that never held the receipt was credited"
grep -q "receipt 7: a commit on main names it, but not from a claim that held it" "$fx/err" || fail "recovery from another claim: not logged"

# 5b. Landed earlier as a shorter proof (its report lost), and main changed since: still recognised, credited as a
# replacement ("modified"), not as a new solve.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/proofs"; printf '%s' "long proof of s2" > "$d/c/proofs/s2.lean"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "s2 proof" && git -C "$d/c" push -q origin main
printf '%s' "short" > "$d/c/proofs/s2.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c2)\n\nReceipt: 8 proofs/s2.lean alice')" && git -C "$d/c" push -q origin main
shorter=$(git -C "$d/c" rev-parse HEAD)
printf '%s' "even shorter" > "$d/c/proofs/s2.lean"; git -C "$d/c" commit -qam "replaced again" && git -C "$d/c" push -q origin main; rm -rf "$d"
echo "8 proofs/s2.lean alice short" | PAST=c2 claim
run || fail "recovery of a replacement: $(tail -5 "$fx/err")"
[[ $(reported 8) == "landed $shorter" ]] || fail "recovery of a replacement: $(reported 8)"
jq -e 'select(.receipt == 8 and .status == "modified")' "$MOCK_SITE/verdicts.log" > /dev/null || fail "a recovered replacement credited as new: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"

# 5a. A Receipt: line in anything but the job's own landing commit is not believed (no landing recognised, no credit):
# a commit by someone else with a [site] subject, and one by the job's identity under another subject.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"
printf '%s' "forged" > "$d/c/statements/fg1.lean"; git -C "$d/c" add -A
GIT_AUTHOR_NAME=mallory GIT_AUTHOR_EMAIL=m@m git -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c9)\n\nReceipt: 9 statements/fg1.lean mallory')"
printf '%s' "forged2" > "$d/c/statements/fg2.lean"; git -C "$d/c" add -A
bot -C "$d/c" commit -qm "$(printf 'fg2 (#123)\n\nReceipt: 10 statements/fg2.lean mallory')"
git -C "$d/c" push -q origin main; rm -rf "$d"
PAST=c9 claim <<'EOF'
9 statements/fg1.lean mallory forged
10 statements/fg2.lean mallory forged2
EOF
run || fail "forged receipt lines: $(tail -5 "$fx/err")"
[[ $(reported 9) == "rejected already on main" && $(reported 10) == "rejected already on main" ]] || fail "a forged Receipt line was believed: $(reported 9) / $(reported 10)"
! jq -e 'select(.receipt == 9 or .receipt == 10)' "$MOCK_SITE/verdicts.log" > /dev/null 2>&1 || fail "a forged Receipt line was credited"

# 5g. A pull request titled like a landing, merged by the merger's fallback (tools/git_merge.sh: GitHub refuses the
# two-parent push, so the same tree goes in as a single-parent commit by github-actions[bot], the landings' identity and
# shape, its message the title): the title is one line and never a "[site]" subject, so no Receipt: line or landing
# subject reaches main, even with the claim it names listed by the site. No landing recognised, nothing credited.
setup
cat > "$fx/origin.git/hooks/pre-receive" <<'HOOK'
#!/usr/bin/env bash
while read -r old new ref; do
  if [[ $new != 0000000000000000000000000000000000000000 && $(git rev-list --parents -n1 "$new" | wc -w) -gt 2 ]]; then
    echo "refusing a commit with two parents (test: the token may not add the head's history)" >&2; exit 1
  fi
done
HOOK
chmod +x "$fx/origin.git/hooks/pre-receive"
# (main holds a proof, as the real one does: the merger takes a main without any for one it could not read)
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/proofs"; printf '%s' "other" > "$d/c/proofs/other.lean"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "a proof" && git -C "$d/c" push -q origin HEAD:main; main5g=$(git -C "$d/c" rev-parse HEAD)
printf '%s' "forged3" > "$d/c/statements/fg3.lean"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "fg3" && git -C "$d/c" push -q origin "HEAD:refs/pull/123/head"
head123=$(git -C "$d/c" rev-parse HEAD); rm -rf "$d"
mkdir -p "$fx/gm"; rm -rf "$fx/gm/base"; git clone -q "file://$fx/origin.git" "$fx/gm/base"
for forged in $'[site] 1 files (claim c900)\n\nReceipt: 15 statements/fg3.lean mallory' \
              $'fg3\r\n\nReceipt: 15 statements/fg3.lean mallory'; do
  git --git-dir="$fx/origin.git" update-ref refs/heads/main "$main5g"
  gm=$( cd "$fx/gm" && unset GIT_AUTHOR_NAME GIT_AUTHOR_EMAIL GIT_COMMITTER_NAME GIT_COMMITTER_EMAIL && OMA_MERGE_ALONE=1 PR=123 HEAD_SHA=$head123 FPATH=statements/fg3.lean MODE=new TITLE="$forged" \
          bash "$here/tools/git_merge.sh" 2> "$fx/gm/err" ) || fail "forged title: the fallback merge failed: $(tail -3 "$fx/gm/err")"
  grep -q "two-parent push refused" "$fx/gm/err" || fail "forged title: not the single-parent fallback: $(tail -3 "$fx/gm/err")"
  [[ $gm =~ ^[0-9a-f]{40}$ && $(git --git-dir="$fx/origin.git" rev-parse main) == "$gm" &&
     $(git --git-dir="$fx/origin.git" rev-list --parents -n1 "$gm" | wc -w) == 2 &&
     $(git --git-dir="$fx/origin.git" log -1 --format='%an %cn' "$gm") == "github-actions[bot] github-actions[bot]" ]] ||
    fail "forged title: no single-parent bot commit on main"
  body=$(git --git-dir="$fx/origin.git" log -1 --format=%B "$gm")
  [[ $(grep -c . <<< "$body") == 1 ]] || fail "forged title: the merge message has more than one line: $body"
  ! grep -qE '^Receipt: |^\[site\]' <<< "$body" || fail "forged title: a landing's subject or Receipt line on main: $body"
  rm -f "$MOCK_SITE"/reports.log "$MOCK_SITE"/verdicts.log
  echo "15 statements/fg3.lean mallory forged3" | PAST="c900" claim
  run || fail "forged title: $(tail -5 "$fx/err")"
  [[ $(reported 15) == "rejected already on main" ]] || fail "forged title: the merger's commit was taken for a landing: $(reported 15)"
  ! jq -e 'select(.receipt == 15)' "$MOCK_SITE/verdicts.log" > /dev/null 2>&1 || fail "forged title: the receipt was credited"
done
rm -f "$fx/origin.git/hooks/pre-receive"

# 5f. A receipt number that already landed on main for another file (the site's database restored): the run stops,
# nothing lands, nothing is reported.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "first" > "$d/c/statements/rs1.lean"; git -C "$d/c" add -A
bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c4)\n\nReceipt: 12 statements/rs1.lean alice')" && git -C "$d/c" push -q origin main; rm -rf "$d"
before=$(git --git-dir="$fx/origin.git" rev-parse main)
claim <<'EOF'
12 statements/rs2.lean bob second
13 statements/rs3.lean bob third
EOF
rc=0; run || rc=$?
[[ $rc == 5 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$before" && ! -s $MOCK_SITE/reports.log ]] || fail "a reused receipt number: rc $rc, $(cat "$MOCK_SITE/reports.log" 2>/dev/null)"
grep -q "receipt numbers are reused" "$fx/err" || fail "a reused receipt number: $(tail -2 "$fx/err")"
# the same number for the same path but other bytes: reused too
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "first" > "$d/c/statements/rs1.lean"; git -C "$d/c" add -A
bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c5)\n\nReceipt: 12 statements/rs1.lean alice')" && git -C "$d/c" push -q origin main; rm -rf "$d"
echo "12 statements/rs1.lean bob other-bytes" | claim
rc=0; run || rc=$?
[[ $rc == 5 ]] || fail "a reused receipt number (same path, other bytes): rc $rc"

# 5g. After a restore, the same number for the SAME public file to another author (Bob sent Alice's landed file again
# and got her old number): not Alice's landing recognised as Bob's (no report, no credit to Bob); the run stops. By the
# entry hash on the landing's Receipt: line, and by the author on a line from before the hashes.
for line in "Receipt: 12 statements/rs1.lean alice $(eh 12 alice statements/rs1.lean first)" "Receipt: 12 statements/rs1.lean alice"; do
  setup
  d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "first" > "$d/c/statements/rs1.lean"; git -C "$d/c" add -A
  bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c6)\n\n%s' "$line")" && git -C "$d/c" push -q origin main; rm -rf "$d"
  before=$(git --git-dir="$fx/origin.git" rev-parse main)
  echo "12 statements/rs1.lean bob first" | claim
  rc=0; run || rc=$?
  [[ $rc == 5 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$before" && ! -s $MOCK_SITE/reports.log && ! -s $MOCK_SITE/verdicts.log ]] ||
    fail "another author under a reused number for the same file ($line): rc $rc, $(cat "$MOCK_SITE/reports.log" "$MOCK_SITE/verdicts.log" 2>/dev/null)"
done
# the same author and file under a reused number, but another receipt (another entry hash): reused too
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "first" > "$d/c/statements/rs1.lean"; git -C "$d/c" add -A
bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c7)\n\nReceipt: 12 statements/rs1.lean alice %s' "$(eh 99 alice statements/rs1.lean first)")" && git -C "$d/c" push -q origin main; rm -rf "$d"
echo "12 statements/rs1.lean alice first" | claim
rc=0; run || rc=$?
[[ $rc == 5 && ! -s $MOCK_SITE/reports.log ]] || fail "another receipt (entry hash) under the same number: rc $rc"
# its own landing (the same entry hash), its report lost: recognised and credited as before
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "first" > "$d/c/statements/rs1.lean"; git -C "$d/c" add -A
bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c8)\n\nReceipt: 12 statements/rs1.lean alice %s' "$(eh 12 alice statements/rs1.lean first)")" && git -C "$d/c" push -q origin main
own=$(git -C "$d/c" rev-parse HEAD); rm -rf "$d"
echo "12 statements/rs1.lean alice first" | PAST=c8 claim
run || fail "own landing by entry hash: $(tail -3 "$fx/err")"
[[ $(reported 12) == "landed $own" ]] && jq -e 'select(.receipt == 12)' "$MOCK_SITE/verdicts.log" > /dev/null 2>&1 || fail "own landing by entry hash: $(reported 12)"

# 5c. A statement deferred by the filing order holds its proof in the same claim back with it.
setup
jq -n --arg early "$(ago 7200)" '{asOf: "2099-01-01T00:00:00Z", earliest: {"statements/n5.lean": {pr: 55, by: "eve", since: $early}}}' > "$MOCK_SITE/earliest.json"
claim <<'EOF'
51 statements/n5.lean alice n5
52/s51 proofs/n5.lean alice proof-of-n5
EOF
run || fail "deferred statement: $(tail -5 "$fx/err")"
[[ $(reported 51) == defer* && $(reported 52) == "defer its statements/n5.lean waits" && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "deferred statement: $(reported 51) / $(reported 52)"

# 5e. A statement landed earlier (its report lost) and its proof in the same claim: the proof lands on it.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "n6" > "$d/c/statements/n6.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c3)\n\nReceipt: 71 statements/n6.lean alice')" && git -C "$d/c" push -q origin main
earlier=$(git -C "$d/c" rev-parse HEAD); rm -rf "$d"
PAST=c3 claim <<'EOF'
71 statements/n6.lean alice n6
72/s71 proofs/n6.lean alice proof-of-n6
EOF
run || fail "recovered statement: $(tail -5 "$fx/err")"
[[ $(reported 71) == "landed $earlier" && $(reported 72) == "landed $(git --git-dir="$fx/origin.git" rev-parse main)" && $(git --git-dir="$fx/origin.git" rev-parse main) != "$earlier" ]] || fail "recovered statement: $(reported 71) / $(reported 72)"

# 5d. The claim lapsed (another run took its files): nothing lands.
setup; touch "$MOCK_SITE/lapsed"
echo "61 statements/l1.lean alice l1" | claim
run || fail "lapsed: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "a lapsed claim landed"

# 6. GitHub fails the push with a server error (an outage): the accepted files go back to the queue, keeping their
# receipt (a deferral, not a fault: the author did nothing wrong), with no count and no clock. The push is tried three
# times; then a probe (a push with no file) fails too, so it is GitHub: the run stops and no file is blamed.
hook() { printf '#!/bin/sh\n%s\n' "$1" > "$fx/origin.git/hooks/pre-receive"; chmod +x "$fx/origin.git/hooks/pre-receive"; }
sleep() { :; }; export -f sleep
setup
hook 'echo "remote: internal error" >&2; exit 1'
echo "31 statements/p1.lean alice p1" | claim
run || fail "refused push: $(tail -5 "$fx/err")"
[[ $(reported 31) == "defer the push to main failed ("*"a push with no file too: GitHub, not a file"* && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "refused push: $(reported 31)"
jq -e 'select(.seq == 31 and (.retryAt | length > 0) and (has("keep") | not))' "$MOCK_SITE/reports.log" > /dev/null || fail "refused push: no retry time, or a keep: $(cat "$MOCK_SITE/reports.log")"
(( $(grep -cE 'push [0-9]+ refused \(1 files, transient\)' "$fx/err") == 3 )) && grep -q 'push probe: failed' "$fx/err" && grep -q 'an outage; no file is blamed' "$fx/err" || fail "refused push: $(tail -6 "$fx/err")"

# every push failing (GitHub down) with several files: the same, nothing split, no file blamed
setup
hook 'echo "remote: Internal Server Error" >&2; exit 1'
claim <<'EOF'
38 statements/u1.lean alice u1
39 statements/u2.lean bob u2
40 statements/u3.lean carol u3
41 proofs/s2.lean dave proof-of-s2
EOF
run || fail "all refused: $(tail -5 "$fx/err")"
for s in 38 39 40 41; do jq -e --argjson s $s 'select(.seq == $s and .outcome == "defer" and (has("keep") | not))' "$MOCK_SITE/reports.log" > /dev/null || fail "all refused: receipt $s: $(reported $s) $(cat "$MOCK_SITE/reports.log")"; done
(( $(grep -cE 'push [0-9]+ refused' "$fx/err") == 3 )) && grep -q 'push probe: failed' "$fx/err" || fail "all refused: $(grep -cE 'push [0-9]+ refused' "$fx/err") pushes refused: $(tail -5 "$fx/err")"
# without a probe (SITE_PROBE_REF=none): no answer, so the run goes on splitting, down to single files (a group without a
# failing file would land); nothing lands on main, so each file that failed alone is kept "lone" (not counted; the site
# rejects it once the first of these is KEEP_LONE_HOURS old)
setup
hook 'echo "error: RPC failed; HTTP 502 curl 22 The requested URL returned error: 502" >&2; exit 1'
claim <<'EOF'
38 statements/u1.lean alice u1
39 statements/u2.lean bob u2
EOF
SITE_PROBE_REF=none run || fail "all refused (no probe): $(tail -5 "$fx/err")"
(( $(grep -cE 'push [0-9]+ refused' "$fx/err") == 9 )) && grep -q 'push probe: no answer' "$fx/err" && [[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "all refused (no probe): $(grep -cE 'push [0-9]+ refused' "$fx/err") pushes refused"
for s in 38 39; do jq -e --argjson s $s 'select(.seq == $s and .outcome == "defer" and .keep == "lone")' "$MOCK_SITE/reports.log" > /dev/null || fail "all refused (no probe): receipt $s: $(reported $s)"; done
# main closed to the job for a reason no file controls (a protected branch, a rule that changes come through a pull
# request; review of series2b: P3, X4), whatever the probe could do: the run stops at the first refusal, no keep
for msg in 'remote: error: GH006: Protected branch update failed for refs/heads/main.' \
           'remote: error: GH013: Repository rule violations found for refs/heads/main.\nremote: - Changes must be made through a pull request.'; do
  setup
  hook "while read -r old new ref; do [ \"\$ref\" = refs/heads/main ] && { printf '$msg\n' >&2; exit 1; }; done; exit 0"
  claim <<'EOF'
2 statements/a1.lean alice a1
3 statements/a2.lean alice a2
4 proofs/s2.lean bob proof-of-s2
EOF
  run || fail "main closed: $(tail -5 "$fx/err")"
  (( $(grep -cE 'push [0-9]+ refused \(3 files, closed\)' "$fx/err") == 1 && $(grep -cE 'push [0-9]+ refused' "$fx/err") == 1 )) || fail "main closed ($msg): $(tail -5 "$fx/err")"
  for s in 2 3 4; do jq -e --argjson s $s 'select(.seq == $s and .outcome == "defer" and (has("keep") | not) and (.reason | test("main refuses every push")))' "$MOCK_SITE/reports.log" > /dev/null || fail "main closed: receipt $s: $(reported $s)"; done
done

# 6a. One file GitHub refuses (a content rule): the claim is split until that file is alone; every other file lands
# (a statement with its proof, in order), the refused one keeps its place as a counted deferral (the site rejects it
# after KEEP_MAX of them); nothing else waits for it.
setup
cat > "$fx/origin.git/hooks/pre-receive" <<'EOF'
#!/bin/sh
while read -r old new ref; do
  for f in $(git diff --name-only "$old" "$new"); do
    if git show "$new:$f" | grep -q POISON; then echo "remote: error: GH013: Repository rule violations found for $f" >&2; exit 1; fi
  done
done
EOF
chmod +x "$fx/origin.git/hooks/pre-receive"
claim <<'EOF'
32 statements/q2.lean alice q2
33/s32 proofs/q2.lean alice proof-of-q2
34 statements/q3.lean mallory POISON
35 statements/q4.lean carol q4
36 proofs/s2.lean dave proof-of-s2
37/s34 proofs/q3.lean mallory proof-of-q3
EOF
sleep() { :; }; export -f sleep
run || fail "one refused file: $(tail -5 "$fx/err")"
unset -f sleep; rm -f "$fx/origin.git/hooks/pre-receive"
for s in 32 33 35 36; do [[ $(reported $s) == landed* ]] || fail "one refused file held back receipt $s: $(reported $s)"; done
[[ $(reported 34) == "defer the push to main was refused with this file alone"*"GH013"* ]] || fail "the refused file: $(reported 34)"
jq -e 'select(.seq == 34 and .keep == "count")' "$MOCK_SITE/reports.log" > /dev/null || fail "the refused file is not a counted deferral"
[[ $(reported 37) == "defer its statements/q3.lean waits" ]] || fail "the refused statement's proof: $(reported 37)"
! jq -e 'select(.seq != 34 and .keep)' "$MOCK_SITE/reports.log" > /dev/null || fail "an innocent file was counted"
! git --git-dir="$fx/origin.git" cat-file -e main:statements/q3.lean 2>/dev/null || fail "the refused file landed"
git --git-dir="$fx/origin.git" log --format=%s "$main0..main" | grep -qvE '^\[site\] [0-9]+ files \(claim c[0-9]+\)$' && fail "a landing commit not of the job's form"
for s in 32 33 35 36; do grep -q "^Receipt: $s " <(git --git-dir="$fx/origin.git" log --format=%B "$main0..main") || fail "no Receipt line for $s"; done

# 6c. Another author's refused files never cost a place or time (review of series2: E1, E2, E3). A content rule refuses
# every file with POISON in it; mallory's refused files come first in the claim (statements are pushed first). The
# probe shows GitHub takes pushes, the claim is split by author first, breadth first: every innocent file lands, each
# refused file is pushed alone and counted, and no file gets a clock ("time") or a count it did not earn.
poison_hook() {
cat > "$fx/origin.git/hooks/pre-receive" <<'H'
#!/bin/sh
while read -r old new ref; do
  for f in $(git diff --name-only "$old" "$new" 2>/dev/null); do
    if git show "$new:$f" | grep -q POISON; then echo "remote: error: GH013: Repository rule violations found for $f" >&2; exit 1; fi
  done
done
H
chmod +x "$fx/origin.git/hooks/pre-receive"
}
anon=0   # 1: the content rule's message names no file
probe_blocked_hook() {
cat > "$fx/origin.git/hooks/pre-receive" <<H
#!/bin/sh
z=0000000000000000000000000000000000000000
while read -r old new ref; do
  [ "\$ref" = refs/heads/main ] || { echo "remote: error: GH013: Repository rule violations found for \$ref: Cannot create, delete or force-push this ref" >&2; exit 1; }
  for f in \$(git diff --name-only "\$old" "\$new" 2>/dev/null); do
    if git show "\$new:\$f" | grep -q POISON; then
      if [ $anon = 1 ]; then echo "remote: error: GH013: Repository rule violations found for refs/heads/main: push contains a forbidden pattern" >&2
      else echo "remote: error: GH013: Repository rule violations found for \$f" >&2; fi
      exit 1
    fi
  done
done
H
chmod +x "$fx/origin.git/hooks/pre-receive"
}
innocents_ok() {  # $1 label, $2 the poison receipts (space separated): every other receipt landed, every poison one counted
  local s
  for s in $(jq -r '.seq' "$MOCK_SITE/reports.log" | sort -nu); do
    if [[ " $2 " == *" $s "* ]]; then
      jq -e --argjson s "$s" 'select(.seq == $s and .outcome == "defer" and .keep == "count")' "$MOCK_SITE/reports.log" > /dev/null || fail "$1: refused receipt $s: $(reported "$s")"
      ! git --git-dir="$fx/origin.git" cat-file -e "main:$(jq -r --argjson s "$s" '.[] | select(.seq == $s) | .path' "$MOCK_SITE/claim.served")" 2>/dev/null || fail "$1: refused receipt $s landed"
    else
      [[ $(reported "$s") == landed* ]] || fail "$1: innocent receipt $s did not land: $(reported "$s")"
    fi
  done
  ! jq -e 'select(.keep == "time")' "$MOCK_SITE/reports.log" > /dev/null || fail "$1: a file was kept by time: $(jq -c 'select(.keep == "time") | .seq' "$MOCK_SITE/reports.log" | tr '\n' ' ')"
  ! grep -q 'push probe' "$fx/err" || fail "$1: a probe for a decline (declines are never taken for an outage)"
}
sleep() { :; }; export -f sleep
# E1: four refused statements from mallory first, six files from four other authors after them
setup; poison_hook
claim <<'EOF'
1 statements/m1.lean mallory POISON-1
2 statements/m2.lean mallory POISON-2
3 statements/m3.lean mallory POISON-3
4 statements/m4.lean mallory POISON-4
5 statements/a1.lean alice a1
6 statements/a2.lean alice a2
7 proofs/s2.lean bob proof-of-s2
8 statements/c1.lean carol c1
9 statements/c2.lean carol c2
10 statements/d1.lean dave d1
EOF
run || fail "E1: $(tail -5 "$fx/err")"
(( $(jq -s 'length' "$MOCK_SITE/reports.log") == 10 )) || fail "E1: not every receipt reported"
innocents_ok E1 "1 2 3 4"
# E2: a claim of 60, two refused statements first
setup; poison_hook
{ echo "1 statements/m1.lean mallory POISON-1"; echo "2 statements/m2.lean mallory POISON-2"
  for i in $(seq 3 60); do echo "$i statements/x$i.lean u$i x$i"; done; } | claim
run || fail "E2: $(tail -5 "$fx/err")"
(( $(jq -s 'length' "$MOCK_SITE/reports.log") == 60 )) || fail "E2: not every receipt reported"
innocents_ok E2 "1 2"
# E3: seven refused files spread over 60 (every 8th): the push budget is not used up before every innocent file is tried
setup; poison_hook
{ for i in $(seq 1 60); do if (( i % 8 == 0 )); then echo "$i statements/m$i.lean mallory POISON-$i"; else echo "$i statements/x$i.lean u$i x$i"; fi; done; } | claim
run || fail "E3: $(tail -5 "$fx/err")"
innocents_ok E3 "8 16 24 32 40 48 56"
# E3 with seven refusing authors (one file each): whatever the budget leaves untried keeps its place with no count and
# no clock ("mark" at most: its submission is claimed after clean ones)
# (a rule naming no file: the split is by author, which takes more pushes)
setup; anon=1; probe_blocked_hook; anon=0
{ for i in $(seq 1 60); do if (( i % 8 == 0 )); then echo "$i statements/m$i.lean mallory$i POISON-$i"; else echo "$i statements/x$i.lean u$i x$i"; fi; done; } | claim
SITE_PUSH_MAX=20 run || fail "E3 (budget): $(tail -5 "$fx/err")"
! jq -e 'select(.keep and .keep != "mark" and (.seq % 8 != 0))' "$MOCK_SITE/reports.log" > /dev/null || fail "E3 (budget): an innocent file was kept with a count or clock"
jq -e 'select(.outcome == "landed")' "$MOCK_SITE/reports.log" > /dev/null || fail "E3 (budget): nothing landed"
jq -e 'select(.outcome == "defer" and (.keep // "mark") == "mark" and (.reason | test("not pushed alone")))' "$MOCK_SITE/reports.log" > /dev/null || fail "E3 (budget): no file left untried (raise the case): $(tail -3 "$fx/err")"
# A file the site reports refused before is pushed last and alone: everyone else lands in the first push; a proof of it
# (same author) waits for it; mallory's refused statement, pushed alone, is counted again
setup; poison_hook
claim <<'EOF'
1 statements/m1.lean mallory POISON-1
2/s1 proofs/m1.lean mallory proof-of-m1
3 statements/a1.lean alice a1
4/s3 proofs/a1.lean alice proof-of-a1
5 statements/c1.lean carol c1
EOF
jq '(.[] | select(.seq == 1)) |= . + {refused: 2}' "$MOCK_SITE/claim.json" > "$fx/c.json" && mv "$fx/c.json" "$MOCK_SITE/claim.json"
run || fail "refused before: $(tail -5 "$fx/err")"
for s in 3 4 5; do [[ $(reported $s) == landed* ]] || fail "refused before: receipt $s: $(reported $s)"; done
(( $(grep -cE 'push [0-9]+ refused' "$fx/err") == 1 )) || fail "refused before: $(grep -cE 'push [0-9]+ refused' "$fx/err") refusals (want 1: the file alone)"
(( $(git --git-dir="$fx/origin.git" rev-list --count "$main0..main") == 1 )) || fail "refused before: the others did not land in one push"
jq -e 'select(.seq == 1 and .keep == "count")' "$MOCK_SITE/reports.log" > /dev/null || fail "refused before: the refused file: $(reported 1)"
[[ $(reported 2) == "defer its statements/m1.lean waits" ]] || fail "refused before: its proof: $(reported 2)"
# The same with .github/site-kept-group on main ("1"): the files kept before go in ONE push after the others; when it is
# refused it is split as any group: the innocent ones land, the refused file alone is counted. Without the file, or with
# anything else in it, each alone, as before
kept_claim() {   # 1 POISON or not ($1), 2-4 kept before; 5, 6 fresh
  claim <<EOF
1 statements/k1.lean mallory $1
2 statements/k2.lean alice k2
3 statements/k3.lean bob k3
4 statements/k4.lean carol k4
5 statements/n1.lean dave n1
6 statements/n2.lean erin n2
EOF
  jq '(.[] | select(.seq <= 4)) |= . + {refused: 1}' "$MOCK_SITE/claim.json" > "$fx/c.json" && mv "$fx/c.json" "$MOCK_SITE/claim.json"
}
kept_switch() { mkdir -p "$fx/seed/.github"; printf "$1" > "$fx/seed/.github/site-kept-group"; git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm switch; git -C "$fx/seed" push -q "file://$fx/origin.git" main; main1=$(git --git-dir="$fx/origin.git" rev-parse main); }
sizes() { git --git-dir="$fx/origin.git" log --reverse --format=%s "$main1..main" | awk '/^\[site\]/ { print $2 }' | xargs; }
setup; kept_switch '1\n'; kept_claim k1; run || fail "kept group: $(tail -5 "$fx/err")"
[[ $(sizes) == "2 4" ]] || fail "kept group: files a push [$(sizes)], want [2 4]: $(tail -5 "$fx/err")"
for s in 1 2 3 4 5 6; do [[ $(reported $s) == landed* ]] || fail "kept group: receipt $s: $(reported $s)"; done
for v in '0\n' '1' '1\n\n'; do
  setup; kept_switch "$v"; kept_claim k1; run || fail "kept group [$v]: $(tail -5 "$fx/err")"
  [[ $(sizes) == "2 1 1 1 1" ]] || fail "kept group [$v]: files a push [$(sizes)], want each alone"
done
setup; poison_hook; kept_switch '1\n'; kept_claim POISON-1; run || fail "kept group, one refused: $(tail -5 "$fx/err")"
for s in 2 3 4 5 6; do [[ $(reported $s) == landed* ]] || fail "kept group, one refused: receipt $s: $(reported $s)"; done
[[ $(sizes) == 2* ]] && jq -e 'select(.seq == 1 and .keep == "count")' "$MOCK_SITE/reports.log" > /dev/null || fail "kept group, one refused: [$(sizes)], $(reported 1)"
! jq -e 'select(.seq != 1 and .keep)' "$MOCK_SITE/reports.log" > /dev/null || fail "kept group, one refused: an innocent file was kept"
# R1 (review of series2b: P1, P2, X1, X1b). The probe's refs cannot be pushed for a lasting reason (a ruleset that only
# allows main, restricts deletions, blocks force pushes) and a refused file is at the front of the claim: a decline is
# never taken for an outage (no probe is needed for it), so the claim is split, the innocent files land and the refused
# file is counted, run after run, until the site rejects it (KEEP_MAX; tests/submit.test.mjs).
for anon in 0 1; do
  setup; probe_blocked_hook
  claim <<'EOF'
1 statements/m1.lean mallory POISON-1
2 statements/a1.lean alice a1
3 statements/a2.lean alice a2
4 proofs/s2.lean bob proof-of-s2
5 statements/c1.lean carol c1
6 statements/d1.lean dave d1
EOF
  run || fail "R1 ($anon): $(tail -5 "$fx/err")"
  for s in 2 3 4 5 6; do [[ $(reported $s) == landed* ]] || fail "R1 ($anon): innocent receipt $s: $(reported $s)"; done
  jq -e 'select(.seq == 1 and .keep == "count")' "$MOCK_SITE/reports.log" > /dev/null || fail "R1 ($anon): the refused file is not counted: $(reported 1)"
  ! jq -e 'select(.seq != 1 and .keep)' "$MOCK_SITE/reports.log" > /dev/null || fail "R1 ($anon): an innocent file was kept"
  ! grep -q 'push probe' "$fx/err" || fail "R1 ($anon): a probe for a decline"
  # the next run: the refused file comes back (refused: 1) with a fresh innocent file: that lands at once, the refused
  # file is pushed last, alone, and counted again
  claim <<'EOF'
1 statements/m1.lean mallory POISON-1
7 statements/e1.lean erin e1
EOF
  jq '(.[] | select(.seq == 1)) |= . + {refused: 1}' "$MOCK_SITE/claim.json" > "$fx/c.json" && mv "$fx/c.json" "$MOCK_SITE/claim.json"
  : > "$MOCK_SITE/reports.log"; run || fail "R1 ($anon) run 2: $(tail -5 "$fx/err")"
  [[ $(reported 7) == landed* ]] && jq -e 'select(.seq == 1 and .keep == "count")' "$MOCK_SITE/reports.log" > /dev/null || fail "R1 ($anon) run 2: $(cat "$MOCK_SITE/reports.log")"
  # alone in its claim: the refusal naming it counts it; one naming no file, with no push to main landing in the run,
  # could be a rule refusing every push: "lone" (not counted; ended by the site after KEEP_LONE_HOURS; counted again in a
  # run where other files land, as in run 2)
  echo "1 statements/m1.lean mallory POISON-1" | claim
  : > "$MOCK_SITE/reports.log"; run || fail "R1 ($anon) run 3: $(tail -5 "$fx/err")"
  want=count; (( anon )) && want=lone
  jq -e --arg k $want 'select(.seq == 1 and .outcome == "defer" and (.keep // "none") == $k)' "$MOCK_SITE/reports.log" > /dev/null || fail "R1 ($anon) run 3: want $want: $(cat "$MOCK_SITE/reports.log")"
done
anon=0

# R2 (review of series2b: X2, X2b). A server error once on an innocent author's push alone, while a refused file forces
# a split: tried again, it lands; never counted. With sock puppets interleaved (a rule naming no file, so the split is
# by author) the same.
flake_hook() {   # $1 the file whose push ALONE fails once with a server error; POISON refused (naming no file if $anon)
cat > "$fx/origin.git/hooks/pre-receive" <<H
#!/bin/sh
d=\$(dirname "\$0")
while read -r old new ref; do
  files=\$(git diff --name-only "\$old" "\$new" 2>/dev/null)
  if [ "\$files" = "$1" ] && [ ! -f "\$d/flaked" ]; then touch "\$d/flaked"; echo "remote: Internal Server Error" >&2; exit 1; fi
  for f in \$files; do
    if git show "\$new:\$f" | grep -q POISON; then
      if [ $anon = 1 ]; then echo "remote: error: GH013: Repository rule violations found for refs/heads/main" >&2; else echo "remote: error: GH013: Repository rule violations found for \$f" >&2; fi
      exit 1
    fi
  done
done
H
chmod +x "$fx/origin.git/hooks/pre-receive"
}
setup; flake_hook statements/a1.lean
claim <<'EOF'
1 statements/m1.lean mallory POISON-1
2 statements/a1.lean alice a1
EOF
run || fail "R2: $(tail -5 "$fx/err")"
[[ $(reported 2) == landed* ]] && jq -e 'select(.seq == 1 and .keep == "count")' "$MOCK_SITE/reports.log" > /dev/null || fail "R2: $(cat "$MOCK_SITE/reports.log")"
grep -qE 'push [0-9]+ refused \(1 files, transient\)' "$fx/err" || fail "R2: alice's push alone did not fail once (raise the case): $(grep refused "$fx/err")"
anon=1; setup; flake_hook statements/c1.lean
claim <<'EOF'
1 statements/m1.lean mallory POISON-1
2 statements/a1.lean alice a1
3 statements/m2.lean puppet2 POISON-2
4 statements/b1.lean bob b1
5 statements/m3.lean puppet3 POISON-3
6 statements/c1.lean cat c1
EOF
run || fail "R2b: $(tail -5 "$fx/err")"
for s in 2 4 6; do [[ $(reported $s) == landed* ]] || fail "R2b: innocent receipt $s: $(reported $s)"; done
! jq -e 'select((.seq % 2 == 0) and .keep)' "$MOCK_SITE/reports.log" > /dev/null || fail "R2b: an innocent file was kept: $(cat "$MOCK_SITE/reports.log")"
grep -qE 'push [0-9]+ refused \(1 files, transient\)' "$fx/err" || fail "R2b: cat's push alone did not fail once (raise the case)"
anon=0

# R3. A file whose push always fails with a server error while GitHub takes everything else (the probe goes through):
# the claim is split on it, the other files land, and it is kept by time (bounded by the site), never counted.
setup
cat > "$fx/origin.git/hooks/pre-receive" <<'H'
#!/bin/sh
while read -r old new ref; do
  for f in $(git diff --name-only "$old" "$new" 2>/dev/null); do
    git show "$new:$f" | grep -q SLOW && { echo "remote: Internal Server Error" >&2; exit 1; }
  done
done
exit 0
H
chmod +x "$fx/origin.git/hooks/pre-receive"
claim <<'EOF'
1 statements/m1.lean mallory SLOW-1
2 statements/a1.lean alice a1
3 statements/b1.lean bob b1
EOF
run || fail "R3: $(tail -5 "$fx/err")"
[[ $(reported 2) == landed* && $(reported 3) == landed* ]] || fail "R3: $(cat "$MOCK_SITE/reports.log")"
jq -e 'select(.seq == 1 and .keep == "time")' "$MOCK_SITE/reports.log" > /dev/null || fail "R3: the failing file: $(reported 1)"
grep -q 'push probe: ok' "$fx/err" && [[ -z $(git --git-dir="$fx/origin.git" for-each-ref refs/heads/site-batch-probe*) ]] || fail "R3: probe: $(grep probe "$fx/err")"

# R4 (review of series2b: P4). GitHub goes down after the run's first landing: the refused file's push alone fails with
# server errors, the probe too: an outage; it is not counted, and nothing else is either.
setup; poison_hook
cat > "$fx/origin.git/hooks/pre-receive" <<'H'
#!/bin/sh
d=$(dirname "$0")
while read -r old new ref; do
  [ -f "$d/down" ] && { echo "remote: Internal Server Error" >&2; exit 1; }
  for f in $(git diff --name-only "$old" "$new" 2>/dev/null); do
    if git show "$new:$f" | grep -q POISON; then echo "remote: error: GH013: Repository rule violations found for $f" >&2; exit 1; fi
  done
done
H
printf '#!/bin/sh\nwhile read -r old new ref; do [ "$ref" = refs/heads/main ] && touch "$(dirname "$0")/down"; done; exit 0\n' > "$fx/origin.git/hooks/post-receive"
chmod +x "$fx/origin.git/hooks/pre-receive" "$fx/origin.git/hooks/post-receive"
claim <<'EOF'
1 statements/m1.lean mallory POISON-1
2 statements/a1.lean alice a1
3 statements/b1.lean bob b1
EOF
run || fail "R4: $(tail -5 "$fx/err")"
[[ $(reported 2) == landed* && $(reported 3) == landed* ]] || fail "R4: $(cat "$MOCK_SITE/reports.log")"
! jq -e 'select(.keep)' "$MOCK_SITE/reports.log" > /dev/null || fail "R4: a file was kept in an outage: $(cat "$MOCK_SITE/reports.log")"
grep -q 'push probe: failed' "$fx/err" && grep -q 'an outage' "$fx/err" || fail "R4: $(tail -4 "$fx/err")"
rm -f "$fx/origin.git/hooks/post-receive"

# B1 (review of series2c: X2b, X1b). Files whose push fails with a server error while main takes the others, more of
# them than the probe cap (SITE_PROBES), or with no probe at all: a probe cap reached, or no probe, is not an outage;
# a landing on main shows GitHub takes pushes. Every innocent file lands; the failing files are kept by time (bounded),
# never counted.
slow_hook() {
cat > "$fx/origin.git/hooks/pre-receive" <<'H'
#!/bin/sh
while read -r old new ref; do
  [ "$ref" = refs/heads/main ] || continue
  for f in $(git diff --name-only "$old" "$new" 2>/dev/null); do git show "$new:$f" | grep -q SLOW && { echo "remote: Internal Server Error" >&2; exit 1; }; done
done
exit 0
H
chmod +x "$fx/origin.git/hooks/pre-receive"
}
setup; slow_hook
{ for k in $(seq 1 12); do if (( k % 3 == 1 )); then echo "$k statements/p$k.lean m$k SLOW-$k"; else echo "$k statements/i$k.lean u$k i$k"; fi; done; } | claim
SITE_PROBES=1 run || fail "B1 (cap): $(tail -5 "$fx/err")"
for k in $(seq 1 12); do
  if (( k % 3 == 1 )); then jq -e --argjson s $k 'select(.seq == $s and .outcome == "defer" and (.keep // "time") == "time")' "$MOCK_SITE/reports.log" > /dev/null || fail "B1 (cap): failing receipt $k: $(reported $k)"
  else [[ $(reported $k) == landed* ]] || fail "B1 (cap): innocent receipt $k: $(reported $k)"; fi
done
jq -e 'select(.keep == "time")' "$MOCK_SITE/reports.log" > /dev/null || fail "B1 (cap): no failing file kept by time"
grep -q 'push probe: cap reached' "$fx/err" && ! grep -q 'an outage' "$fx/err" || fail "B1 (cap): $(grep probe "$fx/err" | tail -3)"
setup; slow_hook
claim <<'EOF'
1 statements/m1.lean mallory SLOW-1
2 statements/a1.lean alice a1
3 statements/b1.lean bob b1
4 statements/c1.lean carol c1
EOF
SITE_PROBE_REF=none run || fail "B1 (no probe): $(tail -5 "$fx/err")"
for s in 2 3 4; do [[ $(reported $s) == landed* ]] || fail "B1 (no probe): innocent receipt $s: $(reported $s)"; done
jq -e 'select(.seq == 1 and .keep == "time")' "$MOCK_SITE/reports.log" > /dev/null || fail "B1 (no probe): $(reported 1)"

# B2 (review of series2c: X4). Main fails every push with a server error while other refs take pushes (the probe goes
# through): no push to main landed, so no file is counted or put on the day's clock; each kept "lone" (ended by the site
# only if this lasts KEEP_LONE_HOURS).
setup
hook 'while read -r old new ref; do [ "$ref" = refs/heads/main ] && { echo "remote: Internal Server Error" >&2; exit 1; }; done; exit 0'
claim <<'EOF'
1 statements/a1.lean alice a1
2 statements/b1.lean bob b1
3 statements/c1.lean carol c1
EOF
run || fail "B2: $(tail -5 "$fx/err")"
grep -q 'push probe: ok' "$fx/err" || fail "B2: the probe did not go through (raise the case)"
for s in 1 2 3; do jq -e --argjson s $s 'select(.seq == $s and .outcome == "defer" and .keep == "lone")' "$MOCK_SITE/reports.log" > /dev/null || fail "B2: receipt $s: $(reported $s)"; done

# B3 (review of series2c: X3). Rules on main that refuse every push for a reason no file controls (the merge queue,
# signed commits, code scanning) are "closed": no keep; one not recognised, refusing every push without naming a file,
# with no push to main landing in the run, is not counted either: "lone".
for why in "Changes must be made through the merge queue" "Commits must have verified signatures." "Code scanning is waiting for results from CodeQL for the commits" "Some rule no one listed"; do
  setup
  hook "while read -r old new ref; do [ \"\$ref\" = refs/heads/main ] || continue; printf 'error: GH013: Repository rule violations found for refs/heads/main.\n\n- $why\n' >&2; exit 1; done"
  claim <<'EOF'
1 statements/a1.lean alice a1
2 statements/b1.lean bob b1
3 statements/c1.lean carol c1
EOF
  run || fail "B3 ($why): $(tail -5 "$fx/err")"
  want=none; [[ $why == Some* ]] && want=lone
  for s in 1 2 3; do jq -e --argjson s $s --arg k $want 'select(.seq == $s and .outcome == "defer" and (.keep // "none") == $k)' "$MOCK_SITE/reports.log" > /dev/null || fail "B3 ($why): receipt $s: $(reported $s)"; done
  [[ $why == Some* ]] || (( $(grep -cE 'push [0-9]+ refused \(3 files, closed\)' "$fx/err") == 1 )) || fail "B3 ($why): not closed: $(grep refused "$fx/err" | head -2)"
done

# B4 (review of series2c: X5). A pushed path that is a prefix of another refused one, the refused one ending in a word
# that would read as "closed" or as a race: the paths are taken out longest first, so it stays a decline of that file.
for tail in GH006 non-fast-forward; do
  setup
  hook 'while read -r old new ref; do [ "$ref" = refs/heads/main ] || continue; for f in $(git diff --name-only "$old" "$new" 2>/dev/null); do git show "$new:$f" | grep -q POISON && { printf "error: GH013: Repository rule violations found for refs/heads/main.\n- GITHUB PUSH PROTECTION\n  - path: %s:1\n" "$f" >&2; exit 1; }; done; done; exit 0'
  claim <<EOF
1 statements/x.lean mallory x
2 statements/x.lean-$tail.lean mallory2 POISON
3 statements/a1.lean alice a1
EOF
  run || fail "B4 ($tail): $(tail -5 "$fx/err")"
  [[ $(reported 1) == landed* && $(reported 3) == landed* ]] && jq -e 'select(.seq == 2 and .keep == "count")' "$MOCK_SITE/reports.log" > /dev/null || fail "B4 ($tail): $(cat "$MOCK_SITE/reports.log")"
done

# B5. A push that keeps racing (another writer always ahead, or a message that reads as a race): after five races in a
# row it is a transient failure, so the run ends, bounded, and the file is not counted ("lone").
setup
hook 'echo "remote: error: failed to push some refs: non-fast-forward" >&2; exit 1'
echo "1 statements/a1.lean alice a1" | claim
run || fail "B5: $(tail -5 "$fx/err")"
n=$(grep -cE 'push [0-9]+ refused' "$fx/err")
(( n >= 5 && n <= 15 )) && grep -qE 'push 5 refused \(1 files, transient\)' "$fx/err" || fail "B5: $(grep -c refused "$fx/err") refusals: $(grep refused "$fx/err" | tail -3)"
jq -e 'select(.seq == 1 and .outcome == "defer" and .keep == "lone")' "$MOCK_SITE/reports.log" > /dev/null || fail "B5: $(reported 1)"

# B5b. .github/site-race-whole on main ("1"): a push refused because another writer moved main is not counted: after seven
# such refusals in a row the group of three still lands in ONE push (without the file, the fifth is read as a server error).
# Main not moved between the refusals: counted, as in B5
race_switch() { mkdir -p "$fx/seed/.github"; printf "$1" > "$fx/seed/.github/site-race-whole"; git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm switch; git -C "$fx/seed" push -q "file://$fx/origin.git" main; }
three() { claim <<EOF
1 statements/a1.lean alice a1
2 statements/a2.lean bob a2
3 statements/a3.lean carol a3
EOF
}
# (the hook: another writer's commit on main first, then the refusal; $1 times)
moving() { rm -f "$fx/moved"; hook 'cat > /dev/null; f='"$fx"'/moved; echo x >> $f; [ "$(wc -l < $f)" -gt '"$1"' ] && exit 0
unset GIT_QUARANTINE_PATH GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES
git update-ref refs/heads/main "$(echo other | git commit-tree "main^{tree}" -p main)"
echo "remote: error: failed to push some refs: non-fast-forward" >&2; exit 1'; }
( sleep() { command sleep 0.1; }; export -f sleep
setup; race_switch '1\n'; three; moving 7; run || fail "B5b: $(tail -5 "$fx/err")"
n=$(grep -cE 'push [0-9]+ refused \(3 files, race\)' "$fx/err")
(( n == 7 )) && ! grep -q transient "$fx/err" && grep -q 'landed 3 files' "$fx/err" || fail "B5b: $n races: $(grep -E 'refused|landed|probe' "$fx/err")"
setup; race_switch '0\n'; three; moving 7; run || fail "B5b (0): $(tail -5 "$fx/err")"
grep -qE 'push 5 refused \(3 files, transient\)' "$fx/err" || fail "B5b (0): $(grep -E 'refused|landed|probe' "$fx/err")"
setup; race_switch '1\n'; echo "1 statements/a1.lean alice a1" | claim; hook 'echo "remote: error: failed to push some refs: non-fast-forward" >&2; exit 1'; run || fail "B5b (still): $(tail -5 "$fx/err")"
grep -qE 'push 5 refused \(1 files, transient\)' "$fx/err" || fail "B5b (still): $(grep -E 'refused|landed|probe' "$fx/err")"
exit $FAILS ); FAILS=$?

# B6 (review of series2c, round 5: x6). One submission whose files all fail alone, a refusal naming no file, nothing else
# in the claim: no file is counted, every one is kept "lone", so the site ends them (KEEP_LONE_HOURS) and claims them
# after fresher submissions (tests/submit.test.mjs).
setup
hook 'while read -r old new ref; do [ "$ref" = refs/heads/main ] || continue; for f in $(git diff --name-only "$old" "$new" 2>/dev/null); do git show "$new:$f" | grep -q POISON && { echo "error: GH013: Repository rule violations found for refs/heads/main. - Push rejected by a content rule" >&2; exit 1; }; done; done; exit 0'
for k in 1 2 3 4 5 6; do echo "$k statements/m$k.lean bob POISON-$k"; done | claim
run || fail "B6: $(tail -5 "$fx/err")"
(( $(jq -s '[.[] | select(.outcome == "defer" and .keep == "lone")] | length' "$MOCK_SITE/reports.log") == 6 )) || fail "B6: $(jq -c '{seq, keep}' "$MOCK_SITE/reports.log" | tr '\n' ' ')"

# A small landing leaves the first seconds of an opening to a larger one (.github/site-larger-first, tools/site_batch.sh
# small_hold; its times short here): it lands after them; without the file, right after the push gap
small() {  # <the file's content, - none>: one file, the last [site] landing just now, a gap of 15 s and 20 s more
  setup; sed -i 's/ SMALL_WAIT=75 / SMALL_WAIT=20 /' "$fx/repo/tools/site_batch.sh"
  mkdir -p "$fx/seed/.github"; [[ $1 == - ]] || printf "$1" > "$fx/seed/.github/site-larger-first"
  git -C "$fx/seed" add -A; git -C "$fx/seed" commit -q --allow-empty -m "[site] 9 files (claim c0)"; git -C "$fx/seed" push -q "file://$fx/origin.git" main; t0=$(date +%s)
  echo "1 statements/a1.lean alice a1" | claim
  BATCH_PUSH_GAP=15 BATCH_STARVED_GAP=0 run || fail "small landing [$1]: $(tail -5 "$fx/err")"
  [[ $(reported 1) == landed* ]] || fail "small landing [$1]: $(reported 1)"
}
small '1\n'; t1=$(git --git-dir="$fx/origin.git" log -1 --format=%ct main)
grep -q "a small landing: this opening left to a larger one" "$fx/err" && (( t1 - t0 >= 34 )) || fail "small landing held: $(( t1 - t0 )) s after, $(grep -E 'gap|small' "$fx/err")"
small -; t1=$(git --git-dir="$fx/origin.git" log -1 --format=%ct main); (( t1 - t0 >= 14 )) || fail "small landing without the file: $(( t1 - t0 )) s after"
! grep -q "a small landing" "$fx/err" || fail "small landing without the file: held"

# B7 (review of series2c, round 6: x8, x8b). A refusal naming EVERY pushed file (push protection on each): each is
# pushed alone at once and counted; those the push budget does not reach are kept "lone" when the refused push held
# only their author's files, else "mark" (the site claims them after clean submissions); never no keep.
named_hook() {
cat > "$fx/origin.git/hooks/pre-receive" <<'H'
#!/bin/sh
while read -r old new ref; do
  [ "$ref" = refs/heads/main ] || continue
  bad=""; for f in $(git diff --name-only "$old" "$new" 2>/dev/null); do git show "$new:$f" | grep -q POISON && bad="$bad $f"; done
  [ -n "$bad" ] && { echo "error: GH013: Repository rule violations found for refs/heads/main." >&2; for f in $bad; do echo "    - path: $f:1" >&2; done; exit 1; }
done
exit 0
H
chmod +x "$fx/origin.git/hooks/pre-receive"
}
setup; named_hook
for k in $(seq 1 10); do echo "$k statements/m$k.lean bob POISON-$k"; done | claim
SITE_PUSH_MAX=6 run || fail "B7: $(tail -5 "$fx/err")"
(( $(jq -s '[.[] | select(.keep == "count")] | length' "$MOCK_SITE/reports.log") == 5 && $(jq -s '[.[] | select(.keep == "lone")] | length' "$MOCK_SITE/reports.log") == 5 )) || fail "B7 (one author): $(jq -c '{seq, keep}' "$MOCK_SITE/reports.log" | tr '\n' ' ')"
setup; named_hook
for k in $(seq 1 10); do echo "$k statements/m$k.lean bob$(( k % 2 )) POISON-$k"; done | claim
SITE_PUSH_MAX=6 run || fail "B7 (two authors): $(tail -5 "$fx/err")"
(( $(jq -s '[.[] | select(.keep == "count")] | length' "$MOCK_SITE/reports.log") == 5 && $(jq -s '[.[] | select(.keep == "mark")] | length' "$MOCK_SITE/reports.log") == 5 )) || fail "B7 (two authors): $(jq -c '{seq, keep}' "$MOCK_SITE/reports.log" | tr '\n' ' ')"
unset -f sleep; rm -f "$fx/origin.git/hooks/pre-receive"

# 6d. A split: the statement lands in one push, another commit changes it on main, then its proof's push comes. What
# this run landed is no change under its checks only while main holds the version it checked: changed since, the proof
# (checked against the old statement) does not land; it goes back in its place to be checked again (no keep).
setup
cat > "$fx/origin.git/hooks/pre-receive" <<'EOF'
#!/bin/sh
# (a rule refusing, naming no file, a push that adds the statement and its proof at once: the job splits them)
while read -r old new ref; do
  f=$(git diff --name-only "$old" "$new")
  if echo "$f" | grep -qx statements/r1.lean && echo "$f" | grep -qx proofs/r1.lean; then echo "remote: error: GH013: Repository rule violations found" >&2; exit 1; fi
done
EOF
cat > "$fx/origin.git/hooks/post-receive" <<EOF
#!/bin/sh
# right after the statement lands: someone else's commit changes it on main
while read -r old new ref; do
  [ "\$ref" = refs/heads/main ] && [ ! -e "$fx/r1-changed" ] || continue
  git cat-file -e "\$new:statements/r1.lean" 2>/dev/null && ! git cat-file -e "\$old:statements/r1.lean" 2>/dev/null || continue
  touch "$fx/r1-changed"
  b=\$(echo "r1, corrected by someone else" | git hash-object -w --stdin)
  GIT_INDEX_FILE="$fx/r1.idx" git read-tree "\$new" && GIT_INDEX_FILE="$fx/r1.idx" git update-index --cacheinfo "100644,\$b,statements/r1.lean" &&
    c=\$(GIT_INDEX_FILE="$fx/r1.idx" git write-tree) && c=\$(git commit-tree "\$c" -p "\$new" -m "a pull request changes r1") &&
    git update-ref refs/heads/main "\$c" "\$new"
  rm -f "$fx/r1.idx"
done
EOF
chmod +x "$fx/origin.git/hooks/pre-receive" "$fx/origin.git/hooks/post-receive"; rm -f "$fx/r1-changed"
claim <<'EOF'
51 statements/r1.lean alice r1
52/s51 proofs/r1.lean alice proof-of-r1
EOF
run || fail "changed after it landed: $(tail -5 "$fx/err")"
rm -f "$fx/origin.git/hooks/pre-receive" "$fx/origin.git/hooks/post-receive"
[[ -e $fx/r1-changed && $(reported 51) == landed* ]] || fail "changed after it landed: the statement did not land first: $(reported 51)"
[[ $(reported 52) == "defer statements/r1.lean changed on main after it landed"* ]] || fail "a proof landed on a statement changed after its check: $(reported 52)"
! git --git-dir="$fx/origin.git" cat-file -e main:proofs/r1.lean 2>/dev/null || fail "the proof is on main"
! jq -e 'select(.seq == 52 and .keep)' "$MOCK_SITE/reports.log" > /dev/null || fail "changed after it landed: a keep for the proof"

# 6b. Main moves under the check (a proof's statement changes; another file's path is taken by a pull request): not the
# author's doing, so both keep their receipts (deferred and checked again), nothing lands.
setup
cat > "$fx/check-moving.sh" <<EOF
#!/usr/bin/env bash
if [[ ! -f "$fx/moved" ]]; then
  touch "$fx/moved"; d=\$(mktemp -d); git clone -q "file://$fx/origin.git" "\$d/c"
  echo "s2 changed" > "\$d/c/statements/s2.lean"; echo "theirs" > "\$d/c/statements/m2.lean"
  git -C "\$d/c" add -A && git -C "\$d/c" commit -qm "a pull request" && git -C "\$d/c" push -q origin main; rm -rf "\$d"
fi
exec bash "$fx/check.sh" "\$@"
EOF
rm -f "$fx/moved"
claim <<'EOF'
81 proofs/s2.lean bob proof-of-s2
82 statements/m2.lean gina mine
EOF
CHECK="$fx/check-moving.sh" run || fail "main moved: $(tail -5 "$fx/err")"
[[ $(reported 81) == "defer statements/s2.lean changed on main while this file was checked"* ]] || fail "main moved (statement): $(reported 81)"
[[ $(reported 82) == "defer statements/m2.lean changed on main while this file was checked"* ]] || fail "main moved (path): $(reported 82)"
[[ $(git --git-dir="$fx/origin.git" log -1 --format=%s main) == "a pull request" ]] || fail "main moved: something landed"

# 7. The credit sweep: a landed file whose statement is old is credited; a proof of a fresh statement stays held.
setup
claim <<'EOF'
41 statements/f1.lean alice f1
42/s41 proofs/f1.lean alice proof-of-f1
43 proofs/s2.lean bob proof-of-s2
EOF
run || fail "sweep setup: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
rm -f "$MOCK_SITE/verdicts.log" "$MOCK_SITE/credits.log"
jq -n --arg c "$tip" '[{seq: 42, path: "proofs/f1.lean", landedSha: $c}, {seq: 43, path: "proofs/s2.lean", landedSha: $c}]' > "$MOCK_SITE/owed.json"
run --sweep || fail "sweep: $(tail -5 "$fx/err")"
jq -e 'select(.receipt == 43)' "$MOCK_SITE/verdicts.log" > /dev/null && ! jq -e 'select(.receipt == 42)' "$MOCK_SITE/verdicts.log" > /dev/null || fail "sweep credit: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"
jq -e 'select(.seq == 43 and .credit == "ok")' "$MOCK_SITE/credits.log" > /dev/null && jq -e 'select(.seq == 42 and .credit == "held")' "$MOCK_SITE/credits.log" > /dev/null || fail "sweep states: $(cat "$MOCK_SITE/credits.log")"
HOLD_HOURS=0 run --sweep || fail "sweep due: $(tail -5 "$fx/err")"
jq -e 'select(.receipt == 42)' "$MOCK_SITE/verdicts.log" > /dev/null || fail "held credit not sent once due"

# 8. The job's clone is blob-less and GitHub cannot serve a blob (GIT_NO_LAZY_FETCH=1 stands for the lazy fetch failing):
# whether a landed file replaced one on main is read from the trees, never from a blob, so a recovered replacement
# (main path and sweep) is still credited as "modified", not as a new solve (review of landing, 1).
setup
git --git-dir="$fx/origin.git" config uploadpack.allowFilter true
rm -rf "$fx/ws"; GIT_NO_LAZY_FETCH=0 git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/proofs"; printf '%s' "long proof of s2" > "$d/c/proofs/s2.lean"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "s2 proof" && git -C "$d/c" push -q origin main
printf '%s' "short" > "$d/c/proofs/s2.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c2)\n\nReceipt: 8 proofs/s2.lean alice')" && git -C "$d/c" push -q origin main
shorter=$(git -C "$d/c" rev-parse HEAD); rm -rf "$d"
GIT_NO_LAZY_FETCH=0 git -C "$fx/ws" fetch -q origin && GIT_NO_LAZY_FETCH=0 git -C "$fx/ws" checkout -q -B main origin/main
echo "8 proofs/s2.lean alice short" | PAST=c2 claim
GIT_NO_LAZY_FETCH=1 run || fail "partial clone recovery: $(tail -5 "$fx/err")"
[[ $(reported 8) == "landed $shorter" ]] || fail "partial clone recovery: $(reported 8)"
jq -e 'select(.receipt == 8 and .status == "modified")' "$MOCK_SITE/verdicts.log" > /dev/null || fail "partial clone: a recovered replacement credited as new: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"
rm -f "$MOCK_SITE/verdicts.log"
jq -n --arg c "$shorter" '[{seq: 8, path: "proofs/s2.lean", landedSha: $c}]' > "$MOCK_SITE/owed.json"
GIT_NO_LAZY_FETCH=1 run --sweep || fail "partial clone sweep: $(tail -5 "$fx/err")"
jq -e 'select(.receipt == 8 and .status == "modified")' "$MOCK_SITE/verdicts.log" > /dev/null || fail "partial clone: the sweep credited a replacement as new: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"

# 9. Renew the lease during a long check. Release the first 60 s timer once the checker starts.
# The real renewal must reach the mock site before the checker finishes. Later timers sleep normally.
setup
mkdir -p "$fx/renew"
cat > "$fx/renew/sleep" <<'EOF'
#!/usr/bin/env bash
if [[ $1 == 60 && ! -e $MOCK_SITE/released ]]; then
  # The timer starts before the checker. Allow the full interval for slow setup.
  for i in {1..600}; do
    if [[ -e $MOCK_SITE/checking ]]; then touch "$MOCK_SITE/released"; exit 0; fi
    /bin/sleep 0.1
  done
  exit 1
fi
# exec keeps this PID. A removed renewal.pid alone cannot prove the timer stopped.
if [[ $1 == 60 ]]; then echo "$$" > "$MOCK_SITE/timer.pid"; fi
exec /bin/sleep "$@"
EOF
chmod +x "$fx/renew/sleep"
cat > "$fx/check-slow.sh" <<EOF
#!/usr/bin/env bash
echo '{"check": "begin"}' >> "$MOCK_SITE/requests.log"
touch "$MOCK_SITE/checking"
for i in {1..600}; do
  grep -q '"action": "renew"' "$MOCK_SITE/requests.log" && break
  command sleep 0.1
done
echo '{"check": "done"}' >> "$MOCK_SITE/requests.log"
exec bash "$fx/check.sh" "\$@"
EOF
echo "101 statements/slow.lean alice slow" | claim
PATH="$fx/renew:$PATH" CHECK="$fx/check-slow.sh" SITE_RENEW_SECONDS=1 run || fail "slow checks: $(tail -5 "$fx/err")"
[[ -e $MOCK_SITE/released ]] || fail "SITE_RENEW_SECONDS=1 was not clamped to 60"
[[ ! -e $fx/bc/renewal.pid ]] || fail "the renewal was not stopped and waited for at the run's end"
awk '/"check": "begin"/ { c = 1 } c && /"action": "renew"/ { r = 1 } /"check": "done"/ { d = 1; exit } END { exit !(r && d) }' "$MOCK_SITE/requests.log" ||
  fail "no renewal during the check: $(grep -oE '"(action|check)": "[a-z]+"' "$MOCK_SITE/requests.log" | tr '\n' ' ')"
[[ $(reported 101) == landed* ]] || fail "slow checks: $(reported 101)"
command sleep 2; n=$(grep -c '"action": "renew"' "$MOCK_SITE/requests.log"); command sleep 2
[[ $(grep -c '"action": "renew"' "$MOCK_SITE/requests.log") == "$n" ]] || fail "the renewal outlived the run"
if [[ -s $MOCK_SITE/timer.pid ]] && ps -p "$(<"$MOCK_SITE/timer.pid")" -o stat= | grep -q '^[^Z]'; then
  fail "a live renewal timer outlasted the run"
fi
(( n <= 4 )) || fail "renewed $n times during a single slow check"
# a value that is not a whole number of seconds is not taken (else a renewal loop with no pause)
echo "102 statements/slow2.lean alice slow2" | claim
SITE_RENEW_SECONDS=0.0 run || fail "bad SITE_RENEW_SECONDS: $(tail -5 "$fx/err")"
(( $(grep -c '"action": "renew"' "$MOCK_SITE/requests.log") < n + 10 )) || fail "a non-numeric SITE_RENEW_SECONDS hammered the site"
# each process's answer from the site in a file of its own (the renewal calls the site while the run does)
grep -qF 'ao="$BC/api.$BASHPID.out"' "$here/tools/site_batch.sh" || fail "queue_api's answer file is shared between the run and its renewal"

# 9b. The run's deadline (SITE_DEADLINE, from tools/batch_pr.sh): no check is started that could not end before it
# (SITE_CHECK_MAX), the files checked are still pushed and reported, the others go back in their place (no keep); and
# with no time for a claim's checks, nothing is claimed.
setup
cat > "$fx/check-deadline.sh" <<EOF
#!/usr/bin/env bash
echo "\$3" >> "$MOCK_SITE/checked"
exec bash "$fx/check.sh" "\$@"
EOF
claim <<'EOF'
141 statements/dl.lean alice dl
142 proofs/s2.lean bob proof-of-s2
EOF
# Allow 120 s for slow setup. Charge 125 s once the checker starts, leaving at most
# 175 s to land 141, five seconds short of another 180 s check. Keep the unrelated
# pre-claim main sync out of this window as it was with the shorter deadline.
(
  date() {
    if [[ $* == +%s && -e $MOCK_SITE/checked ]]; then echo "$(( $(command date +%s) + 125 ))"
    else command date "$@"; fi
  }
  export -f date
  CHECK="$fx/check-deadline.sh" SITE_DEADLINE=$(( $(date +%s) + 300 )) SITE_CHECK_MAX=180 SITE_MAIN_SYNC_SECONDS=0 run
) || fail "deadline: $(tail -5 "$fx/err")"
[[ $(reported 141) == landed* ]] || fail "deadline: a file checked in time was not landed: $(reported 141)"
[[ $(reported 142) == "defer the run's deadline came before this file was checked"* ]] || fail "deadline: $(reported 142)"
jq -e 'select(.seq == 142 and (has("keep") | not))' "$MOCK_SITE/reports.log" > /dev/null || fail "deadline: a keep for a file never checked"
echo "143 statements/dl2.lean alice dl2" | claim
SITE_DEADLINE=$(( $(date +%s) + 60 )) run || fail "deadline, no claim: $(tail -5 "$fx/err")"
[[ $(cat "$MOCK_SITE/checked") == 141 ]] || fail "deadline: only receipt 141 should be checked"
[[ $(grep -c '"action": "claim"' "$MOCK_SITE/requests.log") == 1 ]] || fail "deadline: unexpected claim count"
[[ -e $MOCK_SITE/claim.json ]] || fail "deadline: a claim was taken with no time for its checks"

# 10. GitHub takes the push but the answer is lost (and ls-remote fails too): the next attempt finds the landing on main
# and reports and credits it, instead of sending the files back to be checked again (review of landing, 3) -- alone,
# and in a group of several files.
setup
mkdir -p "$fx/lostbin"
cat > "$fx/lostbin/timeout" <<'EOF'
#!/usr/bin/env bash
while [[ $1 == -* ]]; do [[ $1 == -k ]] && shift; shift; done; shift
if [[ " $* " == *" push "* && " $* " == *"refs/heads/main"* ]]; then "$@" > /dev/null 2>&1; echo "error: RPC failed; HTTP 502 curl 22" >&2; exit 1; fi
if [[ " $* " == *" ls-remote "* ]]; then exit 128; fi
exec "$@"
EOF
chmod +x "$fx/lostbin/timeout"
echo "111 statements/ack.lean alice ack" | claim
PATH="$fx/lostbin:$PATH" run || fail "lost push answer: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $tip != "$main0" && $(reported 111) == "landed $tip" ]] || fail "lost push answer: $(reported 111)"
jq -e 'select(.receipt == 111)' "$MOCK_SITE/verdicts.log" > /dev/null || fail "lost push answer: not credited"
(( $(git --git-dir="$fx/origin.git" rev-list --count "$main0..main") == 1 )) || fail "lost push answer: pushed again"
setup
claim <<'EOF'
112 statements/ack2.lean alice ack2
113/s112 proofs/ack2.lean alice proof-of-ack2
114 statements/ack3.lean bob ack3
EOF
PATH="$fx/lostbin:$PATH" run || fail "lost push answer (group): $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(reported 112) == "landed $tip" && $(reported 113) == "landed $tip" && $(reported 114) == "landed $tip" ]] ||
  fail "lost push answer (group): $(reported 112) / $(reported 113) / $(reported 114)"
grep -q 'found on main: the push.s answer was lost' "$fx/err" || fail "lost push answer (group): not logged"

# 10c. The same with the push budget spent by that push (SITE_PUSH_MAX=1): no attempt follows, so the landing is found by
# the one more fetch of main after the loop.
setup
echo "115 statements/ack5.lean alice ack5" | claim
PATH="$fx/lostbin:$PATH" SITE_PUSH_MAX=1 run || fail "lost push answer, last push: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $tip != "$main0" && $(reported 115) == "landed $tip" ]] || fail "lost push answer, last push: $(reported 115)"

# 11. The ledger refuses a credit for good (unknown problem, bad reduction...): recorded as refused, not owed (owed is
# sent again every two hours, forever) (review of landing, 4). Any other failure stays owed.
setup; echo unknown_problem > "$MOCK_SITE/verdict_error"
echo "121 statements/unknown.lean alice unknown" | claim
run || fail "refused credit: $(tail -5 "$fx/err")"
jq -e 'select(.seq == 121 and .credit == "refused")' "$MOCK_SITE/credits.log" > /dev/null || fail "refused credit: $(cat "$MOCK_SITE/credits.log" 2>/dev/null)"
setup; echo busy > "$MOCK_SITE/verdict_error"
echo "122 statements/busy.lean alice busy" | claim
run || fail "credit not recorded: $(tail -5 "$fx/err")"
jq -e 'select(.seq == 122 and .credit == "owed")' "$MOCK_SITE/credits.log" > /dev/null || fail "credit not recorded: $(cat "$MOCK_SITE/credits.log" 2>/dev/null)"
# not_formalized_yet comes from the Worker's build-time catalogue (app/api/verdict/route.ts): a statement formalized
# after the last deploy is known at a later one, so the credit stays owed (the sweep sends it again), never refused
setup; echo not_formalized_yet > "$MOCK_SITE/verdict_error"
echo "123 statements/later.lean alice later" | claim
run || fail "not formalized yet: $(tail -5 "$fx/err")"
jq -e 'select(.seq == 123 and .credit == "owed")' "$MOCK_SITE/credits.log" > /dev/null &&
  ! jq -e 'select(.seq == 123 and .credit == "refused")' "$MOCK_SITE/credits.log" > /dev/null ||
  fail "not formalized yet: not owed: $(cat "$MOCK_SITE/credits.log" 2>/dev/null)"
rm -f "$MOCK_SITE/verdict_error"

# 8b. The sweep in a clone whose trees cannot be had either (tree-less, GIT_NO_LAZY_FETCH=1): whether the landing
# replaced a file is unknown, so its credit stays owed (sent again later), never sent as a new solve.
setup
git --git-dir="$fx/origin.git" config uploadpack.allowFilter true
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/proofs"; printf '%s' "long" > "$d/c/proofs/s2.lean"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "s2 proof" && git -C "$d/c" push -q origin main
printf '%s' "short" > "$d/c/proofs/s2.lean"; git -C "$d/c" commit -qam "[site]" && git -C "$d/c" push -q origin main
c8=$(git -C "$d/c" rev-parse HEAD); rm -rf "$d"
rm -rf "$fx/ws"; GIT_NO_LAZY_FETCH=0 git clone -q --filter=tree:0 --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
jq -n --arg c "$c8" '[{seq: 9, path: "proofs/s2.lean", landedSha: $c}]' > "$MOCK_SITE/owed.json"
GIT_NO_LAZY_FETCH=1 run --sweep || fail "tree-less sweep: $(tail -5 "$fx/err")"
jq -e 'select(.seq == 9 and .credit == "owed")' "$MOCK_SITE/credits.log" > /dev/null && ! jq -e 'select(.receipt == 9)' "$MOCK_SITE/verdicts.log" > /dev/null 2>&1 ||
  fail "tree-less sweep: the credit was sent although whether it replaced a file is unknown: $(cat "$MOCK_SITE/credits.log" "$MOCK_SITE/verdicts.log" 2>/dev/null)"

# 12. The sweep: a landing commit not on main is put back two hours (owed), not left first in line for every sweep
# (review of landing, 5).
setup
jq -n '[{seq: 131, path: "proofs/s2.lean", landedSha: "1111111111111111111111111111111111111111"}]' > "$MOCK_SITE/owed.json"
run --sweep || fail "sweep not on main: $(tail -5 "$fx/err")"
jq -e 'select(.seq == 131 and .credit == "owed")' "$MOCK_SITE/credits.log" > /dev/null || fail "sweep not on main: no state recorded: $(cat "$MOCK_SITE/credits.log" 2>/dev/null)"

# 13. Second tries. A check that runs over its time limit (check.sh's "timeout: ") gets ONE more check, in a LATER claim
# ("defer" with slow: true; the site counts it, sub_slow, and gives the count back as "slow"), never alone in this one,
# so the claim's other files land without waiting a second 30 minutes; its proof waits with it. With slow >= 1 the file
# is checked alone, before the rest of its phase, and that verdict stands, saying so. Other faults (out of memory
# included): reported as faults (the site's MAX_ATTEMPTS), not checked again here; a proof whose statement faulted waits. A rejection whose
# text merely mentions "memory" or "timed out" is a rejection. A runner failure (no verdict) defers with runnerFault, at
# most 3 times; a file with counts that passes and goes back sends slowPassed. A site that does not send "slow", "attempts"
# and "runnerFaults" (an older Worker), or
# SITE_SECOND_TRY=0: checked again alone, as before.
cat > "$fx/check-timeout.sh" <<EOF
#!/usr/bin/env bash
c=\$4; f=\$(git -C "\$WS" diff --name-only "\$c^" "\$c"); echo "\$f \$(date +%s%N)" >> "$fx/calls"
body=\$(git -C "\$WS" show "\$c:\$f")
if grep -q chainok <<< "\$body"; then echo '{"verdict":"accepted","reason":""}'; exit 0; fi
if grep -q slowpoke <<< "\$body"; then sleep 1; echo '{"verdict":"rejected","reason":"timeout: over 30 minutes"}'; exit 0; fi
if grep -q hungry <<< "\$body"; then echo '{"verdict":"fault","reason":"checker produced no verdict: out of memory (over 6G)"}'; exit 0; fi
if grep -q flaky <<< "\$body"; then echo '{"verdict":"fault","reason":"could not prepare the formal-conjectures project"}'; exit 0; fi
if grep -q wordy <<< "\$body"; then echo '{"verdict":"rejected","reason":"does not compile: out of memory timed out killed"}'; exit 0; fi
exec bash "$fx/check.sh" "\$@"
EOF
chmod +x "$fx/check-timeout.sh"
slow() {  # <seq> <n>: the claim's answer gives every file a slow count (0 unless named here)
  jq --argjson s "$1" --argjson n "$2" 'map(. + {slow: (if .seq == $s then $n else (.slow // 0) end), attempts: (.attempts // 1), runnerFaults: (.runnerFaults // 0)})' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
}
checks() { grep -c "^$1 " "$fx/calls" 2>/dev/null || true; }
setup; rm -f "$fx/calls"
claim <<'EOF'
141 statements/sp.lean alice slowpoke-statement
142/s141 proofs/sp.lean alice proof-of-sp
143 proofs/s2.lean bob proof-of-s2
144 proofs/old.lean carol slowpoke-proof
145 statements/f.lean dave flaky
146/s145 proofs/f.lean dave proof-of-f
147 statements/w.lean erin wordy
148 statements/h.lean fay hungry
EOF
slow 0 0
CHECK="$fx/check-timeout.sh" run || fail "second try: $(tail -5 "$fx/err")"
jq -e 'select(.seq == 141 and .outcome == "defer" and .slow == true and (.reason | startswith("second try: a check ran over its time limit")))' "$MOCK_SITE/reports.log" > /dev/null ||
  fail "second try, first timeout: $(reported 141)"
[[ $(reported 148) == "fault checker produced no verdict: out of memory"* ]] && ! jq -e 'select(.seq == 148 and .slow)' "$MOCK_SITE/reports.log" > /dev/null || fail "an OOM is a fault: $(reported 148)"
[[ $(reported 142) == "defer its statements/sp.lean waits" ]] || fail "second try, its proof: $(reported 142)"
jq -e 'select(.seq == 144 and .slow == true)' "$MOCK_SITE/reports.log" > /dev/null || fail "second try, a timed-out proof: $(reported 144)"
[[ $(reported 143) == landed* ]] || fail "second try, the others land: $(reported 143)"
[[ $(reported 145) == "fault could not prepare"* ]] && ! jq -e 'select(.seq == 145 and .slow)' "$MOCK_SITE/reports.log" > /dev/null || fail "second try, a fault: $(reported 145)"
[[ $(reported 146) == "defer its statements/f.lean waits" ]] || fail "second try, a proof of a faulted statement: $(reported 146)"
[[ $(reported 147) == "rejected does not compile: out of memory timed out killed" ]] || fail "second try, words in a rejection: $(reported 147)"
(( $(checks statements/sp.lean) == 1 && $(checks proofs/old.lean) == 1 && $(checks statements/f.lean) == 1 && $(checks statements/w.lean) == 1 && $(checks proofs/sp.lean) == 0 && $(checks proofs/f.lean) == 0 )) ||
  fail "second try: checks: $(awk '{print $1}' "$fx/calls" | sort | uniq -c | tr '\n' ' ')"
! grep -qE "again, alone|checked alone" "$fx/err" || fail "second try: something checked alone in its first claim"
r=$(jq -r 'select(.seq == 141) | .retryAt' "$MOCK_SITE/reports.log" | tail -1); t=$(date -u -d "$r" +%s)
(( t > $(date +%s) + 300 && t <= $(date +%s) + 600 )) || fail "second try: retryAt $r (want about 10 minutes)"
# its second try, in another claim: alone, BEFORE the other files of its phase, and rejected for good, saying so
setup; rm -f "$fx/calls"
claim <<'EOF'
144 proofs/old.lean carol slowpoke-proof
149 proofs/s2.lean bob proof-of-s2
150 statements/n5.lean bob n5
EOF
slow 144 1
printf '#!/usr/bin/env bash\nf=$(git -C "$WS" diff --name-only "$4^" "$4")\necho "$f mem=${CHECK_MEM-unset}" >> %q\nexec bash %q "$@"\n' \
  "$fx/mem.log" "$fx/check-timeout.sh" > "$fx/check-mem.sh"; rm -f "$fx/mem.log"
CHECK="$fx/check-mem.sh" CHECK_MEM=6G run || fail "second try, last: $(tail -5 "$fx/err")"
# (checked alone: CHECK_MEM_ALONE, 13G by default; the files that share the runner: CHECK_MEM)
[[ $(grep '^proofs/old.lean ' "$fx/mem.log") == "proofs/old.lean mem=13G" ]] && ! grep -v '^proofs/old.lean ' "$fx/mem.log" | grep -qv ' mem=6G$' ||
  fail "second try, last: memory caps: $(cat "$fx/mem.log")"
[[ $(reported 144) == "rejected timeout: checked alone, in a later batch than an earlier check that ran over its time limit, it ran over its time limit again"* ]] || fail "second try, last: $(reported 144)"
! jq -e 'select(.seq == 144 and .slow)' "$MOCK_SITE/reports.log" > /dev/null || fail "second try, last: deferred again"
(( $(checks proofs/old.lean) == 1 )) || fail "second try, last: $(checks proofs/old.lean) checks (want 1)"
[[ $(reported 149) == landed* && $(reported 150) == landed* ]] || fail "second try, last: the others: $(reported 149) / $(reported 150)"
grep -q "proofs/old.lean: checked alone" "$fx/err" || fail "second try, last: not alone"
t_old=$(awk '$1 == "proofs/old.lean" { print $2 }' "$fx/calls"); t_s2=$(awk '$1 == "proofs/s2.lean" { print $2 }' "$fx/calls")
(( t_s2 > t_old + 900000000 )) || fail "second try, last: proofs/s2.lean started while the second try ran"
# two second tries in one claim: the first (receipt order) is checked alone; the other goes back, uncounted
setup; rm -f "$fx/calls"
claim <<'EOT'
155 statements/a1.lean alice slowpoke-a
156 statements/a2.lean bob slowpoke-b
157/s156 proofs/a2.lean bob proof-of-a2
EOT
slow 155 1; slow 156 1
CHECK="$fx/check-timeout.sh" run || fail "two second tries: $(tail -5 "$fx/err")"
[[ $(reported 155) == "rejected timeout: checked alone"* ]] || fail "two second tries, first: $(reported 155)"
[[ $(reported 156) == "defer waits for a batch where it can be checked alone" ]] && ! jq -e 'select(.seq == 156 and .slow)' "$MOCK_SITE/reports.log" > /dev/null ||
  fail "two second tries, second: $(reported 156)"
[[ $(reported 157) == "defer its statements/a2.lean waits" ]] || fail "two second tries, its proof: $(reported 157)"
(( $(checks statements/a1.lean) == 1 && $(checks statements/a2.lean) == 0 )) || fail "two second tries: checks"
# the receipts' real order (a manifest sorts by path: proofs/ before statements/): a proof and its statement both owed a
# second try; the statement takes the turn (the proof depends on it) and lands, the proof waits for a later batch (where
# its statement is on main): nothing deadlocks
setup; rm -f "$fx/calls"
claim <<'EOT'
158/s158 proofs/q.lean alice proof-of-q
159/s158 statements/q.lean alice statement-q
EOT
slow 158 1; slow 159 1
CHECK="$fx/check-timeout.sh" run || fail "manifest order: $(tail -5 "$fx/err")"
[[ $(reported 159) == landed* && $(reported 158) == "defer waits for a batch where it can be checked alone" ]] || fail "manifest order: $(reported 159) / $(reported 158)"
(( $(checks statements/q.lean) == 1 && $(checks proofs/q.lean) == 0 )) || fail "manifest order: checks"
grep -q "statements/q.lean: checked alone" "$fx/err" || fail "manifest order: the statement did not take the turn"
# a file on its last attempt (attempts >= MAX_ATTEMPTS): checked alone, first, and its fault reported (the site ends it)
setup; rm -f "$fx/calls"
echo "160 statements/fl.lean alice flaky" | claim; slow 0 0
jq 'map(. + {attempts: 5})' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
CHECK="$fx/check-timeout.sh" run || fail "last attempt: $(tail -5 "$fx/err")"
(( $(checks statements/fl.lean) == 1 )) && grep -q "statements/fl.lean: checked alone (slow 0, attempt 5)" "$fx/err" || fail "last attempt: not checked alone"
[[ $(reported 160) == fault* ]] || fail "last attempt: $(reported 160)"
# the turn goes to the OLDEST receipt owed a check alone (a slow statement does not displace an older slow proof)
setup; rm -f "$fx/calls"
claim <<'EOT'
161 proofs/s2.lean bob proof-of-s2
162 statements/z.lean alice z
EOT
slow 161 1; slow 162 1
CHECK="$fx/check-timeout.sh" run || fail "oldest first: $(tail -5 "$fx/err")"
[[ $(reported 161) == landed* && $(reported 162) == "defer waits for a batch where it can be checked alone" ]] || fail "oldest first: $(reported 161) / $(reported 162)"
# a chain proof -> reduction -> statement in one submission (manifest order), the proof and the statement owed a check
# alone, the reduction not: the statement takes the turn (past the reduction), so the chain moves, never deadlocks; a
# file on its last attempt that is also owed a second try is checked alone once
setup; rm -f "$fx/calls"
claim <<'EOT'
163/s163 proofs/c.R1.H1.lean alice chainok-proof
164/s163 reductions/c.R1.lean alice chainok-reduction
165/s163 statements/c.lean alice chainok-statement
EOT
slow 163 1; slow 165 1
jq 'map(if .seq == 165 then . + {attempts: 5} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
CHECK="$fx/check-timeout.sh" run || fail "chain: $(tail -5 "$fx/err")"
[[ $(reported 165) == landed* && $(reported 164) == landed* && $(reported 163) == "defer waits for a batch where it can be checked alone" ]] ||
  fail "chain: $(reported 165) / $(reported 164) / $(reported 163)"
(( $(checks statements/c.lean) == 1 && $(checks reductions/c.R1.lean) == 1 && $(checks proofs/c.R1.H1.lean) == 0 )) || fail "chain: checks: $(awk '{print $1}' "$fx/calls" | sort | uniq -c | tr '\n' ' ')"
grep -q "statements/c.lean: checked alone" "$fx/err" || fail "chain: the statement did not take the turn"
# malformed attempts from the site: the old path
setup; rm -f "$fx/calls"
echo "166 statements/sp.lean alice slowpoke-statement" | claim; slow 0 0
jq 'map(. + {attempts: "x"})' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
CHECK="$fx/check-timeout.sh" run || fail "malformed attempts: $(tail -5 "$fx/err")"
grep -q "again, alone" "$fx/err" || fail "malformed attempts: not the old path"
# a second try that passes lands
setup
echo "151 statements/ok.lean alice fine-now" | claim; slow 151 1
CHECK="$fx/check-timeout.sh" run || fail "second try, passes: $(tail -5 "$fx/err")"
[[ $(reported 151) == landed* ]] || fail "second try, passes: $(reported 151)"
# a malformed "slow" from the site: the old path, nothing aborts
setup; rm -f "$fx/calls"
echo "152 statements/sp.lean alice slowpoke-statement" | claim
jq 'map(. + {slow: "1"})' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
CHECK="$fx/check-timeout.sh" run || fail "second try, malformed: $(tail -5 "$fx/err")"
[[ $(reported 152) == "rejected timeout: over 30 minutes" ]] && grep -q "again, alone" "$fx/err" || fail "second try, malformed: $(reported 152)"
# an older site (no slow), or SITE_SECOND_TRY=0: checked again alone, as before
for mode in old off; do
  setup; rm -f "$fx/calls"
  echo "153 statements/sp.lean alice slowpoke-statement" | claim
  st=1; if [[ $mode == off ]]; then slow 0 0; st=0; fi
  printf '#!/usr/bin/env bash\nf=$(git -C "$WS" diff --name-only "$4^" "$4")\necho "$f mem=${CHECK_MEM-unset}" >> %q\nexec bash %q "$@"\n' \
    "$fx/mem.log" "$fx/check-timeout.sh" > "$fx/check-mem.sh"; rm -f "$fx/mem.log"
  CHECK="$fx/check-mem.sh" CHECK_MEM=6G SITE_SECOND_TRY=$st run || fail "second try ($mode): $(tail -5 "$fx/err")"
  [[ $(reported 153) == "rejected timeout: over 30 minutes" ]] || fail "second try ($mode): $(reported 153)"
  # (first with the files that share the runner: CHECK_MEM; again, alone: CHECK_MEM_ALONE, 13G by default)
  [[ $(tr '\n' ' ' < "$fx/mem.log") == "statements/sp.lean mem=6G statements/sp.lean mem=13G " ]] || fail "second try ($mode): memory caps: $(cat "$fx/mem.log")"
  (( $(checks statements/sp.lean) == 2 )) && grep -q "again, alone" "$fx/err" || fail "second try ($mode): not checked again alone"
done
# a bare "no verdict (exit 124)": a runner failure, not the file's: back to the queue without spending an attempt
# (runnerFault), at most SITE_RUNNER_FAULTS (3) times, then a fault (the site's MAX_ATTEMPTS); never a second try or a
# timeout rejection
printf '%s\n' '#!/usr/bin/env bash' "echo '{\"verdict\":\"fault\",\"reason\":\"checker produced no verdict (exit 124)\"}'" > "$fx/check-124.sh"; chmod +x "$fx/check-124.sh"
setup
echo "154 statements/st.lean alice stalled" | claim; slow 154 1
CHECK="$fx/check-124.sh" run || fail "exit 124: $(tail -5 "$fx/err")"
jq -e 'select(.seq == 154 and .outcome == "defer" and .runnerFault == true and (.slow | not) and (.reason | startswith("the checker gave no verdict")))' "$MOCK_SITE/reports.log" > /dev/null || fail "exit 124: $(reported 154)"
setup
echo "154 statements/st.lean alice stalled" | claim; slow 154 1
jq 'map(. + {runnerFaults: 3})' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
CHECK="$fx/check-124.sh" run || fail "exit 124, 4th: $(tail -5 "$fx/err")"
[[ $(reported 154) == "fault checker produced no verdict (exit 124)" ]] || fail "exit 124, 4th: $(reported 154)"
# a file owed a second try that passes, then goes back for another reason (here: no push this run): its counts are
# cleared (slowPassed), so a later timeout is a first one again
setup
echo "167 statements/pz.lean alice fine-now" | claim; slow 167 1
CHECK="$fx/check-timeout.sh" SITE_PUSH_MAX=0 run || fail "passed: $(tail -5 "$fx/err")"
jq -e 'select(.seq == 167 and .outcome == "defer" and .slowPassed == true)' "$MOCK_SITE/reports.log" > /dev/null || fail "passed: $(reported 167) $(jq -c 'select(.seq == 167)' "$MOCK_SITE/reports.log")"
# one that lands sends no slowPassed (nothing left to clear: a landed receipt shows no note)
setup
echo "168 statements/pq.lean alice fine-now" | claim; slow 168 1
CHECK="$fx/check-timeout.sh" run || fail "passed, landed: $(tail -5 "$fx/err")"
[[ $(reported 168) == landed* ]] || fail "passed, landed: $(reported 168)"
jq -e 'select(.seq == 168 and .slowPassed)' "$MOCK_SITE/reports.log" > /dev/null && fail "passed, landed: sent slowPassed"
# runner failures only (no slow count) that then pass and go back: cleared too
setup
echo "169 statements/pr.lean alice fine-now" | claim; slow 169 0
jq 'map(. + {runnerFaults: 2})' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
CHECK="$fx/check-timeout.sh" SITE_PUSH_MAX=0 run || fail "runner, passed: $(tail -5 "$fx/err")"
jq -e 'select(.seq == 169 and .outcome == "defer" and .slowPassed == true and (.runnerFault | not))' "$MOCK_SITE/reports.log" > /dev/null || fail "runner, passed: $(jq -c 'select(.seq == 169)' "$MOCK_SITE/reports.log")"
# with SITE_SECOND_TRY=0 too: counts kept from before never outlive a pass (else, turned back on, the next timeout of
# a file that passed would count as its second)
setup
echo "170 statements/ps.lean alice fine-now" | claim; slow 170 1
CHECK="$fx/check-timeout.sh" SITE_SECOND_TRY=0 SITE_PUSH_MAX=0 run || fail "legacy, passed: $(tail -5 "$fx/err")"
jq -e 'select(.seq == 170 and .outcome == "defer" and .slowPassed == true)' "$MOCK_SITE/reports.log" > /dev/null || fail "legacy, passed: $(jq -c 'select(.seq == 170)' "$MOCK_SITE/reports.log")"
# a checker that prints nothing ("the checker printed no verdict"): a runner failure as well
printf '%s\n' '#!/usr/bin/env bash' 'exit 0' > "$fx/check-empty.sh"; chmod +x "$fx/check-empty.sh"
setup
echo "171 statements/pe.lean alice silent" | claim; slow 171 0
CHECK="$fx/check-empty.sh" run || fail "empty output: $(tail -5 "$fx/err")"
jq -e 'select(.seq == 171 and .outcome == "defer" and .runnerFault == true)' "$MOCK_SITE/reports.log" > /dev/null || fail "empty output: $(jq -c 'select(.seq == 171)' "$MOCK_SITE/reports.log")"
# SITE_RUNNER_FAULTS with a leading zero is decimal (08: eight), not a broken octal number
setup
echo "172 statements/po.lean alice stalled" | claim; slow 172 0
jq 'map(. + {runnerFaults: 3})' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
CHECK="$fx/check-124.sh" SITE_RUNNER_FAULTS=08 run || fail "runner max 08: $(tail -5 "$fx/err")"
jq -e 'select(.seq == 172 and .outcome == "defer" and .runnerFault == true)' "$MOCK_SITE/reports.log" > /dev/null || fail "runner max 08: $(reported 172)"
# a site that sends no runnerFaults (an older Worker): the old path (checked again alone, then a fault), no runnerFault
setup
echo "173 statements/pn.lean alice stalled" | claim; slow 173 0
jq 'map(del(.runnerFaults))' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
CHECK="$fx/check-124.sh" run || fail "no runnerFaults: $(tail -5 "$fx/err")"
[[ $(reported 173) == "fault checker produced no verdict (exit 124)" ]] && ! jq -e 'select(.seq == 173 and .runnerFault)' "$MOCK_SITE/reports.log" > /dev/null || fail "no runnerFaults: $(reported 173)"

# (round 13, Antigravity 3) SITE_BATCH_MAX=0 claims nothing (the site would read n 0 as its default, 100): no claim
# sent, exit 0, the queue untouched.
setup; echo "175 statements/n0.lean alice n0" | claim
SITE_BATCH_MAX=0 run || fail "batch max 0: exit $RC: $(tail -3 "$fx/err")"
grep -q "SITE_BATCH_MAX=0: nothing claimed" "$fx/err" && ! jq -e 'select(.action == "claim")' "$MOCK_SITE/requests.log" > /dev/null &&
  [[ -e $MOCK_SITE/claim.json && -z $(reported 175) ]] || fail "batch max 0: a claim sent, or not logged: $(tail -3 "$fx/err")"

# (18 Dec 18:04-18:09Z, a desk outage) The landing's renewal and the report are not given up after 3 tries while the
# lease holds: a 503 or no answer is tried again with growing pauses until the lease's expiry less SITE_LEASE_MARGIN
# (queue_api QA_UNTIL, hold_until). (a) 503 desk_unavailable 8 times, then 200: the claim is kept and lands. (b) A 4xx
# (not this claim's): lapsed at once, no retry. (c) 503 until the margin: lapsed then, nothing lands.
# Skip only queue_api's retry pauses in the four cases that check outcomes, not elapsed time.
# The lease margin and landing bounds below still use their own clocks.
run_without_backoff() (
  # No case needs more than seven pauses. Bound a broken retry loop even on a permanent 409.
  export TEST_QUEUE_PAUSES=0
  sleep() {
    if [[ ${FUNCNAME[1]:-} != queue_api ]]; then command sleep "$@"; return; fi
    (( ++TEST_QUEUE_PAUSES <= 7 )) || { echo "too many queue retries" >&2; exit 1; }
  }
  export -f sleep
  run
)
setup
echo "181 statements/rr1.lean alice rr1" | claim; echo 8 > "$MOCK_SITE/renew503n"
run_without_backoff || fail "renew 503 then 200: $(tail -5 "$fx/err")"
[[ $(reported 181) == landed* ]] || fail "renew 503 then 200: the claim was not kept: $(reported 181): $(grep -E 'renew|lapse' "$fx/err" | tail -4)"
grep -qE "the site's queue \(renew\): try [4-9] failed, HTTP 503: desk_unavailable: again in [0-9]+s \(tried until [0-9:]+Z" "$fx/err" &&
  ! grep -q "holds nothing any more" "$fx/err" || fail "renew 503 then 200: no retry past the 3 tries logged: $(grep -E 'renew' "$fx/err" | tail -4)"
setup
echo "182 statements/rr2.lean alice rr2" | claim; echo 409 > "$MOCK_SITE/renew_status"
run_without_backoff || fail "renew 4xx: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] && grep -q "the claim holds nothing any more (its lease lapsed): nothing lands" "$fx/err" ||
  fail "renew 4xx: not lapsed: $(reported 182): $(grep -E 'renew|lapse' "$fx/err" | tail -3)"
# (the renewal after each check phase keeps its 3 tries; the landing's, the last, stops at the 4xx: one request)
k=$(grep -c "the site's queue answered HTTP 409" "$fx/err"); n=$(jq -r 'select(.action == "renew") | .action' "$MOCK_SITE/requests.log" | grep -c .)
(( k >= 1 && n == 3 * (k - 1) + 1 )) || fail "renew 4xx: the landing's renewal tried again after a 4xx ($n renewals sent, $k answered 409)"
setup
echo "183 statements/rr3.lean alice rr3" | claim; echo 503 > "$MOCK_SITE/renew_status"
t0=$(date +%s)
( sleep() { command sleep 1; }; export -f sleep; SITE_LEASE_SECONDS=3600 SITE_LEASE_MARGIN=3540 run ) || fail "renew 503 to the margin: $(tail -5 "$fx/err")"
t1=$(date +%s)
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] && grep -q "the claim holds nothing any more (its lease lapsed): nothing lands" "$fx/err" ||
  fail "renew 503 to the margin: not lapsed: $(reported 183): $(grep -E 'renew|lapse' "$fx/err" | tail -3)"
grep -qE "the site's queue answered HTTP 503, then none \(the bound of its tries" "$fx/err" && grep -qE "\(renew\): try [4-9] failed" "$fx/err" ||
  fail "renew 503 to the margin: $(grep -E 'renew|answered' "$fx/err" | tail -3)"
(( t1 - t0 < 90 )) || fail "renew 503 to the margin: held $(( t1 - t0 ))s, past the lease's expiry less its margin (60 s)"
# the report: 503 five times (past the 3 tries), then recorded
setup
echo "184 statements/rr4.lean alice rr4" | claim; echo 5 > "$MOCK_SITE/report503"
run_without_backoff || fail "report 503 then 200: $(tail -5 "$fx/err")"
[[ $(reported 184) == landed* ]] && ! grep -q "could not report the outcomes" "$fx/err" || fail "report 503 then 200: $(reported 184): $(grep -E 'report' "$fx/err" | tail -3)"

# SITE_LAND_WAIT_MAX: a landing that waits (here a push gap) past its bound after the checks stops; the accepted file
# goes back by the report, keeping its place (a deferral with no keep: no lapse, no keep), never reported landed.
setup
echo "185 statements/lw1.lean alice lw1" | claim; date +%s > "$fx/stamp"
( sleep() { command sleep 1; }; export -f sleep; BATCH_PUSH_GAP=600 BATCH_STARVED_GAP=0 BATCH_PUSH_STAMP="$fx/stamp" SITE_LAND_WAIT_MAX=2 run ) ||
  fail "landing bound: $(tail -5 "$fx/err")"
[[ $(reported 185) == "defer not landed within 2s of the end of its checks"* && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] ||
  fail "landing bound: $(reported 185): $(grep -E 'landing|gap' "$fx/err" | tail -3)"
jq -e 'select(.seq == 185 and (has("keep") | not))' "$MOCK_SITE/reports.log" > /dev/null || fail "landing bound: a keep: $(jq -c 'select(.seq == 185)' "$MOCK_SITE/reports.log")"
grep -qE "the landing has waited 2s since the checks ended|runs past the landing's bound \(2s after the checks\)" "$fx/err" || fail "landing bound: not logged"
# the site's renewal failing (503) while the landing's bound comes: its retries stop at that bound (land_hold_until), and
# the files go back as at the bound (a deferral, no keep), not as a lapse
setup
echo "186 statements/lw2.lean alice lw2" | claim; echo 503 > "$MOCK_SITE/renew_status"
t0=$(date +%s)
( sleep() { command sleep 1; }; export -f sleep; SITE_LAND_WAIT_MAX=8 run ) || fail "landing bound, renewal 503: $(tail -5 "$fx/err")"
t1=$(date +%s)
[[ $(reported 186) == "defer not landed within 8s of the end of its checks"* && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] &&
  ! grep -q "holds nothing any more" "$fx/err" && grep -q "the landing's bound (8s after the checks) came during the site's renewal" "$fx/err" ||
  fail "landing bound, renewal 503: $(reported 186): $(grep -E 'renew|bound|lapse' "$fx/err" | tail -4)"
jq -e 'select(.seq == 186 and (has("keep") | not))' "$MOCK_SITE/reports.log" > /dev/null || fail "landing bound, renewal 503: a keep"
(( t1 - t0 < 60 )) || fail "landing bound, renewal 503: the renewal held $(( t1 - t0 ))s past the landing's bound"
# the landing's bound reached: the report after it is not held through a site outage (3 tries, then the run ends)
setup
echo "188 statements/lw3.lean alice lw3" | claim; date +%s > "$fx/stamp"; echo 20 > "$MOCK_SITE/report503"
t0=$(date +%s)
( sleep() { command sleep 1; }; export -f sleep; BATCH_PUSH_GAP=600 BATCH_STARVED_GAP=0 BATCH_PUSH_STAMP="$fx/stamp" SITE_LAND_WAIT_MAX=2 run ); t1=$(date +%s)
grep -q "could not report the outcomes" "$fx/err" && ! grep -qE "\(report\): try [4-9] failed" "$fx/err" && (( t1 - t0 < 60 )) ||
  fail "landing bound, report 503: held past the bound ($(( t1 - t0 ))s): $(grep -E 'report|bound' "$fx/err" | tail -3)"
rm -f "$MOCK_SITE/report503"
# a renewal that answered "holds nothing" (lease.gone): the report is not held for the empty claim (3 tries, as before)
setup
echo "187 statements/rr5.lean alice rr5" | claim; touch "$MOCK_SITE/lapsed"; echo 20 > "$MOCK_SITE/report503"
run_without_backoff; grep -q "the claim holds nothing any more" "$fx/err" && (( $(grep -c "(report): try" "$fx/err") <= 2 )) ||
  fail "empty claim: the report was held: $(grep -E 'report' "$fx/err" | tail -3)"
rm -f "$MOCK_SITE/report503"

# The lane's overlap (tools/site_lane.sh SITE_LANE_OVERLAP=1): SITE_CHECKED_FILE written when the checks end;
# SITE_LAND_AFTER, the previous claim's marker: nothing pushed until it exists (FIFO), the lease renewed meanwhile;
# SITE_LANDED_FILE written once this landing is over. The previous claim's marker written 3 s after the checks ended:
# main had not moved then, the file lands after it.
setup
echo "186 statements/ov1.lean alice ov1" | claim
rm -f "$fx/ov.prev" "$fx/ov.checked" "$fx/ov.landed" "$fx/ov.main"
( for k in $(seq 1 600); do [[ -e $fx/ov.checked ]] && break; command sleep 0.1; done
  command sleep 3; git --git-dir="$fx/origin.git" rev-parse main > "$fx/ov.main"; : > "$fx/ov.prev" ) &
ovw=$!
SITE_LAND_AFTER="$fx/ov.prev" SITE_CHECKED_FILE="$fx/ov.checked" SITE_LANDED_FILE="$fx/ov.landed" SITE_LAND_AFTER_POLL=1 run ||
  fail "overlap: $(tail -5 "$fx/err")"
wait "$ovw"
[[ $(cat "$fx/ov.main" 2>/dev/null) == "$main0" ]] || fail "overlap: pushed before the previous claim's landing was over"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $tip != "$main0" && $(reported 186) == "landed $tip" ]] || fail "overlap: not landed after the previous claim: $(reported 186)"
[[ -e $fx/ov.checked && -e $fx/ov.landed ]] || fail "overlap: the lane's markers not written"
grep -q "the lane's previous claim is still landing: this claim lands after it (FIFO)" "$fx/err" || fail "overlap: the wait not logged"
lw=$(sed -n "s/.*landwait: \([0-9]*\)s waiting for the lane's previous claim to land.*/\1/p" "$fx/err" | tail -1)
[[ $lw =~ ^[0-9]+$ ]] && (( lw >= 2 )) || fail "overlap: the wait's length not logged (landwait): '$lw'"
# The previous claim still landing when this landing's bound (SITE_LAND_WAIT_MAX) is reached: nothing pushed; the file
# goes back keeping its place (a deferral with no keep, as the landing's bound always does); the marker written.
setup
echo "187 statements/ov2.lean alice ov2" | claim; rm -f "$fx/ov.prev" "$fx/ov.landed"
SITE_LAND_AFTER="$fx/ov.prev" SITE_LANDED_FILE="$fx/ov.landed" SITE_LAND_AFTER_POLL=1 SITE_LAND_WAIT_MAX=2 run ||
  fail "overlap bound: $(tail -5 "$fx/err")"
[[ $(reported 187) == "defer not landed within 2s of the end of its checks"* && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] ||
  fail "overlap bound: $(reported 187): $(grep -E 'landing|FIFO' "$fx/err" | tail -3)"
jq -e 'select(.seq == 187 and (has("keep") | not))' "$MOCK_SITE/reports.log" > /dev/null || fail "overlap bound: a keep: $(jq -c 'select(.seq == 187)' "$MOCK_SITE/reports.log")"
[[ -e $fx/ov.landed ]] || fail "overlap bound: the landed marker not written (the next claim would wait for nothing)"
# Its own ref of main (BATCH_MAIN_REF, the lane's slot: refs/batch/main-s<slot>): fetched, read and landed on there,
# refs/batch/main untouched (the other claim's fetch of main never moves this one's back); its claim id written to
# SITE_OUTBOX_LIVE_FILE (the other slot's outbox replay leaves its rows alone). Anything but refs/batch/main-s<digit>
# is refused before anything is claimed.
setup
echo "188 statements/ov3.lean alice ov3" | claim; rm -f "$fx/ov.live"
git -C "$fx/ws" update-ref refs/batch/main "$main0"
BATCH_MAIN_REF=refs/batch/main-s1 SITE_OUTBOX_LIVE_FILE="$fx/ov.live" run || fail "own ref: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(reported 188) == "landed $tip" && $(git -C "$fx/ws" rev-parse refs/batch/main) == "$main0" && $(git -C "$fx/ws" rev-parse refs/batch/main-s1) =~ ^($tip|$main0)$ ]] ||
  fail "own ref: $(reported 188), refs/batch/main $(git -C "$fx/ws" rev-parse refs/batch/main), -s1 $(git -C "$fx/ws" rev-parse -q --verify refs/batch/main-s1)"
grep -qxE "c[0-9]+" "$fx/ov.live" && [[ $(jq -r 'select(.action == "claim") | .claim' "$MOCK_SITE/requests.log" | tail -1) == "$(cat "$fx/ov.live")" ]] || fail "own ref: the live-claim file: $(cat "$fx/ov.live" 2>/dev/null)"
setup
echo "189 statements/ov4.lean alice ov4" | claim
BATCH_MAIN_REF=refs/heads/main run; (( RC != 0 )) && ! grep -q '"action": "claim"' "$MOCK_SITE/requests.log" || fail "own ref: a bad ref not refused (rc $RC)"

# (20 Dec, hz1: no check spent on a known verdict) Before any check: a step proof whose reduction is neither on main nor
# in the claim waits (a deferral, not the lint's rejection); a proof not shorter than main's (tools/prooflen.py in the
# tools tree) is rejected in the stock check's words; a shorter one is checked as before.
setup; cp "$here/tools/prooflen.py" "$fx/repo/tools/"
echo "theorem old : True := by trivial -- a long proof" > "$fx/seed/proofs/old.lean"; echo "theorem s2 : True := by trivial -- a long proof" > "$fx/seed/proofs/s2.lean"
git -C "$fx/seed" add -A; GIT_COMMITTER_DATE="2026-11-01T00:00:01Z" git -C "$fx/seed" commit -qm p; git -C "$fx/seed" push -q "file://$fx/origin.git" main
printf '%s\n' "191 proofs/q1.R1.H1.lean alice p-q1" "192 proofs/old.lean bob theorem old : True := by   trivial" "193 proofs/s2.lean carol p-s2" | claim
run || fail "known verdicts: $(tail -5 "$fx/err")"
[[ $(reported 191) == "defer its prerequisite reductions/q1.R1.lean is not on main yet: tried again once it is" ]] || fail "known verdicts, a reduction not on main: $(reported 191)"
[[ $(reported 192) == "rejected already proved: proofs/old.lean is on main. A new proof replaces it only if it is at least 5% and 20 characters shorter, comments, spaces, unused declarations and local helper names not counted (yours: 25, current: 25); otherwise take another problem" ]] ||
  fail "known verdicts, not shorter: $(reported 192)"
! grep -qE 'proofs/(q1\.R1\.H1|old)\.lean \(receipt 19[12]\): (accepted|rejected)' "$fx/err" || fail "known verdicts: checked: $(grep -E 'receipt 19[12]' "$fx/err")"
[[ $(reported 193) == rejected* ]] && grep -q 'proofs/s2.lean (receipt 193): rejected' "$fx/err" || fail "known verdicts, shorter: checked as before: $(reported 193)"

echo
if (( FAILS == 0 )); then echo "site batch: all checks passed"; else echo "site batch: $FAILS FAILED"; exit 1; fi
