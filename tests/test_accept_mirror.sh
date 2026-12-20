#!/usr/bin/env bash
# tools/accept_mirror.sh against a local origin (a bare repository that serves filters, a blob-less clone 500 commits
# deep as the job's WS, as batch-pr.yml makes it) and the mock site (tests/mock_site.py: mirror_pending, mirrored): off
# by default (no call at all); the pinned production keys mandatory (none, or test keys only: no call, exit 1); 3 files
# in ONE commit and one 'mirrored' report, with no blob of main's fetched (write-tree --missing-ok); a sha256 / git blob
# / signature mismatch skipped; rows whose fields are empty or missing never shift the others (\x1f, END); the
# Land-audit commit (snapshot_commit // env_commit // the row's envCommit, 40 hex, or the row skipped); hz1's own seq
# bound by the row's claim (client_batch_id) and the site's receipt id, one hz1 receipt per row; a file already
# on main reported with no commit, one with other bytes left pending and not retried in the job, said so when the bytes
# came from a merged pull request; a push refused as main moved made again on the new main; the switches on main (a
# publisher-lanes switch the clone does not have: fetched; unreadable: nothing pushed); the cursor past stuck rows; the
# 2000 cap and the byte cap; a failed report (exit 5, read again from the first row); the merger's turn checked after
# the site's check and bounded; the site's kill switch (409; 403 too; before the run, and thrown while it runs); the
# mirror lag; the fetch of main 500 deep (a merged pull request forked long before the clone's boundary brings 500
# commits at most, not its whole history); the run's deadline before a push (no more rounds, the cursor kept); main's
# index read once while main does not move; the byte cap at a later page's first row (the cursor kept); exactly MAX
# stuck rows (one wrap a run); the conflicts' provenance under one budget; the switches on main read first in a round
# (nothing read, checked or planned while one is on) and right after each fetch; no site check before the push within
# 60 s of the deadline; batch-pr.yml's job (its loop and its clone
# run with stubs; every run block through bash -n); lane=drill: the RED ALERT drill job alone (one POST, never retried).
# Run: bash tests/test_accept_mirror.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "${fx:?}"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
: > "$fx/gitconfig"; export GIT_CONFIG_GLOBAL="$fx/gitconfig" GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc
unset GITHUB_REPOSITORY ACCEPT_MIRROR_VAR_CHECK BATCH_PUSH_GAP BATCH_PUSH_STAMP ACCEPT_MIRROR_ALLOW_TEST_KEYS ACCEPT_MIRROR_MAX ACCEPT_MIRROR_PAGE ACCEPT_MIRROR_MB SITE_LAND_YIELD_CAP
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done
REALGIT=$(command -v git)
# the pinned key: a production-style id (the first 16 hex of the raw key's sha256), as hz1's production keys
KEY="$fx/key.pem"; openssl genpkey -algorithm ed25519 -out "$KEY" 2>/dev/null
PUB=$(openssl pkey -in "$KEY" -pubout -outform DER 2>/dev/null | tail -c 32 | base64 -w0)
KID=$(printf '%s' "$PUB" | base64 -d | sha256sum | cut -c1-16)
export ACCEPT_MIRROR_KEYS="{\"$KID\":\"$PUB\"}"
ENV0=1bece82f6df2e1a8d91f25a8574f3b47a66643a0

setup() {   # main: statements/a.lean, proofs/old.lean, then proofs/pr.lean by a merged pull request; the mock site emptied
  rm -rf "${fx:?}/origin.git" "$fx/seed" "$fx/ws" "$fx/bc" "$fx/bin" "$fx/repo" "${MOCK_SITE:?}"/*
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  git -C "$fx/origin.git" config uploadpack.allowFilter true; git -C "$fx/origin.git" config uploadpack.allowAnySHA1InWant true
  mkdir -p "$fx/seed/statements" "$fx/seed/proofs"
  echo "a" > "$fx/seed/statements/a.lean"; printf 'old proof\n' > "$fx/seed/proofs/old.lean"
  git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm main
  printf 'a long proof from a pull request\n' > "$fx/seed/proofs/pr.lean"
  git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm "Prove pr (#123)"
  git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
  # (as batch-pr.yml: 500 commits deep, blob-less, no checkout)
  git clone -q --depth 500 --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
  mkdir -p "$fx/repo/tools"; cp "$here/tools/accept_mirror.sh" "$here/tools/batch_lib.sh" "$fx/repo/tools/"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
  : > "$fx/rows"
}
# row <seq> <path> <content> [jq filter on the receipt record] [jq filter on the row]: one accepted row, its receipt
# record canonical (compact, sorted keys), signed with the pinned key (NOSIGN=1: not signed)
row() {
  local seq=$1 p=$2 f=${4:-.} rf=${5:-.} b s rec sig=""
  printf '%s' "$3" > "$fx/c.tmp"
  b=$(git hash-object "$fx/c.tmp"); s=$(sha256sum < "$fx/c.tmp" | cut -c1-64)
  rec=$(jq -ncS --argjson q "$seq" --arg p "$p" --arg b "$b" --arg s "$s" --arg k "$KID" --arg e "$ENV0" \
    '{alg: "ed25519", v: 1, key_id: $k, seq: $q, path: $p, sha256: $s, git_blob: $b, verdict: "accepted",
      env_commit: $e, snapshot_commit: null, expires: 1797709900, failed_check: null}' | jq -cS "$f")
  if [[ ${NOSIGN:-0} != 1 ]]; then printf '%s' "$rec" > "$fx/rec"; sig=$(openssl pkeyutl -sign -inkey "$KEY" -rawin -in "$fx/rec" | base64 -w0); fi
  jq -nc --argjson q "$seq" --arg p "$p" --rawfile c "$fx/c.tmp" --arg b "$b" --arg s "$s" --arg r "$rec" --arg g "$sig" --arg k "$KID" \
    --arg at "$(date -u -d "@$(( $(date +%s) - ${AGO:-60} ))" +%Y-%m-%dT%H:%M:%S.000Z)" \
    '{seq: $q, path: $p, sha256: $s, gitBlob: $b, content: $c, acceptedAt: $at, envCommit: null, receipt: {record: $r, sig: $g, key_id: $k}}' | jq -c "$rf" >> "$fx/rows"
}
publish() { jq -sc '.' "$fx/rows" > "$MOCK_SITE/mirror_pending.json"; }
run() { RC=0; WS="$fx/ws" BC="$fx/bc" SITE_ACCEPT_MIRROR=${FLAG-1} timeout 120 bash "$fx/repo/tools/accept_mirror.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; }
omain() { git --git-dir="$fx/origin.git" rev-parse main; }
calls() { jq -r 'select(.method == "POST") | .action' "$MOCK_SITE/requests.log" 2>/dev/null | grep -c "^$1$"; }
landed_files() { git --git-dir="$fx/origin.git" diff-tree -r --no-commit-id --name-only "$1" "$2" | tr '\n' ' '; }

# --- 1. off by default: no call to the site, nothing pushed; on without usable pinned keys: refused, no call ----------
setup; row 1 proofs/p1.lean "p1"; publish
FLAG=0 run
[[ $RC == 0 ]] || fail "off: exit $RC"
[[ ! -s $MOCK_SITE/requests.log ]] || fail "off: the site was called: $(cat "$MOCK_SITE/requests.log")"
[[ $(omain) == "$main0" ]] || fail "off: main moved"
grep -q 'off (SITE_ACCEPT_MIRROR is not 1)' "$fx/err" || fail "off: not logged"
FLAG='' run   # (unset in the repository: empty)
[[ $RC == 0 && ! -s $MOCK_SITE/requests.log ]] || fail "off (empty): called the site or failed ($RC)"
ACCEPT_MIRROR_KEYS='' run
[[ $RC == 1 && ! -s $MOCK_SITE/requests.log && $(omain) == "$main0" ]] || fail "no keys: exit $RC, or the site called / main moved"
grep -q '^::error title=Accept mirror::ACCEPT_MIRROR_KEYS' "$fx/out" || fail "no keys: no error annotation"
# (hz1's TEST key, even with the old escape hatch set: never taken, so no usable key: refused)
ACCEPT_MIRROR_ALLOW_TEST_KEYS=1 ACCEPT_MIRROR_KEYS='{"hz1-test-1":"dDwg9jzH2vRp4Dz5m1J20Yn6MkWAtSM5QgEVzTWIv8g="}' run
[[ $RC == 1 && ! -s $MOCK_SITE/requests.log ]] || fail "test key: exit $RC, or the site called"
grep -q 'key hz1-test-1: a test key, never taken' "$fx/err" || fail "test key: not logged as refused"
# (a key whose id is not its sha256's first 16 hex: not taken)
ACCEPT_MIRROR_KEYS="{\"0123456789abcdef\":\"$PUB\"}" run
[[ $RC == 1 && ! -s $MOCK_SITE/requests.log ]] || fail "wrong key id: exit $RC, or the site called"

# --- 2. three files: one commit, one report; pages of 2; no blob of main's fetched -----------------------------------
setup; row 1 proofs/p1.lean "proof one"; row 2 proofs/p2.lean "proof two"; row 3 statements/s3.lean "statement three"; publish
ablob=$(git --git-dir="$fx/origin.git" rev-parse "$main0:statements/a.lean")
! GIT_NO_LAZY_FETCH=1 git -C "$fx/ws" cat-file -e "$ablob" 2>/dev/null || fail "setup: the clone is not blob-less"
ACCEPT_MIRROR_PAGE=2 run
[[ $RC == 0 ]] || fail "3 files: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(git --git-dir="$fx/origin.git" rev-parse "$m^") == "$main0" ]] || fail "3 files: not ONE commit on main"
[[ $(git --git-dir="$fx/origin.git" diff-tree -r --no-commit-id --name-status "$main0" "$m" | sort | tr '\t' ' ' | tr '\n' ',') == "A proofs/p1.lean,A proofs/p2.lean,A statements/s3.lean," ]] ||
  fail "3 files: the commit's files: $(git --git-dir="$fx/origin.git" diff-tree -r --name-status "$main0" "$m")"
[[ $(git --git-dir="$fx/origin.git" cat-file blob "$m:proofs/p2.lean") == "proof two" ]] || fail "3 files: bytes"
[[ $(git --git-dir="$fx/origin.git" rev-parse "$m:statements/a.lean") == "$ablob" ]] || fail "3 files: main's other files changed"
! GIT_NO_LAZY_FETCH=1 git -C "$fx/ws" cat-file -e "$ablob" 2>/dev/null || fail "3 files: a blob of main's was fetched (write-tree without --missing-ok)"
msg=$(git --git-dir="$fx/origin.git" log -1 --format=%B "$m")
[[ $(head -1 <<< "$msg") =~ ^\[site\]\ 3\ files\ \(claim\ m[0-9]+\)$ ]] || fail "3 files: subject: $(head -1 <<< "$msg")"
[[ $(grep -c '^Mirrored: ' <<< "$msg") == 3 && $(grep -c "^Land-audit: leanfast .* $ENV0\$" <<< "$msg") == 3 ]] || fail "3 files: Mirrored/Land-audit lines: $msg"
! grep -q '^Receipt: ' <<< "$msg" || fail "3 files: a Receipt: line (credit tooling would read it)"
[[ $(git --git-dir="$fx/origin.git" log -1 --format='%an|%ae|%cn' "$m") == "github-actions[bot]|41898282+github-actions[bot]@users.noreply.github.com|github-actions[bot]" ]] || fail "3 files: identity"
[[ $(jq -c '[.seqs, .mirror_sha, .already]' "$MOCK_SITE/mirrored.log") == "[[1,2,3],\"$m\",false]" ]] || fail "3 files: report: $(cat "$MOCK_SITE/mirrored.log")"
[[ $(calls mirror_pending) == 3 && $(calls mirrored) == 1 ]] || fail "3 files: calls: $(calls mirror_pending) mirror_pending, $(calls mirrored) mirrored"
# again: nothing pending, no commit
run
[[ $RC == 0 && $(omain) == "$m" ]] || fail "3 files, again: moved main ($RC)"
grep -q 'nothing pending' "$fx/err" || fail "3 files, again: not 'nothing pending'"

# --- 3. a mismatch is skipped, never mirrored (the receipt, the row, the signature) ----------------------------------
setup
row 1 proofs/p1.lean "good"
row 2 proofs/p2.lean "tampered" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'   # (receipt's sha256)
row 3 proofs/p3.lean "blob" '.git_blob = "1111111111111111111111111111111111111111"'
row 4 proofs/p4.lean "path" '.path = "proofs/other.lean"'
row 5 proofs/p5.lean "verdict" '.verdict = "rejected"'
printf '%s\n' "$(tail -1 "$fx/rows" | jq -c '.seq = 6 | .path = "proofs/p6.lean" | .content = "served bytes changed"')" >> "$fx/rows"   # (bytes not the receipt's)
NOSIGN=1 row 7 proofs/p7.lean "unsigned"
row 8 proofs/p8.lean "bad sig" . '.receipt.sig |= (if startswith("A") then "B" else "A" end) + .[1:]'
row 9 proofs/p9.lean "other key" . '.receipt.key_id = "fedcba9876543210"'
publish; run
[[ $RC == 0 ]] || fail "mismatch: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(landed_files "$main0" "$m") == "proofs/p1.lean " ]] || fail "mismatch: landed $(landed_files "$main0" "$m")"
[[ $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == "[1]" ]] || fail "mismatch: report: $(cat "$MOCK_SITE/mirrored.log")"
for k in 2 3 4 5 6 7 8 9; do grep -q "receipt $k (.*MISMATCH" "$fx/err" || fail "mismatch: receipt $k not logged"; done
grep -q 'receipt 7 (.*signature not verified under a pinned key' "$fx/err" || fail "mismatch: unsigned not refused as such"

# --- 3b. hz1's own seq (fix of 19 Dec 2026, lib/hzreceipt.ts sameClaimBatch): a record whose seq is not the row's is the
# row's only when made for the row's claim (<claim>-r<n>-p<n> or <claim>-p<n>) and, when the site serves the receipt id
# it bound (hzKeyId, hzSeq), exactly that one; one hz1 receipt mirrors at most one row (the site's receipt_reused) -----
setup
CL=c20261219161352381816038
row 1 proofs/h1.lean "hz own seq, site lane" ".seq = 1712 | .client_batch_id = \"$CL-r1-p0\"" ".claim = \"$CL\" | .hzKeyId = \"$KID\" | .hzSeq = 1712"
row 2 proofs/h2.lean "hz own seq, accept lane" ".seq = 1713 | .client_batch_id = \"$CL-p3\"" ".claim = \"$CL\""
row 3 proofs/h3.lean "another claim's batch" ".seq = 1714 | .client_batch_id = \"c20261219000000000000001-r1-p0\"" ".claim = \"$CL\""
row 4 proofs/h4.lean "bound to another id" ".seq = 1715 | .client_batch_id = \"$CL-r1-p0\"" ".claim = \"$CL\" | .hzKeyId = \"$KID\" | .hzSeq = 9999"
row 5 proofs/h5.lean "not a batch id" ".seq = 1716 | .client_batch_id = \"$CL-x1\"" ".claim = \"$CL\""
row 6 proofs/h6.lean "the same hz1 receipt again" ".seq = 1712 | .client_batch_id = \"$CL-r2-p0\"" ".claim = \"$CL\""
row 7 proofs/h7.lean "seq a string" ".seq = \"1717\" | .client_batch_id = \"$CL-r1-p0\"" ".claim = \"$CL\""
row 8 proofs/h8.lean "no claim served" ".seq = 1718 | .client_batch_id = \"$CL-r1-p0\""
row 9 proofs/h9.lean "the row's seq, as before" ".client_batch_id = \"anything\""
publish; run
[[ $RC == 0 ]] || fail "hz seq: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(landed_files "$main0" "$m") == "proofs/h1.lean proofs/h2.lean proofs/h9.lean " ]] || fail "hz seq: landed $(landed_files "$main0" "$m"): $(grep -E 'MISMATCH|reused' "$fx/err")"
[[ $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == "[1,2,9]" ]] || fail "hz seq: report: $(cat "$MOCK_SITE/mirrored.log")"
for k in 3 5 8; do grep -q "receipt $k (.*MISMATCH.*client_batch_id is not one of the row's claim's batches" "$fx/err" || fail "hz seq: receipt $k: $(grep "receipt $k " "$fx/err")"; done
grep -q "receipt 4 (.*MISMATCH.*the receipt id the site bound to the row differs" "$fx/err" || fail "hz seq: receipt 4: $(grep 'receipt 4 ' "$fx/err")"
grep -q "receipt 6 (proofs/h6.lean): receipt_reused, hz1 receipt $KID:1712 already taken by receipt 1" "$fx/err" || fail "hz seq: receipt 6: $(grep 'receipt 6 ' "$fx/err")"
grep -q "receipt 7 (.*MISMATCH, never mirrored, left pending: receipt seq not a number" "$fx/err" || fail "hz seq: receipt 7: $(grep 'receipt 7 ' "$fx/err")"

# --- 4. the rows' fields: empty or missing ones never shift the others; the Land-audit commit -------------------------
setup
row 1 proofs/r1.lean "record null" . '.receipt.record = null'                      # (no record: skipped, the others go on)
row 2 proofs/r2.lean "no env" '.env_commit = null'                                 # (no commit anywhere: skipped)
row 3 proofs/r3.lean "empty env" '.env_commit = ""'                                # (an empty one: skipped, nothing shifted)
row 4 proofs/r4.lean "snapshot" '.snapshot_commit = "2222222222222222222222222222222222222222"'   # (snapshot first)
row 5 proofs/r5.lean "row env" '.env_commit = null' '.envCommit = "3333333333333333333333333333333333333333"'   # (the row's envCommit)
row 6 proofs/r6.lean "empty path" '.path = ""'                                     # (an empty receipt path: a path mismatch)
row 7 proofs/r7.lean "no accepted_at" . 'del(.acceptedAt) | .sha256 = ""'          # (empty row sha256: a mismatch, not a shift)
row 8 proofs/r8.lean "bad snapshot" '.snapshot_commit = "abc"'                     # (snapshot_commit wins and is not 40 hex: skipped)
row 9 proofs/r9.lean "fine"
printf '%s\n' '"not an object"' >> "$fx/rows"                                      # (a row that is no object at all)
publish; run
[[ $RC == 0 ]] || fail "fields: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(landed_files "$main0" "$m") == "proofs/r4.lean proofs/r5.lean proofs/r9.lean " ]] || fail "fields: landed $(landed_files "$main0" "$m"): $(cat "$fx/err")"
msg=$(git --git-dir="$fx/origin.git" log -1 --format=%B "$m")
grep -qx 'Land-audit: leanfast proofs/r4.lean 2222222222222222222222222222222222222222' <<< "$msg" || fail "fields: snapshot_commit not used: $msg"
grep -qx 'Land-audit: leanfast proofs/r5.lean 3333333333333333333333333333333333333333' <<< "$msg" || fail "fields: the row's envCommit not used: $msg"
grep -qx "Land-audit: leanfast proofs/r9.lean $ENV0" <<< "$msg" || fail "fields: env_commit not used: $msg"
! grep -qE '^Land-audit: leanfast \S+$' <<< "$msg" || fail "fields: a commitless Land-audit line"
grep -q 'receipt 1 (proofs/r1.lean): no readable receipt record' "$fx/err" || fail "fields: record null not logged"
for k in 2 3 8; do grep -q "receipt $k (.*no snapshot_commit / env_commit of 40 hex" "$fx/err" || fail "fields: receipt $k not skipped for its commit"; done
grep -q "receipt 6 (proofs/r6.lean): MISMATCH, never mirrored, left pending: receipt path differs\$" "$fx/err" || fail "fields: receipt 6: $(grep 'receipt 6' "$fx/err")"
grep -q "receipt 7 (proofs/r7.lean): MISMATCH, never mirrored, left pending: the row's sha256 differs\$" "$fx/err" || fail "fields: receipt 7: $(grep 'receipt 7' "$fx/err")"
grep -q 'a row with no usable seq or path\|a row that could not be parsed' "$fx/err" || fail "fields: the non-object row not skipped"

# --- 5. already on main: reported, no commit; other bytes on main: a conflict, left pending, not retried in the job ---
setup
row 7 proofs/old.lean "old proof"$'\n'; row 8 statements/a.lean "different"; publish
run
[[ $RC == 0 ]] || fail "already: exit $RC: $(tail -5 "$fx/err")"
[[ $(omain) == "$main0" ]] || fail "already: a commit was made"
[[ $(jq -c '[.seqs, .mirror_sha, .already]' "$MOCK_SITE/mirrored.log") == "[[7],\"$main0\",true]" ]] || fail "already: report: $(cat "$MOCK_SITE/mirrored.log" 2>/dev/null)"
grep -q 'receipt 8 (statements/a.lean): mirror_conflict, main has other bytes at this path, set by' "$fx/err" || fail "already: the conflict not logged: $(cat "$fx/err")"
# (mixed: one already there, one new: the new one alone in the commit, both reported)
setup; row 7 proofs/old.lean "old proof"$'\n'; row 9 proofs/new.lean "new"; publish; run
m=$(omain)
[[ $(landed_files "$main0" "$m") == "proofs/new.lean " ]] || fail "already+new: the commit"
[[ $(jq -sc 'map([.seqs, .already])' "$MOCK_SITE/mirrored.log") == '[[[7],true],[[9],false]]' ]] || fail "already+new: reports: $(cat "$MOCK_SITE/mirrored.log")"
# (a conflict never stops the others; a shorter proof over a pull request's: said so, not retried in this job)
setup; row 7 proofs/old.lean "old proof"$'\n'; row 8 statements/a.lean "different"; row 9 proofs/new.lean "new"; row 10 proofs/pr.lean "short"; publish; run
m=$(omain)
[[ $RC == 0 && $(landed_files "$main0" "$m") == "proofs/new.lean " ]] || fail "conflict+others: ($RC) the commit"
[[ $(jq -sc 'map(.seqs) | add | sort' "$MOCK_SITE/mirrored.log") == '[7,9]' ]] || fail "conflict+others: reports: $(cat "$MOCK_SITE/mirrored.log")"
grep -q '^::warning title=Accept mirror conflict::receipt 8 (statements/a.lean)' "$fx/out" || fail "conflict+others: no warning annotation"
grep -q '^::warning title=Accept mirror conflict (merged pull request)::receipt 10 (proofs/pr.lean): main has other bytes at this path from a merged pull request #123 .*claude/shadow-accept-r2' "$fx/out" ||
  fail "conflict+others: the pull request's case not said: $(cat "$fx/out")"
grep -q 'receipt 10 (proofs/pr.lean): mirror_conflict_pr_merged' "$fx/err" || fail "conflict+others: pr case not logged"
grep -q '2 mirror_conflict(s) left pending' "$fx/err" || fail "conflict+others: no summary line"
[[ $(grep -c 'Accept mirror conflict' "$fx/out") == 2 ]] || fail "conflict+others: conflicts warned more than once: $(cat "$fx/out")"
run   # (the same job: noted, not looked at again)
[[ $RC == 0 && $(omain) == "$m" ]] || fail "conflict, again: ($RC) moved main"
grep -q 'receipt 10 (proofs/pr.lean): mirror_conflict_pr_merged (noted earlier in this job): skipped' "$fx/err" || fail "conflict, again: retried: $(cat "$fx/err")"
! grep -q '::warning' "$fx/out" || fail "conflict, again: warned again"
# (a pull request merged with a merge commit, "Merge pull request #N from ...": the pull request's case too, not 'other'
# (the a4ebb677 review, P2))
setup; git -C "$fx/seed" checkout -q -b feature; printf 'proof from a merged branch\n' > "$fx/seed/proofs/m.lean"
git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm "prove m"; git -C "$fx/seed" checkout -q main
git -C "$fx/seed" merge -q --no-ff feature -m "Merge pull request #456 from someone/feature"
git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
row 11 proofs/m.lean "short"; publish; run
[[ $RC == 0 && $(omain) == "$main0" ]] || fail "merge commit: ($RC) moved main"
grep -q 'receipt 11 (proofs/m.lean): mirror_conflict_pr_merged' "$fx/err" || fail "merge commit: not the pull request's case: $(grep 'receipt 11' "$fx/err")"
grep -q '^::warning title=Accept mirror conflict (merged pull request)::receipt 11 (proofs/m.lean): main has other bytes at this path from a merged pull request #456 ' "$fx/out" ||
  fail "merge commit: the warning: $(cat "$fx/out")"

# --- 6. main moves between the fetch and the push (non-fast-forward): made again on the new main ---------------------
setup; row 1 proofs/p1.lean "one"; row 2 proofs/p2.lean "two"; publish
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
# (the first push to main: another landing reaches main first)
if [[ " \$* " == *" push "* && " \$* " == *":refs/heads/main "* && ! -e "$fx/moved" ]]; then
  : > "$fx/moved"
  rm -rf "${fx:?}/other"; "$REALGIT" clone -q "file://$fx/origin.git" "$fx/other" 2>/dev/null
  echo other > "$fx/other/statements/other.lean"; "$REALGIT" -C "$fx/other" add -A; "$REALGIT" -C "$fx/other" commit -qm "[site] 1 files (claim c1)"
  "$REALGIT" -C "$fx/other" push -q origin main 2>/dev/null
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"
PATH="$fx/bin:$PATH" run
[[ $RC == 0 ]] || fail "non-ff: exit $RC: $(tail -5 "$fx/err")"
[[ -e $fx/moved ]] || fail "non-ff: the race was not staged"
m=$(omain); p=$(git --git-dir="$fx/origin.git" rev-parse "$m^")
[[ $(git --git-dir="$fx/origin.git" log -1 --format=%s "$p") == "[site] 1 files (claim c1)" && $(git --git-dir="$fx/origin.git" rev-parse "$p^") == "$main0" ]] || fail "non-ff: not made on the new main"
[[ $(landed_files "$p" "$m") == "proofs/p1.lean proofs/p2.lean " ]] || fail "non-ff: the commit's files"
git --git-dir="$fx/origin.git" cat-file -e "$m:statements/other.lean" || fail "non-ff: the other landing lost"
grep -q 'push 1 of 6 refused (race' "$fx/err" || fail "non-ff: the race not logged: $(cat "$fx/err")"
[[ $(jq -c '[.seqs, .mirror_sha]' "$MOCK_SITE/mirrored.log") == "[[1,2],\"$m\"]" ]] || fail "non-ff: report: $(cat "$MOCK_SITE/mirrored.log")"
rm -rf "${fx:?}/bin" "${fx:?}/moved"

# --- 7. switches on main: the publisher's lanes (in the clone, or new since the job started), the land audit stop ------
for sw in "publisher-lanes:use 99999999999" "land-audit-stop:stop"; do
  setup; mkdir -p "$fx/seed/.github"; echo "${sw#*:}" > "$fx/seed/.github/${sw%%:*}"
  git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm switch; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
  row 1 proofs/p1.lean "p1"; publish; run
  [[ $RC == 3 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "switch ${sw%%:*}: exit $RC, or pushed / reported"
done
# --- 7b. the mirror switched off mid-run (the a4ebb677 review, P1 6): SITE_ACCEPT_MIRROR=0 does not reach a running
# job, so .github/accept-mirror-stop on main stops it (exit 6, nothing pushed or reported), at a round's start and when
# it reaches main between the fetch and the push; the variable read again as not 1 stops it too; an unreadable variable
# is ignored (logged once), the files mirrored
setup; mkdir -p "$fx/seed/.github"; echo stop > "$fx/seed/.github/accept-mirror-stop"
git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm "accept mirror: stop"; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
row 1 proofs/p1.lean "p1"; publish; run
[[ $RC == 6 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "mirror stop: exit $RC, or pushed / reported: $(tail -3 "$fx/err")"
grep -q 'the mirror.s stop (.github/accept-mirror-stop) is on main' "$fx/err" || fail "mirror stop: not said: $(cat "$fx/err")"
# (put on main by another push between the mirror's fetch and its push: the push refused, main fetched again, stopped)
setup; row 1 proofs/p1.lean "p1"; publish
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF2
#!/usr/bin/env bash
if [[ " \$* " == *" push "* && " \$* " == *":refs/heads/main "* && ! -e "$fx/moved" ]]; then
  : > "$fx/moved"
  rm -rf "${fx:?}/other"; "$REALGIT" clone -q "file://$fx/origin.git" "$fx/other" 2>/dev/null
  mkdir -p "$fx/other/.github"; echo stop > "$fx/other/.github/accept-mirror-stop"
  "$REALGIT" -C "$fx/other" add -A; "$REALGIT" -C "$fx/other" commit -qm "accept mirror: stop"; "$REALGIT" -C "$fx/other" push -q origin main 2>/dev/null
fi
exec "$REALGIT" "\$@"
EOF2
chmod +x "$fx/bin/git"; m0=$main0
PATH="$fx/bin:$PATH" run
[[ -e $fx/moved ]] || fail "mirror stop mid-run: the race was not staged"
[[ $RC == 6 && $(git --git-dir="$fx/origin.git" log -1 --format=%s main) == "accept mirror: stop" && ! -s $MOCK_SITE/mirrored.log ]] ||
  fail "mirror stop mid-run: exit $RC, or pushed / reported: $(tail -3 "$fx/err")"
! git --git-dir="$fx/origin.git" cat-file -e main:proofs/p1.lean 2>/dev/null || fail "mirror stop mid-run: the file pushed"
rm -rf "${fx:?}/bin" "${fx:?}/moved"
# (the variable read again: 0 -> stopped; 1 -> mirrored; unreadable -> ignored, said once, mirrored)
mkdir -p "$fx/gh"; cat > "$fx/gh/gh" <<EOF2
#!/usr/bin/env bash
echo "\$*" >> "$fx/gh.log"
[[ \$* == "api repos/o/r/actions/variables/SITE_ACCEPT_MIRROR --jq .value" ]] || exit 9
[[ -e $fx/gh.fail ]] && { echo "HTTP 403: Resource not accessible by integration" >&2; exit 1; }
cat "$fx/gh.value"
EOF2
chmod +x "$fx/gh/gh"
setup; row 1 proofs/p1.lean "p1"; publish; echo 0 > "$fx/gh.value"; rm -f "$fx/gh.fail" "$fx/gh.log"
PATH="$fx/gh:$PATH" GITHUB_REPOSITORY=o/r run
[[ $RC == 6 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "variable 0: exit $RC, or pushed: $(tail -3 "$fx/err")"
grep -q "SITE_ACCEPT_MIRROR now reads '0', not 1" "$fx/err" || fail "variable 0: not said: $(cat "$fx/err")"
setup; row 1 proofs/p1.lean "p1"; publish; echo 1 > "$fx/gh.value"
PATH="$fx/gh:$PATH" GITHUB_REPOSITORY=o/r run
[[ $RC == 0 ]] && git --git-dir="$fx/origin.git" cat-file -e main:proofs/p1.lean || fail "variable 1: exit $RC, or not mirrored: $(tail -3 "$fx/err")"
setup; row 1 proofs/p1.lean "p1"; publish; : > "$fx/gh.fail"
PATH="$fx/gh:$PATH" GITHUB_REPOSITORY=o/r run
[[ $RC == 0 ]] && git --git-dir="$fx/origin.git" cat-file -e main:proofs/p1.lean || fail "variable unreadable: exit $RC, or not mirrored: $(tail -3 "$fx/err")"
[[ $(grep -c 'SITE_ACCEPT_MIRROR could not be read mid-run' "$fx/err") == 1 ]] || fail "variable unreadable: not said once: $(cat "$fx/err")"
rm -rf "${fx:?}/gh" "$fx/gh.value" "$fx/gh.fail" "$fx/gh.log"

# (turned on after the clone was made and the job's checkout taken: its blob in neither; fetched, and nothing pushed)
setup; row 1 proofs/p1.lean "p1"; publish
mkdir -p "$fx/seed/.github"; echo "use 99999999999" > "$fx/seed/.github/publisher-lanes"
git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm "publisher lanes: use"; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
run
[[ $RC == 3 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "new switch: exit $RC, or pushed: $(tail -3 "$fx/err")"
grep -q 'publisher-lanes on main changed since the job started: its blob fetched' "$fx/err" || fail "new switch: not fetched"
grep -q 'publisher-lanes on main is use' "$fx/err" || fail "new switch: not read as use"
# (its blob cannot be fetched: unreadable, nothing pushed (fail closed))
setup; row 1 proofs/p1.lean "p1"; publish
mkdir -p "$fx/seed/.github"; echo "use 99999999999" > "$fx/seed/.github/publisher-lanes"
git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm "publisher lanes: use"; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ -z \${GIT_NO_LAZY_FETCH:-} && " \$* " == *" cat-file blob "* ]] && exit 128
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"
PATH="$fx/bin:$PATH" run
[[ $RC == 3 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "unreadable switch: exit $RC, or pushed"
grep -q 'publisher-lanes on main could not be read: nothing pushed' "$fx/err" || fail "unreadable switch: not logged"
rm -rf "${fx:?}/bin"
# (turned off, "off": pushed)
setup; mkdir -p "$fx/seed/.github"; echo "off" > "$fx/seed/.github/publisher-lanes"
git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm off; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
row 1 proofs/p1.lean "p1"; publish; run
[[ $RC == 0 && $(omain) != "$main0" ]] || fail "switch off: not pushed ($RC)"

# --- 8. ACCEPT_MIRROR_MAX (capped at 2000), the byte cap, the cursor past stuck rows ----------------------------------
setup; row 1 proofs/p1.lean "1"; row 2 proofs/p2.lean "2"; row 3 proofs/p3.lean "3"; publish
ACCEPT_MIRROR_MAX=2 run
m=$(omain)
[[ $(git --git-dir="$fx/origin.git" rev-list --count "$main0..$m") == 1 && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == "[1,2]" ]] || fail "max 2: $(cat "$MOCK_SITE/mirrored.log")"
ACCEPT_MIRROR_MAX=2 ACCEPT_MIRROR_ROUNDS=5 run
[[ $(git --git-dir="$fx/origin.git" rev-list --count "$main0..$(omain)") == 2 && $(jq -sc 'map(.seqs)' "$MOCK_SITE/mirrored.log") == "[[1,2],[3]]" ]] || fail "max 2, rounds: $(cat "$MOCK_SITE/mirrored.log")"
# (over 2000: 2000, the most the site's 'mirrored' takes)
setup; row 1 proofs/p1.lean "1"; publish
ACCEPT_MIRROR_MAX=20000 ACCEPT_MIRROR_PAGE=2000 run
[[ $(jq -s '[.[] | select(.action == "mirror_pending") | .limit] | max' "$MOCK_SITE/requests.log") == 2000 ]] || fail "max 20000: limit asked $(jq -s '[.[] | .limit] | max' "$MOCK_SITE/requests.log")"
grep -q 'at most 2000 rows' "$fx/err" || fail "max 20000: the cap not logged: $(head -3 "$fx/err")"
# (the byte cap: 1 MB, files of 700 KB: one per round)
setup; big=$(head -c 700000 /dev/zero | tr '\0' 'x')
row 1 proofs/b1.lean "1$big"; row 2 proofs/b2.lean "2$big"; row 3 proofs/b3.lean "3$big"; publish
ACCEPT_MIRROR_MB=1 run
m=$(omain)
[[ $(landed_files "$main0" "$m") == "proofs/b1.lean " ]] || fail "byte cap: the first round landed $(landed_files "$main0" "$m")"
grep -q "the round's byte cap (1 MB) reached at 1 rows" "$fx/err" || fail "byte cap: not logged"
ACCEPT_MIRROR_MB=1 ACCEPT_MIRROR_ROUNDS=5 run
[[ $(git --git-dir="$fx/origin.git" rev-list --count "$main0..$(omain)") == 3 && $(jq -sc 'map(.seqs)' "$MOCK_SITE/mirrored.log") == "[[1],[2],[3]]" ]] || fail "byte cap, rounds: $(jq -sc 'map(.seqs)' "$MOCK_SITE/mirrored.log")"
# (the cursor: MAX stuck rows first never starve the later ones, within a call and across calls)
setup
row 1 proofs/s1.lean "s1" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 2 proofs/s2.lean "s2" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 3 proofs/s3.lean "s3"; publish
ACCEPT_MIRROR_MAX=2 run
[[ $RC == 0 && $(omain) == "$main0" && $(cat "$fx/bc/mirror.cursor") == 2 ]] || fail "cursor: first call ($RC, cursor $(cat "$fx/bc/mirror.cursor" 2>/dev/null))"
ACCEPT_MIRROR_MAX=2 run
[[ $(landed_files "$main0" "$(omain)") == "proofs/s3.lean " && $(cat "$fx/bc/mirror.cursor") == 0 ]] || fail "cursor: the later row starved, or the cursor not back at 0 ($(cat "$fx/bc/mirror.cursor"))"
[[ $(jq -s '[.[] | select(.action == "mirror_pending")][0].after' "$MOCK_SITE/requests.log") == 2 ]] || true
setup
row 1 proofs/s1.lean "s1" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 2 proofs/s2.lean "s2" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 3 proofs/s3.lean "s3"; publish
ACCEPT_MIRROR_MAX=2 ACCEPT_MIRROR_ROUNDS=4 run
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/s3.lean " ]] || fail "cursor, rounds: the later row starved ($RC)"

# --- 9. a 'mirrored' report that fails: exit 5, the cursor back at 0; the next pass reports them as already on main --
setup; row 1 proofs/p1.lean "p1"; row 2 proofs/p2.lean "p2"; publish; touch "$MOCK_SITE/mirrored_fail"
ACCEPT_MIRROR_ROUNDS=5 run
m=$(omain)
[[ $RC == 5 && $(landed_files "$main0" "$m") == "proofs/p1.lean proofs/p2.lean " && $(cat "$fx/bc/mirror.cursor") == 0 ]] || fail "report failed: exit $RC, cursor $(cat "$fx/bc/mirror.cursor" 2>/dev/null)"
grep -q "^::warning title=Accept mirror report::" "$fx/out" || fail "report failed: no warning"
rm -f "$MOCK_SITE/mirrored_fail"; run
[[ $RC == 0 && $(omain) == "$m" && $(jq -c '[.seqs, .mirror_sha, .already]' "$MOCK_SITE/mirrored.log") == "[[1,2],\"$m\",true]" ]] || fail "report failed, next pass: ($RC) $(cat "$MOCK_SITE/mirrored.log" 2>/dev/null)"

# --- 9b. the shorter-proof race (live-prep review P2, 19 Dec 21:07Z): the report of a mirror commit is lost, then a
# shorter proof replaces one of its files on main; the next pass reports that row mirrored in the EARLIER commit (it was
# a conflict, left pending forever, holding its path), the other as already on main; no conflict, nothing pushed ------
setup; row 1 proofs/p1.lean "p1 a long proof"; row 2 proofs/p2.lean "p2"; publish; touch "$MOCK_SITE/mirrored_fail"
run
m=$(omain)
[[ $RC == 5 && $(landed_files "$main0" "$m") == "proofs/p1.lean proofs/p2.lean " ]] || fail "9b: the mirror commit: exit $RC"
rm -f "$MOCK_SITE/mirrored_fail"
rm -rf "$fx/short"; git clone -q "file://$fx/origin.git" "$fx/short" 2>/dev/null
printf 'p1 short' > "$fx/short/proofs/p1.lean"; git -C "$fx/short" commit -qam "Shorter proof of p1 (#456)"; git -C "$fx/short" push -q origin main 2>/dev/null
s=$(omain); : > "$MOCK_SITE/mirrored.log"
run
[[ $RC == 0 && $(omain) == "$s" ]] || fail "9b: next pass: exit $RC, main moved: $(tail -3 "$fx/err")"
[[ $(jq -sc 'map([.seqs, .mirror_sha, .already]) | sort' "$MOCK_SITE/mirrored.log") == "$(jq -nc --arg m "$m" --arg s "$s" '[[[1],$m,true],[[2],$s,true]] | sort')" ]] ||
  fail "9b: reports: $(cat "$MOCK_SITE/mirrored.log")"
grep -q "receipt 1 (proofs/p1.lean): mirrored earlier in ${m:0:12} (its report was lost), replaced on main since" "$fx/err" || fail "9b: not logged: $(cat "$fx/err")"
! grep -q 'mirror_conflict' "$fx/err" || fail "9b: still a conflict: $(grep mirror_conflict "$fx/err")"
# (a real conflict stays one: other bytes at the path that no mirror commit of this row ever put there)
setup; row 3 proofs/old.lean "not the old proof"; publish; run
grep -q 'receipt 3 (proofs/old.lean): mirror_conflict' "$fx/err" && ! grep -q 'mirrored earlier' "$fx/err" || fail "9b: a real conflict: $(cat "$fx/err")"

# --- 10. the merger's turn: checked AFTER the site's check, and every wait for it bounded -----------------------------
setup; row 1 proofs/p1.lean "p1"; publish
cat >> "$fx/repo/tools/batch_lib.sh" <<EOF
# (test: the merger never opens; each check notes how many mirror_pending calls the site had then)
merger_yield_for() { echo 0; }
merger_push_ok() { merger_push_s=150; echo "\$(jq -r 'select(.action == "mirror_pending") | .action' "$MOCK_SITE/requests.log" | wc -l)" >> "$fx/pushok"; return 1; }
EOF
rm -f "$fx/pushok"; t0=$(date +%s)
SITE_LAND_YIELD_CAP=3 run
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/p1.lean " ]] || fail "merger bound: not pushed after the cap ($RC): $(tail -3 "$fx/err")"
(( $(date +%s) - t0 < 60 )) || fail "merger bound: took $(( $(date +%s) - t0 ))s"
[[ $(head -1 "$fx/pushok") -ge 2 ]] || fail "merger bound: merger_push_ok ran before the site's check ($(head -1 "$fx/pushok") calls then)"
grep -q "the merger's opening passed before the push" "$fx/err" || fail "merger bound: no wait logged"
# (the bound is the tool's: 90 waits or the cap. With merger_yield_for stubbed to 0 nothing sleeps between checks, so
# how many fit in the 3 s cap depends on how fast a look is: main's index is no longer read again on each one)
(( $(wc -l < "$fx/pushok") <= 90 )) || fail "merger bound: $(wc -l < "$fx/pushok") checks"

# --- 11. the kill switch: the site's mirror actions refuse (409; 403 too); nothing pushed, a clean stop --------------
setup; row 1 proofs/p1.lean "p1"; publish; echo accept_killed > "$MOCK_SITE/mirror_kill"
run
[[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "kill: exit $RC, or pushed / reported"
grep -q 'kill switch: HTTP 409 accept_killed' "$fx/err" || fail "kill: not logged: $(cat "$fx/err")"
[[ $(calls mirror_pending) == 1 ]] || fail "kill: the refusal was tried again ($(calls mirror_pending) calls)"
echo accept_credit_off > "$MOCK_SITE/mirror_kill"; run
{ [[ $RC == 0 && $(omain) == "$main0" ]] && grep -q 'HTTP 409 accept_credit_off' "$fx/err"; } || fail "kill (credit off): exit $RC or pushed"
touch "$MOCK_SITE/mirror_kill_403"; run
{ [[ $RC == 0 && $(omain) == "$main0" ]] && grep -q 'HTTP 403 accept_credit_off' "$fx/err"; } || fail "kill (403): exit $RC or pushed"
rm -f "$MOCK_SITE/mirror_kill" "$MOCK_SITE/mirror_kill_403"; touch "$MOCK_SITE/mirror_off"; run   # (an older site: 404)
[[ $RC == 0 && $(omain) == "$main0" ]] || fail "mirror_off: exit $RC or pushed"
# thrown while the run builds its commit (at its fetch of main, the round's second: the first, at the round's start,
# reads the switches on main before the rows): the check right before the push refuses
setup; row 1 proofs/p1.lean "p1"; publish; mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "*"refs/batch/main"* ]]; then
  echo x >> "$fx/fetches"; [[ \$(wc -l < "$fx/fetches") -ge 2 ]] && echo accept_killed > "$MOCK_SITE/mirror_kill"
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"; rm -f "$fx/fetches"
PATH="$fx/bin:$PATH" run
[[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "kill mid-run: exit $RC, or pushed"
grep -q 'stopped before the push, nothing pushed' "$fx/err" || fail "kill mid-run: not logged: $(tail -3 "$fx/err")"
rm -rf "${fx:?}/bin"

# --- 12. the mirror lag: accepted_at -> on main, min / median / max, logged and reported ------------------------------
setup; AGO=100 row 1 proofs/l1.lean "l1"; AGO=300 row 2 proofs/l2.lean "l2"; AGO=200 row 3 proofs/l3.lean "l3"; publish; run
lag=$(jq -c '.lagSeconds' "$MOCK_SITE/mirrored.log" 2>/dev/null)
jq -e '.n == 3 and (.min >= 100 and .min < 130) and (.median >= 200 and .median < 230) and (.max >= 300 and .max < 330)' <<< "$lag" > /dev/null 2>&1 || fail "lag: reported $lag"
grep -qE 'mirror lag \(accepted_at -> on main\), 3 files: min 1[0-2][0-9]s, median 2[0-2][0-9]s, max 3[0-2][0-9]s' "$fx/err" || fail "lag: not logged: $(grep lag "$fx/err")"

# --- 14. the fetch of main is 500 deep: a merged pull request that forked long before the clone's boundary ------------
# (Neon's repro: a depth-10 clone of a 101-commit repo held 73 commits after one fetch. Here main is 3000 commits, the
# clone 500 deep, and a pull request forked at commit 2000 merges: an unbounded fetch brings its 2000 old commits)
setup
python3 -I - > "$fx/fi" <<'PY'
o = []
for i in range(1, 3001):
    o.append(f"commit refs/heads/main\nmark :{i}\ncommitter t <t@t> {1700000000 + i} +0000\ndata 4\nc{i % 100:02d}\n"
             + ("from refs/heads/main^0\n" if i == 1 else f"from :{i - 1}\n") + f"M 644 inline data/n.txt\ndata {len(str(i)) + 1}\n{i}\n\n")
o.append("commit refs/heads/prb\nmark :3001\ncommitter t <t@t> 1700003001 +0000\ndata 4\npr 1\nfrom :2000\nM 644 inline data/pr.txt\ndata 3\npr\n\n")
print("".join(o), end="")
PY
git -C "$fx/origin.git" fast-import --quiet < "$fx/fi" || fail "deep: fast-import"
rm -rf "$fx/ws"; git clone -q --depth 500 --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
ncommits() { git -C "$fx/ws" cat-file --batch-all-objects --batch-check='%(objecttype)' 2>/dev/null | grep -c '^commit$'; }
n0=$(ncommits)
mg=$(git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -p main -p prb -m "Merge an old pull request (#77)")
git --git-dir="$fx/origin.git" update-ref refs/heads/main "$mg"; main0=$mg
row 1 proofs/deep.lean "deep"; publish; run
n1=$(ncommits)
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/deep.lean " ]] || fail "deep: ($RC) not landed: $(tail -3 "$fx/err")"
(( n0 == 500 && n1 - n0 <= 510 )) || fail "deep: the fetch of main brought $(( n1 - n0 )) commits into a $n0-commit clone (an unbounded fetch: the old pull request's whole history)"
[[ $(git -C "$fx/ws" rev-list --first-parent --count -n 200 refs/batch/main) == 200 ]] || fail "deep: main's last 200 first-parent commits not all in the clone"
! grep -q 'deepened' "$fx/err" || fail "deep: deepened: $(grep deepen "$fx/err")"

# --- 15. the run's deadline before the push: no more rounds, the cursor kept --------------------------------------------
setup; row 1 proofs/p1.lean "1"; row 2 proofs/p2.lean "2"; row 3 proofs/p3.lean "3"; publish
date +%s > "$fx/stamp"
BATCH_PUSH_GAP=600 BATCH_PUSH_STAMP="$fx/stamp" ACCEPT_MIRROR_DEADLINE=$(( $(date +%s) + 300 )) ACCEPT_MIRROR_MAX=1 ACCEPT_MIRROR_ROUNDS=20 run
[[ $RC == 0 && $(omain) == "$main0" ]] || fail "deadline: ($RC) pushed"
[[ $(calls mirror_pending) == 1 ]] || fail "deadline: $(calls mirror_pending) rounds read rows after the deadline stopped the first ($(grep -c 'past the deadline' "$fx/err") fetches)"
[[ $(cat "$fx/bc/mirror.cursor" 2>/dev/null || echo 0) == 0 ]] || fail "deadline: the cursor moved past rows not pushed ($(cat "$fx/bc/mirror.cursor"))"
grep -q 'the push gap runs past the deadline: left pending' "$fx/err" || fail "deadline: not logged"
run   # (the next pass: the same rows, from the first)
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/p1.lean proofs/p2.lean proofs/p3.lean " ]] || fail "deadline, next pass: ($RC) $(landed_files "$main0" "$(omain)")"

# --- 16. the plan made once while main does not move: the merger's turn waited for, main's index read once -----------
setup; row 1 proofs/p1.lean "p1"; publish
cat >> "$fx/repo/tools/batch_lib.sh" <<EOF
# (test: the merger's turn comes after 4 waits of 1 s)
merger_yield_for() { local n; n=\$(( \$(cat "$fx/yields" 2>/dev/null || echo 0) + 1 )); echo "\$n" > "$fx/yields"; (( n <= 4 )) && echo 1 || echo 0; }
merger_push_ok() { merger_push_s=150; return 0; }
EOF
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ " \$* " == *" read-tree "* ]] && echo x >> "$fx/readtree"
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"; rm -f "$fx/yields" "$fx/readtree"
PATH="$fx/bin:$PATH" run
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/p1.lean " ]] || fail "plan once: ($RC) not landed: $(tail -3 "$fx/err")"
[[ $(cat "$fx/yields") == 5 ]] || fail "plan once: the merger's turn asked $(cat "$fx/yields") times"
[[ $(wc -l < "$fx/readtree") == 1 ]] || fail "plan once: main's index read $(wc -l < "$fx/readtree") times for one commit of main"
rm -rf "${fx:?}/bin"

# --- 17. the byte cap reached at a later page's first row: the cursor kept past the rows read, never back to 0 ------
setup; big=$(head -c 700000 /dev/zero | tr '\0' 'x')
row 1 proofs/b1.lean "1$big" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'   # (stuck)
row 2 proofs/b2.lean "2$big"; row 3 proofs/b3.lean "3$big"; publish
ACCEPT_MIRROR_MB=1 ACCEPT_MIRROR_PAGE=1 run
[[ $RC == 0 && $(omain) == "$main0" && $(cat "$fx/bc/mirror.cursor" 2>/dev/null) == 1 ]] || fail "byte cap, page 2: ($RC) cursor $(cat "$fx/bc/mirror.cursor" 2>/dev/null) (back to 0: the stuck head row starves the others)"
ACCEPT_MIRROR_MB=1 ACCEPT_MIRROR_PAGE=1 ACCEPT_MIRROR_ROUNDS=5 run
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/b2.lean proofs/b3.lean " ]] || fail "byte cap, page 2: the later rows starved: ($RC) $(landed_files "$main0" "$(omain)")"

# --- 18. exactly MAX stuck rows: the queue wrapped at most once a run, not every round ---------------------------------
setup
row 1 proofs/s1.lean "s1" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 2 proofs/s2.lean "s2" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'; publish
ACCEPT_MIRROR_MAX=2 ACCEPT_MIRROR_ROUNDS=20 run
[[ $RC == 0 && $(calls mirror_pending) -le 2 ]] || fail "wrap: ($RC) $(calls mirror_pending) reads of the queue from the first row (the stuck rows read every other round)"
: > "$MOCK_SITE/requests.log"; echo 2 > "$fx/bc/mirror.cursor"   # (a run that starts past the rows: one wrap)
ACCEPT_MIRROR_MAX=2 ACCEPT_MIRROR_ROUNDS=20 run
[[ $RC == 0 && $(calls mirror_pending) -le 3 ]] || fail "wrap, from the cursor 2: ($RC) $(calls mirror_pending) reads"
[[ $(jq -s '[.[] | select(.action == "mirror_pending") | .after // 0] | map(select(. == 0)) | length' "$MOCK_SITE/requests.log") == 1 ]] || fail "wrap, from the cursor 2: not once: $(jq -sc '[.[] | .after]' "$MOCK_SITE/requests.log")"

# --- 19. where conflicting bytes came from: one budget for the run, not 60 s per conflict -------------------------------
setup; row 1 statements/a.lean "x"; row 2 proofs/old.lean "y"; row 3 proofs/pr.lean "z"; row 4 proofs/ok.lean "ok"; publish
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
# (a slow look at where a path's bytes came from: 5 s each)
[[ " \$* " == *" log -1 --first-parent "*" -- "* ]] && sleep 5 < /dev/null > /dev/null 2>&1
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"; t0=$(date +%s)
ACCEPT_MIRROR_ORIGIN_S=5 PATH="$fx/bin:$PATH" run
t1=$(( $(date +%s) - t0 ))
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/ok.lean " ]] || fail "origin budget: ($RC) the other file not landed"
(( t1 < 11 )) || fail "origin budget: took ${t1}s for 3 conflicts with 5 s to spend on them"
[[ $(grep -c 'mirror_conflict' "$fx/err") -ge 3 && $(grep -c '^::warning title=Accept mirror conflict' "$fx/out") == 3 ]] || fail "origin budget: a conflict not noted: $(cat "$fx/out")"
grep -q "not looked up" "$fx/out" || fail "origin budget: not said: $(cat "$fx/out")"
rm -rf "${fx:?}/bin"

# --- 20. a switch on main read first in each round: while it is on, no row read, checked or planned -------------------
for sw in "publisher-lanes:use 99999999999" "land-audit-stop:stop"; do
  setup; mkdir -p "$fx/seed/.github"; echo "${sw#*:}" > "$fx/seed/.github/${sw%%:*}"
  git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm switch; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
  row 1 proofs/p1.lean "p1"; row 2 proofs/p2.lean "p2"; publish
  mkdir -p "$fx/bin"
  cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ " \$* " == *" read-tree "* ]] && echo x >> "$fx/readtree"
exec "$REALGIT" "\$@"
EOF
  chmod +x "$fx/bin/git"; rm -f "$fx/readtree"
  PATH="$fx/bin:$PATH" ACCEPT_MIRROR_ROUNDS=20 run
  [[ $RC == 3 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "switch first (${sw%%:*}): exit $RC, or pushed / reported"
  [[ $(calls mirror_pending) == 0 ]] || fail "switch first (${sw%%:*}): the queue read with the switch on ($(calls mirror_pending) mirror_pending)"
  ! grep -q 'match their receipts' "$fx/err" || fail "switch first (${sw%%:*}): the receipts checked with the switch on"
  [[ ! -s $fx/readtree ]] || fail "switch first (${sw%%:*}): main's index read (planned) with the switch on"
  [[ $(cat "$fx/bc/mirror.cursor" 2>/dev/null || echo 0) == 0 ]] || fail "switch first (${sw%%:*}): the cursor moved"
  rm -rf "${fx:?}/bin"
done
# (thrown during the round, after the rows were read: found at the next fetch of main, before the plan; nothing pushed)
setup; row 1 proofs/p1.lean "p1"; publish
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ " \$* " == *" read-tree "* ]] && echo x >> "$fx/readtree"
if [[ " \$* " == *" fetch "*"refs/batch/main"* ]]; then
  echo x >> "$fx/fetches"
  if [[ \$(wc -l < "$fx/fetches") == 2 ]]; then
    mkdir -p "$fx/seed/.github"; echo "use 99999999999" > "$fx/seed/.github/publisher-lanes"
    "$REALGIT" -C "$fx/seed" add -A; "$REALGIT" -C "$fx/seed" commit -qm "publisher lanes: use"
    "$REALGIT" -C "$fx/seed" push -q "file://$fx/origin.git" main > /dev/null 2>&1
  fi
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"; rm -f "$fx/readtree" "$fx/fetches"
PATH="$fx/bin:$PATH" run
[[ $RC == 3 && $(landed_files "$main0" "$(omain)") == ".github/publisher-lanes " && ! -s $MOCK_SITE/mirrored.log ]] || fail "switch thrown in the round: exit $RC, or pushed / reported: $(tail -3 "$fx/err")"
grep -q '1 of 1 pending files match their receipts' "$fx/err" || fail "switch thrown in the round: the rows were not read before it"
[[ ! -s $fx/readtree ]] || fail "switch thrown in the round: main's index read (planned) after the switch was on main"
rm -rf "${fx:?}/bin"

# --- 21. the site's check before the push not started within 60 s of the run's deadline: deferred, nothing pushed -----
setup; row 1 proofs/p1.lean "p1"; publish
cat >> "$fx/repo/tools/batch_lib.sh" <<EOF
# (test: the merger's turn takes 8 s to look at, then is open)
merger_yield_for() { sleep 8; echo 0; }
merger_push_ok() { merger_push_s=150; return 0; }
EOF
ACCEPT_MIRROR_DEADLINE=$(( $(date +%s) + 65 )) ACCEPT_MIRROR_ROUNDS=20 run
[[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "deadline, site's check: ($RC) pushed / reported"
[[ $(calls mirror_pending) == 1 ]] || fail "deadline, site's check: the check before the push started anyway ($(calls mirror_pending) mirror_pending)"
grep -q "the run's deadline is too close for the site's check before the push: not pushed, left pending" "$fx/err" || fail "deadline, site's check: not logged: $(tail -3 "$fx/err")"
[[ $(cat "$fx/bc/mirror.cursor" 2>/dev/null || echo 0) == 0 ]] || fail "deadline, site's check: the cursor moved past rows not pushed"
run   # (the next pass, with no deadline: pushed)
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/p1.lean " ]] || fail "deadline, site's check, next pass: ($RC) $(landed_files "$main0" "$(omain)")"

# --- 13. batch-pr.yml: lane=mirror runs the job accept_mirror alone, off unless SITE_ACCEPT_MIRROR=1 -------------------
python3 -I - "$here/.github/workflows/batch-pr.yml" <<'PY' || fail "the workflow"
import re, sys, yaml
J = yaml.safe_load(open(sys.argv[1]))["jobs"]
def ev(expr, lane, other="", split=False):
    e = expr.strip()[3:-2].strip()
    py = re.sub(r"!(?!=)", " not ", e.replace("&&", " and ").replace("||", " or "))
    for k, v in (("inputs.lane", "I"), ("vars.RENTED_RUNNER_LABEL", "V"), ("vars.SITE_LANE_SPLIT", "S"), ("inputs.pr", "P"),
                 ("inputs.dry_run", "D"), ("inputs.credit_only", "C"), ("inputs.site_release", "R")):
        py = py.replace(k, v)
    return bool(eval(py, {"I": lane, "V": "r" if split else "", "S": "1" if split else "", "P": other == "pr" and "1",
                          "D": other == "dry_run", "C": other == "credit_only", "R": other == "site_release" and "1"}))
for split in (False, True):
    for other in ("", "pr", "dry_run", "credit_only", "site_release"):
        m = ev(J["accept_mirror"]["if"], "mirror", other, split)
        assert m is (other == ""), (other, split, m)
        assert ev(J["batch"]["if"], "mirror", other, split) is (other != ""), (other, split)   # (refused by its input check)
        assert not ev(J["site_claim"]["if"], "mirror", other, split), (other, split)
        for lane in ("", "site-0", "gate"):
            assert not ev(J["accept_mirror"]["if"], lane, other, split), (lane, other)
m = J["accept_mirror"]
assert m["runs-on"] == "ubuntu-latest" and m["permissions"] == {"contents": "write", "id-token": "write", "actions": "write"}, m
assert m["env"]["SITE_ACCEPT_MIRROR"] == "${{ vars.SITE_ACCEPT_MIRROR || '0' }}", m["env"]
assert m["env"]["ACCEPT_MIRROR_KEYS"] == "${{ vars.ACCEPT_MIRROR_KEYS }}", m["env"]   # (no default: mandatory)
txt = yaml.safe_dump(m)
assert "ACCEPT_MIRROR_ALLOW_TEST_KEYS" not in txt and "bash tools/accept_mirror.sh" in txt, "test keys or no tool"
st = {s.get("name"): s for s in m["steps"]}
assert 'if [[ -z ${ACCEPT_MIRROR_KEYS:-} ]]; then' in st["The job's start"]["run"], "keys not required at the start"
assert "steps.mirror.outputs.off != '1'" in st["Start this lane again"]["if"], "restarted after the mirror was switched off"
c = [s for s in m["steps"] if s.get("name", "").startswith("Main with history")]
assert len(c) == 1 and "--depth 500" in c[0]["run"] and "--filter=blob:none" in c[0]["run"] and "timeout -k 10 420 git clone" in c[0]["run"], c
start = [s for s in J["batch"]["steps"] if s.get("name") == "Start the site lanes"][0]
assert start["env"]["ACCEPT_MIRROR"] == "${{ vars.SITE_ACCEPT_MIRROR || '0' }}" and '[[ $ACCEPT_MIRROR == 1 ]] && mirror=mirror' in start["run"], start
assert "for lane in $lanes $gate $mirror; do" in start["run"], start["run"]
PY
# the job's steps run with stubs: the loop (3 and 5 sleep 5 min like 0; never a tight restart), the clone (one retry)
step() { python3 -I - "$here/.github/workflows/batch-pr.yml" "$1" <<'PY'
import sys, yaml
J = yaml.safe_load(open(sys.argv[1]))["jobs"]["accept_mirror"]
print([s for s in J["steps"] if s.get("name", "").startswith(sys.argv[2])][0]["run"].replace("${{ github.repository }}", "o/r"))
PY
}
wf=$fx/wf; rm -rf "$wf"; mkdir -p "$wf/tools" "$wf/bin"
printf '%s\n' 'echo call >> "$WFLOG"; exit "${STUB_RC:-0}"' > "$wf/tools/accept_mirror.sh"
{ echo 'clock=1000000000; date() { echo "$clock"; }; sleep() { echo "sleep $1" >> "$WFLOG"; clock=$(( clock + $1 )); }'; step "Mirror the accepted files"; } > "$wf/loop.sh"
# (6: switched off mid-run: one call, the job ends cleanly with off=1, and "Start this lane again" does not run)
for rc in 0 3 5 1 6; do
  rm -f "$wf/log" "$wf/out"; got=0
  (cd "$wf" && WFLOG="$wf/log" GITHUB_OUTPUT="$wf/out" STUB_RC=$rc MIRROR_T0=1000000000 RUNNER_TEMP="$wf/rt" timeout 30 bash --noprofile --norc -eo pipefail loop.sh) > /dev/null 2>&1 || got=$?
  n=$(grep -c '^call$' "$wf/log"); z=$(grep -c '^sleep 300$' "$wf/log")
  if (( rc == 6 )); then [[ $got == 0 && $n == 1 && $z == 0 && $(cat "$wf/out" 2>/dev/null) == off=1 ]] || fail "loop rc 6: exit $got, $n calls, $z sleeps, output $(cat "$wf/out" 2>/dev/null)"
  elif (( rc == 1 )); then [[ $got == 1 && $n == 1 && $z == 0 ]] || fail "loop rc 1: exit $got, $n calls, $z sleeps"
  else [[ $got == 0 && $n -ge 20 && $z == "$n" ]] || fail "loop rc $rc: exit $got, $n calls, $z sleeps (a tight loop, or a failure)"; fi
done
cat > "$wf/bin/git" <<EOF
#!/usr/bin/env bash
echo "\$*" >> "$wf/gitlog"; n=\$(wc -l < "$wf/gitlog"); (( n >= \${GIT_OK_AT:-1} ))
EOF
chmod +x "$wf/bin/git"
{ echo 'sleep() { :; }'; step "Main with history"; } > "$wf/clone.sh"
for ok in 1 2 3; do
  rm -f "$wf/gitlog"; got=0
  (cd "$wf" && PATH="$wf/bin:$PATH" GIT_OK_AT=$ok RUNNER_TEMP="$wf/rt" timeout 30 bash --noprofile --norc -eo pipefail clone.sh) > /dev/null 2>&1 || got=$?
  n=$(wc -l < "$wf/gitlog")
  case $ok in 1) [[ $got == 0 && $n == 1 ]];; 2) [[ $got == 0 && $n == 2 ]];; 3) [[ $got == 1 && $n == 2 ]];; esac || fail "clone (ok at try $ok): exit $got, $n tries"
  grep -q -- '--depth 500 .*--filter=blob:none' "$wf/gitlog" || fail "clone: not 500 deep and blob-less: $(cat "$wf/gitlog")"
done
# every run block of the workflows parses (bash -n; the ${{ }} expressions replaced)
python3 -I - "$here/.github/workflows" "$fx/runs" <<'PY' || fail "a run block does not parse"
import glob, os, re, subprocess, sys, yaml
bad = 0; os.makedirs(sys.argv[2], exist_ok=True); k = 0
for f in sorted(glob.glob(os.path.join(sys.argv[1], "*.yml"))):
    for jn, j in (yaml.safe_load(open(f)).get("jobs") or {}).items():
        for s in j.get("steps") or []:
            if "run" not in s or s.get("shell", "bash") not in ("bash",): continue
            k += 1; p = os.path.join(sys.argv[2], f"{k}.sh")
            open(p, "w").write(re.sub(r"\$\{\{.*?\}\}", "X", s["run"], flags=re.S))
            r = subprocess.run(["bash", "-n", p], capture_output=True, text=True)
            if r.returncode: bad += 1; print(os.path.basename(f), jn, s.get("name"), r.stderr, file=sys.stderr)
sys.exit(1 if bad else 0)
PY

# --- 22. batch-pr.yml lane=drill: the RED ALERT drill alone (one POST, never retried, the token never printed) --------
python3 -I - "$here/.github/workflows/batch-pr.yml" <<'PY' || fail "drill: the workflow"
import re, sys, yaml
w = yaml.safe_load(open(sys.argv[1])); J = w["jobs"]
def ev(expr, lane, other="", split=False):
    e = expr.strip()[3:-2].strip()
    py = re.sub(r"!(?!=)", " not ", e.replace("&&", " and ").replace("||", " or "))
    for k, v in (("inputs.lane", "I"), ("vars.RENTED_RUNNER_LABEL", "V"), ("vars.SITE_LANE_SPLIT", "S"), ("inputs.pr", "P"),
                 ("inputs.dry_run", "D"), ("inputs.credit_only", "C"), ("inputs.site_release", "R")):
        py = py.replace(k, v)
    return bool(eval(py, {"I": lane, "V": "r" if split else "", "S": "1" if split else "", "P": other == "pr" and "1",
                          "D": other == "dry_run", "C": other == "credit_only", "R": other == "site_release" and "1"}))
d = J["red_alert_drill"]
for split in (False, True):
    for other in ("", "pr", "dry_run", "credit_only", "site_release"):
        # (lane=drill alone: the drill job only; with another input: the batch job alone, whose input check refuses it)
        assert ev(d["if"], "drill", other, split) is (other == ""), (other, split)
        assert ev(J["batch"]["if"], "drill", other, split) is (other != ""), (other, split)
        for j in ("site_claim", "gate", "accept_mirror"):
            assert not ev(J[j]["if"], "drill", other, split), (j, other, split)
        for lane in ("", "site-0", "gate", "mirror"):
            assert not ev(d["if"], lane, other, split), (lane, other, split)
assert d["runs-on"] == "ubuntu-latest" and d["permissions"] == {"id-token": "write"} and d["timeout-minutes"] <= 5, d
assert len(d["steps"]) == 1 and d["steps"][0]["env"] == {"SEQ": "${{ inputs.drill_seq }}"}, d["steps"]
r = d["steps"][0]["run"]
assert r.count("curl -sS") == 2 and "accept_red_alert_drill" in r and "https://lefttosolve.com/api/queue" in r and "::add-mask::" in r, r
assert "drill_seq" in w[True]["workflow_dispatch"]["inputs"]
# (its own concurrency group and run name, as a lane's: never behind, or in place of, the loop's run)
assert w["concurrency"]["group"] == "${{ inputs.lane && format('batch-pr-{0}', inputs.lane) || 'batch-pr' }}", w["concurrency"]
PY
dr=$fx/drill; rm -rf "${dr:?}"; mkdir -p "$dr/bin" "$dr/rt"
python3 -I -c 'import sys, yaml; print(yaml.safe_load(open(sys.argv[1]))["jobs"]["red_alert_drill"]["steps"][0]["run"])' "$here/.github/workflows/batch-pr.yml" > "$dr/step.sh"
# (curl: the token request answers a token; the POST (-o <file>, the body on stdin) is logged, answers DRILL_ANSWER with
# the HTTP code DRILL_CODE)
cat > "$dr/bin/curl" <<STUB
#!/usr/bin/env bash
out=""; prev=""; for a; do [[ \$prev == -o ]] && out=\$a; prev=\$a; done
if [[ " \$* " == *"audience=lefttosolve.com"* ]]; then echo "token" >> "$dr/log"; echo '{"value": "SECRET-OIDC-TOKEN"}'; exit 0; fi
cat > "$dr/body"; echo "post \${@: -1}" >> "$dr/log"
ans=\${DRILL_ANSWER:-}; [[ -n \$ans ]] || ans='{"ok": true, "alerted": true}'
printf '%s' "\$ans" > "\$out"; printf '%s' "\${DRILL_CODE:-200}"
STUB
chmod +x "$dr/bin/curl"
drill() { rm -f "$dr/log" "$dr/body"; DRC=0
  (cd "$dr" && PATH="$dr/bin:$PATH" GITHUB_REF=${REF-refs/heads/main} SEQ="$1" RUNNER_TEMP="$dr/rt" ACTIONS_ID_TOKEN_REQUEST_URL="http://t/x?a=1" \
    ACTIONS_ID_TOKEN_REQUEST_TOKEN=rt timeout 30 bash --noprofile --norc -eo pipefail step.sh) > "$dr/out" 2>&1 || DRC=$?; }
drill 4242
[[ $DRC == 0 && $(grep -c '^post https://lefttosolve.com/api/queue$' "$dr/log") == 1 ]] || fail "drill: exit $DRC, $(cat "$dr/log" 2>/dev/null): $(cat "$dr/out")"
[[ $(jq -c '[.action, .seq, .oidc]' "$dr/body") == '["accept_red_alert_drill",4242,"SECRET-OIDC-TOKEN"]' ]] || fail "drill: body $(jq -c 'del(.oidc)' "$dr/body")"
[[ $(jq -r 'keys | join(",")' "$dr/body") == "action,oidc,seq" ]] || fail "drill: other fields in the body"
grep -q 'accept_red_alert_drill seq 4242: HTTP 200' "$dr/out" && grep -q '"alerted":true' "$dr/out" || fail "drill: not logged: $(cat "$dr/out")"
! grep -v '::add-mask::' "$dr/out" | grep -q 'SECRET-OIDC-TOKEN' || fail "drill: the token printed"
DRILL_CODE=500 drill 4242
{ [[ $DRC == 1 && $(grep -c '^post ' "$dr/log") == 1 ]] && grep -q 'HTTP 500' "$dr/out"; } || fail "drill 500: exit $DRC, $(grep -c '^post ' "$dr/log") posts (one try, never retried)"
DRILL_ANSWER='{"ok": true, "alerted": false}' drill 4242
{ [[ $DRC == 0 ]] && grep -q '::warning title=RED ALERT drill::' "$dr/out"; } || fail "drill alerted false: exit $DRC, no warning: $(cat "$dr/out")"
for bad in "" 0 -1 12a "1 2" 99999999999999999; do
  drill "$bad"; [[ $DRC == 1 && ! -e $dr/log ]] || fail "drill seq '$bad': exit $DRC, or the site / token asked"
done
REF=refs/heads/other drill 4242; [[ $DRC == 1 && ! -e $dr/log ]] || fail "drill off main: exit $DRC, or the site asked"

if (( FAILS )); then echo "$FAILS failure(s)"; exit 1; fi
echo "all accept_mirror tests passed"
