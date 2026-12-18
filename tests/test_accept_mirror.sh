#!/usr/bin/env bash
# tools/accept_mirror.sh against a local origin (a bare repository, a blob-less clone as the job's WS) and the mock site
# (tests/mock_site.py: mirror_pending, mirrored): off by default (no call at all); 3 files in ONE commit and one
# 'mirrored' report; a sha256 / git blob mismatch skipped; a file already on main reported with no commit, one with
# other bytes left pending; a push refused as main moved (non-fast-forward) made again on the new main; the receipt's
# signature (the hz1 TEST samples, tests' own key); the switches on main; the site's kill switch (before the run, and
# thrown while it runs: nothing pushed); the mirror lag (accepted_at -> on main) logged and reported; a mirror_conflict
# left pending while the other files go on. Run: bash tests/test_accept_mirror.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "${fx:?}"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc
unset BATCH_PUSH_GAP BATCH_PUSH_STAMP ACCEPT_MIRROR_KEYS ACCEPT_MIRROR_ALLOW_TEST_KEYS ACCEPT_MIRROR_MAX ACCEPT_MIRROR_PAGE
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done
REALGIT=$(command -v git)

setup() {   # main: statements/a.lean and proofs/old.lean; the mock site emptied
  rm -rf "${fx:?}/origin.git" "$fx/seed" "$fx/ws" "$fx/bc" "$fx/bin" "${MOCK_SITE:?}"/*
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  mkdir -p "$fx/seed/statements" "$fx/seed/proofs"
  echo "a" > "$fx/seed/statements/a.lean"; printf 'old proof\n' > "$fx/seed/proofs/old.lean"
  git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm main
  git -C "$fx/seed" push -q "file://$fx/origin.git" main
  git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
  mkdir -p "$fx/repo/tools"; cp "$here/tools/accept_mirror.sh" "$here/tools/batch_lib.sh" "$fx/repo/tools/"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
  : > "$fx/rows"
}
# row <seq> <path> <content> [jq filter applied to the receipt record]: one accepted row, its receipt record canonical
# (compact, sorted keys), signed with the tests' own key when $KEY is set
row() {
  local seq=$1 p=$2 c=$3 f=${4:-.} b s rec sig=""
  b=$(printf '%s' "$c" | git hash-object --stdin); s=$(printf '%s' "$c" | sha256sum | cut -c1-64)
  rec=$(jq -ncS --argjson q "$seq" --arg p "$p" --arg b "$b" --arg s "$s" \
    '{alg: "ed25519", v: 1, key_id: "hz1-test-local", seq: $q, path: $p, sha256: $s, git_blob: $b, verdict: "accepted",
      env_commit: "1bece82f6df2e1a8d91f25a8574f3b47a66643a0", expires: 1797709900, failed_check: null}' | jq -cS "$f")
  if [[ -n ${KEY:-} ]]; then printf '%s' "$rec" > "$fx/rec"; sig=$(openssl pkeyutl -sign -inkey "$KEY" -rawin -in "$fx/rec" | base64 -w0); fi
  jq -nc --argjson q "$seq" --arg p "$p" --arg c "$c" --arg b "$b" --arg s "$s" --arg r "$rec" --arg g "$sig" \
    --arg at "$(date -u -d "@$(( $(date +%s) - ${AGO:-60} ))" +%Y-%m-%dT%H:%M:%S.000Z)" \
    '{seq: $q, path: $p, sha256: $s, gitBlob: $b, content: $c, acceptedAt: $at, receipt: {record: $r, sig: $g, key_id: "hz1-test-local"}}' >> "$fx/rows"
}
publish() { jq -sc '.' "$fx/rows" > "$MOCK_SITE/mirror_pending.json"; }
run() { RC=0; WS="$fx/ws" BC="$fx/bc" SITE_ACCEPT_MIRROR=${FLAG-1} bash "$fx/repo/tools/accept_mirror.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; }
omain() { git --git-dir="$fx/origin.git" rev-parse main; }
calls() { jq -r 'select(.method == "POST") | .action' "$MOCK_SITE/requests.log" 2>/dev/null | grep -c "^$1$"; }

# --- 1. off by default: no call to the site, nothing pushed ----------------------------------------------------------
setup; row 1 proofs/p1.lean "p1"; publish
FLAG=0 run
[[ $RC == 0 ]] || fail "off: exit $RC"
[[ ! -s $MOCK_SITE/requests.log ]] || fail "off: the site was called: $(cat "$MOCK_SITE/requests.log")"
[[ $(omain) == "$main0" ]] || fail "off: main moved"
grep -q 'off (SITE_ACCEPT_MIRROR is not 1)' "$fx/err" || fail "off: not logged"
FLAG='' run   # (unset in the repository: empty)
[[ $RC == 0 && ! -s $MOCK_SITE/requests.log ]] || fail "off (empty): called the site or failed ($RC)"

# --- 2. three files: one commit, one report; pages of 2 -------------------------------------------------------------
setup; row 1 proofs/p1.lean "proof one"; row 2 proofs/p2.lean "proof two"; row 3 statements/s3.lean "statement three"; publish
ACCEPT_MIRROR_PAGE=2 run
[[ $RC == 0 ]] || fail "3 files: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(git --git-dir="$fx/origin.git" rev-parse "$m^") == "$main0" ]] || fail "3 files: not ONE commit on main"
[[ $(git --git-dir="$fx/origin.git" diff-tree -r --no-commit-id --name-status "$main0" "$m" | sort | tr '\t' ' ' | tr '\n' ',') == "A proofs/p1.lean,A proofs/p2.lean,A statements/s3.lean," ]] ||
  fail "3 files: the commit's files: $(git --git-dir="$fx/origin.git" diff-tree -r --name-status "$main0" "$m")"
[[ $(git --git-dir="$fx/origin.git" cat-file blob "$m:proofs/p2.lean") == "proof two" ]] || fail "3 files: bytes"
msg=$(git --git-dir="$fx/origin.git" log -1 --format=%B "$m")
[[ $(head -1 <<< "$msg") =~ ^\[site\]\ 3\ files\ \(claim\ m[0-9]+\)$ ]] || fail "3 files: subject: $(head -1 <<< "$msg")"
[[ $(grep -c '^Mirrored: ' <<< "$msg") == 3 && $(grep -c '^Land-audit: leanfast .* 1bece82f6df2e1a8d91f25a8574f3b47a66643a0$' <<< "$msg") == 3 ]] || fail "3 files: Mirrored/Land-audit lines: $msg"
! grep -q '^Receipt: ' <<< "$msg" || fail "3 files: a Receipt: line (credit tooling would read it)"
[[ $(git --git-dir="$fx/origin.git" log -1 --format='%an|%ae|%cn' "$m") == "github-actions[bot]|41898282+github-actions[bot]@users.noreply.github.com|github-actions[bot]" ]] || fail "3 files: identity"
[[ $(jq -c '[.seqs, .mirror_sha, .already]' "$MOCK_SITE/mirrored.log") == "[[1,2,3],\"$m\",false]" ]] || fail "3 files: report: $(cat "$MOCK_SITE/mirrored.log")"
[[ $(calls mirror_pending) == 3 && $(calls mirrored) == 1 ]] || fail "3 files: calls: $(calls mirror_pending) mirror_pending, $(calls mirrored) mirrored"
# again: nothing pending, no commit
run
[[ $RC == 0 && $(omain) == "$m" ]] || fail "3 files, again: moved main ($RC)"
grep -q 'nothing pending' "$fx/err" || fail "3 files, again: not 'nothing pending'"

# --- 3. a mismatch is skipped, never mirrored ------------------------------------------------------------------------
setup
row 1 proofs/p1.lean "good"
row 2 proofs/p2.lean "tampered" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'   # (receipt's sha256)
row 3 proofs/p3.lean "blob" '.git_blob = "1111111111111111111111111111111111111111"'
row 4 proofs/p4.lean "path" '.path = "proofs/other.lean"'
row 5 proofs/p5.lean "verdict" '.verdict = "rejected"'
printf '%s\n' "$(tail -1 "$fx/rows" | jq -c '.seq = 6 | .path = "proofs/p6.lean" | .content = "served bytes changed"')" >> "$fx/rows"   # (bytes not the receipt's)
publish; run
[[ $RC == 0 ]] || fail "mismatch: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(git --git-dir="$fx/origin.git" diff-tree -r --no-commit-id --name-only "$main0" "$m" | tr '\n' ' ') == "proofs/p1.lean " ]] || fail "mismatch: landed $(git --git-dir="$fx/origin.git" diff-tree -r --name-only "$main0" "$m")"
[[ $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == "[1]" ]] || fail "mismatch: report: $(cat "$MOCK_SITE/mirrored.log")"
for k in 2 3 4 5 6; do grep -q "receipt $k (.*MISMATCH" "$fx/err" || fail "mismatch: receipt $k not logged"; done

# --- 4. already on main: reported, no commit; other bytes on main: a conflict, left pending ---------------------------
setup
row 7 proofs/old.lean "old proof"$'\n'; row 8 statements/a.lean "different"; publish
run
[[ $RC == 0 ]] || fail "already: exit $RC: $(tail -5 "$fx/err")"
[[ $(omain) == "$main0" ]] || fail "already: a commit was made"
[[ $(jq -c '[.seqs, .mirror_sha, .already]' "$MOCK_SITE/mirrored.log") == "[[7],\"$main0\",true]" ]] || fail "already: report: $(cat "$MOCK_SITE/mirrored.log" 2>/dev/null)"
grep -q 'receipt 8 (statements/a.lean): mirror_conflict' "$fx/err" || fail "already: the conflict not logged"
# (mixed: one already there, one new: the new one alone in the commit, both reported)
setup; row 7 proofs/old.lean "old proof"$'\n'; row 9 proofs/new.lean "new"; publish; run
m=$(omain)
[[ $(git --git-dir="$fx/origin.git" diff-tree -r --no-commit-id --name-only "$main0" "$m" | tr '\n' ' ') == "proofs/new.lean " ]] || fail "already+new: the commit"
[[ $(jq -sc 'map([.seqs, .already])' "$MOCK_SITE/mirrored.log") == '[[[7],true],[[9],false]]' ]] || fail "already+new: reports: $(cat "$MOCK_SITE/mirrored.log")"

# (a conflict never stops the others: one conflict, one new file, one already there)
setup; row 7 proofs/old.lean "old proof"$'\n'; row 8 statements/a.lean "different"; row 9 proofs/new.lean "new"; publish; run
m=$(omain)
[[ $RC == 0 && $(git --git-dir="$fx/origin.git" diff-tree -r --no-commit-id --name-only "$main0" "$m" | tr '\n' ' ') == "proofs/new.lean " ]] || fail "conflict+others: ($RC) the commit"
[[ $(jq -sc 'map(.seqs) | add | sort' "$MOCK_SITE/mirrored.log") == '[7,9]' ]] || fail "conflict+others: reports: $(cat "$MOCK_SITE/mirrored.log")"
grep -q '^::warning title=Accept mirror conflict::receipt 8 (statements/a.lean)' "$fx/out" || fail "conflict+others: no warning annotation"
grep -q '1 mirror_conflict(s) left pending' "$fx/err" || fail "conflict+others: no summary line"

# --- 5. main moves between the fetch and the push (non-fast-forward): made again on the new main ---------------------
setup; row 1 proofs/p1.lean "one"; row 2 proofs/p2.lean "two"; publish
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
# (the first push to main: another landing reaches main first)
if [[ " \$* " == *" push "* && " \$* " == *":refs/heads/main "* && ! -e "$fx/moved" ]]; then
  : > "$fx/moved"
  rm -rf "${fx:?}/other"; "$REALGIT" clone -q "file://$fx/origin.git" "$fx/other" 2>/dev/null
  echo other > "$fx/other/statements/other.lean"; "$REALGIT" -C "$fx/other" add -A; "$REALGIT" -C "$fx/other" commit -qm "[site] 1 files (claim c1)"
  "$REALGIT" -C "$fx/other" push -q origin main
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"
PATH="$fx/bin:$PATH" run
[[ $RC == 0 ]] || fail "non-ff: exit $RC: $(tail -5 "$fx/err")"
[[ -e $fx/moved ]] || fail "non-ff: the race was not staged"
m=$(omain); p=$(git --git-dir="$fx/origin.git" rev-parse "$m^")
[[ $(git --git-dir="$fx/origin.git" log -1 --format=%s "$p") == "[site] 1 files (claim c1)" && $(git --git-dir="$fx/origin.git" rev-parse "$p^") == "$main0" ]] || fail "non-ff: not made on the new main"
[[ $(git --git-dir="$fx/origin.git" diff-tree -r --no-commit-id --name-only "$p" "$m" | tr '\n' ' ') == "proofs/p1.lean proofs/p2.lean " ]] || fail "non-ff: the commit's files"
git --git-dir="$fx/origin.git" cat-file -e "$m:statements/other.lean" || fail "non-ff: the other landing lost"
grep -q 'push 1 of 6 refused (race' "$fx/err" || fail "non-ff: the race not logged: $(cat "$fx/err")"
[[ $(jq -c '[.seqs, .mirror_sha]' "$MOCK_SITE/mirrored.log") == "[[1,2],\"$m\"]" ]] || fail "non-ff: report: $(cat "$MOCK_SITE/mirrored.log")"
rm -rf "${fx:?}/bin" "${fx:?}/moved"

# --- 6. the receipt's signature: hz1's TEST samples (tests/hz1_test_receipts.json data, TEST key only) ---------------
setup
pub=dDwg9jzH2vRp4Dz5m1J20Yn6MkWAtSM5QgEVzTWIv8g=
r1='{"alg":"ed25519","attempt":1,"batch_id":"b_test00000000000000000001","bytes":55,"checker_sha256":"403ed63a82f8799653835ba52d62d31ebc7f7cd1b57847394ba5581026850fa8","checks":["shortest","lint","compile","guard","axioms"],"client_batch_id":"TEST-ONLY","engine":"leanfast","env_commit":"1bece82f6df2e1a8d91f25a8574f3b47a66643a0","expires":1797709900,"failed_check":null,"git_blob":"8e16875eda9eacc21a85e645aecbd96baa79df25","issued":1797623500,"job_id":"j_test00000000000000000001","key_id":"hz1-test-1","leanfast_release":"0.2.0-rc9w-lake-noret","lts_check_commit":"0000000000000000000000000000000000000000","parity":"reviewed","path":"proofs/sample-1.lean","prereqs":[{"blob":"0000000000000000000000000000000000000000","module":"OMAStatements.TestOnly.Sample","path":"statements/TestOnly/Sample.lean"}],"seq":1,"sha256":"8010f225db129a005a790e7c6bdf7433789028a469cc893dd2bafdf818cc3d0f","snapshot_commit":null,"toolchain":"lean-4.33.1-819816b2","v":1,"verdict":"accepted"}'
s1='y+aqM8lYYf/yjZsvUJjaCojmTk6RTHpFLMBiYExR5p0jKgvcMLL/q6iklZz6XKbUWkPAuFoDtu4SsG+5E01GBw=='
f1=$(printf '%s' 'LS0gVEVTVCBPTkxZIGR1bW15IGZpbGUgMQp0aGVvcmVtIHQxIDogVHJ1ZSA6PSB0cml2aWFsCg==' | base64 -d)$'\n'   # (the file ends in a newline)
r2='{"alg":"ed25519","attempt":1,"batch_id":"b_test00000000000000000001","bytes":55,"checker_sha256":"403ed63a82f8799653835ba52d62d31ebc7f7cd1b57847394ba5581026850fa8","checks":["shortest","lint","compile"],"client_batch_id":"TEST-ONLY","engine":"leanfast","env_commit":"1bece82f6df2e1a8d91f25a8574f3b47a66643a0","expires":1797709900,"failed_check":"compile","git_blob":"6327d2a63c89cfd8dad24c6cb09f9a372c3d8fc6","issued":1797623500,"job_id":"j_test00000000000000000002","key_id":"hz1-test-1","leanfast_release":"0.2.0-rc9w-lake-noret","lts_check_commit":"0000000000000000000000000000000000000000","parity":"reviewed","path":"proofs/sample-2.lean","prereqs":[{"blob":"0000000000000000000000000000000000000000","module":"OMAStatements.TestOnly.Sample","path":"statements/TestOnly/Sample.lean"}],"seq":2,"sha256":"bb53738493df1953e996ede639453433f847ec19250a3ff7bcf91a8967cb60e0","snapshot_commit":null,"toolchain":"lean-4.33.1-819816b2","v":1,"verdict":"rejected"}'
s2='r658TUUbZWrdPRVZg0z4CYKysDNuj1lLF8e1aDiglFYHIA+p2Fiu6suUS+QwmpU48jFSfs583dNGvA+k/v5zDw=='
f2=$(printf '%s' 'LS0gVEVTVCBPTkxZIGR1bW15IGZpbGUgMgp0aGVvcmVtIHQyIDogVHJ1ZSA6PSB0cml2aWFsCg==' | base64 -d)$'\n'
sample() {  # <seq> <path> <content> <record> <sig>
  jq -nc --argjson q "$1" --arg p "$2" --arg c "$3" --arg r "$4" --arg g "$5" --arg s "$(printf '%s' "$3" | sha256sum | cut -c1-64)" --arg b "$(printf '%s' "$3" | git hash-object --stdin)" \
    '{seq: $q, path: $p, sha256: $s, gitBlob: $b, content: $c, receipt: {record: $r, sig: $g, key_id: "hz1-test-1"}}' >> "$fx/rows"
}
sample 1 proofs/sample-1.lean "$f1" "$r1" "$s1"
sample 2 proofs/sample-2.lean "$f2" "$r2" "$s2"   # (verdict rejected: never mirrored)
# (a third: sample 1's record under seq 3? no: its record names seq 1. A bad signature on sample 1's own bytes instead)
publish
ACCEPT_MIRROR_KEYS="{\"hz1-test-1\":\"$pub\"}" run
[[ $RC == 1 ]] || fail "test key without ACCEPT_MIRROR_ALLOW_TEST_KEYS: exit $RC, not 1"
grep -q 'key hz1-test-1: a test key, not taken' "$fx/err" || fail "test key: not logged as refused"
[[ $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "test key refused: something was mirrored"
ACCEPT_MIRROR_ALLOW_TEST_KEYS=1 ACCEPT_MIRROR_KEYS="{\"hz1-test-1\":\"$pub\"}" run
[[ $RC == 0 ]] || fail "samples: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(git --git-dir="$fx/origin.git" diff-tree -r --no-commit-id --name-only "$main0" "$m" | tr '\n' ' ') == "proofs/sample-1.lean " ]] || fail "samples: landed $(git --git-dir="$fx/origin.git" diff-tree -r --name-only "$main0" "$m" 2>&1)"
[[ $(git --git-dir="$fx/origin.git" rev-parse "$m:proofs/sample-1.lean") == 8e16875eda9eacc21a85e645aecbd96baa79df25 ]] || fail "samples: sample 1's git blob"
grep -q "receipt 2 (proofs/sample-2.lean): MISMATCH.*receipt verdict 'rejected'" "$fx/err" || fail "samples: sample 2 not skipped as rejected"
# a signature that does not verify (one byte of sample 1's changed)
setup; bad=$(printf '%s' "$s1" | sed 's/^y/z/'); sample 1 proofs/sample-1.lean "$f1" "$r1" "$bad"; publish
ACCEPT_MIRROR_ALLOW_TEST_KEYS=1 ACCEPT_MIRROR_KEYS="{\"hz1-test-1\":\"$pub\"}" run
[[ $RC == 0 && $(omain) == "$main0" ]] || fail "bad signature: mirrored ($RC)"
grep -q 'receipt 1 (proofs/sample-1.lean): MISMATCH.*signature not verified' "$fx/err" || fail "bad signature: not logged"
# the tests' own key (rows signed by row()): verified
setup; KEY="$fx/key.pem"; openssl genpkey -algorithm ed25519 -out "$KEY" 2>/dev/null
lpub=$(openssl pkey -in "$KEY" -pubout -outform DER 2>/dev/null | tail -c 32 | base64 -w0)
row 1 proofs/k1.lean "k1"; row 2 proofs/k2.lean "k2"; publish; unset KEY
ACCEPT_MIRROR_ALLOW_TEST_KEYS=1 ACCEPT_MIRROR_KEYS="{\"hz1-test-local\":\"$lpub\"}" run
[[ $RC == 0 && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log" 2>/dev/null) == "[1,2]" ]] || fail "own key: not mirrored ($RC): $(tail -3 "$fx/err")"

# --- 7. switches on main: the publisher's lanes, the land audit stop ----------------------------------------------------
for sw in "publisher-lanes:use 99999999999" "land-audit-stop:stop"; do
  setup; mkdir -p "$fx/seed/.github"; echo "${sw#*:}" > "$fx/seed/.github/${sw%%:*}"
  git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm switch; git -C "$fx/seed" push -q "file://$fx/origin.git" main; main0=$(omain)
  row 1 proofs/p1.lean "p1"; publish; run
  [[ $RC == 3 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "switch ${sw%%:*}: exit $RC, or pushed / reported"
done

# --- 8. ACCEPT_MIRROR_MAX: at most that many in one commit; a second round takes the rest ----------------------------
setup; row 1 proofs/p1.lean "1"; row 2 proofs/p2.lean "2"; row 3 proofs/p3.lean "3"; publish
ACCEPT_MIRROR_MAX=2 run
m=$(omain)
[[ $(git --git-dir="$fx/origin.git" rev-list --count "$main0..$m") == 1 && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == "[1,2]" ]] || fail "max 2: $(cat "$MOCK_SITE/mirrored.log")"
ACCEPT_MIRROR_MAX=2 ACCEPT_MIRROR_ROUNDS=5 run
[[ $(git --git-dir="$fx/origin.git" rev-list --count "$main0..$(omain)") == 2 && $(jq -sc 'map(.seqs)' "$MOCK_SITE/mirrored.log") == "[[1,2],[3]]" ]] || fail "max 2, rounds: $(cat "$MOCK_SITE/mirrored.log")"

# --- 9. the kill switch: the site's mirror actions refuse; nothing pushed, a clean stop ---------------------------------
setup; row 1 proofs/p1.lean "p1"; publish; echo accept_killed > "$MOCK_SITE/mirror_kill"
run
[[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "kill: exit $RC, or pushed / reported"
grep -q 'kill switch: HTTP 403 accept_killed' "$fx/err" || fail "kill: not logged: $(cat "$fx/err")"
[[ $(calls mirror_pending) == 1 ]] || fail "kill: the refusal was tried again ($(calls mirror_pending) calls)"
echo accept_credit_off > "$MOCK_SITE/mirror_kill"; run
{ [[ $RC == 0 && $(omain) == "$main0" ]] && grep -q 'accept_credit_off' "$fx/err"; } || fail "kill (credit off): exit $RC or pushed"
rm -f "$MOCK_SITE/mirror_kill"; touch "$MOCK_SITE/mirror_off"; run   # (an older site: 404)
[[ $RC == 0 && $(omain) == "$main0" ]] || fail "mirror_off: exit $RC or pushed"
# thrown while the run builds its commit (at its fetch of main): the check right before the push refuses
setup; row 1 proofs/p1.lean "p1"; publish; mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ " \$* " == *" fetch "* ]] && echo accept_killed > "$MOCK_SITE/mirror_kill"
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"
PATH="$fx/bin:$PATH" run
[[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "kill mid-run: exit $RC, or pushed"
grep -q 'stopped before the push, nothing pushed' "$fx/err" || fail "kill mid-run: not logged: $(tail -3 "$fx/err")"
rm -rf "${fx:?}/bin"

# --- 10. the mirror lag: accepted_at -> on main, min / median / max, logged and reported ------------------------------
setup; AGO=100 row 1 proofs/l1.lean "l1"; AGO=300 row 2 proofs/l2.lean "l2"; AGO=200 row 3 proofs/l3.lean "l3"; publish; run
lag=$(jq -c '.lagSeconds' "$MOCK_SITE/mirrored.log" 2>/dev/null)
jq -e '.n == 3 and (.min >= 100 and .min < 130) and (.median >= 200 and .median < 230) and (.max >= 300 and .max < 330)' <<< "$lag" > /dev/null 2>&1 || fail "lag: reported $lag"
grep -qE 'mirror lag \(accepted_at -> on main\), 3 files: min 1[0-2][0-9]s, median 2[0-2][0-9]s, max 3[0-2][0-9]s' "$fx/err" || fail "lag: not logged: $(grep lag "$fx/err")"

# --- 11. batch-pr.yml: lane=mirror runs the job accept_mirror alone, off unless SITE_ACCEPT_MIRROR=1 -------------------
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
txt = yaml.safe_dump(m)
assert "ACCEPT_MIRROR_ALLOW_TEST_KEYS" not in txt and "bash tools/accept_mirror.sh" in txt, "test keys or no tool"
start = [s for s in J["batch"]["steps"] if s.get("name") == "Start the site lanes"][0]
assert start["env"]["ACCEPT_MIRROR"] == "${{ vars.SITE_ACCEPT_MIRROR || '0' }}" and '[[ $ACCEPT_MIRROR == 1 ]] && mirror=mirror' in start["run"], start
PY

if (( FAILS )); then echo "$FAILS failure(s)"; exit 1; fi
echo "all accept_mirror tests passed"
