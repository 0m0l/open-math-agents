#!/usr/bin/env bash
# tools/accept_lane.py (the accept lane on the checking box) against the mock site (tests/mock_site.py, its lane bearer
# token: MOCK_SITE_LANE_TOKEN) and the mock checking server (tests/mock_leanfast.py: signed requests, /v1/health, signed
# Ed25519 receipts with MOCK_LF_RECEIPT_SEED). Each case is one claim (ACCEPT_LANE_ONCE=1):
#   1 the full loop: health and capacity, main_state, claim, one POST, events, receipts verified here, accept (one file
#     credited), the rest given back (report defer): a rejection (default: given back), a Lean timeout (slow)
#   2 ACCEPT_LANE_REJECT=report: a signed rejection reported "rejected" with the server's reason
#   3 a timeout: no verdict within ACCEPT_LANE_WAIT_MAX: given back, the server batch cancelled
#   4 receipts refused here (forged signature, another seq's receipt, expired, none): never sent to accept, given back
#   5 the kill switch: accept_killed -> given back, exit 0; accept off (404 at main_state) -> nothing claimed, exit 0
#   6 the site refuses the key -> exit 2, nothing claimed; the lane's key refused for an action outside its scope (403)
#   7 config refused: a loopback gateway without the test switch, LEANFAST_SECRET in the environment, no pinned key,
#     ACCEPT_LANE_ENABLED unset (off: exit 0, no request)
#   8 SIGTERM while waiting: the files given back ("stopped"), the batch cancelled, exit 0
#   9 a proof whose statement is in the same claim is not sent; a content that does not match its git blob is not sent
# Logs never carry the site token, the gateway secret or a file's text. Run: bash tests/test_accept_lane.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
python3 -c 'import cryptography' 2> /dev/null || { echo "SKIP: python3 cryptography is needed for the mock's receipts"; exit 0; }
fx=$(mktemp -d)
export MOCK_SITE="$fx/site" MOCK_LF="$fx/lf" MOCK_LF_SECRET=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff
export MOCK_SITE_LANE_TOKEN=lane-token-0123456789abcdefghijklmnopqrstuvwxyz
export MOCK_LF_RECEIPT_SEED=9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60
mkdir -p "$MOCK_SITE" "$MOCK_LF"
MOCK_PORT_FILE="$fx/site.port" python3 -I "$here/tests/mock_site.py" 0 & MOCK=$!
MOCK_PORT_FILE="$fx/lf.port" python3 -I "$here/tests/mock_leanfast.py" 0 & MOCKLF=$!
trap 'kill $MOCK $MOCKLF 2>/dev/null; rm -rf "$fx"' EXIT
for _ in $(seq 1 100); do [[ -s $fx/site.port && -s $fx/lf.port ]] && break; sleep 0.05; done
PORT=$(cat "$fx/site.port" 2>/dev/null); LPORT=$(cat "$fx/lf.port" 2>/dev/null)
[[ $PORT =~ ^[0-9]+$ && $LPORT =~ ^[0-9]+$ ]] || { echo "FAIL: the mock servers did not start" >&2; exit 1; }
export NO_PROXY=127.0.0.1,localhost no_proxy=127.0.0.1,localhost
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
ok() { echo "ok: $*"; }

# the lane's key files (0400, as on the box) and its pinned receipt key (the mock's public key)
printf '%s\n' "$MOCK_SITE_LANE_TOKEN" > "$fx/site-lane.key"; printf '%s\n' "$MOCK_LF_SECRET" > "$fx/gateway-lane.key"
chmod 0400 "$fx/site-lane.key" "$fx/gateway-lane.key"
PINNED=$(python3 -I -c '
import base64, hashlib, json, sys
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives import serialization
p = Ed25519PrivateKey.from_private_bytes(bytes.fromhex(sys.argv[1])).public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
print(json.dumps({hashlib.sha256(p).hexdigest()[:16]: base64.b64encode(p).decode()}))' "$MOCK_LF_RECEIPT_SEED")
lane_env=(ACCEPT_LANE_ENABLED=1 ACCEPT_LANE_ONCE=1 ACCEPT_LANE_ALLOW_HTTP=1 ACCEPT_LANE_SITE="http://127.0.0.1:$PORT"
  ACCEPT_LANE_SITE_KEY_FILE="$fx/site-lane.key" LEANFAST_URL="http://127.0.0.1:$LPORT" LEANFAST_KEY_ID=test-key
  LEANFAST_SECRET_FILE="$fx/gateway-lane.key" ACCEPT_LANE_RECEIPT_KEYS="$PINNED" ACCEPT_LANE_RETRY_SECONDS=600
  ACCEPT_LANE_ERROR_SECONDS=1 ACCEPT_LANE_IDLE_SECONDS=1)
lane() { env -u LEANFAST_SECRET "${lane_env[@]}" "$@" python3 -I "$here/tools/accept_lane.py" > "$fx/out" 2>&1; }

# claim <seq:path:content>...: the next claim's files (claim.json), each with its git blob and a receipt time
claim() {
  python3 -I -c '
import hashlib, json, sys
out = []
for i, a in enumerate(sys.argv[1:]):
    seq, path, content = a.split(":", 2)
    data = content.encode()
    blob = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
    if "badblob" in content: blob = "0" * 40
    out.append({"seq": int(seq), "path": path, "handle": "alice", "gitBlob": blob, "content": content,
                "receivedAt": "2026-12-18T10:00:%02d.123Z" % i, "submission": "s1", "agent": "a", "model": "m"})
print(json.dumps(out))' "$@" > "$MOCK_SITE/claim.json"
}
reset() {
  rm -rf "${MOCK_SITE:?}"/* "${MOCK_LF:?}"/*
  curl -s -o /dev/null -X POST "http://127.0.0.1:$LPORT/mock/reset"
  echo '{"commit": "'"$(printf 'a%.0s' {1..40})"'"}' > "$MOCK_SITE/main.json"
  echo true > "$MOCK_SITE/live"
}
reports() { jq -c "select(.seq == $1)" "$MOCK_SITE/reports.log" 2> /dev/null; }
no_secrets() {
  ! grep -qF "$MOCK_SITE_LANE_TOKEN" "$fx/out" "$MOCK_SITE"/*.log 2> /dev/null || fail "$1: the site token in a log"
  ! grep -qF "$MOCK_LF_SECRET" "$fx/out" || fail "$1: the gateway secret in the log"
  ! grep -q "theorem" "$fx/out" || fail "$1: a file's text in the log"
}

# --- 1 the full loop ----------------------------------------------------------------------------------------------
reset
claim "101:proofs/good-1.lean:theorem good : True := trivial" "102:proofs/bad-1.lean:theorem bad rejectme" \
  "103:proofs/slow-1.lean:theorem slow slowpoke"
echo 101 > "$MOCK_SITE/accept_credit"
lane; st=$?
[[ $st == 0 ]] || fail "1: exit $st: $(tail -5 "$fx/out")"
[[ $(jq -r .action "$MOCK_SITE/lane.log" | tr '\n' ' ') == "main_state claim accept report " ]] || fail "1: lane actions $(jq -r .action "$MOCK_SITE/lane.log" | tr '\n' ' ')"
[[ $(jq -r 'select(.action == "claim") | .n' "$MOCK_SITE/lane.log") == 120 ]] || fail "1: claim size not the server's room (120)"
[[ $(jq -c '[.files[].id]' "$MOCK_LF/posts.log") == '["s101","s102","s103"]' ]] || fail "1: posted $(jq -c '[.files[].id]' "$MOCK_LF/posts.log")"
[[ $(jq -r '.oma_commit' "$MOCK_LF/posts.log") == "$(printf 'a%.0s' {1..40})" ]] || fail "1: oma_commit"
[[ $(jq -r '.client_batch_id' "$MOCK_LF/posts.log") =~ ^hzl[0-9]{14}[0-9a-f]{8}-p1$ ]] || fail "1: client_batch_id"
grep -q '"path": "/v1/health' "$MOCK_LF/calls.log" || fail "1: no health call"
grep -q 'hz1 busy [0-9]*% (running' "$fx/out" || fail "1: no busy % logged"
acc=$(jq -c '[.files[] | {seq, sig: (.receipt.sig | length > 0), sha256}]' "$MOCK_SITE/accepts.log")
[[ $(jq -c '[.[].seq]' <<< "$acc") == '[101]' ]] || fail "1: accept sent $acc"
[[ -z $(reports 101) ]] || fail "1: the credited file reported"
r=$(reports 102); [[ $(jq -r '.outcome + " " + (.reason | test("^accept lane: rejected: Lean error") | tostring)' <<< "$r") == "defer true" ]] || fail "1: the rejection: $r"
r=$(reports 103); [[ $(jq -r '.outcome + " " + (.slow | tostring)' <<< "$r") == "defer true" ]] || fail "1: the Lean timeout: $r"
[[ $(jq -r '.retryAt' <<< "$r") > $(date -u -d '+500 seconds' +%Y-%m-%dT%H:%M:%SZ) ]] || fail "1: retryAt"
grep -q "done: 1 credited, 2 given back, 0 rejected" "$fx/out" || fail "1: summary $(grep done: "$fx/out")"
no_secrets 1
(( FAILS == 0 )) && ok "1 claim -> batch -> accept (credited), a rejection and a Lean timeout given back"

# --- 2 rejections reported --------------------------------------------------------------------------------------
reset; f0=$FAILS
claim "201:proofs/bad-2.lean:theorem bad rejectme" "202:proofs/bad-3.lean:theorem bad rejectme noreceipt"
touch "$MOCK_SITE/lane_reject"
lane ACCEPT_LANE_REJECT=report; st=$?
[[ $st == 0 ]] || fail "2: exit $st"
r=$(reports 201); [[ $(jq -r '.outcome + "|" + .reason' <<< "$r") == "rejected|checking server: Lean error" ]] || fail "2: $r"
r=$(reports 202); [[ $(jq -r .outcome <<< "$r") == defer ]] || fail "2: an unsigned rejection must be given back: $r"
[[ ! -e $MOCK_SITE/accepts.log ]] || fail "2: accept called with no accept"
(( FAILS == f0 )) && ok "2 a signed rejection reported (ACCEPT_LANE_REJECT=report); an unsigned one given back"

# --- 3 a timeout: no verdict in time -------------------------------------------------------------------------------
reset; f0=$FAILS
claim "301:proofs/late-1.lean:theorem late straggler" "302:proofs/good-2.lean:theorem good"
echo 30 > "$MOCK_LF/delay"
lane ACCEPT_LANE_WAIT_MAX=3; st=$?
[[ $st == 0 ]] || fail "3: exit $st"
r=$(reports 301); [[ $(jq -r '.outcome + "|" + .reason + "|" + (.slow // false | tostring)' <<< "$r") == "defer|accept lane: no verdict from the checking server in time|false" ]] || fail "3: $r"
r=$(reports 302); [[ $(jq -r '.outcome + "|" + .reason' <<< "$r") == "defer|accept lane: shadow: not credited at acceptance" ]] || fail "3: shadow give-back: $r"
grep -q '"method": "DELETE"' "$MOCK_LF/calls.log" || fail "3: the batch not cancelled"
(( FAILS == f0 )) && ok "3 no verdict within ACCEPT_LANE_WAIT_MAX: given back, batch cancelled; shadow: not credited, given back"

# --- 4 receipts refused here ----------------------------------------------------------------------------------------
reset; f0=$FAILS
claim "401:proofs/f-1.lean:theorem a forgereceipt" "402:proofs/f-2.lean:theorem b otherseqreceipt" \
  "403:proofs/f-3.lean:theorem c expiredreceipt" "404:proofs/f-4.lean:theorem d noreceipt" "405:proofs/f-5.lean:theorem e"
echo "401 402 403 404 405" > "$MOCK_SITE/accept_credit"
lane; st=$?
[[ $st == 0 ]] || fail "4: exit $st"
[[ $(jq -c '[.files[].seq]' "$MOCK_SITE/accepts.log") == '[405]' ]] || fail "4: sent to accept: $(jq -c '[.files[].seq]' "$MOCK_SITE/accepts.log")"
for x in "401 bad_sig" "402 receipt_mismatch" "403 expired" "404 unsigned"; do
  r=$(reports "${x% *}"); [[ $(jq -r .reason <<< "$r") == "accept lane: receipt refused here (${x#* })" ]] || fail "4: ${x% *}: $r"
done
grep -q 'receipts refused here: {"bad_sig": 1, "expired": 1, "receipt_mismatch": 1, "unsigned": 1}' "$fx/out" || fail "4: log $(grep refused "$fx/out")"
# with no pinned key matching (another key pinned): every accept refused here, none sent
reset
claim "406:proofs/f-6.lean:theorem f"
lane ACCEPT_LANE_RECEIPT_KEYS='{"748a0fabf475b93f":"QoWIuWenDf9qNkxUM2XnDKtuJqvvPGZEjDzvmbzJ6J8="}'; st=$?
[[ $st == 0 && ! -e $MOCK_SITE/accepts.log ]] || fail "4: an unpinned key's receipt sent"
[[ $(jq -r .reason <<< "$(reports 406)") == "accept lane: receipt refused here (unknown_key)" ]] || fail "4: unknown key: $(reports 406)"
(( FAILS == f0 )) && ok "4 forged, other-seq, expired, unsigned and unpinned receipts never reach accept"

# --- 5 the kill switch ------------------------------------------------------------------------------------------
reset; f0=$FAILS
claim "501:proofs/k-1.lean:theorem k" "502:proofs/k-2.lean:theorem k rejectme"
touch "$MOCK_SITE/accept_killed"
lane ACCEPT_LANE_ONCE=0; st=$?
[[ $st == 0 ]] || fail "5: exit $st (the kill switch is a clean stop)"
grep -q "kill switch (accept_killed)" "$fx/out" || fail "5: not logged: $(tail -3 "$fx/out")"
[[ $(jq -s 'length' "$MOCK_SITE/reports.log") == 2 ]] || fail "5: not given back"
[[ $(grep -c '"action": "claim"' "$MOCK_SITE/lane.log") == 1 ]] || fail "5: claimed again after the kill switch"
reset
touch "$MOCK_SITE/accept_off"; claim "503:proofs/k-3.lean:theorem k"
# (the mock answers main_state regardless of accept_off: the real site answers 404 for every lane action; the lane
# then stops at main_state. Here: accept_off at accept, as the site whose switch went off mid-claim)
lane ACCEPT_LANE_ONCE=0; st=$?
[[ $st == 0 ]] || fail "5: accept off: exit $st"
grep -q "kill switch (accept_shadow_disabled)" "$fx/out" || fail "5: accept off not logged"
[[ $(jq -s 'length' "$MOCK_SITE/reports.log") == 1 ]] || fail "5: accept off: not given back"
(( FAILS == f0 )) && ok "5 kill switch (accept_killed, accept_shadow_disabled): files given back, clean stop, no new claim"

# --- 6 the site refuses the key; scope -----------------------------------------------------------------------------
reset; f0=$FAILS
claim "601:proofs/a-1.lean:theorem a"
printf '%s\n' "lane-token-WRONG56789abcdefghijklmnopqrstuvwxyz" > "$fx/wrong.key"
lane ACCEPT_LANE_SITE_KEY_FILE="$fx/wrong.key" ACCEPT_LANE_ONCE=0; st=$?
[[ $st == 2 ]] || fail "6: exit $st (want 2)"
[[ -e $MOCK_SITE/claim.json ]] || fail "6: claimed with a refused key"
[[ ! -e $MOCK_LF/posts.log ]] || fail "6: posted with a refused key"
for a in credit release verdict mirror_pending mirrored pr_ledger_put recheck owed main_sync; do
  c=$(curl -s -o /dev/null -w '%{http_code}' -H "Authorization: Bearer $MOCK_SITE_LANE_TOKEN" -H 'Content-Type: application/json' \
    --data "{\"action\": \"$a\"}" "http://127.0.0.1:$PORT/api/queue")
  [[ $c == 403 ]] || fail "6: $a with the lane key: HTTP $c"
done
c=$(curl -s -o /dev/null -w '%{http_code}' -H "Authorization: Bearer $MOCK_SITE_LANE_TOKEN" -H 'Content-Type: application/json' \
  --data '{"action": "report", "claim": "x", "results": [{"seq": 1, "outcome": "landed", "sha": "aaaa"}]}' "http://127.0.0.1:$PORT/api/queue")
[[ $c == 403 ]] || fail "6: report landed with the lane key: HTTP $c"
(( FAILS == f0 )) && ok "6 a refused key stops the lane (exit 2), nothing claimed; actions outside the scope 403"

# --- 7 config refusals ---------------------------------------------------------------------------------------------
reset; f0=$FAILS
claim "701:proofs/c-1.lean:theorem c"
lane ACCEPT_LANE_ALLOW_HTTP=0; st=$?; [[ $st == 2 ]] && grep -q "must be an https URL" "$fx/out" || fail "7: http accepted ($st)"
env -u LEANFAST_SECRET "${lane_env[@]}" ACCEPT_LANE_ALLOW_HTTP=0 ACCEPT_LANE_SITE=https://site.example LEANFAST_URL=https://127.0.0.1:9 \
  python3 -I "$here/tools/accept_lane.py" > "$fx/out" 2>&1; st=$?
[[ $st == 2 ]] && grep -q "must not be a loopback" "$fx/out" || fail "7: loopback gateway accepted ($st)"
env "${lane_env[@]}" LEANFAST_SECRET="$MOCK_LF_SECRET" python3 -I "$here/tools/accept_lane.py" > "$fx/out" 2>&1; st=$?
[[ $st == 2 ]] && grep -q "LEANFAST_SECRET must not be set" "$fx/out" || fail "7: LEANFAST_SECRET accepted ($st)"
! grep -qF "$MOCK_LF_SECRET" "$fx/out" || fail "7: the secret printed"
lane ACCEPT_LANE_RECEIPT_KEYS='{}'; st=$?; [[ $st == 2 ]] && grep -q "pins no usable key" "$fx/out" || fail "7: no pinned key accepted ($st)"
lane ACCEPT_LANE_RECEIPT_KEYS='{"hz1-test-1":"dDwg9jzH2vRp4Dz5m1J20Yn6MkWAtSM5QgEVzTWIv8g="}'; st=$?
[[ $st == 2 ]] || fail "7: a test key pinned without ACCEPT_LANE_ALLOW_TEST_KEYS ($st)"
lane ACCEPT_LANE_ENABLED=0; st=$?; [[ $st == 0 ]] && grep -q "off (ACCEPT_LANE_ENABLED" "$fx/out" || fail "7: off ($st)"
[[ ! -e $MOCK_SITE/lane.log && -e $MOCK_SITE/claim.json ]] || fail "7: a request was made"
(( FAILS == f0 )) && ok "7 config: http, loopback gateway, LEANFAST_SECRET in env, no pinned key, a test key refused; off by default"

# --- 8 SIGTERM while waiting ------------------------------------------------------------------------------------
reset; f0=$FAILS
claim "801:proofs/t-1.lean:theorem t straggler" "802:proofs/t-2.lean:theorem t straggler"
echo 60 > "$MOCK_LF/delay"
env -u LEANFAST_SECRET "${lane_env[@]}" python3 -I "$here/tools/accept_lane.py" > "$fx/out" 2>&1 & lp=$!
for _ in $(seq 1 100); do [[ -s $MOCK_LF/posts.log ]] && break; sleep 0.1; done
sleep 0.5; kill -TERM "$lp"; wait "$lp"; st=$?
[[ $st == 0 ]] || fail "8: exit $st"
[[ $(jq -r 'select(.seq == 801 or .seq == 802) | .reason' "$MOCK_SITE/reports.log" | sort -u) == "accept lane: stopped" ]] || fail "8: $(cat "$MOCK_SITE/reports.log" 2>/dev/null)"
grep -q '"method": "DELETE"' "$MOCK_LF/calls.log" || fail "8: the batch not cancelled"
(( FAILS == f0 )) && ok "8 SIGTERM: files given back (stopped), batch cancelled, exit 0"

# --- 9 prerequisite in the claim; content not matching its blob -----------------------------------------------------
reset; f0=$FAILS
claim "901:statements/x-9.lean:theorem s" "902:proofs/x-9.lean:theorem p" "903:proofs/y-9.lean:theorem q badblob"
lane; st=$?
[[ $st == 0 ]] || fail "9: exit $st"
[[ $(jq -c '[.files[].id]' "$MOCK_LF/posts.log") == '["s901"]' ]] || fail "9: posted $(jq -c '[.files[].id]' "$MOCK_LF/posts.log")"
[[ $(jq -r .reason <<< "$(reports 902)") == "accept lane: its prerequisite statements/x-9.lean is in this claim" ]] || fail "9: $(reports 902)"
[[ $(jq -r .reason <<< "$(reports 903)") == "accept lane: the content does not match its receipt's git blob here" ]] || fail "9: $(reports 903)"
(( FAILS == f0 )) && ok "9 a proof waits for its statement in the same claim; a content not matching its blob is not sent"

if (( FAILS )); then echo "accept lane: $FAILS FAILED"; exit 1; fi
echo "accept lane: all cases passed"
