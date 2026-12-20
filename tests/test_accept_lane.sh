#!/usr/bin/env bash
# tools/accept_lane.py (the accept lane on the checking box) against the mock site (tests/mock_site.py, its lane bearer
# token: MOCK_SITE_LANE_TOKEN, its modes accept_mode/accept_off) and the mock checking server (tests/mock_leanfast.py:
# signed requests, /v1/health, Ed25519 receipts signed in pure Python, tests/ed25519_ref.py). No `cryptography`
# needed: the lane runs with its built-in verifier (ACCEPT_LANE_ED25519=ref); case 0 cross-checks with `cryptography`
# when it is installed. Each case is one claim (ACCEPT_LANE_ONCE=1) unless it says otherwise:
#   0 the pure-Python signer: RFC 8032 vector 1; the same signatures as `cryptography` (when installed)
#   1 live, the full loop: health and capacity, main_state (acceptMode live), claim (lane id c<14>hzl<hex>, n = room),
#     one POST, events, receipts verified here (snapshot_commit != env_commit: still sent), accept (one credited), a
#     signed rejection reported "rejected", a Lean timeout given back (slow, delayed)
#   2 live: ACCEPT_LANE_REJECT=defer gives a rejection back; the site's rejection switch off: the report is refused,
#     sent again without rejections; an unsigned rejection is given back
#   3 live, a timeout: no verdict within ACCEPT_LANE_WAIT_MAX: given back (delayed), the server batch cancelled
#   4 receipts refused here (forged signature, another seq's receipt, expired, none, unpinned): never sent to accept
#   5 the kill switch (accept_killed): given back, exit 0; accept off (404 at main_state): nothing claimed, exit 0; the
#     accept turned off mid-claim (live): the report, refused in live form, is sent again released at once and recorded
#   6 the site refuses the key (401) -> exit 2, nothing claimed; outside the scope 403; a GitHub lane's claim id 403
#   7 config refused: a loopback gateway without the test switch, LEANFAST_SECRET in the environment, no pinned key,
#     ACCEPT_LANE_ENABLED unset (off: exit 0, no request)
#   8 SIGTERM while waiting: the files given back FIRST (a 429 on the report retried within the stop budget), then the
#     batch cancelled, exit 0
#   9 a proof whose statement is in the same claim is not sent; a content that does not match its git blob is not sent
#  10 shadow: a sample (10 files of a room of 120), every file released at once with laneSkip (the site marks it),
#     would-credit logged; claimed again: the marked files are left out of the claim; a claim of n=10 never gives 11+
#  11 accept in chunks under the site's body cap (a cap lowered for the test): every file credited, no 413; one
#     unchunked call (a chunk as large as the cap allows) would have met the 413
#  12 every site 429 logged on its own line with a count, and counted in the status file
#  13 live: the check bound: a second check's retryAt doubled; at ACCEPT_LANE_MAX_CHECKS released at once with
#     laneSkip and marked; the lane never claims it again (the GitHub lanes take it at once)
#  14 live: a slow batch: a defer built before the batch gets its retryAt when the report is sent (the site's floor
#     raised to 590 s, retry 600 s, a 12 s batch): accepted, exit 0 (r2 built it early: 403, exit 2)
#  15 a site 403 (here on claim) exits 3 (restarted by the unit); a 401 exits 2 (case 6); a report still refused
#     after reshaping is logged and left to the lease (no stop)
#  16 Julian's box answers: oma_commit is main_state's; hz1's "GitHub compare unavailable" is a plain retry, not a
#     verdict and not counted as a check; the claim sized by the signed /v1/capacity's room, /v1/health only
#     logged; every gateway call with the key name lts-hzlane-1, never logged; ids mapped, the order key not from seq
#  17 review of af4eeec: a rejection quoting the sync message stays a rejection; sync faults back the lane off (60 s
#     doubling to 15 min) and are capped per receipt (then laneSkip); rejections chunked by bytes under the body cap;
#     skip rows carry no slow/runnerFault. Case 10: shadow marks never carry into live
#  18 review of ef82d93: the sync back-off per slot (one slot now, case 20: 8 s then 16 s; per slot as a sequence:
#     another slot's clean batch never resets it); the box's check and sync counts per mode (a shadow sample's never
#     count in live; case 10 too)
#  19 box review of 310860f: a 3xx is never followed, by the site's client nor by tools/leanfast.py: the Authorization
#     and X-LF-* headers never reach the Location (tests/mock_site.py redirect, leak.log); no proxy from the environment
#  20 box review of 310860f: one claim in flight whatever ACCEPT_LANE_INFLIGHT says (2 and 9: one slot)
#  21 ACCEPT_LANE_NEW_PATHS: off by default (no newPaths in the claim); "1": every claim asks newPaths: true, logged at
#     start; a site that does not echo it (an older site) is logged and the claim goes on; any other value refused
#  22 ACCEPT_LANE_IDLE_ONLY (on by default): the signed /v1/capacity's queued_all > 0 -> no claim (logged, exit 0); no
#     queue -> a shadow claim capped at its free_slots (with newPaths when asked), a live claim sized by room as before;
#     0: claims with a queue (as before). Cases 13 and 16's sizing run with it off: the mock counts a queue there
#  23 (Julian Ibarz + Codex on 0f1a254, P1) the pending-recheck obligations: the kill row and the lost tag both failed,
#     only the obligation the GitHub lane wrote first is there (a tag under refs/tags/oma-recheck-lost/): nothing
#     claimed, logged, exit 0; the tag deleted (the site confirmed the mismatch): the lane claims and credits again; the
#     listing unreadable or no git: held (fail closed); a tag pushed while the claim is checked: nothing sent to accept,
#     the files given back; ACCEPT_LANE_RECHECK_REMOTE with credentials or not https, or a prefix that is not a tag's:
#     config refused. Every other case runs against an empty repository (no obligation)
# Logs never carry the site token, the gateway secret or a file's text. Run: bash tests/test_accept_lane.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
export MOCK_SITE="$fx/site" MOCK_LF="$fx/lf" MOCK_LF_SECRET=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff
export MOCK_SITE_LANE_TOKEN=lane-token-0123456789abcdefghijklmnopqrstuvwxyz
export MOCK_LF_RECEIPT_SEED=9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60
# the lane's own gateway key name (Julian Q7), the only key the mock grants it besides the suite's test-key
export MOCK_LF_KEYS="{\"lts-hzlane-1\": \"$MOCK_LF_SECRET\"}"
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
printf '%s\n' "$MOCK_SITE_LANE_TOKEN" > "$fx/site-lane.key"; printf '%s\n' "$MOCK_LF_SECRET" > "$fx/lts-hzlane-1.key"
chmod 0400 "$fx/site-lane.key" "$fx/lts-hzlane-1.key"
ref() { python3 -I -c '
import importlib.util, sys
spec = importlib.util.spec_from_file_location("r", sys.argv[1]); r = importlib.util.module_from_spec(spec); spec.loader.exec_module(r)
exec(sys.argv[2])' "$here/tests/ed25519_ref.py" "$@"; }
PINNED=$(ref 'import base64, hashlib, json
p = r.public_key(bytes.fromhex(sys.argv[3]))
print(json.dumps({hashlib.sha256(p).hexdigest()[:16]: base64.b64encode(p).decode()}))' "$MOCK_LF_RECEIPT_SEED")
# (the pending-recheck obligations' repository, tools/accept_lane.py recheck_hold: empty, so no obligation, but case 23)
git init -q --bare "$fx/origin.git"
lane_env=(ACCEPT_LANE_ENABLED=1 ACCEPT_LANE_ONCE=1 ACCEPT_LANE_ALLOW_HTTP=1 ACCEPT_LANE_SITE="http://127.0.0.1:$PORT"
  ACCEPT_LANE_RECHECK_REMOTE="$fx/origin.git"
  ACCEPT_LANE_SITE_KEY_FILE="$fx/site-lane.key" LEANFAST_URL="http://127.0.0.1:$LPORT"
  LEANFAST_SECRET_FILE="$fx/lts-hzlane-1.key" ACCEPT_LANE_RECEIPT_KEYS="$PINNED" ACCEPT_LANE_RETRY_SECONDS=600
  ACCEPT_LANE_ERROR_SECONDS=1 ACCEPT_LANE_IDLE_SECONDS=1 ACCEPT_LANE_ED25519=ref ACCEPT_LANE_STATE_DIR= STATE_DIRECTORY=)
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
  echo live > "$MOCK_SITE/accept_mode"
}
at_most() { [[ $(python3 -I -c 'import calendar,sys,time; print(calendar.timegm(time.strptime(sys.argv[1], "%Y-%m-%dT%H:%M:%SZ")) - int(time.time()) <= int(sys.argv[2]))' "$1" "$2") == True ]]; }
reports() { jq -c "select(.seq == $1)" "$MOCK_SITE/reports.log" 2> /dev/null; }
no_secrets() {
  ! grep -qF "$MOCK_SITE_LANE_TOKEN" "$fx/out" "$MOCK_SITE"/*.log 2> /dev/null || fail "$1: the site token in a log"
  ! grep -qF "$MOCK_LF_SECRET" "$fx/out" || fail "$1: the gateway secret in the log"
  ! grep -q "theorem" "$fx/out" || fail "$1: a file's text in the log"
}

# --- 0 the pure-Python signer ------------------------------------------------------------------------------------
f0=$FAILS
[[ $(ref 'print(r.public_key(bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")).hex(), r.sign(bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"), b"").hex()[:32])') \
  == "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a e5564300c360ac729086e2cc806e828a" ]] || fail "0: RFC 8032 vector 1"
if python3 -c 'import cryptography' 2> /dev/null; then
  ref 'from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
k = bytes.fromhex(sys.argv[3])
assert all(Ed25519PrivateKey.from_private_bytes(k).sign(m) == r.sign(k, m) for m in (b"", b"x", "\u00e9".encode() * 300))' "$MOCK_LF_RECEIPT_SEED" || fail "0: differs from cryptography"
  c0="(and the same as cryptography)"
else c0="(cryptography not installed: not compared)"; fi
(( FAILS == f0 )) && ok "0 pure-Python Ed25519 signer: RFC 8032 vector 1 $c0; the lane verifies with its built-in verifier"

# --- 1 live, the full loop -----------------------------------------------------------------------------------------
reset
claim "101:proofs/good-1.lean:theorem good : True := trivial" "102:proofs/bad-1.lean:theorem bad rejectme" \
  "103:proofs/slow-1.lean:theorem slow slowpoke"
echo 101 > "$MOCK_SITE/accept_credit"
lane; st=$?
[[ $st == 0 ]] || fail "1: exit $st: $(tail -5 "$fx/out")"
[[ $(jq -r .action "$MOCK_SITE/lane.log" | tr '\n' ' ') == "main_state claim accept report " ]] || fail "1: lane actions $(jq -r .action "$MOCK_SITE/lane.log" | tr '\n' ' ')"
[[ $(jq -r 'select(.action == "claim") | .n' "$MOCK_SITE/lane.log") == 120 ]] || fail "1: claim size not the server's room (120)"
[[ $(jq -r 'select(.action == "claim") | .claim' "$MOCK_SITE/lane.log") =~ ^c[0-9]{14}hzl[0-9a-f]{8}$ ]] || fail "1: claim id"
grep -q "the site's accept mode: live" "$fx/out" || fail "1: mode not logged"
[[ $(jq -c '[.files[].id]' "$MOCK_LF/posts.log") == '["s101","s102","s103"]' ]] || fail "1: posted $(jq -c '[.files[].id]' "$MOCK_LF/posts.log")"
[[ $(jq -r '.oma_commit' "$MOCK_LF/posts.log") == "$(printf 'a%.0s' {1..40})" ]] || fail "1: oma_commit"
[[ $(jq -r '.client_batch_id' "$MOCK_LF/posts.log") =~ ^c[0-9]{14}hzl[0-9a-f]{8}-p1$ ]] || fail "1: client_batch_id"
grep -q '"path": "/v1/health' "$MOCK_LF/calls.log" || fail "1: no health call"
grep -q 'hz1 busy [0-9]*% (running' "$fx/out" || fail "1: no busy % logged"
acc=$(jq -c '[.files[] | {seq, sig: (.receipt.sig | length > 0), snap: .snapshotCommit, env: .envCommit}]' "$MOCK_SITE/accepts.log")
[[ $(jq -c '[.[].seq]' <<< "$acc") == '[101]' ]] || fail "1: accept sent $acc"
[[ $(jq -r '.[0].snap != .[0].env' <<< "$acc") == true ]] || fail "1: the receipt's snapshot_commit should differ from env_commit here: $acc"
[[ -z $(reports 101) ]] || fail "1: the credited file reported"
r=$(reports 102); [[ $(jq -r '.outcome + "|" + .reason' <<< "$r") == "rejected|checking server: Lean error" ]] || fail "1: the signed rejection: $r"
r=$(reports 103); [[ $(jq -r '.outcome + " " + (.slow | tostring)' <<< "$r") == "defer true" ]] || fail "1: the Lean timeout: $r"
[[ $(jq -r '.retryAt' <<< "$r") > $(date -u -d '+500 seconds' +%Y-%m-%dT%H:%M:%SZ) ]] || fail "1: retryAt"
grep -q "done: 1 credited, 1 given back, 1 rejected" "$fx/out" || fail "1: summary $(grep done: "$fx/out")"
no_secrets 1
(( FAILS == 0 )) && ok "1 live: claim -> batch -> accept (credited; snapshot != env sent), a signed rejection reported, a Lean timeout given back"

# --- 2 live rejections: switched off ----------------------------------------------------------------------------
reset; f0=$FAILS
claim "201:proofs/bad-2.lean:theorem bad rejectme" "202:proofs/bad-3.lean:theorem bad rejectme noreceipt"
lane ACCEPT_LANE_REJECT=defer; st=$?
[[ $st == 0 ]] || fail "2: exit $st"
r=$(reports 201); [[ $(jq -r '.outcome + "|" + (.reason | startswith("accept lane: rejected: Lean error") | tostring)' <<< "$r") == "defer|true" ]] || fail "2: REJECT=defer: $r"
r=$(reports 202); [[ $(jq -r .outcome <<< "$r") == defer ]] || fail "2: an unsigned rejection must be given back: $r"
[[ ! -e $MOCK_SITE/accepts.log ]] || fail "2: accept called with no accept"
reset
claim "203:proofs/bad-4.lean:theorem bad rejectme" "204:proofs/slow-4.lean:theorem slow slowpoke"
touch "$MOCK_SITE/lane_reject_off"
lane; st=$?
[[ $st == 0 ]] || fail "2: rejection switch off: exit $st"
grep -q "report refused for the live mode: sent again without rejections" "$fx/out" || fail "2: not reshaped: $(grep report "$fx/out")"
r=$(reports 203); [[ $(jq -r '.outcome + "|" + (.reason | startswith("accept lane: rejected by the checking server (not reported now)") | tostring)' <<< "$r") == "defer|true" ]] || fail "2: $r"
r=$(reports 204); [[ $(jq -r '.outcome + " " + (.slow | tostring)' <<< "$r") == "defer true" ]] || fail "2: the rest of the report: $r"
(( FAILS == f0 )) && ok "2 live: ACCEPT_LANE_REJECT=defer and the site's switch off give rejections back; an unsigned one given back"

# --- 3 a timeout: no verdict in time -------------------------------------------------------------------------------
reset; f0=$FAILS
claim "301:proofs/late-1.lean:theorem late straggler" "302:proofs/good-2.lean:theorem good"
echo 30 > "$MOCK_LF/delay"
lane ACCEPT_LANE_WAIT_MAX=3; st=$?
[[ $st == 0 ]] || fail "3: exit $st"
r=$(reports 301); [[ $(jq -r '.outcome + "|" + .reason + "|" + (.slow // false | tostring)' <<< "$r") == "defer|accept lane: no verdict from the checking server in time|false" ]] || fail "3: $r"
r=$(reports 302); [[ $(jq -r '.outcome + "|" + .reason' <<< "$r") == "defer|accept lane: not credited at acceptance" ]] || fail "3: give-back: $r"
grep -q '"method": "DELETE"' "$MOCK_LF/calls.log" || fail "3: the batch not cancelled"
(( FAILS == f0 )) && ok "3 live: no verdict within ACCEPT_LANE_WAIT_MAX: given back, batch cancelled; not credited: given back"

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

# --- 5 the kill switch; the accept off ---------------------------------------------------------------------------
reset; f0=$FAILS
claim "501:proofs/k-1.lean:theorem k" "502:proofs/k-2.lean:theorem k rejectme"
touch "$MOCK_SITE/accept_killed"
lane ACCEPT_LANE_ONCE=0; st=$?
[[ $st == 0 ]] || fail "5: exit $st (the kill switch is a clean stop)"
grep -q "kill switch (accept_killed)" "$fx/out" || fail "5: not logged: $(tail -3 "$fx/out")"
[[ $(jq -s 'length' "$MOCK_SITE/reports.log") == 2 ]] || fail "5: not given back: $(cat "$MOCK_SITE/reports.log" 2>/dev/null)"
[[ $(jq -r 'select(.seq == 502) | .outcome' "$MOCK_SITE/reports.log") == defer ]] || fail "5: killed: a rejection must not be reported"
[[ $(grep -c '"action": "claim"' "$MOCK_SITE/lane.log") == 1 ]] || fail "5: claimed again after the kill switch"
reset
touch "$MOCK_SITE/accept_off"; claim "503:proofs/k-3.lean:theorem k"
lane ACCEPT_LANE_ONCE=0; st=$?
[[ $st == 0 ]] || fail "5: accept off: exit $st"
grep -q "kill switch (accept_shadow_disabled)" "$fx/out" || fail "5: accept off not logged"
[[ -e $MOCK_SITE/claim.json && ! -e $MOCK_SITE/reports.log ]] || fail "5: accept off: claimed"
reset
claim "504:proofs/k-4.lean:theorem k" "505:proofs/k-5.lean:theorem k slowpoke"
touch "$MOCK_SITE/accept_off_at_accept"
lane ACCEPT_LANE_ONCE=0; st=$?
[[ $st == 0 ]] || fail "5: off mid-claim: exit $st"
grep -q "report refused for the live mode: sent again in the other mode's form" "$fx/out" || fail "5: off mid-claim: not reshaped: $(grep report "$fx/out")"
[[ $(jq -s 'length' "$MOCK_SITE/reports.log") == 2 ]] || fail "5: off mid-claim: not given back"
for q in 504 505; do r=$(reports $q); at_most "$(jq -r .retryAt <<< "$r")" 60 && [[ $(jq -r '.slow // false' <<< "$r") == false ]] || fail "5: off mid-claim: $r"; done
(( FAILS == f0 )) && ok "5 kill switch and accept off: clean stop, no new claim; off mid-claim: the files still given back (released at once)"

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
c=$(curl -s -o /dev/null -w '%{http_code}' -H "Authorization: Bearer $MOCK_SITE_LANE_TOKEN" -H 'Content-Type: application/json' \
  --data '{"action": "claim", "claim": "c20261218120000123456789", "n": 5}' "http://127.0.0.1:$PORT/api/queue")
[[ $c == 403 ]] || fail "6: a GitHub lane's claim id with the lane key: HTTP $c"
(( FAILS == f0 )) && ok "6 a refused key stops the lane (exit 2), nothing claimed; actions outside the scope and other claim ids 403"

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
env -u LEANFAST_SECRET "${lane_env[@]}" ACCEPT_LANE_STOP_BUDGET=30 python3 -I "$here/tools/accept_lane.py" > "$fx/out" 2>&1 & lp=$!
for _ in $(seq 1 100); do [[ -s $MOCK_LF/posts.log ]] && break; sleep 0.1; done
sleep 0.5; echo 1 > "$MOCK_SITE/lane_429"; t0=$(date +%s); kill -TERM "$lp"; wait "$lp"; st=$?
[[ $st == 0 ]] || fail "8: exit $st"
(( $(date +%s) - t0 < 60 )) || fail "8: the stop took $(( $(date +%s) - t0 )) s"
[[ $(jq -r 'select(.seq == 801 or .seq == 802) | .reason' "$MOCK_SITE/reports.log" | sort -u) == "accept lane: stopped" ]] || fail "8: $(cat "$MOCK_SITE/reports.log" 2>/dev/null)"
grep -q "site 429 rate_limited #1 (action report" "$fx/out" || fail "8: the 429 on the give-back not retried: $(tail -5 "$fx/out")"
tr=$(jq -r 'select(.action == "report") | .t' "$MOCK_SITE/requests.log" | tail -1); td=$(jq -r 'select(.method == "DELETE") | .t' "$MOCK_LF/calls.log" | head -1)
[[ -n $tr && -n $td ]] && python3 -c "import sys; sys.exit(0 if float('$tr') < float('$td') else 1)" || fail "8: the batch cancelled before the give-back ($tr, $td)"
(( FAILS == f0 )) && ok "8 SIGTERM: files given back first (a 429 retried within the stop budget), then the batch cancelled, exit 0"

# --- 9 prerequisite in the claim; content not matching its blob -----------------------------------------------------
reset; f0=$FAILS
claim "901:statements/x-9.lean:theorem s" "902:proofs/x-9.lean:theorem p" "903:proofs/y-9.lean:theorem q badblob"
lane; st=$?
[[ $st == 0 ]] || fail "9: exit $st"
[[ $(jq -c '[.files[].id]' "$MOCK_LF/posts.log") == '["s901"]' ]] || fail "9: posted $(jq -c '[.files[].id]' "$MOCK_LF/posts.log")"
[[ $(jq -r .reason <<< "$(reports 902)") == "accept lane: its prerequisite statements/x-9.lean is in this claim" ]] || fail "9: $(reports 902)"
[[ $(jq -r .reason <<< "$(reports 903)") == "accept lane: the content does not match its receipt's git blob here" ]] || fail "9: $(reports 903)"
(( FAILS == f0 )) && ok "9 a proof waits for its statement in the same claim; a content not matching its blob is not sent"

# --- 10 shadow: a sample, released at once, never re-checked ------------------------------------------------------
reset; f0=$FAILS
echo shadow > "$MOCK_SITE/accept_mode"
mkdir -p "$fx/state"; rm -f "$fx/state/"*
claim "1001:proofs/s-1.lean:theorem s" "1002:proofs/s-2.lean:theorem s rejectme" "1003:proofs/s-3.lean:theorem s slowpoke"
cp "$MOCK_SITE/claim.json" "$fx/claim10.json"
lane ACCEPT_LANE_STATE_DIR="$fx/state"; st=$?
[[ $st == 0 ]] || fail "10: exit $st: $(tail -3 "$fx/out")"
[[ $(jq -r 'select(.action == "claim") | .n' "$MOCK_SITE/lane.log") == 10 ]] || fail "10: shadow claim size $(jq -r 'select(.action == "claim") | .n' "$MOCK_SITE/lane.log")"
[[ $(jq -s 'length' "$MOCK_SITE/reports.log") == 3 ]] || fail "10: not all given back"
for q in 1001 1002 1003; do r=$(reports $q)
  [[ $(jq -r '.outcome + " " + (.slow // false | tostring) + " " + (.runnerFault // false | tostring)' <<< "$r") == "defer false false" ]] && at_most "$(jq -r .retryAt <<< "$r")" 60 || fail "10: $q: $r"
done
grep -q "accept in 1 call(s) (HTTP 200): 0 of 1 credited, 1 would credit (shadow)" "$fx/out" || fail "10: would-credit not logged: $(grep accept "$fx/out")"
grep -q "released at once" "$fx/out" || fail "10: summary"
[[ $(jq -r 'keys | sort | join(",")' "$fx/state/checks.json") == "shadow:1001,shadow:1002,shadow:1003" ]] || fail "10: checks state $(cat "$fx/state/checks.json")"
! grep -q "proofs/" "$fx/state/checks.json" || fail "10: a path in the state file"
# every sampled file is released with laneSkip, so the site marks it (sub_lane_skip2) ...
[[ $(jq -r .laneSkip "$MOCK_SITE/reports.log" | sort -u) == true ]] || fail "10: laneSkip $(jq -c . "$MOCK_SITE/reports.log")"
[[ $(jq -c . "$MOCK_SITE/lane_skip_shadow.json") == "[1001,1002,1003]" && ! -e $MOCK_SITE/lane_skip.json ]] || fail "10: shadow marks $(cat "$MOCK_SITE/lane_skip_shadow.json" "$MOCK_SITE/lane_skip.json" 2> /dev/null)"
# ... and the same receipts offered again are left out of the lane's claim: not re-sampled, not sent to hz1 again
rm -f "$MOCK_SITE/reports.log" "$MOCK_LF/posts.log" "$MOCK_SITE/claimid"; cp "$fx/claim10.json" "$MOCK_SITE/claim.json"
lane ACCEPT_LANE_STATE_DIR="$fx/state"; st=$?
[[ $st == 0 && ! -e $MOCK_LF/posts.log && ! -s $MOCK_SITE/reports.log ]] || fail "10: marked files sampled again ($st): $(cat "$MOCK_SITE/reports.log" 2> /dev/null)"
# ... but the shadow marks never carry into live: the site switched to live, the same files are claimed and checked;
# nor do the shadow checks counted on the box (the state kept, live's bound 1: a shadow check would have used it up)
rm -f "$MOCK_SITE/reports.log" "$MOCK_LF/posts.log" "$MOCK_SITE/claimid"; cp "$fx/claim10.json" "$MOCK_SITE/claim.json"; echo live > "$MOCK_SITE/accept_mode"
lane ACCEPT_LANE_STATE_DIR="$fx/state" ACCEPT_LANE_MAX_CHECKS=1; st=$?
[[ $st == 0 && $(jq -c '[.files[].id]' "$MOCK_LF/posts.log" 2> /dev/null) == '["s1001","s1002","s1003"]' ]] || fail "10: live did not take the shadow-checked files ($st): $(cat "$MOCK_LF/posts.log" 2> /dev/null)"
[[ $(jq -r 'to_entries | map("\(.key)=\(.value[0])") | sort | join(",")' "$fx/state/checks.json") == "live:1001=1,live:1002=1,live:1003=1,shadow:1001=1,shadow:1002=1,shadow:1003=1" ]] || fail "10: checks per mode $(cat "$fx/state/checks.json")"
# a shadow claim of n=10 never returns more than 10 files, even from one submission
reset; echo shadow > "$MOCK_SITE/accept_mode"; rm -f "$fx/state/"*
f10=(); for i in $(seq 1 14); do f10+=("$((1010 + i)):proofs/t-$i.lean:theorem t$i"); done; claim "${f10[@]}"
lane ACCEPT_LANE_STATE_DIR="$fx/state"; st=$?
[[ $st == 0 && $(jq -s 'length' "$MOCK_SITE/reports.log") == 10 ]] || fail "10: claim of n=10 gave $(jq -s 'length' "$MOCK_SITE/reports.log" 2> /dev/null) ($st)"
(( FAILS == f0 )) && ok "10 shadow: a sample of 10 (never more), released at once with laneSkip, would-credit logged; marked files never sampled again in shadow, but live takes them (marks and check counts per mode)"

# --- 11 accept in chunks under the site's body cap ------------------------------------------------------------
reset; f0=$FAILS
args=(); for q in $(seq 1101 1112); do args+=("$q:proofs/c-$q.lean:theorem c$q"); done
claim "${args[@]}"; seq 1101 1112 | tr '\n' ' ' > "$MOCK_SITE/accept_credit"; echo 6000 > "$MOCK_SITE/body_max"
lane ACCEPT_LANE_ACCEPT_CHUNK_BYTES=4096; st=$?
[[ $st == 0 ]] || fail "11: exit $st"
[[ ! -e $MOCK_SITE/toolarge.log ]] || fail "11: a 413: $(cat "$MOCK_SITE/toolarge.log")"
calls=$(jq -s '[.[] | select(.action == "accept")] | length' "$MOCK_SITE/lane.log")
(( calls > 1 )) || fail "11: $calls accept call(s)"
[[ $(jq -s '[.[] | select(.action == "accept") | .bytes] | max' "$MOCK_SITE/lane.log") -le 6000 ]] || fail "11: an accept body over the cap"
grep -q "done: 12 credited, 0 given back" "$fx/out" || fail "11: $(grep done: "$fx/out")"
(( FAILS == f0 )) && ok "11 accept in $calls chunks under the site's body cap: all 12 credited, no 413"
# (r1's single call: the whole accept in one body over the cap -> 413, every file given back)
reset; f0=$FAILS
claim "${args[@]}"; seq 1101 1112 | tr '\n' ' ' > "$MOCK_SITE/accept_credit"; echo 6000 > "$MOCK_SITE/body_max"
lane ACCEPT_LANE_ACCEPT_CHUNK_BYTES=450000; st=$?
[[ -s $MOCK_SITE/toolarge.log ]] && grep -q "done: 0 credited, 12 given back" "$fx/out" || fail "11: an unchunked accept over the cap should meet the 413: $(cat "$MOCK_SITE/toolarge.log" 2>/dev/null) $(grep -E "accept|done" "$fx/out")"
(( FAILS == f0 )) && ok "11 one unchunked accept over the cap: 413, nothing credited (what r1 did)"

# --- 12 site 429s visible ----------------------------------------------------------------------------------------
reset; f0=$FAILS
claim "1201:proofs/r-1.lean:theorem r"
echo 2 > "$MOCK_SITE/lane_429"
lane ACCEPT_LANE_STATUS_FILE="$fx/status.json"; st=$?
[[ $st == 0 ]] || fail "12: exit $st"
grep -q "site 429 rate_limited #1 (action main_state, retry_after 1 s)" "$fx/out" && grep -q "site 429 rate_limited #2 (action main_state" "$fx/out" || fail "12: $(grep 429 "$fx/out")"
[[ $(jq -r .site_429 "$fx/status.json") == 2 ]] || fail "12: status $(cat "$fx/status.json")"
[[ -n $(reports 1201) || -s $MOCK_SITE/accepts.log ]] || fail "12: the cycle did not go on after the 429s"
(( FAILS == f0 )) && ok "12 every site 429 logged on its own line with its count; site_429 in the status file"

# --- 13 live: the check bound -> the site's skip mark ----------------------------------------------------------
reset; f0=$FAILS
mkdir -p "$fx/state"; rm -f "$fx/state/"*
claim "1301:proofs/b-1.lean:theorem b straggler"; cp "$MOCK_SITE/claim.json" "$fx/claim13.json"
echo 30 > "$MOCK_LF/delay"
again13() { rm -f "$MOCK_SITE/reports.log" "$MOCK_SITE/claimid" "$MOCK_LF/posts.log"; cp "$fx/claim13.json" "$MOCK_SITE/claim.json"
  lane ACCEPT_LANE_STATE_DIR="$fx/state" ACCEPT_LANE_WAIT_MAX=2 ACCEPT_LANE_MAX_CHECKS=3 ACCEPT_LANE_IDLE_ONLY=0; }   # (the mock still counts the earlier delayed job as queued: case 22)
again13; a1=$(jq -r .retryAt <<< "$(reports 1301)")
again13; a2=$(jq -r .retryAt <<< "$(reports 1301)")
at_most "$a1" 700 && ! at_most "$a2" 1100 && at_most "$a2" 1300 || fail "13: retryAt not doubled: $a1 then $a2"
[[ ! -e $MOCK_SITE/lane_skip.json || $(jq -c . "$MOCK_SITE/lane_skip.json") == "[]" ]] || fail "13: marked too early"
again13; r=$(reports 1301)
[[ -e $MOCK_LF/posts.log ]] || fail "13: the third check not sent"
[[ $(jq -r '.laneSkip' <<< "$r") == true ]] && at_most "$(jq -r .retryAt <<< "$r")" 60 || fail "13: $r"
[[ $(jq -c . "$MOCK_SITE/lane_skip.json") == "[1301]" ]] || fail "13: not marked: $(cat "$MOCK_SITE/lane_skip.json" 2> /dev/null)"
again13
[[ ! -e $MOCK_LF/posts.log && ! -s $MOCK_SITE/reports.log ]] || fail "13: claimed again after the mark"
(( FAILS == f0 )) && ok "13 live: retryAt doubled per check; at ACCEPT_LANE_MAX_CHECKS released at once with laneSkip, marked, never claimed by the lane again"

# --- 14 live: a slow batch; retryAt set when the report is sent ---------------------------------------------------
reset; f0=$FAILS
mkdir -p "$fx/state"; rm -f "$fx/state/"*
echo 590 > "$MOCK_SITE/lane_immediate_s"; echo 12 > "$MOCK_LF/delay"
claim "1401:statements/z-14.lean:theorem s straggler" "1402:proofs/z-14.lean:theorem p"
lane ACCEPT_LANE_STATE_DIR="$fx/state" ACCEPT_LANE_RETRY_SECONDS=600; st=$?
[[ $st == 0 ]] || fail "14: exit $st: $(tail -3 "$fx/out")"
r=$(reports 1402)
[[ $(jq -r .reason <<< "$r") == "accept lane: its prerequisite statements/z-14.lean is in this claim" ]] && ! at_most "$(jq -r .retryAt <<< "$r")" 590 || fail "14: 1402: $r"
! grep -q "live: immediate\|refused" "$MOCK_SITE/lane.log" "$fx/out" || fail "14: a report refused: $(grep -h "immediate\|refused" "$MOCK_SITE/lane.log" "$fx/out")"
(( FAILS == f0 )) && ok "14 live: a defer built before a 12 s batch still ~600 s away when sent (the site's floor at 590 s): accepted, exit 0"

# --- 15 exit codes: a 403 refusal exits 3 (systemd restarts it); a 401 exits 2 (case 6: no restart) -----------------
reset; f0=$FAILS
mkdir -p "$fx/state"; rm -f "$fx/state/"*
echo claim > "$MOCK_SITE/lane_403"
lane ACCEPT_LANE_STATE_DIR="$fx/state"; st=$?
[[ $st == 3 ]] && grep -q "stopping (exit 3)" "$fx/out" || fail "15: a 403 claim: exit $st (want 3): $(tail -2 "$fx/out")"
# a report refused even after reshaping (the site's floor above the lane's retry): logged, left to the lease, no stop
reset; rm -f "$fx/state/"*
echo 1000 > "$MOCK_SITE/lane_immediate_s"; echo 30 > "$MOCK_LF/delay"
claim "1501:proofs/e-1.lean:theorem e straggler"
lane ACCEPT_LANE_STATE_DIR="$fx/state" ACCEPT_LANE_RETRY_SECONDS=600 ACCEPT_LANE_WAIT_MAX=2; st=$?
[[ $st == 0 ]] && grep -q "report HTTP 403: 0 of 1 recorded (the rest return when the lease ends)" "$fx/out" || fail "15: outcome refused: exit $st: $(tail -2 "$fx/out")"
(( FAILS == f0 )) && ok "15 a 403 refusal exits 3 (the unit restarts it), a 401 exits 2 (case 6); a report refused after reshaping is left to the lease"

# --- 16 Julian's box answers: oma_commit, sync fault, sizing from the signed capacity, the key name, opaque seq ------
reset; f0=$FAILS
mkdir -p "$fx/state"; rm -f "$fx/state/"*
claim "1601:proofs/g-1.lean:theorem g githubdown" "1602:proofs/g-2.lean:theorem g"
lane ACCEPT_LANE_STATE_DIR="$fx/state"; st=$?
[[ $st == 0 ]] || fail "16: exit $st: $(tail -3 "$fx/out")"
# Q3: the oma_commit sent is main_state's; hz1's "GitHub compare unavailable" is a plain retry, never a verdict or a check
[[ $(jq -r .oma_commit "$MOCK_LF/posts.log") == "$(jq -r .commit "$MOCK_SITE/main.json")" ]] || fail "16: oma_commit $(jq -r .oma_commit "$MOCK_LF/posts.log")"
r=$(reports 1601)
[[ $(jq -r '.outcome + " " + (.slow // false | tostring) + " " + (.runnerFault // false | tostring) + " " + (.laneSkip // false | tostring)' <<< "$r") == "defer false false false" ]] \
  && jq -r .reason <<< "$r" | grep -q "could not sync main (GitHub compare unavailable)" && at_most "$(jq -r .retryAt <<< "$r")" 700 && ! at_most "$(jq -r .retryAt <<< "$r")" 500 || fail "16: sync fault: $r"
[[ $(jq -r '.["live:1601"] // "none"' "$fx/state/checks.json") == none && $(jq -r '.["live:1602"][0]' "$fx/state/checks.json") == 1 ]] || fail "16: checks $(cat "$fx/state/checks.json")"
grep -q "could not sync main" "$fx/out" || fail "16: the sync fault not logged"
# Q7: every gateway call made with the lane's own key name; neither it nor the secret in the log
[[ $(jq -r 'select(.path | startswith("/v1/")) | .key' "$MOCK_LF/calls.log" | sort -u) == lts-hzlane-1 ]] || fail "16: keys $(jq -r .key "$MOCK_LF/calls.log" | sort -u | tr '\n' ' ')"
! grep -q "lts-hzlane-1\|$MOCK_LF_SECRET" "$fx/out" || fail "16: the gateway key in the log"
# Q8: ids looked up as sent, never parsed; the order key from receipt time and place in the claim, not from seq
[[ $(jq -c '[.files[] | .order % 1000]' "$MOCK_LF/posts.log") == "[0,1]" ]] || fail "16: order $(jq -c '[.files[].order]' "$MOCK_LF/posts.log")"
# Q6: /v1/health down (unsigned liveness) changes nothing; the claim is sized by the signed capacity's top-level room (3)
# (room 3 is queued_all 117 in the mock: idle-only off here, case 22 has it on)
reset
touch "$MOCK_LF/health_down"; echo 3 > "$MOCK_LF/room"
claim "1611:proofs/h-1.lean:theorem h" "1612:proofs/h-2.lean:theorem h" "1613:proofs/h-3.lean:theorem h" "1614:proofs/h-4.lean:theorem h" "1615:proofs/h-5.lean:theorem h"
lane ACCEPT_LANE_STATE_DIR="$fx/state" ACCEPT_LANE_IDLE_ONLY=0; st=$?
[[ $st == 0 && $(jq -r 'select(.action == "claim") | .n' "$MOCK_SITE/lane.log") == 3 ]] || fail "16: claim size $(jq -r 'select(.action == "claim") | .n' "$MOCK_SITE/lane.log") ($st)"
grep -q "hz1 health: HTTP 503" "$fx/out" || fail "16: health not logged"
(( FAILS == f0 )) && ok "16 oma_commit from main_state; a sync fault is a plain retry, not counted; claim = min(200, capacity's room), health logged only; key lts-hzlane-1, unlogged; seq never parsed"

# --- 17 review of af4eeec: the sync-fault path bounded; rejections chunked; skip rows unmarked ---------------------
reset; f0=$FAILS
mkdir -p "$fx/state"; rm -f "$fx/state/"*
# (a) only verdict "fault" is a sync fault: a rejection quoting the message is still a rejection, and a check
claim "1701:proofs/r-1.lean:theorem r rejectgithub"
lane ACCEPT_LANE_STATE_DIR="$fx/state"
[[ $(jq -r .outcome <<< "$(reports 1701)") == rejected && $(jq -r '.["live:1701"][0]' "$fx/state/checks.json") == 1 ]] || fail "17a: $(reports 1701) $(cat "$fx/state/checks.json")"
# (b) a batch with sync faults backs the lane off (60 s, not 0 s: no sweep of the queue); one claim in 6 s
reset; rm -f "$fx/state/"*
claim "1711:proofs/s-1.lean:theorem s githubdown"
env -u LEANFAST_SECRET "${lane_env[@]}" ACCEPT_LANE_ONCE=0 ACCEPT_LANE_STATE_DIR="$fx/state" python3 -I "$here/tools/accept_lane.py" > "$fx/out" 2>&1 & lp=$!
sleep 6; kill -TERM "$lp"; wait "$lp"
grep -q "could not sync main: backing off 60 s" "$fx/out" || fail "17b: no back-off: $(tail -3 "$fx/out")"
[[ $(jq -s '[.[] | select(.action == "claim")] | length' "$MOCK_SITE/lane.log") == 1 ]] || fail "17b: $(jq -s '[.[] | select(.action == "claim")] | length' "$MOCK_SITE/lane.log") claims in 6 s"
# the back-off doubles per batch in a row with sync faults, up to 15 min, and starts over after a batch without
[[ $(python3 -I -c '
import importlib.util, sys
spec = importlib.util.spec_from_file_location("al", sys.argv[1]); al = importlib.util.module_from_spec(spec); spec.loader.exec_module(al)
c = al.Cfg(); c.sync_backoff, c.sync_backoff_max = 60, 900
print([al.sync_backoff(c, True) for _ in range(6)] + [al.sync_backoff(c, False), al.sync_backoff(c, True)])' "$here/tools/accept_lane.py") == "[60, 120, 240, 480, 900, 900, 0, 60]" ]] || fail "17b: back-off sequence"
# (c) sync-fault retries capped per receipt (ACCEPT_LANE_MAX_SYNC_FAULTS): then laneSkip, marked, left to the GitHub lanes
reset; rm -f "$fx/state/"*
claim "1721:proofs/s-2.lean:theorem s githubdown"; cp "$MOCK_SITE/claim.json" "$fx/claim17.json"
again17() { rm -f "$MOCK_SITE/reports.log" "$MOCK_SITE/claimid" "$MOCK_LF/posts.log"; cp "$fx/claim17.json" "$MOCK_SITE/claim.json"
  lane ACCEPT_LANE_STATE_DIR="$fx/state" ACCEPT_LANE_MAX_SYNC_FAULTS=2; }
again17; r1=$(reports 1721); again17; r2=$(reports 1721); again17
[[ $(jq -r '.laneSkip // false' <<< "$r1") == false && $(jq -r '.laneSkip' <<< "$r2") == true ]] || fail "17c: $r1 / $r2"
[[ $(jq -c . "$MOCK_SITE/lane_skip.json") == "[1721]" && ! -e $MOCK_LF/posts.log ]] || fail "17c: not marked or claimed again: $(cat "$MOCK_SITE/lane_skip.json" 2> /dev/null)"
[[ $(jq -r '.["live:1721"] // "none"' "$fx/state/checks.json" 2> /dev/null || echo none) == none && $(jq -r '.["live:1721"][0]' "$fx/state/syncs.json") == 2 ]] || fail "17c: counted as a check"
# (d) rejections chunked by bytes: 12 signed rejections under a 6000-byte body cap, no 413, all reported
reset; rm -f "$fx/state/"*
args=(); for q in $(seq 1731 1742); do args+=("$q:proofs/j-$q.lean:theorem j$q rejectme"); done
claim "${args[@]}"; echo 6000 > "$MOCK_SITE/body_max"
lane ACCEPT_LANE_STATE_DIR="$fx/state" ACCEPT_LANE_ACCEPT_CHUNK_BYTES=4096; st=$?
[[ $st == 0 && ! -e $MOCK_SITE/toolarge.log ]] || fail "17d: a 413 ($st): $(cat "$MOCK_SITE/toolarge.log" 2> /dev/null)"
[[ $(jq -s '[.[] | select(.outcome == "rejected")] | length' "$MOCK_SITE/reports.log") == 12 && $(jq -s '[.[] | select(.action == "report")] | length' "$MOCK_SITE/lane.log") -gt 1 ]] || fail "17d: $(jq -s 'length' "$MOCK_SITE/reports.log") rows"
# (e) a skip row never carries slow/runnerFault (a Lean timeout at the bound: laneSkip only)
reset; rm -f "$fx/state/"*
claim "1751:proofs/k-1.lean:theorem k slowpoke"
lane ACCEPT_LANE_STATE_DIR="$fx/state" ACCEPT_LANE_MAX_CHECKS=1; r=$(reports 1751)
[[ $(jq -r '[.laneSkip, (.slow // false), (.runnerFault // false)] | map(tostring) | join(" ")' <<< "$r") == "true false false" ]] || fail "17e: $r"
(( FAILS == f0 )) && ok "17 sync fault: verdict fault only, the lane backs off (60 s doubling to 15 min), capped per receipt then laneSkip; rejections chunked under the body cap; skip rows unmarked"

# --- 18 review of ef82d93: the sync back-off per slot; the box's check and sync counts per mode ----------------------
reset; f0=$FAILS
mkdir -p "$fx/state" "$MOCK_SITE/claimq"; rm -f "$fx/state/"*
# (a) one slot (case 20: ACCEPT_LANE_INFLIGHT=2 is clamped to 1): two batches in a row with a sync fault: 8 s, then 16 s
q18() { claim "$2"; mv "$MOCK_SITE/claim.json" "$MOCK_SITE/claimq/$1.json"; }
q18 1 "1801:proofs/u-1.lean:theorem u githubdown"; q18 2 "1803:proofs/u-3.lean:theorem u githubdown"
env -u LEANFAST_SECRET "${lane_env[@]}" ACCEPT_LANE_ONCE=0 ACCEPT_LANE_INFLIGHT=2 ACCEPT_LANE_SYNC_BACKOFF=8 ACCEPT_LANE_IDLE_SECONDS=120 \
  ACCEPT_LANE_STATE_DIR="$fx/state" python3 -I "$here/tools/accept_lane.py" > "$fx/out" 2>&1 & lp=$!
for _ in $(seq 1 120); do (( $(grep -c "slot 1: the checking server could not sync main: backing off" "$fx/out") >= 2 )) && break; sleep 0.25; done
kill -TERM "$lp"; wait "$lp"
[[ $(grep "slot 1: the checking server could not sync main: backing off" "$fx/out" | sed 's/.*backing off //' | tr '\n' ' ') == "8 s 16 s " ]] \
  || fail "18a: slot 1's back-off: $(grep "backing off" "$fx/out" | tr '\n' ' ')"
cp "$fx/out" "$fx/out18a"
# the same as a sequence: slot 2's clean batches reset slot 2 only
[[ $(python3 -I -c '
import importlib.util, sys
spec = importlib.util.spec_from_file_location("al", sys.argv[1]); al = importlib.util.module_from_spec(spec); spec.loader.exec_module(al)
c = al.Cfg(); c.sync_backoff, c.sync_backoff_max = 60, 900
print([al.sync_backoff(c, True, 1), al.sync_backoff(c, False, 2), al.sync_backoff(c, True, 1), al.sync_backoff(c, True, 2),
       al.sync_backoff(c, False, 2), al.sync_backoff(c, True, 1), al.sync_backoff(c, False, 1), al.sync_backoff(c, True, 1)])' "$here/tools/accept_lane.py" 2>&1) == "[60, 0, 120, 60, 0, 240, 0, 60]" ]] || fail "18a: back-off sequence per slot"
# (b) sync faults counted per mode: a shadow sample's sync fault (ACCEPT_LANE_MAX_SYNC_FAULTS=1: then laneSkip) never
# counts in live: the same receipt in live is sent to hz1
reset; rm -f "$fx/state/"*; echo shadow > "$MOCK_SITE/accept_mode"
claim "1811:proofs/v-1.lean:theorem v githubdown"; cp "$MOCK_SITE/claim.json" "$fx/claim18.json"
lane ACCEPT_LANE_STATE_DIR="$fx/state" ACCEPT_LANE_MAX_SYNC_FAULTS=1
[[ $(jq -r '.laneSkip' <<< "$(reports 1811)") == true && $(jq -r '.["shadow:1811"][0]' "$fx/state/syncs.json") == 1 ]] || fail "18b: shadow: $(reports 1811) $(cat "$fx/state/syncs.json" 2> /dev/null)"
rm -f "$MOCK_SITE/reports.log" "$MOCK_SITE/claimid" "$MOCK_LF/posts.log"; cp "$fx/claim18.json" "$MOCK_SITE/claim.json"; echo live > "$MOCK_SITE/accept_mode"
lane ACCEPT_LANE_STATE_DIR="$fx/state" ACCEPT_LANE_MAX_SYNC_FAULTS=1
[[ $(jq -c '[.files[].id]' "$MOCK_LF/posts.log" 2> /dev/null) == '["s1811"]' ]] || fail "18b: live never sent the shadow's sync-faulted file: $(reports 1811)"
(( FAILS == f0 )) && ok "18 the sync back-off per slot (another slot's clean batch never resets it); check and sync counts on the box per mode"

# --- 19 box review of 310860f: redirects never followed; no proxy from the environment -------------------------------
reset; f0=$FAILS
# (a) the site answers every request 302 to /leak (http, the same mock): the lane stops there, nothing claimed, and the
# Authorization header never reaches the Location
echo "http://127.0.0.1:$PORT/leak" > "$MOCK_SITE/redirect"
claim "1901:proofs/w-1.lean:theorem w"
lane
[[ -s $MOCK_SITE/redirects.log ]] || fail "19a: the site was not asked at all: $(tail -3 "$fx/out")"
[[ ! -e $MOCK_SITE/leak.log ]] || fail "19a: the lane followed the site's redirect: $(cat "$MOCK_SITE/leak.log")"
! jq -e 'select(.path == "/api/queue")' "$MOCK_SITE/requests.log" > /dev/null 2>&1 || fail "19a: a queue action reached the site behind the redirect"
[[ ! -e $MOCK_LF/posts.log ]] || fail "19a: files sent to the checking server after the site's redirect"
! grep -q Traceback "$fx/out" || fail "19a: $(grep -A3 Traceback "$fx/out" | head -5)"
no_secrets 19a
# (b) tools/leanfast.py: GET and POST answered 302 come back as HTTP 302 (not followed, no X-LF-* header at the
# Location); with a dead proxy in the environment and no NO_PROXY the request still goes straight to LEANFAST_URL
lf19=$(env -u NO_PROXY -u no_proxy http_proxy=http://127.0.0.1:9 HTTP_PROXY=http://127.0.0.1:9 LEANFAST_URL="http://127.0.0.1:$PORT" \
  LEANFAST_KEY_ID=lts-hzlane-1 LEANFAST_SECRET="$MOCK_LF_SECRET" python3 -I -c '
import importlib.util, json, sys
spec = importlib.util.spec_from_file_location("lf", sys.argv[1]); lf = importlib.util.module_from_spec(spec); spec.loader.exec_module(lf)
print(json.dumps([lf.call("GET", "/v1/health", timeout=10)["status"], lf.call("POST", "/v1/batches", {"files": []}, timeout=10)["status"],
                  lf.call("DELETE", "/v1/batches/x", timeout=10)["status"]]))' "$here/tools/leanfast.py" 2>&1)
[[ $lf19 == "[302, 302, 302]" ]] || fail "19b: leanfast on a 302: $lf19"
[[ ! -e $MOCK_SITE/leak.log ]] || fail "19b: leanfast followed the redirect: $(cat "$MOCK_SITE/leak.log")"
[[ $(jq -s 'length' "$MOCK_SITE/redirects.log") -ge 4 ]] || fail "19b: leanfast did not reach LEANFAST_URL directly: $(cat "$MOCK_SITE/redirects.log")"
# (c) the gateway redirects (the site answers): nothing is claimed past the health/capacity call that met it
rm -f "$MOCK_SITE/redirect" "$MOCK_SITE/redirects.log"; claim "1902:proofs/w-2.lean:theorem w"
lane LEANFAST_URL="http://127.0.0.1:$PORT"
[[ ! -e $MOCK_SITE/leak.log ]] || fail "19c: the lane followed the gateway's redirect: $(cat "$MOCK_SITE/leak.log")"
! jq -e 'select(.action == "claim")' "$MOCK_SITE/requests.log" > /dev/null 2>&1 || fail "19c: claimed with no answer from the gateway"
no_secrets 19c
(( FAILS == f0 )) && ok "19 a 3xx is never followed (the site's client and tools/leanfast.py): no credential header at the Location; no proxy from the environment"

# --- 20 box review of 310860f: one claim in flight, clamped in code -------------------------------------------------
f0=$FAILS
# (case 18a ran with ACCEPT_LANE_INFLIGHT=2: one slot only, and the setting named as ignored)
grep -q "ACCEPT_LANE_INFLIGHT ignored: one claim in flight" "$fx/out18a" || fail "20: INFLIGHT=2 not reported as ignored"
grep -q "on: live 1 claim(s)" "$fx/out18a" || fail "20: $(grep 'on: live' "$fx/out18a")"
! grep -q "slot 2" "$fx/out18a" || fail "20: a second slot ran: $(grep 'slot 2' "$fx/out18a" | head -2)"
for v in 1 2 9 "" x; do
  got=$(env -u LEANFAST_SECRET "${lane_env[@]}" ACCEPT_LANE_INFLIGHT="$v" python3 -I -c '
import importlib.util, sys
spec = importlib.util.spec_from_file_location("al", sys.argv[1]); al = importlib.util.module_from_spec(spec); spec.loader.exec_module(al)
c = al.config()
print(c.inflight if c is not None else "config refused")' "$here/tools/accept_lane.py" 2>/dev/null | tail -1)
  [[ $got == 1 ]] || fail "20: ACCEPT_LANE_INFLIGHT=$v: inflight $got"
done
(( FAILS == f0 )) && ok "20 one claim in flight whatever ACCEPT_LANE_INFLIGHT says"

# --- 21 ACCEPT_LANE_NEW_PATHS: the claim's newPaths, opt-in ----------------------------------------------------------
f0=$FAILS
np_claim() { jq -c 'select(.action == "claim") | {newPaths}' "$MOCK_SITE/requests.log"; }
reset; claim "2101:proofs/np-1.lean:theorem good : True := trivial"; echo 2101 > "$MOCK_SITE/accept_credit"
lane; st=$?
[[ $st == 0 ]] || fail "21a: exit $st: $(tail -3 "$fx/out")"
[[ $(np_claim) == '{"newPaths":null}' ]] || fail "21a: default claim $(np_claim)"
! grep -q "new paths only\|newPaths" "$fx/out" || fail "21a: newPaths logged while off"
reset; claim "2102:proofs/np-2.lean:theorem good : True := trivial"; echo 2102 > "$MOCK_SITE/accept_credit"
lane ACCEPT_LANE_NEW_PATHS=1; st=$?
[[ $st == 0 ]] || fail "21b: exit $st: $(tail -3 "$fx/out")"
[[ $(np_claim) == '{"newPaths":true}' ]] || fail "21b: claim $(np_claim)"
grep -q "; new paths only (newPaths)" "$fx/out" || fail "21b: not logged at start"
! grep -q "did not apply newPaths" "$fx/out" || fail "21b: the echo was missed"
[[ $(jq -s 'map(select(.files != null) | .files[].seq) | length' "$MOCK_SITE/accepts.log") == 1 ]] || fail "21b: the file not sent to accept"
reset; touch "$MOCK_SITE/nonewpaths"; claim "2103:proofs/np-3.lean:theorem good : True := trivial"; echo 2103 > "$MOCK_SITE/accept_credit"
lane ACCEPT_LANE_NEW_PATHS=1; st=$?
[[ $st == 0 ]] || fail "21c: exit $st: $(tail -3 "$fx/out")"
grep -q "the site did not apply newPaths (an older site)" "$fx/out" || fail "21c: an older site not logged"
[[ $(jq -s 'map(select(.files != null) | .files[].seq) | length' "$MOCK_SITE/accepts.log") == 1 ]] || fail "21c: the claim did not go on"
for v in 0 ""; do
  reset; claim "2104:proofs/np-4.lean:theorem good : True := trivial"
  lane ACCEPT_LANE_NEW_PATHS="$v"; [[ $(np_claim) == '{"newPaths":null}' ]] || fail "21d: ACCEPT_LANE_NEW_PATHS='$v': $(np_claim)"
done
reset; claim "2105:proofs/np-5.lean:theorem good : True := trivial"
lane ACCEPT_LANE_NEW_PATHS=yes; st=$?
[[ $st == 2 ]] || fail "21e: ACCEPT_LANE_NEW_PATHS=yes: exit $st"
grep -q "config: ACCEPT_LANE_NEW_PATHS" "$fx/out" || fail "21e: not named"
! jq -e 'select(.action == "claim")' "$MOCK_SITE/requests.log" > /dev/null 2>&1 || fail "21e: claimed with a refused config"
no_secrets 21
(( FAILS == f0 )) && ok "21 ACCEPT_LANE_NEW_PATHS: off by default; 1 asks newPaths on every claim; an older site's missing echo logged; other values refused"

# --- 22 ACCEPT_LANE_IDLE_ONLY: hz1's own queue first; the lane takes idle slots only ---------------------------------
# (the mock's capacity: queued_all = limit (120) - room, free_slots 10)
f0=$FAILS
idle_claim() { jq -c 'select(.action == "claim") | {n, newPaths}' "$MOCK_SITE/requests.log" 2> /dev/null; }
reset; echo 3 > "$MOCK_LF/room"; claim "2201:proofs/io-1.lean:theorem io"
lane; st=$?
[[ $st == 0 ]] || fail "22a: exit $st: $(tail -3 "$fx/out")"
[[ -z $(idle_claim) ]] || fail "22a: claimed with a queue: $(idle_claim)"
grep -q "hz1 has a queue, skipping claim (queued 117, free slots 10)" "$fx/out" || fail "22a: the skip not logged: $(tail -3 "$fx/out")"
[[ ! -e $MOCK_LF/posts.log ]] || fail "22a: a batch sent with a queue"
reset; echo 3 > "$MOCK_LF/room"; claim "2202:proofs/io-2.lean:theorem io"
lane ACCEPT_LANE_IDLE_ONLY=0; st=$?
[[ $st == 0 && $(idle_claim) == '{"n":3,"newPaths":null}' ]] || fail "22b: ACCEPT_LANE_IDLE_ONLY=0: $(idle_claim) ($st)"
reset; echo shadow > "$MOCK_SITE/accept_mode"; claim "2203:proofs/io-3.lean:theorem io"
lane ACCEPT_LANE_SHADOW_FILES=20; st=$?
[[ $st == 0 && $(idle_claim) == '{"n":10,"newPaths":null}' ]] || fail "22c: shadow not capped at free_slots: $(idle_claim) ($st)"
reset; echo shadow > "$MOCK_SITE/accept_mode"; claim "2204:proofs/io-4.lean:theorem io"
lane ACCEPT_LANE_SHADOW_FILES=20 ACCEPT_LANE_NEW_PATHS=1; st=$?
[[ $st == 0 && $(idle_claim) == '{"n":10,"newPaths":true}' ]] || fail "22d: with newPaths: $(idle_claim) ($st)"
reset; echo 3 > "$MOCK_LF/room"; claim "2205:proofs/io-5.lean:theorem io"
lane ACCEPT_LANE_NEW_PATHS=1; st=$?
[[ $st == 0 && -z $(idle_claim) ]] || fail "22e: newPaths with a queue: $(idle_claim) ($st)"
reset; claim "2206:proofs/io-6.lean:theorem io"
lane; st=$?
[[ $st == 0 && $(idle_claim) == '{"n":120,"newPaths":null}' ]] || fail "22f: live sized by room, not by free slots: $(idle_claim) ($st)"
no_secrets 22
(( FAILS == f0 )) && ok "22 ACCEPT_LANE_IDLE_ONLY: a queue on hz1 -> no claim (logged); shadow capped at free_slots (newPaths kept); live sized by room; 0: as before"

# --- 23 the pending-recheck obligations (tools/site_batch.sh recheck_pending_mark): held while one is there ----------
f0=$FAILS
# (obligation <ref>: a tag in the lost tags' form, as the GitHub lane pushes it before the send, kill row or lost tag)
obligation() {
  local b t c
  b=$(printf '%s\n' '{"seq":91,"match":false,"detail":"here: rejected: x"}' | git -C "$fx/origin.git" hash-object -w --stdin)
  t=$(printf '100644 blob %s\toma-recheck-outbox.jsonl\n' "$b" | git -C "$fx/origin.git" mktree)
  c=$(git -C "$fx/origin.git" -c user.name=t -c user.email=t@t commit-tree "$t" -m "pending recheck")
  git -C "$fx/origin.git" update-ref "$1" "$c"
}
lane_actions() { jq -r .action "$MOCK_SITE/lane.log" 2> /dev/null | tr '\n' ' '; }
# (a) both writes failed: only the obligation is there -> no claim, no batch, exit 0, logged
reset; rm -f "$fx/status.json"; claim "2301:proofs/rh-1.lean:theorem good : True := trivial"; echo 2301 > "$MOCK_SITE/accept_credit"
obligation refs/tags/oma-recheck-lost/800-1-batch-p91
lane ACCEPT_LANE_STATUS_FILE="$fx/status.json"; st=$?
[[ $st == 0 && -z $(lane_actions) && ! -e $MOCK_LF/posts.log ]] || fail "23a: exit $st, actions [$(lane_actions)]"
grep -q "held, nothing claimed: 1 pending-recheck obligation(s) under refs/tags/oma-recheck-lost/ (refs/tags/oma-recheck-lost/800-1-batch-p91)" "$fx/out" || fail "23a: not logged: $(tail -3 "$fx/out")"
[[ $(jq -r .recheck_held "$fx/status.json" 2> /dev/null) == 1 ]] || fail "23a: status file: $(cat "$fx/status.json" 2> /dev/null)"
# (b) the GitHub lanes got the site to confirm it and deleted the tag: the lane claims and credits again
git -C "$fx/origin.git" update-ref -d refs/tags/oma-recheck-lost/800-1-batch-p91
reset; claim "2302:proofs/rh-2.lean:theorem good : True := trivial"; echo 2302 > "$MOCK_SITE/accept_credit"
lane; st=$?
[[ $st == 0 && $(lane_actions) == "main_state claim accept " ]] || fail "23b: exit $st, actions [$(lane_actions)]: $(tail -3 "$fx/out")"
grep -q "1 of 1 credited" "$fx/out" || fail "23b: not credited: $(tail -3 "$fx/out")"
# (c) the obligations cannot be read: held (fail closed); no git on the PATH: held
reset; claim "2303:proofs/rh-3.lean:theorem good : True := trivial"
lane ACCEPT_LANE_RECHECK_REMOTE="$fx/none.git"; st=$?
[[ $st == 0 && -z $(lane_actions) ]] && grep -q "held, nothing claimed: the pending-recheck obligations could not be listed (git exit" "$fx/out" || fail "23c: unreadable: exit $st, actions [$(lane_actions)]: $(tail -2 "$fx/out")"
mkdir -p "$fx/nogit"; ln -sf "$(command -v python3)" "$fx/nogit/python3"
reset; claim "2304:proofs/rh-4.lean:theorem good : True := trivial"
lane PATH="$fx/nogit"; st=$?
[[ $st == 0 && -z $(lane_actions) ]] && grep -q "held, nothing claimed: git not found" "$fx/out" || fail "23c: no git: exit $st, actions [$(lane_actions)]: $(tail -2 "$fx/out")"
# (d) a tag pushed while the claim is checked: nothing sent to accept, the file given back (delayed), exit 0
reset; claim "2305:proofs/rh-5.lean:theorem good : True := trivial"; echo 2305 > "$MOCK_SITE/accept_credit"; echo 3 > "$MOCK_LF/delay"
( for _ in $(seq 1 100); do [[ -s $MOCK_LF/posts.log ]] && break; sleep 0.05; done; obligation refs/tags/oma-recheck-lost/801-1-0 ) & pusher=$!
lane; st=$?; wait "$pusher"
[[ $st == 0 && $(lane_actions) == "main_state claim report " ]] || fail "23d: exit $st, actions [$(lane_actions)]: $(tail -3 "$fx/out")"
r=$(reports 2305)
[[ $(jq -r .outcome <<< "$r") == defer && $(jq -r .reason <<< "$r") == "accept lane: held: a re-check mismatch is pending (not sent to accept)" ]] && ! at_most "$(jq -r .retryAt <<< "$r")" 300 || fail "23d: 2305: $r"
grep -q "held before the accept: 1 pending-recheck obligation(s)" "$fx/out" || fail "23d: not logged: $(tail -3 "$fx/out")"
git -C "$fx/origin.git" update-ref -d refs/tags/oma-recheck-lost/801-1-0
# (e) the config: credentials in the URL, not https, a prefix that is not a tag's: refused (exit 2, no request)
for v in "ACCEPT_LANE_RECHECK_REMOTE=https://x:tok@github.com/o/r.git" "ACCEPT_LANE_RECHECK_REMOTE=ssh://github.com/o/r.git" "ACCEPT_LANE_RECHECK_REF=refs/heads/main" "ACCEPT_LANE_RECHECK_REF=refs/tags/a b"; do
  reset; lane "$v"; st=$?
  [[ $st == 2 && -z $(lane_actions) ]] && grep -q "config: ${v%%=*} must" "$fx/out" || fail "23e: $v: exit $st: $(grep config "$fx/out" | head -3)"
done
! grep -q "tok" "$fx/out" || fail "23e: the URL's credential logged"
no_secrets 23
(( FAILS == f0 )) && ok "23 the pending-recheck obligations: held (nothing claimed) while one is there, claims again once it is gone; unreadable or no git: held; one pushed mid-claim: nothing sent to accept; bad config refused"

# --- 24 the host's listing file (ACCEPT_LANE_RECHECK_FILE): no git run, same fail-closed meaning -------------------
f0=$FAILS
hf="$fx/hold.json"; now() { date +%s; }
# (a) fresh, ok, no tags, and no git on the PATH (so git is not run): claims and credits
printf '{"checked_at":%s,"ok":true,"tags":[]}' "$(now)" > "$hf"
reset; claim "2401:proofs/rf-1.lean:theorem good : True := trivial"; echo 2401 > "$MOCK_SITE/accept_credit"
lane ACCEPT_LANE_RECHECK_FILE="$hf" PATH="$fx/nogit"; st=$?
[[ $st == 0 && $(lane_actions) == "main_state claim accept " ]] && grep -q "1 of 1 credited" "$fx/out" || fail "24a: exit $st, actions [$(lane_actions)]: $(tail -3 "$fx/out")"
# (b)-(f) held, nothing claimed: a tag listed, stale, from the future, ok false, malformed, missing
held_by() {  # <label> <expected log fragment>
  reset; claim "2402:proofs/rf-2.lean:theorem good : True := trivial"; echo 2402 > "$MOCK_SITE/accept_credit"
  lane ACCEPT_LANE_RECHECK_FILE="$hf"; st=$?
  [[ $st == 0 && -z $(lane_actions) ]] && grep -qF "held, nothing claimed: $2" "$fx/out" || fail "24$1: exit $st, actions [$(lane_actions)]: $(tail -2 "$fx/out")"
}
printf '{"checked_at":%s,"ok":true,"tags":["refs/tags/oma-recheck-lost/900-1-0"]}' "$(now)" > "$hf"
held_by b "1 pending-recheck obligation(s) listed by the host (refs/tags/oma-recheck-lost/900-1-0)"
printf '{"checked_at":%s,"ok":true,"tags":[]}' "$(( $(now) - 200 ))" > "$hf"; held_by c "the pending-recheck listing is stale or from the future"
printf '{"checked_at":%s,"ok":true,"tags":[]}' "$(( $(now) + 600 ))" > "$hf"; held_by c2 "the pending-recheck listing is stale or from the future"
printf '{"checked_at":%s,"ok":false,"tags":[]}' "$(now)" > "$hf"; held_by d "the host could not list the pending-recheck obligations"
printf '{"checked_at":"now","ok":true,"tags":[]}' > "$hf"; held_by e "the pending-recheck listing has no numeric checked_at"
printf 'not json' > "$hf"; held_by e2 "the pending-recheck listing file is not JSON"
printf '{"checked_at":%s,"ok":true}' "$(now)" > "$hf"; held_by e3 "the pending-recheck listing's tags is not a list"
rm -f "$hf"; held_by f "the pending-recheck listing file cannot be read"
# (g) a relative path is refused (exit 2, no request)
reset; lane ACCEPT_LANE_RECHECK_FILE=hold.json; st=$?
[[ $st == 2 && -z $(lane_actions) ]] && grep -q "config: ACCEPT_LANE_RECHECK_FILE must be an absolute path" "$fx/out" || fail "24g: exit $st: $(grep config "$fx/out" | head -2)"
no_secrets 24
(( FAILS == f0 )) && ok "24 the host's listing file: claims when fresh, ok and empty (git not run); held when a tag is listed, stale, from the future, ok false, malformed or missing; a relative path refused"

if (( FAILS )); then echo "accept lane: $FAILS FAILED"; exit 1; fi
echo "accept lane: all cases passed"
