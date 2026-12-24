#!/usr/bin/env bash
# The merger's own check on hz1 (tools/merger_hz1.sh, tools/merger_hz1.py; repository variable MERGER_CHECK) against a
# local origin (git file://: refs/pull/<n>/head and merge) and the mock checking server (tests/mock_leanfast.py: signed
# requests, per-key caps, Ed25519 receipts signed in pure Python, tests/ed25519_ref.py). Nothing here runs pull request
# code: the heads' files are read as bytes from Git and sent to the mock.
#   1 off (MERGER_CHECK unset, "off", or not a mode): no poller, nothing noted, no request, no file; merger_loop.sh calls
#     the hooks only through declare -F guards, each a no-op off
#   2 a mode but no key (LTS_MERGER_KEY empty): skipped, said once (two setups), no request; the merger as with off.
#     No fallback: the site lanes' key is never taken, even when present in the environment
#   3 shadow: check-proof's heads checked on hz1 (one POST, oma_commit = base's main, key lts-merger-1, the key out of
#     the environment), no queue row and no batch/ file; the parity: hz1-accept/check-proof-reject reported (and the
#     reverse), agreements not; once each; the summary (job summary file) lists it
#   4 hz1: one row only for the accept whose receipt verifies against the head's bytes (sha256, git blob), in
#     tools/batch_verdicts.sh's form (canonical identity, order.json = verdict.json + batch, checker remote, env_commit),
#     read by tools/verdict_one.sh's decision as accepted; a fault, a rejection, a forged receipt, a receipt for other
#     bytes, no receipt: no row, never an accept, recorded as unverified (its code) and not sent again; heads not one
#     new file, already decided, or closed: not sent
#   4b the receipt's env_commit: a main newer than base/'s (base/ shallow, not fetched there): fetched and verified, a
#     row; one unknown to main or one before base's: unverified, no row, recorded, not sent again; main read 1000 deep
#     by default; no path found: the log tells "not in the fetched window", "history cut by the fetched window" (too
#     shallow) and "both present, not descendant" apart (ids only)
#   5 batches of at most 20 files (MERGER_HZ1_BATCH=40 clamped; the key capped at 20 open in the mock), oldest first;
#     within /v1/capacity's room (no room, or a 429: nothing sent, exit 4: asked again later, never an error)
#   6 hz1 unreachable (no answer) and a batch hz1 lost (404): no row, no recorded verdict, exit 2 / tried again later
#   7 the land audit stop on main: hz1's accept recorded, no row
#   8 the poller: rows reach the spool, each as its verdict comes (not held for a straggler of its batch); stopped while a
#     batch runs: the batch cancelled (DELETE), no process left
#   9 hz1's slots (hz1 mode): of the heads with the same bytes or the same path only the oldest is sent (5 pull requests,
#     one file's bytes: one sent); a head whose path or bytes hz1 accepted for a pull request still open is not sent
#     again (that one closed: the next oldest is); a path on main and a file importing a merged module main does not
#     hold are not sent (one whose import is on main is; the prerequisite merged: it is); each left to check-proof,
#     counted in the summary, never a file's text in the log; the first missing import named (a module name only); an
#     import oma_stage.lean can never stage (A.B.C, a key no file name maps to): skip.tsv once, never held again
#  10 main's modules indexed by the rule of tools/oma_stage.lean, read from its own text (prefixes, hidden and non-.lean
#     files, direct children only, each non-ASCII-alphanumeric character as _, a shared key left out) on representative
#     file names; the header's import names mapped to the same keys
#  11 hz1/held.tsv rewritten at the start of a pass: its last hour (the hold, if longer), well-formed rows only
#  12 top-up (MERGER_HZ1_TOPUP, on by default): while a pass's first batch runs, the capacity asked at most every
#     MERGER_HZ1_TOPUP_SECONDS (a proxy in front of the mock sets queued_all and free_slots): free_slots > 0 or
#     queued_all < 2 -> a small batch of the next oldest vetted heads (at most 4; order after the first batch's; the
#     same claim, -p2, -p3, ...; receipts verified, rows, tries, results as for the first; a head decided meanwhile left
#     out); queued_all >= 2 and free_slots == 0 -> none; the merger's unanswered files never over 20 (the key's cap);
#     stopped: every batch in flight cancelled (a TERM: by the pass; a KILL: hz1/inflight lists them all, `cancel`,
#     and an earlier version's one-id file still read); MERGER_HZ1_TOPUP=0: one batch a pass, as before
#  13 a repeat-timeout fault from hz1 ("timeout (repeat: ..."): recorded as the code repeat_timeout (never hz1's text);
#     its bytes held for 6 h whatever the pull request (held.tsv, the log, the summary), then sent again
#  14 bytes hz1 rejected (a proof withdrawn from main: the one "new" file of every head branched before whose own file has
#     landed since): sent once, then held 6 h for every such head (rejected_bytes), past MERGER_HZ1_HOLD_SECONDS, never in
#     the way of the path's other bytes, no verdict recorded for the heads held; sent again when a statement the file
#     imports changed on main (other changes: not), after 6 h, and by a new merger (no state): once
# Run: bash tests/test_merger_hz1.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
export MOCK_LF="$fx/lf" MOCK_LF_SECRET=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff
export MOCK_LF_RECEIPT_SEED=9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60
export MOCK_LF_RECEIPT_CBID=1   # (records carry the batch's client_batch_id, as hz1's do: the merger binds by claim)
MERGER_SECRET=a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf
export MOCK_LF_KEYS="{\"lts-merger-1\": \"$MERGER_SECRET\"}"
mkdir -p "$MOCK_LF"
MOCK_PORT_FILE="$fx/lf.port" python3 -I "$here/tests/mock_leanfast.py" 0 & MOCKLF=$!
trap 'kill $MOCKLF 2>/dev/null; rm -rf "$fx"' EXIT
for _ in $(seq 1 100); do [[ -s $fx/lf.port ]] && break; sleep 0.05; done
LPORT=$(cat "$fx/lf.port" 2>/dev/null); [[ $LPORT =~ ^[0-9]+$ ]] || { echo "FAIL: the mock did not start" >&2; exit 1; }
export NO_PROXY=127.0.0.1,localhost no_proxy=127.0.0.1,localhost
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
ok() { echo "ok: $*"; }
export MERGER_HZ1_RECEIPT_KEYS ACCEPT_LANE_ED25519=ref
MERGER_HZ1_RECEIPT_KEYS=$(python3 -I -c '
import base64, hashlib, importlib.util, json, sys
spec = importlib.util.spec_from_file_location("r", sys.argv[1]); r = importlib.util.module_from_spec(spec); spec.loader.exec_module(r)
p = r.public_key(bytes.fromhex(sys.argv[2]))
print(json.dumps({hashlib.sha256(p).hexdigest()[:16]: base64.b64encode(p).decode()}))' "$here/tests/ed25519_ref.py" "$MOCK_LF_RECEIPT_SEED")
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_TERMINAL_PROMPT=0
G() { git -c init.defaultBranch=main -c core.hooksPath=/dev/null "$@"; }

# the origin (one per case, fresh): main with a statement; each pull request a branch from main adding its files
O="$fx/origin.git"; W="$fx/work"
origin() {
  rm -rf "$O" "$W"
  G init -q --bare "$O"; G -C "$O" config uploadpack.allowAnySHA1InWant true; G -C "$O" config uploadpack.allowFilter true
  G init -q "$W"; mkdir -p "$W/statements"
  printf 'theorem a : True := trivial\n' > "$W/statements/a.lean"; printf 'readme\n' > "$W/README.md"
  G -C "$W" add -A; G -C "$W" commit -qm main; G -C "$W" push -q "$O" HEAD:refs/heads/main
  MAIN=$(G -C "$W" rev-parse HEAD)
}
# pr <n> <open:1/0> <path=content>...: refs/pull/<n>/head (and /merge when open); prints the head
pr() {
  local n=$1 open=$2 kv; shift 2
  G -C "$W" checkout -q --detach "$MAIN"
  for kv in "$@"; do mkdir -p "$W/$(dirname "${kv%%=*}")"; printf '%s\n' "${kv#*=}" > "$W/${kv%%=*}"; done
  G -C "$W" add -A; G -C "$W" commit -qm "pr $n"
  G -C "$W" push -q "$O" "HEAD:refs/pull/$n/head"
  (( open )) && G -C "$W" push -q "$O" "HEAD:refs/pull/$n/merge"
  G -C "$W" rev-parse HEAD
}
# a fresh merger directory: base/ = a clone of main with the tools of this checkout
fresh() {  # (the origin too; the pull requests after it)
  R="$fx/root.$1"; rm -rf "$R"; mkdir -p "$R/done"; origin
  G clone -q "$O" "$R/base"; mkdir -p "$R/base/tools"
  cp "$here/tools/merger_hz1.py" "$here/tools/merger_hz1.sh" "$here/tools/accept_lane.py" "$here/tools/leanfast.py" "$R/base/tools/"
  curl -s -o /dev/null -X POST "http://127.0.0.1:$LPORT/mock/reset"; rm -f "$MOCK_LF"/*
}
# the merger's side as merger_loop.sh has it: the functions sourced, setup run in this shell
load() {  # $1 MERGER_CHECK, $2 LTS_MERGER_KEY, [$3 LEANFAST_KEY_ID, $4 LEANFAST_SECRET: the site lanes' key, the fallback]
  unset -f merger_hz1_setup; source "$R/base/tools/merger_hz1.sh"
  ROOT=$R; MERGER_CHECK=$1; LTS_MERGER_KEY=$2; END=$(( $(date -u +%s) + 3600 ))
  MERGER_HZ1_FALLBACK_KEY_ID=${3:-}; MERGER_HZ1_FALLBACK_SECRET=${4:-}
  MERGER_HZ1_URL="http://127.0.0.1:$LPORT"; REPO=o/r; GITHUB_RUN_ID=777
  export REPO GITHUB_RUN_ID MERGER_HZ1_GIT_URL="file://$O" MERGER_HZ1_REFS_MAX_AGE=10
  merger_hz1_setup > "$fx/setup.out"
}
# note <pr> <head> <verdict> <path>: check-proof's verdict for a head, as verdict() notes it after its worker
note() {
  local w="$fx/w.$1"; rm -rf "$w"; mkdir -p "$w/artifact"
  printf '{"verdict":"%s","reason":""}\n' "$3" > "$w/artifact/verdict.json"
  printf '%s\n%s\n\nproof\n\nnew\n' "$3" "$4" > "$w/decision.txt"
  merger_hz1_note_checkproof "$1" "$2" "$w" ""
}
posts() { jq -s 'length' "$MOCK_LF/posts.log" 2>/dev/null || echo 0; }

# --- 1 -----------------------------------------------------------------------------------------------------------------
fresh 1; H1=$(pr 1 1 proofs/a.lean='theorem x : True := trivial')
for v in "" off; do
  load "$v" "$MERGER_SECRET"
  [[ $MERGER_CHECK_MODE == off && $MERGER_HZ1_ON == 0 ]] || fail "1: MERGER_CHECK='$v' is not off ($MERGER_CHECK_MODE/$MERGER_HZ1_ON)"
  merger_hz1_start; [[ -z $HZ1PID ]] || fail "1: a poller started off"
  note 1 "$H1" rejected proofs/a.lean; merger_hz1_summary; merger_hz1_stop
  [[ ! -e $R/hz1 && ! -e $R/merger_hz1_parity.jsonl && ! -s $fx/setup.out ]] || fail "1: files or words off ($v)"
  ( ROOT=$R MERGER_CHECK_MODE=off LEANFAST_URL="http://127.0.0.1:$LPORT" LEANFAST_KEY_ID=lts-merger-1 LEANFAST_SECRET=$MERGER_SECRET \
      python3 -I "$R/base/tools/merger_hz1.py" pass ) > "$fx/out" 2>&1 || fail "1: pass off failed"
done
load bogus "$MERGER_SECRET"
[[ $MERGER_CHECK_MODE == off && $MERGER_HZ1_ON == 0 ]] && grep -q 'not off, shadow or hz1: taken as off' "$fx/setup.out" || fail "1: an unknown value is not off"
[[ ! -e $MOCK_LF/calls.log ]] || fail "1: a request was made off"
# merger_loop.sh: every hook through a declare -F guard (the functions above are no-ops off)
L="$here/tools/merger_loop.sh"
[[ $(grep -c 'merger_hz1' "$L") == 7 ]] || fail "1: merger_loop.sh's hz1 lines changed ($(grep -c merger_hz1 "$L"))"
while IFS= read -r line; do
  [[ $line =~ declare\ -F\ merger_hz1_|merger_hz1\.sh|merger_hz1_setup\;\ fi ]] || fail "1: an unguarded hook: $line"
done < <(grep 'merger_hz1_[a-z_]* ' "$L" | grep -v '^ *#')
ok "1 off: nothing runs, nothing is noted or sent"

# --- 2 -----------------------------------------------------------------------------------------------------------------
fresh 2; H2=$(pr 2 1 proofs/b.lean='theorem y : True := trivial')
load shadow ""; load shadow ""
[[ $MERGER_CHECK_MODE == shadow && $MERGER_HZ1_ON == 0 ]] || fail "2: on without a key"
[[ $(grep -c 'no key (secret LTS_MERGER_KEY empty)' "$R/merger_out.txt") == 1 ]] || fail "2: not said exactly once: $(cat "$R/merger_out.txt")"
merger_hz1_start; note 2 "$H2" rejected proofs/b.lean; merger_hz1_summary
[[ -z $HZ1PID && ! -e $R/hz1/checkproof.tsv && ! -e $MOCK_LF/calls.log ]] || fail "2: work without a key"
load shadow "" test-key ""
[[ $MERGER_HZ1_ON == 0 ]] || fail "2: on with a key id but no secret"
ok "2 empty key: skipped, said once"

fresh 2; H2=$(pr 2 1 proofs/b.lean='theorem y : True := trivial')
load shadow "" test-key "$MOCK_LF_SECRET"
[[ $MERGER_HZ1_ON == 0 && ! -e $R/hz1/key ]] || fail "2: the site lanes' key was taken"
note 2 "$H2" rejected proofs/b.lean
[[ ! -e $MOCK_LF/calls.log ]] || fail "2: a request without LTS_MERGER_KEY"
fresh 2; load shadow "$MERGER_SECRET"$'\n' test-key "$MOCK_LF_SECRET"
[[ $(cat "$R/hz1/key_id") == lts-merger-1 && $(cat "$R/hz1/key") == "$MERGER_SECRET" ]] || fail "2: LTS_MERGER_KEY (as its key file, a newline after) not taken"
fresh 2; load shadow "lts-merger-1:$MERGER_SECRET" test-key "$MOCK_LF_SECRET"
[[ $MERGER_HZ1_ON == 0 && ! -e $R/hz1/key ]] && grep -q 'LTS_MERGER_KEY is not a hex secret' "$fx/setup.out" &&
  ! grep -q "$MERGER_SECRET" "$fx/setup.out" "$R/merger_out.txt" || fail "2: a malformed LTS_MERGER_KEY"
ok "2 LTS_MERGER_KEY only: no fallback to the site lanes' key"

# --- 3 -----------------------------------------------------------------------------------------------------------------
fresh 3
H11=$(pr 11 1 proofs/p11.lean='theorem p11 : True := trivial')
H12=$(pr 12 1 proofs/p12.lean='theorem p12 : True := trivial')
H13=$(pr 13 1 proofs/p13.lean='theorem p13 : True := by rejectme')
H14=$(pr 14 1 proofs/p14.lean='theorem p14 : True := by rejectme')
load shadow "$MERGER_SECRET"
[[ $MERGER_HZ1_ON == 1 && -z ${LTS_MERGER_KEY+x} && $(stat -c %a "$R/hz1/key") == 600 ]] || fail "3: the key is not moved to its file"
[[ $(cat "$R/hz1/key") == "$MERGER_SECRET" ]] || fail "3: the key file"
note 11 "$H11" accepted proofs/p11.lean; note 12 "$H12" rejected proofs/p12.lean
note 13 "$H13" rejected proofs/p13.lean; note 14 "$H14" accepted proofs/p14.lean
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && ! -s $fx/rows && ! -e $R/batch ]] || fail "3: shadow wrote rows (rc $rc): $(cat "$fx/rows" "$fx/err")"
[[ $(posts) == 1 ]] || fail "3: posts $(posts)"
jq -e --arg m "$MAIN" '.oma_commit == $m and (.files | length) == 4 and .try_timeout_s == 1800 and .lease_s == 900 and
  (.client_batch_id | test("^mhz777x0001[0-9a-f]{6}-p1$")) and ([.files[].id] | sort) == ["s11","s12","s13","s14"]' \
  "$MOCK_LF/posts.log" > /dev/null || fail "3: the POST: $(cat "$MOCK_LF/posts.log")"
jq -se 'all(.[]; .key == "lts-merger-1" and .auth)' "$MOCK_LF/calls.log" > /dev/null || fail "3: a call with another key"
! grep -q "$MERGER_SECRET" "$fx/err" "$R/merger_out.txt" "$MOCK_LF/posts.log" || fail "3: the key in a log"
! grep -q 'theorem' "$fx/err" || fail "3: a file's text in the log"
merger_hz1_py report > "$fx/rep" 2>> "$fx/err"
grep -qx "MERGER_SHADOW hz1_accept_checkproof_reject pr=12 head=$H12 path=proofs/p12.lean env=$MAIN" "$fx/rep" || fail "3: pr 12 not reported: $(cat "$fx/rep")"
grep -q "MERGER_SHADOW hz1_reject_checkproof_accept pr=14 " "$fx/rep" || fail "3: pr 14 not reported"
[[ $(wc -l < "$fx/rep") == 2 && $(wc -l < "$R/merger_hz1_parity.jsonl") == 4 ]] || fail "3: report $(cat "$fx/rep")"
merger_hz1_py report > "$fx/rep2"; [[ ! -s $fx/rep2 ]] || fail "3: reported twice"
GITHUB_STEP_SUMMARY="$fx/summary.md" merger_hz1_summary > "$fx/sum.out"
grep -q 'hz1 accepts that check-proof rejected: 1' "$fx/summary.md" && grep -q '#12 `proofs/p12.lean`' "$fx/summary.md" &&
  grep -q 'MERGER_SHADOW summary heads=4 hz1_accept_checkproof_reject=1 hz1_reject_checkproof_accept=1' "$fx/sum.out" ||
  fail "3: summary: $(cat "$fx/summary.md" "$fx/sum.out")"
merger_hz1_py pass > /dev/null 2>&1; [[ $? == 3 && $(posts) == 1 ]] || fail "3: checked again"
ok "3 shadow: decisions untouched, hz1-accept/check-proof-reject reported"

# --- 4 -----------------------------------------------------------------------------------------------------------------
fresh 4
H21=$(pr 21 1 proofs/p21.lean='theorem p21 : True := trivial')
H22=$(pr 22 1 proofs/p22.lean='theorem p22 : True := by flaky')
H23=$(pr 23 1 proofs/p23.lean='theorem p23 : True := by forgereceipt')
H24=$(pr 24 1 proofs/p24.lean='theorem p24 : True := by otherbytesreceipt')
H25=$(pr 25 1 proofs/p25.lean='theorem p25 : True := by rejectme')
H26=$(pr 26 1 proofs/p26.lean='theorem p26 : True := trivial' proofs/p26b.lean='theorem q : True := trivial')
H27=$(pr 27 1 proofs/p27.lean='theorem p27 : True := trivial')
H28=$(pr 28 0 proofs/p28.lean='theorem p28 : True := trivial')
H29=$(pr 29 1 proofs/p29.lean='theorem p29 : True := by noreceipt')
H30=$(pr 30 1 statements/s30.lean='theorem s30 : True := sorry')
touch "$R/done/pr.27.$H27"
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 ]] || fail "4: rc $rc $(cat "$fx/err")"
jq -e '([.files[].id] | sort) == ["s21","s22","s23","s24","s25","s29","s30"]' "$MOCK_LF/posts.log" > /dev/null ||
  fail "4: sent $(jq -c '[.files[].id]' "$MOCK_LF/posts.log")"
[[ $(wc -l < "$fx/rows") == 2 ]] || fail "4: rows: $(cat "$fx/rows")"
row=$(grep -P '^b21-' "$fx/rows"); row30=$(grep -P '^b30-' "$fx/rows")
IFS=$'\t' read -r id sha att url upd conc title mode extra <<< "$row"
[[ $id =~ ^b21-${H21:0:12}-r[1-9][0-9]*$ && $sha == "$H21" && $att == 3 && $url == "https://github.com/o/r/actions/runs/777#pr-21-${H21:0:12}" &&
   $conc == success && $title == "batch #21" && $mode == batch && -z $extra ]] || fail "4: the row: $row"
( REPO=o/r; source "$here/tools/merger_pick.sh"; canonical_batch_identity "$id" "$sha" "$url" "$title" ) || fail "4: not a canonical batch row"
d="$R/batch/$id"
[[ $(cat "$d/pr.txt") == 21 ]] && jq -e --arg m "$MAIN" '. == {verdict:"accepted",reason:"",problem:"p21",kind:null,polarity:null,checker:"remote",env_commit:$m}' "$d/verdict.json" > /dev/null &&
  jq -e --slurpfile v "$d/verdict.json" --arg id "$id" --arg h "$H21" --arg w "$upd" \
    '.batch == {id:$id,pr:21,head:$h,checked_at:$w} and del(.batch) == $v[0]' "$d/order.json" > /dev/null || fail "4: the batch files: $(cat "$d"/*)"
# tools/verdict_one.sh's own decision on these files: accepted, the head's one new file
mkdir -p "$fx/v4/artifact" "$fx/v4/base/data"; cp "$d/verdict.json" "$fx/v4/artifact/"
printf '{"problems":[]}' > "$fx/v4/base/data/catalog.json"; printf '[{"filename":"proofs/p21.lean","status":"added"}]' > "$fx/v4/files.json"
sed -n "/^tick refs; REST_FILES=/,/^PY$/p" "$here/tools/verdict_one.sh" | sed '1d;$d' > "$fx/decide.py"
[[ $(cd "$fx/v4" && python3 -I "$fx/decide.py" | sed -n '1p;2p' | tr '\n' ' ') == "accepted proofs/p21.lean " ]] || fail "4: verdict_one.sh does not read it as accepted"
for p in 22 23 24 25 29; do ! grep -qP "^b$p-" "$fx/rows" || fail "4: a row for #$p"; done
jq -se 'map({(.pr|tostring): [.hz1, .receipt]}) | add == {"21":["accepted","ok"],"22":["fault","none"],"23":["unverified","bad_sig"],
  "24":["unverified","receipt_mismatch"],"25":["rejected","none"],"29":["unverified","unsigned"],"30":["accepted","ok"]}' "$R/hz1/results.jsonl" > /dev/null ||
  fail "4: results $(jq -sc 'map([.pr,.hz1,.receipt])' "$R/hz1/results.jsonl")"
[[ $(ls "$R/batch" | sort | cut -d- -f1 | tr '\n' ' ') == "b21 b30 " ]] || fail "4: batch files: $(ls "$R/batch")"
jq -se 'map(select(.hz1 == "unverified")) | all(.[]; (keys | sort) == ["batch_id","env_commit","head","hz1","mode","oma_commit","path","pr","receipt","sha256","t"])' \
  "$R/hz1/results.jsonl" > /dev/null || fail "4: an unverified line with more than codes"
! grep -qiE 'compiles|theorem' "$R/hz1/results.jsonl" || fail "4: hz1's text in results.jsonl"
grep -q '#23 proofs/p23.lean: accept with a receipt refused here (bad_sig)' "$fx/err" && grep -q '#24 proofs/p24.lean: accept with a receipt refused here (receipt_mismatch)' "$fx/err" &&
  grep -q '#29 proofs/p29.lean: accept with a receipt refused here (unsigned)' "$fx/err" || fail "4: refusals not logged: $(cat "$fx/err")"
grep -qP "^26\t$H26\tnot one new file" "$R/hz1/skip.tsv" || fail "4: #26 not skipped"
[[ -e $R/hz1/receipts/21.$H21.json ]] || fail "4: the receipt is not kept"
# again: nothing sent (the unverified accepts are recorded answers: hz1 would answer the same bytes the same way)
merger_hz1_py pass > "$fx/rows2" 2>/dev/null; rc=$?
[[ $rc == 3 && ! -s $fx/rows2 && $(posts) == 1 ]] || fail "4: second pass: rc $rc, $(posts) POSTs"
GITHUB_STEP_SUMMARY="$fx/summary4.md" merger_hz1_summary > /dev/null
grep -q 'did not verify here (no row): bad_sig 1, receipt_mismatch 1, unsigned 1' "$fx/summary4.md" || fail "4: summary: $(cat "$fx/summary4.md")"
ok "4 hz1: a row only for a verified receipt of the head's bytes"

# --- 4b: the receipt's main must be base's main or after it (hz1 review, 20 Dec, P2-1) -------------------------------
# base/ as a shallow clone (depth 1) of main; main moves on after it (hz1 checks at its newest main at or after oma)
shallow_base() { rm -rf "$R/base"; G clone -q --depth=1 "file://$O" "$R/base"; mkdir -p "$R/base/tools"
  cp "$here/tools/merger_hz1.py" "$here/tools/merger_hz1.sh" "$here/tools/accept_lane.py" "$here/tools/leanfast.py" "$R/base/tools/"; }
main_moves() {  # $1 commits on main after base/'s: prints the newest
  local i; G -C "$W" checkout -q --detach "$(G -C "$W" ls-remote "$O" refs/heads/main | cut -f1)"
  for i in $(seq 1 "$1"); do printf 'm%s\n' "$i" >> "$W/README.md"; G -C "$W" commit -qam "main $i"; done
  G -C "$W" push -q "$O" HEAD:refs/heads/main; G -C "$W" rev-parse HEAD; }
fresh 4b; H40=$(pr 40 1 proofs/p40.lean='theorem p40 : True := trivial'); shallow_base
NEW=$(main_moves 3); printf '%s' "$NEW" > "$MOCK_LF/env"
! G -C "$R/base" cat-file -e "$NEW" 2>/dev/null && [[ $(G -C "$R/base" rev-parse --is-shallow-repository) == true ]] || fail "4b: the setup"
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
row=$(grep -P '^b40-' "$fx/rows"); id=${row%%$'\t'*}
[[ $(wc -l < "$fx/rows") == 1 && -n $row ]] && jq -e --arg n "$NEW" '.checker == "remote" and .env_commit == $n' "$R/batch/$id/verdict.json" > /dev/null &&
  jq -e --arg n "$NEW" --arg m "$MAIN" '.hz1 == "accepted" and .receipt == "ok" and .env_commit == $n and .oma_commit == $m' "$R/hz1/results.jsonl" > /dev/null ||
  fail "4b: a newer main not fetched and verified: $(cat "$fx/err" "$fx/rows")"
! G -C "$R/base" cat-file -e "$NEW" 2>/dev/null && G -C "$R/hz1/env" merge-base --is-ancestor "$MAIN" "$NEW" || fail "4b: base/ changed, or main not read into hz1/env"
fresh 4b; H41=$(pr 41 1 proofs/p41.lean='theorem p41 : True := trivial')
printf 'e%.0s' $(seq 40) > "$MOCK_LF/env"
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
[[ ! -s $fx/rows && ! -e $R/batch ]] && grep -q '#41 proofs/p41.lean: accept with a receipt refused here (env_unknown)' "$fx/err" &&
  jq -e '.hz1 == "unverified" and .receipt == "env_unknown" and .env_commit == ("e" * 40)' "$R/hz1/results.jsonl" > /dev/null ||
  fail "4b: unknown env_commit: $(cat "$fx/err" "$fx/rows")"
grep -q "env_commit eeeeeeeeeeee not placed against oma ${MAIN:0:12}: env not in the fetched window (depth 1000, or not on main)" "$fx/err" ||
  fail "4b: the gap not told: $(cat "$fx/err")"
merger_hz1_py pass > /dev/null 2>&1; rc=$?
[[ $rc == 3 && $(posts) == 1 ]] || fail "4b: env_unknown sent again (rc $rc, $(posts) POSTs)"
fresh 4c; H42=$(pr 42 1 proofs/p42.lean='theorem p42 : True := trivial')
OLD=$MAIN; MAIN=$(main_moves 2); G -C "$R/base" pull -q --ff-only; printf '%s' "$OLD" > "$MOCK_LF/env"
H43=$(pr 43 1 proofs/p43.lean='theorem p43 : True := trivial')
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
[[ ! -s $fx/rows && ! -e $R/batch ]] && grep -q '#43 proofs/p43.lean: accept with a receipt refused here (env_before_base)' "$fx/err" &&
  jq -se --arg o "$OLD" 'map(select(.pr == 43)) | length == 1 and .[0].hz1 == "unverified" and .[0].receipt == "env_before_base" and .[0].env_commit == $o' "$R/hz1/results.jsonl" > /dev/null ||
  fail "4b: older env_commit: $(cat "$fx/err" "$fx/rows")"
# base/ shallow at the newest main, the receipt's main before it and not in base/: read from main, refused
fresh 4c; OLD=$MAIN; MAIN=$(main_moves 2); shallow_base; printf '%s' "$OLD" > "$MOCK_LF/env"
H44=$(pr 44 1 proofs/p44.lean='theorem p44 : True := trivial')
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
[[ ! -s $fx/rows && ! -e $R/batch ]] && jq -e '.hz1 == "unverified" and .receipt == "env_before_base"' "$R/hz1/results.jsonl" > /dev/null ||
  fail "4b: older env_commit, shallow base/: $(cat "$fx/err" "$fx/rows")"
# a main that is not after base's, both read whole: a real non-descendant, said so
fresh 4d; H45=$(pr 45 1 proofs/p45.lean='theorem p45 : True := trivial')
X=$(G -C "$W" commit-tree "$(G -C "$W" rev-parse "$MAIN^{tree}")" -m unrelated); G -C "$W" push -q "$O" "$X:refs/heads/side"
printf '%s' "$X" > "$MOCK_LF/env"
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
[[ ! -s $fx/rows ]] && jq -e '.hz1 == "unverified" and .receipt == "env_unknown"' "$R/hz1/results.jsonl" > /dev/null &&
  grep -q "env_commit ${X:0:12} not placed against oma ${MAIN:0:12}: both present, not descendant$" "$fx/err" ||
  fail "4b: unrelated env_commit: $(cat "$fx/err" "$fx/rows")"
# a newer main past the window (MERGER_HZ1_ENV_DEPTH 10, main 15 ahead of base's): too shallow, said so
fresh 4e; H46=$(pr 46 1 proofs/p46.lean='theorem p46 : True := trivial'); shallow_base
NEW=$(main_moves 15); printf '%s' "$NEW" > "$MOCK_LF/env"
load hz1 "$MERGER_SECRET"
MERGER_HZ1_ENV_DEPTH=10 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
[[ ! -s $fx/rows ]] && jq -e '.hz1 == "unverified" and .receipt == "env_unknown"' "$R/hz1/results.jsonl" > /dev/null &&
  grep -q "env_commit ${NEW:0:12} not placed against oma ${MAIN:0:12}: both present, history cut by the fetched window (too shallow: depth 10)" "$fx/err" ||
  fail "4b: too shallow: $(cat "$fx/err" "$fx/rows")"
! grep -qiE 'theorem|trivial' "$fx/err" || fail "4b: a file's text in the log"
grep -q '"MERGER_HZ1_ENV_DEPTH", 1000, 10, 5000' "$here/tools/merger_hz1.py" || fail "4b: the depth's default is not 1000"
rm -f "$MOCK_LF/env"
ok "4b a receipt from a newer main: fetched and verified; from a main before base's, or unknown: unverified, recorded, not sent again"

# --- 5 -----------------------------------------------------------------------------------------------------------------
fresh 5
declare -A HB=() HD=()
for n in $(seq 31 55); do HB[$n]=$(pr "$n" 1 "proofs/q$n.lean=theorem q$n : True := trivial"); done
echo '{"lts-merger-1": [20, 150]}' > "$MOCK_LF/keycaps"
load hz1 "$MERGER_SECRET"
MERGER_HZ1_BATCH=40 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
jq -se '.[0].files | length == 20 and ([.[].id] == [range(31;51) | "s\(.)"])' "$MOCK_LF/posts.log" > /dev/null || fail "5: first batch $(jq -sc '.[0].files|map(.id)' "$MOCK_LF/posts.log")"
[[ $(wc -l < "$fx/rows") == 20 && ! -e $MOCK_LF/refused.log ]] || fail "5: rows $(wc -l < "$fx/rows"), refused: $(cat "$MOCK_LF/refused.log" 2>/dev/null)"
[[ $(cut -f7 "$fx/rows" | tr '\n' ' ') == "$(for n in $(seq 31 50); do printf 'batch #%s ' "$n"; done)" ]] || fail "5: not oldest first"
# hz1's room (the shared queue cap, LTS_MAX_QUEUED_ALL 60; the key's own): none -> nothing sent, exit 4 (asked again
# later, never an error); some -> the batch fits it; a 429 all the same -> exit 4, no row, nothing counted against the PR
printf '0\n' > "$MOCK_LF/rooms"
MERGER_HZ1_BATCH=40 merger_hz1_py pass > "$fx/rows" 2>/dev/null; rc=$?
[[ $rc == 4 && ! -s $fx/rows && $(posts) == 1 ]] || fail "5: no room: rc $rc posts $(posts)"
printf '3\n' > "$MOCK_LF/rooms"
MERGER_HZ1_BATCH=40 merger_hz1_py pass > "$fx/rows" 2>/dev/null; rc=$?
jq -se '.[1].files | length == 3 and ([.[].id] == ["s51","s52","s53"])' "$MOCK_LF/posts.log" > /dev/null &&
  [[ $rc == 0 && $(wc -l < "$fx/rows") == 3 ]] || fail "5: room 3: rc $rc $(jq -sc '.[1].files|map(.id)' "$MOCK_LF/posts.log")"
echo 1 > "$MOCK_LF/full"
MERGER_HZ1_BATCH=40 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 4 && ! -s $fx/rows ]] && grep -q 'HTTP 429' "$fx/err" || fail "5: a 429: rc $rc $(cat "$fx/err")"
MERGER_HZ1_BATCH=40 merger_hz1_py pass > "$fx/rows" 2>/dev/null
jq -se '.[-1].files | length == 2 and ([.[].id] == ["s54","s55"])' "$MOCK_LF/posts.log" > /dev/null && [[ $(wc -l < "$fx/rows") == 2 ]] || fail "5: after the 429"
grep -q 'MERGER_HZ1_BATCH:-20' "$here/tools/merger_hz1.sh" && grep -q '^BATCH_CAP = 20 ' "$here/tools/merger_hz1.py" || fail "5: the default is not 20"
ok "5 batches of at most 20, oldest first, within hz1's room (none: wait, never an error)"

# --- 6 -----------------------------------------------------------------------------------------------------------------
fresh 6; H61=$(pr 61 1 proofs/p61.lean='theorem p61 : True := trivial')
load hz1 "$MERGER_SECRET"; MERGER_HZ1_URL=http://127.0.0.1:9
t0=$SECONDS; merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 2 && ! -s $fx/rows && ! -e $R/hz1/results.jsonl && ! -e $R/batch ]] || fail "6: unreachable: rc $rc $(cat "$fx/rows")"
grep -q 'the checking server took no batch (HTTP 0)' "$fx/err" || fail "6: not logged"
(( SECONDS - t0 < 60 )) || fail "6: unreachable took $(( SECONDS - t0 )) s"
MERGER_HZ1_URL="http://127.0.0.1:$LPORT"; touch "$MOCK_LF/gone"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && ! -s $fx/rows && ! -e $R/hz1/results.jsonl && $(grep -c "^61	$H61" "$R/hz1/tries.tsv") == 1 ]] || fail "6: lost batch: rc $rc"
grep -q '"method": "DELETE"' "$MOCK_LF/calls.log" || fail "6: the lost batch not cancelled"
rm -f "$MOCK_LF/gone"; merger_hz1_py pass > "$fx/rows" 2>/dev/null
[[ $(wc -l < "$fx/rows") == 1 ]] || fail "6: not asked again after hz1 came back"
ok "6 unreachable or lost: no row, asked again later"

# --- 7 -----------------------------------------------------------------------------------------------------------------
fresh 7; H71=$(pr 71 1 proofs/p71.lean='theorem p71 : True := trivial')
mkdir -p "$R/base/.github"; touch "$R/base/.github/land-audit-stop"
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
[[ ! -s $fx/rows && ! -e $R/batch ]] && jq -e '.hz1 == "accepted"' "$R/hz1/results.jsonl" > /dev/null || fail "7: a row under the land audit stop"
ok "7 the land audit stop: recorded, no row"

# --- 8 -----------------------------------------------------------------------------------------------------------------
fresh 8; H81=$(pr 81 1 proofs/p81.lean='theorem p81 : True := trivial')
load hz1 "$MERGER_SECRET"; SPOOL="$fx/spool8"; mkdir -p "$SPOOL"
spool() { cat >> "$SPOOL/rows"; }
MERGER_HZ1_IDLE=1 merger_hz1_start
for _ in $(seq 1 100); do [[ -s $SPOOL/rows ]] && break; sleep 0.2; done
[[ $(cut -f7 "$SPOOL/rows" 2>/dev/null) == "batch #81" ]] || fail "8: no row spooled"
echo 60 > "$MOCK_LF/delay"
H82=$(pr 82 1 proofs/p82.lean='theorem p82 : True := by straggler'); H83=$(pr 83 1 proofs/p83.lean='theorem p83 : True := trivial')
for _ in $(seq 1 150); do grep -q 'batch #83' "$SPOOL/rows" && break; sleep 0.2; done
# (the accept of #83 is spooled while #82 still runs: a row is not held for the rest of its batch)
grep -q 'batch #83' "$SPOOL/rows" && [[ -s $R/hz1/inflight ]] || fail "8: #83's row not spooled while its batch runs"
merger_hz1_stop
grep -q '"method": "DELETE"' "$MOCK_LF/calls.log" || fail "8: the batch in flight not cancelled at the stop"
! pgrep -f "$R/base/tools/merger_hz1.py" > /dev/null || fail "8: a pass still runs"
[[ -z $HZ1PID && ! -e $R/hz1/inflight ]] || fail "8: stop"
ok "8 the poller: rows spooled; stopped, its batch cancelled"

# --- 9 -----------------------------------------------------------------------------------------------------------------
fresh 9
S9='theorem s9 : True := sorry'
for n in 90 91 92 93 94; do HD[$n]=$(pr "$n" 1 "statements/s9.lean=$S9"); done   # (5 pull requests, the same bytes)
H95=$(pr 95 1 statements/s95.lean='theorem s95 : True := sorry')
H96=$(pr 96 1 statements/s95.lean='theorem s95b : True := sorry')   # (the same path, other bytes)
H97=$(pr 97 1 statements/a.lean='theorem a2 : True := trivial')     # (a path on main: statements/a.lean)
H99=$(pr 99 1 proofs/p99.lean=$'import OMAStatements.S_missing\n\ntheorem OMA.solution : True := trivial')
H100=$(pr 100 1 proofs/p100.lean=$'-- import OMAStatements.S_missing\n/- import OMAReductions.R_none -/\nimport OMAStatements.«S_a»\nimport Mathlib\n\ntheorem OMA.solution : True := trivial')
H101=$(pr 101 1 proofs/p101.lean=$'import Mathlib\nimport OMAReductions.R_missing_R1\n\ntheorem OMA.solution : True := trivial')
H102=$(pr 102 1 proofs/p102.lean=$'import OMAStatements.S_a.sub\n\ntheorem OMA.solution : True := trivial')   # (never stageable)
H103=$(pr 103 1 proofs/p103.lean=$'import OMAStatements.«S_a-b»\n\ntheorem OMA.solution : True := trivial')   # (no file maps to it)
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 1 ]] && jq -e '([.files[].id] | sort) == ["s100","s90","s95"]' "$MOCK_LF/posts.log" > /dev/null ||
  fail "9: sent $(jq -c '[.files[].id]' "$MOCK_LF/posts.log" 2>/dev/null) (rc $rc) $(cat "$fx/err")"
[[ $(wc -l < "$fx/rows") == 3 ]] || fail "9: rows $(cat "$fx/rows")"
[[ $(awk -F'\t' '{print $2 ":" $4}' "$R/hz1/held.tsv" | sort -n | tr '\n' ' ') == "91:duplicate 92:duplicate 93:duplicate 94:duplicate 96:duplicate 99:prerequisite 101:prerequisite " ]] ||
  fail "9: held $(cat "$R/hz1/held.tsv" 2>/dev/null)"
grep -qP "^97\t$H97\tpath on main$" "$R/hz1/skip.tsv" || fail "9: #97 (path on main) $(cat "$R/hz1/skip.tsv" 2>/dev/null)"
grep -q 'held back, left to check-proof: duplicate 5, prerequisite 2 (first missing import: OMAStatements.S_missing)$' "$fx/err" || fail "9: not logged: $(cat "$fx/err")"
grep -qP "^102\t$H102\timport not stageable$" "$R/hz1/skip.tsv" && grep -qP "^103\t$H103\timport not stageable$" "$R/hz1/skip.tsv" ||
  fail "9: not stageable: $(cat "$R/hz1/skip.tsv")"
! grep -qE 'theorem|sorry' "$fx/err" "$R/hz1/held.tsv" || fail "9: a file's text in the log"
# across passes (no hold: looked at at once): #90 and #95 accepted, still open: their bytes and paths are not sent again
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 3 && $(posts) == 1 && ! -s $fx/rows ]] || fail "9: sent again (rc $rc, $(posts) POSTs) $(cat "$fx/err")"
# within the hold (default 900 s): not even looked at
merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 3 && $(posts) == 1 ]] && ! grep -q 'held back' "$fx/err" || fail "9: the held heads looked at again within the hold"
# #90 closed (no merge ref): the next oldest of its bytes is sent, the others still held
G -C "$O" update-ref -d refs/pull/90/merge; rm -f "$R/hz1/refs.txt"
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 2 ]] && jq -se '.[1].files | map(.id) == ["s91"]' "$MOCK_LF/posts.log" > /dev/null ||
  fail "9: after #90 closed: $(jq -sc '.[1].files | map(.id)' "$MOCK_LF/posts.log" 2>/dev/null) (rc $rc)"
# the prerequisite merged on main (base/ = main): #99 sent; #101's still missing
G -C "$W" checkout -q --detach "$MAIN"; printf 'theorem m : True := sorry\n' > "$W/statements/missing.lean"
G -C "$W" add -A; G -C "$W" commit -qm missing; G -C "$W" push -q "$O" HEAD:refs/heads/main; G -C "$R/base" pull -q --ff-only
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 3 ]] && jq -se '.[2].files | map(.id) == ["s99"]' "$MOCK_LF/posts.log" > /dev/null ||
  fail "9: after the prerequisite merged: $(jq -sc '.[2].files | map(.id)' "$MOCK_LF/posts.log" 2>/dev/null) (rc $rc) $(cat "$fx/err")"
grep -q '(first missing import: OMAReductions.R_missing_R1)$' "$fx/err" || fail "9: the missing import: $(cat "$fx/err")"
[[ $(grep -c 'import not stageable' "$R/hz1/skip.tsv") == 2 ]] && ! grep -qP '^\d+\t10[23]\t' "$R/hz1/held.tsv" ||
  fail "9: a head not stageable looked at again: $(cat "$R/hz1/skip.tsv")"
GITHUB_STEP_SUMMARY="$fx/summary9.md" merger_hz1_summary > /dev/null
grep -q 'hz1 slots saved, heads left to check-proof: duplicate 5, prerequisite not on main 2, repeat timeout 0 (held in the last hour), path on main 1, import not stageable 2' "$fx/summary9.md" ||
  fail "9: summary: $(cat "$fx/summary9.md")"
ok "9 hz1's slots: duplicates (oldest only, across passes too), paths on main, prerequisites not on main: left to check-proof"

# --- 10: the prerequisite index against tools/oma_stage.lean's own rule ---------------------------------------------------
fresh 10
mkdir -p "$fx/m10/statements/sub" "$fx/m10/reductions"
for f in foo-bar a.b "x'y" $'\xc3\xa9t\xc3\xa9' 'with space' 9lives .hidden dup-a dup_a S_ sub/deep; do printf 'x\n' > "$fx/m10/statements/$f.lean"; done
mkdir -p "$fx/m10/statements/dir.lean"; printf 'x\n' > "$fx/m10/statements/dir.lean/inner.lean"; printf 'x\n' > "$fx/m10/statements/README.md"
for f in r-1 'R+2' 'Mixed.Case_3'; do printf 'x\n' > "$fx/m10/reductions/$f.lean"; done
G init -q "$fx/m10"; G -C "$fx/m10" add -A; G -C "$fx/m10" commit -qm fixture
ROOT="$fx/r10" python3 -I - "$here/tools/oma_stage.lean" "$R/base/tools/merger_hz1.py" "$fx/m10" > "$fx/out10" 2>&1 <<'PY' || fail "10: $(cat "$fx/out10")"
import importlib.util, os, re, subprocess, sys
lean = open(sys.argv[1], encoding="utf-8").read()
# oma_stage.lean's rule, from its own text: a change there fails here until merger_hz1.py follows it
need = [r'#\["ls-tree", "-z", "--name-only", "HEAD", "--", directory \+\+ "/"\]',
        r'if name\.startsWith "\." \|\| !name\.endsWith "\.lean" then\s+continue',
        r'let stem := \(name\.dropEnd 5\)\.toString',
        r"let key := modulePrefix \+\+ stem\.map \(fun c => if c\.isAlphanum then c else '_'\)",
        r'index := index\.insert key \(if index\.contains key then none else some \(FilePath\.mk path\)\)',
        r'let some \(some source\) := index\[key\]\?']
for n in need:
    assert re.search(n, lean), "oma_stage.lean's rule changed: " + n
libs = dict((m[0], (m[1], m[2])) for m in re.findall(
    r'\| \.str \(\.str \.anonymous "(\w+)"\) module => some \("\1", "(\w+)", "(\w+)", module\)', lean))
spec = importlib.util.spec_from_file_location("m", sys.argv[2]); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
assert libs == m.OMA_LIBS, (libs, m.OMA_LIBS)
# the same rule written out from Lean's definitions (Char.isAlphanum: ASCII letters and digits only), applied to the
# fixture's ls-tree as oma_stage.lean lists it (the directory's own entries, not recursive)
alnum = lambda c: "A" <= c <= "Z" or "a" <= c <= "z" or "0" <= c <= "9"
want = {}
for lib, (directory, prefix) in libs.items():
    ls = subprocess.run(["git", "-C", sys.argv[3], "ls-tree", "-z", "--name-only", "HEAD", "--", directory + "/"],
                        capture_output=True, check=True).stdout.decode().split("\0")
    index = {}
    for path in ls:
        name = path.rsplit("/", 1)[-1]
        if not path or name.startswith(".") or not name.endswith(".lean"):
            continue
        key = prefix + "".join(c if alnum(c) else "_" for c in name[:-5])
        index[key] = None if key in index else path
    want[lib] = {k for k, v in index.items() if v is not None}
cfg = m.Cfg(); cfg.base = sys.argv[3]
got = m.main_modules(cfg, "HEAD")
assert got == want, (got, want)
assert want["OMAStatements"] == {"S_foo_bar", "S_a_b", "S_x_y", "S__t_", "S_with_space", "S_9lives", "S_S_", "S_dir"}, want
assert want["OMAReductions"] == {"R_r_1", "R_R_2", "R_Mixed_Case_3"}, want
# the header's names: Lean's Name components (\u00ab\u00bb quoted), the key as staged; a name never staged: None
imp = m.oma_imports("import OMAStatements.S_foo_bar\nimport OMAStatements.\u00abS_a_b\u00bb\nimport OMAReductions.R_R_2\n"
                    "import OMAStatements.S_a.sub\nimport OMAStatements.\u00abS_foo-bar\u00bb\nimport OMAReductions.S_x_y\n"
                    "import OMAStatements\nimport Mathlib\n")
assert imp == [("OMAStatements", "S_foo_bar"), ("OMAStatements", "S_a_b"), ("OMAReductions", "R_R_2"),
               ("OMAStatements", None), ("OMAStatements", None), ("OMAReductions", None), ("OMAStatements", None)], imp
assert all(k in got[lib] for lib, k in imp[:3])
assert "S_dup_a" not in got["OMAStatements"]   # (two files, one key: oma_stage.lean has no unique source)
print("ok")
PY
[[ $(cat "$fx/out10") == ok ]] && ok "10 the prerequisite index follows tools/oma_stage.lean's rule (read from its text) on representative names"

# --- 11: held.tsv pruned ---------------------------------------------------------------------------------------------
fresh 11; load hz1 "$MERGER_SECRET"; mkdir -p "$R/hz1"; now=$(date -u +%s); hx=$(printf 'a%.0s' $(seq 40))
printf '%s\t7\t%s\tduplicate\tproofs/old.lean\n%s\t8\t%s\tprerequisite\tproofs/mid.lean\n%s\t9\t%s\tduplicate\tproofs/new.lean\njunk\n%s\t9\t%s\ttheorem x\tproofs/new.lean\n%s\t9\tzz\tduplicate\tproofs/new.lean\n' \
  $((now - 7300)) "$hx" $((now - 5000)) "$hx" $((now - 60)) "$hx" $((now - 60)) "$hx" $((now - 60)) > "$R/hz1/held.tsv"
merger_hz1_py pass > /dev/null 2>&1; rc=$?
[[ $rc == 3 && $(cut -f2 "$R/hz1/held.tsv" | tr '\n' ' ') == "9 " ]] && ! ls -a "$R/hz1" | grep -q '^\.tmp' ||
  fail "11: held.tsv not pruned to the hour (rc $rc): $(cat "$R/hz1/held.tsv")"
printf '%s\t8\t%s\tprerequisite\tproofs/mid.lean\n' $((now - 5000)) "$hx" >> "$R/hz1/held.tsv"
MERGER_HZ1_HOLD_SECONDS=7200 merger_hz1_py pass > /dev/null 2>&1
[[ $(cut -f2 "$R/hz1/held.tsv" | tr '\n' ' ') == "9 8 " ]] || fail "11: a hold longer than the hour cut short: $(cat "$R/hz1/held.tsv")"
ok "11 held.tsv: its last hour (or the hold), well-formed rows only, rewritten at a pass's start"

# --- 12: top-up ------------------------------------------------------------------------------------------------------
# a proxy in front of the mock: every request passed through as is (signed, so it must not change); GET /v1/capacity's
# answer merged with $MOCK_LF/capover (JSON) when it exists: the mock's own free_slots is always 10
cat > "$fx/capproxy.py" <<'PY'
import http.client, json, os, sys, urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
UP, D = int(sys.argv[1]), os.environ["MOCK_LF"]
class P(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass
    def go(self):
        n = int(self.headers.get("Content-Length") or 0)
        body = self.rfile.read(n) if n else None
        hd = {k: v for k, v in self.headers.items() if k.lower() not in ("host", "connection", "content-length")}
        c = http.client.HTTPConnection("127.0.0.1", UP, timeout=120)
        c.request(self.command, self.path, body=body, headers=hd)
        r = c.getresponse(); out = r.read(); st = r.status
        if self.command == "GET" and urllib.parse.urlparse(self.path).path == "/v1/capacity" and st == 200:
            try:
                over = json.load(open(os.path.join(D, "capover")))
                out = json.dumps(dict(json.loads(out), **over)).encode()
            except FileNotFoundError:
                pass
        self.send_response(st)
        for k in ("Retry-After", "Content-Type"):
            if r.getheader(k):
                self.send_header(k, r.getheader(k))
        self.send_header("Content-Length", str(len(out)))
        self.end_headers()
        try:
            self.wfile.write(out)
        except (BrokenPipeError, ConnectionResetError):   # (a pass killed mid-request)
            pass
    do_GET = do_POST = do_DELETE = go
srv = ThreadingHTTPServer(("127.0.0.1", 0), P)
open(sys.argv[2] + ".tmp", "w").write(str(srv.server_address[1])); os.replace(sys.argv[2] + ".tmp", sys.argv[2])
srv.serve_forever()
PY
python3 -I "$fx/capproxy.py" "$LPORT" "$fx/px.port" & CAPPX=$!
trap 'kill $MOCKLF $CAPPX 2>/dev/null; rm -rf "$fx"' EXIT
for _ in $(seq 1 100); do [[ -s $fx/px.port ]] && break; sleep 0.05; done
PPORT=$(cat "$fx/px.port" 2>/dev/null); [[ $PPORT =~ ^[0-9]+$ ]] || fail "12: the proxy did not start"
ids() { jq -sc --argjson i "$1" '.[$i].files | map(.id)' "$MOCK_LF/posts.log" 2>/dev/null; }
orders() { jq -sc --argjson i "$1" '.[$i].files | map(.order)' "$MOCK_LF/posts.log" 2>/dev/null; }
seqids() { local n o=""; for n in $(seq "$1" "$2"); do o+="\"s$n\","; done; printf '[%s]' "${o%,}"; }
caps() { jq -s 'map(select(.path | startswith("/v1/capacity"))) | length' "$MOCK_LF/calls.log"; }
deleted() { jq -sr 'map(select(.method == "DELETE") | .path | split("?")[0] | split("/")[-1]) | sort | join(" ")' "$MOCK_LF/calls.log"; }
# topup_case <case> <first pr> <last pr> <stragglers: the first n> <capover JSON> [<rooms>]: the origin, the merger
# pointed at the proxy (no key caps in the mock: its count of a key's open jobs spans cases, an earlier case's straggler
# would take this one's room; the 20 open are checked from the merger's own counts, 12d)
topup_case() {
  local n c
  fresh "$1"
  for n in $(seq "$2" "$3"); do c=trivial; (( n < $2 + $4 )) && c='by straggler'; pr "$n" 1 "proofs/t$n.lean=theorem t$n : True := $c" > /dev/null; done
  printf '%s' "$5" > "$MOCK_LF/capover"
  [[ -z ${6:-} ]] || printf '%s\n' "$6" > "$MOCK_LF/rooms"
  load hz1 "$MERGER_SECRET"; MERGER_HZ1_URL="http://127.0.0.1:$PPORT"
}
# 12a free_slots > 0 (queued_all 5): 26 heads, the first batch 20 (one straggler, 8 s), top-ups of 4 then 2 from the
# 6 vetted heads left, oldest first, each followed: every file answered, its receipt verified, a row, a try
topup_case 12a 120 145 1 '{"free_slots": 3, "queued_all": 5}'; echo 8 > "$MOCK_LF/delay"
MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
cb=$(jq -sr '.[0].client_batch_id' "$MOCK_LF/posts.log"); cb=${cb%-p1}
[[ $rc == 0 && $(posts) == 3 && $(ids 0) == "$(seqids 120 139)" && $(ids 1) == "$(seqids 140 143)" && $(ids 2) == "$(seqids 144 145)" ]] ||
  fail "12a: rc $rc, posts $(posts): $(ids 0) $(ids 1) $(ids 2) $(cat "$fx/err")"
[[ $(orders 1) == "[20,21,22,23]" && $(orders 2) == "[24,25]" ]] && jq -se --arg c "$cb" '[.[].client_batch_id] == [$c+"-p1", $c+"-p2", $c+"-p3"]' "$MOCK_LF/posts.log" > /dev/null &&
  jq -se --arg m "$MAIN" 'all(.[]; .oma_commit == $m)' "$MOCK_LF/posts.log" > /dev/null || fail "12a: orders, claim or main: $(jq -sc 'map([.client_batch_id, (.files|map(.order))])' "$MOCK_LF/posts.log")"
[[ $(wc -l < "$fx/rows") == 26 && $(wc -l < "$R/hz1/tries.tsv") == 26 && ! -e $R/hz1/inflight ]] ||
  fail "12a: rows $(wc -l < "$fx/rows"), tries $(wc -l < "$R/hz1/tries.tsv" 2>/dev/null)"
jq -se 'length == 26 and all(.[]; .hz1 == "accepted" and .receipt == "ok") and (map(.batch_id) | unique | length) == 3' "$R/hz1/results.jsonl" > /dev/null ||
  fail "12a: results $(jq -sc 'map([.pr, .hz1, .receipt, .batch_id])' "$R/hz1/results.jsonl" 2>/dev/null)"
[[ $(grep -c 'top-up: batch ' "$fx/err") == 2 ]] && grep -q 'and 2 top-up batches (6 files): accepted 26; 26 rows$' "$fx/err" &&
  ! grep -qE 'theorem|trivial' "$fx/err" || fail "12a: the log: $(cat "$fx/err")"
ok "12a top-up: free_slots > 0 -> the next oldest vetted heads sent in small batches, each verified as the first"
# 12b queued_all < 2 with no free slot: a top-up (the first batch one file: the room 1)
topup_case 12b 150 152 1 '{"free_slots": 0, "queued_all": 1}' 1; echo 6 > "$MOCK_LF/delay"
MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 2 && $(ids 0) == '["s150"]' && $(ids 1) == '["s151","s152"]' && $(wc -l < "$fx/rows") == 3 ]] ||
  fail "12b: rc $rc, posts $(posts): $(ids 0) $(ids 1) $(cat "$fx/err")"
# a spare head decided meanwhile (check-proof's done marker, made at the first POST): not in the top-up
topup_case 12b 150 152 1 '{"free_slots": 0, "queued_all": 1}' 1; echo 6 > "$MOCK_LF/delay"
printf 'touch %q' "$R/done/pr.151.$(G -C "$O" rev-parse refs/pull/151/head)" > "$MOCK_LF/onpost"
MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 2 && $(ids 1) == '["s152"]' && $(wc -l < "$fx/rows") == 2 ]] || fail "12b: a decided head in a top-up: $(ids 1) $(cat "$fx/err")"
ok "12b top-up: queued_all < 2 -> sent (a head decided meanwhile left out)"
# 12c queued_all >= 2 and free_slots == 0: the site lanes keep first claim, no top-up; the capacity not asked more
# often than every MERGER_HZ1_TOPUP_SECONDS
topup_case 12c 150 152 1 '{"free_slots": 0, "queued_all": 2}' 1; echo 7 > "$MOCK_LF/delay"
MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
nc=$(caps)
[[ $rc == 0 && $(posts) == 1 && $(wc -l < "$fx/rows") == 1 && $(wc -l < "$R/hz1/tries.tsv") == 1 ]] && (( nc >= 2 && nc <= 5 )) &&
  ! grep -q 'top-up' "$fx/err" || fail "12c: rc $rc, posts $(posts), capacity asked $nc times: $(cat "$fx/err")"
topup_case 12c 150 152 1 '{"free_slots": 0, "queued_all": 9}' 1; echo 4 > "$MOCK_LF/delay"
MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > /dev/null 2>&1
[[ $(posts) == 1 ]] || fail "12c: a top-up with queued_all 9 and no free slot"
ok "12c top-up: queued_all >= 2 and free_slots == 0 -> none (lanes first), the capacity asked sparingly"
# 12d the key's 20 open: 17 stragglers in the first batch -> top-ups of 3 at most (17 + 3 = 20); every top-up's files
# and the merger's unanswered ones before it within 20 (its log: counts only)
topup_case 12d 160 199 17 '{"free_slots": 3, "queued_all": 0}'; echo 9 > "$MOCK_LF/delay"
MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) -ge 3 && $(ids 0) == "$(seqids 160 179)" ]] &&
  jq -se '.[1:] | all(.[]; (.files | length) <= 3)' "$MOCK_LF/posts.log" > /dev/null &&
  [[ $(wc -l < "$fx/rows") == $(jq -s 'map(.files | length) | add' "$MOCK_LF/posts.log") ]] ||
  fail "12d: rc $rc, posts $(jq -sc 'map(.files | length)' "$MOCK_LF/posts.log")"
grep -oP 'top-up: batch \S+ \(\S+\): \K[0-9]+ files \(open before [0-9]+' "$fx/err" | sed -E 's/ files \(open before / /' > "$fx/opens"
[[ $(wc -l < "$fx/opens") == $(( $(posts) - 1 )) ]] || fail "12d: top-ups not logged: $(cat "$fx/err")"
while read -r n o; do (( n + o <= 20 && o >= 17 )) || fail "12d: a top-up of $n with $o open"; done < "$fx/opens"
ok "12d top-up: the merger's unanswered files never over the key's 20"
# 12e stopped while a batch and its top-up run: a TERM cancels both; a KILL leaves hz1/inflight naming both, and
# `cancel` (the next pass's start does the same) cancels both; an earlier version's one-id file still read
for how in TERM KILL; do
  topup_case "12e$how" 210 211 2 '{"free_slots": 3, "queued_all": 0}' 1; echo 30 > "$MOCK_LF/delay"
  ( MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err" ) & bg=$!
  for _ in $(seq 1 100); do [[ $(posts) == 2 ]] && break; sleep 0.2; done
  [[ $(posts) == 2 ]] || fail "12e: no top-up sent ($how): $(cat "$fx/err")"
  sleep 0.5; inf=(); mapfile -t inf < "$R/hz1/inflight" 2>/dev/null
  [[ ${#inf[@]} == 2 && ${inf[0]} != "${inf[1]}" ]] || fail "12e: hz1/inflight does not name both batches ($how): ${inf[*]:-}"
  pkill "-$how" -f "$R/base/tools/merger_hz1.py pass"; wait "$bg" 2>/dev/null
  if [[ $how == KILL ]]; then
    [[ -s $R/hz1/inflight && -z $(deleted) ]] || fail "12e: hz1/inflight gone, or a batch cancelled, after a KILL"
    merger_hz1_py cancel 2>> "$fx/err"
  fi
  want=$(printf '%s\n' "${inf[@]:-}" | sort | tr '\n' ' '); want=${want% }
  [[ -n ${inf[0]:-} && $(deleted) == "$want" && ! -e $R/hz1/inflight && ! -s $fx/rows ]] || fail "12e: cancelled '$(deleted)', in flight '$want' ($how)"
done
printf 'b_oldform' > "$R/hz1/inflight"; merger_hz1_py cancel 2> /dev/null
[[ " $(deleted) " == *" b_oldform "* && ! -e $R/hz1/inflight ]] || fail "12e: an earlier version's inflight: $(deleted)"
ok "12e stopped: every batch in flight cancelled (TERM by the pass; KILL by cancel from hz1/inflight)"
# 12f MERGER_HZ1_TOPUP=0: as before, one batch a pass, the capacity asked once
topup_case 12f 120 145 1 '{"free_slots": 3, "queued_all": 0}'; echo 5 > "$MOCK_LF/delay"
MERGER_HZ1_TOPUP=0 MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 1 && $(ids 0) == "$(seqids 120 139)" && $(caps) == 1 && $(wc -l < "$fx/rows") == 20 && $(wc -l < "$R/hz1/tries.tsv") == 20 ]] &&
  ! grep -q 'top-up' "$fx/err" || fail "12f: rc $rc, posts $(posts), capacity $(caps): $(cat "$fx/err")"
ok "12f MERGER_HZ1_TOPUP=0: one batch a pass, as before"

# --- 13: a repeat-timeout fault holds its bytes for 6 h, whatever the pull request -----------------------------------
fresh 13
H300=$(pr 300 1 proofs/r.lean='theorem r : True := repeatslow')
H301=$(pr 301 1 proofs/r2.lean='theorem r : True := repeatslow')
H302=$(pr 302 1 proofs/r3.lean='theorem r3 : True := trivial')
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 1 ]] && jq -se '.[0].files | map(.id) == ["s300","s302"]' "$MOCK_LF/posts.log" > /dev/null ||
  fail "13: first pass: $(jq -sc '.[0].files | map(.id)' "$MOCK_LF/posts.log" 2>/dev/null) (rc $rc) $(cat "$fx/err")"
jq -se --arg h "$H300" 'map(select(.pr == 300)) | length == 1 and .[0].hz1 == "fault" and .[0].receipt == "repeat_timeout" and .[0].head == $h' \
  "$R/hz1/results.jsonl" > /dev/null || fail "13: #300 not recorded as repeat_timeout: $(cat "$R/hz1/results.jsonl")"
# the next pass: #301 (the same bytes, another pull request and path) is held, never sent; hz1's text in no file here
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 3 && $(posts) == 1 ]] && grep -qP "^\d+\t301\t$H301\trepeat_timeout\tproofs/r2.lean$" "$R/hz1/held.tsv" ||
  fail "13: #301 sent or not held (rc $rc, $(posts) POSTs): $(cat "$R/hz1/held.tsv" 2>/dev/null) $(cat "$fx/err")"
grep -q 'held back, left to check-proof: repeat_timeout 1$' "$fx/err" || fail "13: not logged: $(cat "$fx/err")"
! grep -rqs 'earlier timeouts' "$fx/err" "$R/hz1" || fail "13: hz1's text kept here"
GITHUB_STEP_SUMMARY="$fx/summary13.md" merger_hz1_summary > /dev/null
grep -q 'prerequisite not on main 0, repeat timeout 1 (held in the last hour)' "$fx/summary13.md" || fail "13: summary: $(cat "$fx/summary13.md")"
# 6 h later (the fault's row older than 6 h): #301 is sent
jq -c '.t -= 21700' "$R/hz1/results.jsonl" > "$fx/res13" && mv "$fx/res13" "$R/hz1/results.jsonl"
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 2 ]] && jq -se '.[1].files | map(.id) == ["s301"]' "$MOCK_LF/posts.log" > /dev/null ||
  fail "13: after 6 h: $(jq -sc '.[1].files | map(.id)' "$MOCK_LF/posts.log" 2>/dev/null) (rc $rc) $(cat "$fx/err")"
ok "13 a repeat-timeout fault: its bytes held for 6 h (any pull request), then sent again; hz1's text never kept"

# --- 14: bytes hz1 rejected are held for every head that carries them ---------------------------------------------------
fresh 14
WD=$'import OMAStatements.S_a\n\ntheorem OMA.solution : True := rejectme'
main_push() { G -C "$W" add -A; G -C "$W" commit -qm "$1"; G -C "$W" push -q "$O" HEAD:refs/heads/main; G -C "$R/base" pull -q --ff-only; }
G -C "$W" checkout -q --detach "$MAIN"; mkdir -p "$W/proofs"; printf '%s\n' "$WD" > "$W/proofs/wd.lean"; main_push "a proof lands"
MAIN=$(G -C "$W" rev-parse HEAD)
for n in 400 401 402 403; do HD[$n]=$(pr "$n" 1 "proofs/own$n.lean=theorem o$n : True := trivial"); done
H404=$(pr 404 1 'proofs/wd.lean=theorem other : True := trivial')   # (the same path, a proof of its own)
H405=$(pr 405 1 'proofs/own400.lean=theorem o400b : True := trivial')   # (as #400: opened later)
# main withdraws wd.lean and gets the pull requests' own files: wd.lean is now all that each head "adds"
G -C "$W" checkout -q --detach "$MAIN"; rm "$W/proofs/wd.lean"
for n in 400 401 402 403; do printf 'theorem landed : True := trivial\n' > "$W/proofs/own$n.lean"; done; main_push "withdrawn"
load hz1 "$MERGER_SECRET"
sent14() { jq -sc 'map(.files | map(.id))' "$MOCK_LF/posts.log"; }
G -C "$O" update-ref -d refs/pull/404/merge; G -C "$O" update-ref -d refs/pull/405/merge
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(sent14) == '[["s400"]]' && ! -s $fx/rows ]] || fail "14: first pass: $(sent14) (rc $rc) $(cat "$fx/err")"
jq -se 'length == 1 and .[0].hz1 == "rejected" and (.[0].imports | keys) == ["OMAStatements.S_a"]' "$R/hz1/results.jsonl" > /dev/null ||
  fail "14: recorded: $(cat "$R/hz1/results.jsonl")"
# the other heads, and one opened since: held, not sent (before: one a pass); #404's own bytes at that path are sent
G -C "$O" update-ref refs/pull/404/merge "$H404"; G -C "$O" update-ref refs/pull/405/merge "$H405"; rm -f "$R/hz1/refs.txt"
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(sent14) == '[["s400"],["s404"]]' ]] || fail "14: second pass: $(sent14) (rc $rc) $(cat "$fx/err")"
[[ $(grep -P "\trejected_bytes\tproofs/wd.lean$" "$R/hz1/held.tsv" | cut -f2 | tr '\n' ' ') == "401 402 403 405 " ]] || fail "14: held $(cat "$R/hz1/held.tsv")"
grep -q 'held back, left to check-proof: rejected_bytes 4$' "$fx/err" || fail "14: not logged: $(cat "$fx/err")"
[[ $(jq -s 'map(.pr) | sort == [400, 404]' "$R/hz1/results.jsonl") == true && ! -s $R/hz1/skip.tsv ]] || fail "14: a verdict or a skip for a held head"
GITHUB_STEP_SUMMARY="$fx/summary14.md" merger_hz1_summary > /dev/null
grep -q 'bytes already rejected 4 (last 6 h)$' "$fx/summary14.md" || fail "14: summary: $(cat "$fx/summary14.md")"
# past MERGER_HZ1_HOLD_SECONDS (and held.tsv's hour): the rows kept, the scan still moves past those heads
awk -F'\t' -v OFS='\t' '{ $1 -= 7200 } 1' "$R/hz1/held.tsv" | grep rejected_bytes > "$fx/held14"; cp "$fx/held14" "$R/hz1/held.tsv"
G -C "$O" update-ref -d refs/pull/404/merge; rm -f "$R/hz1/refs.txt"   # (#404 landed or closed)
merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 3 && $(posts) == 2 && ! -s $fx/err ]] && cmp -s "$fx/held14" "$R/hz1/held.tsv" || fail "14: looked at again within 6 h (rc $rc) $(cat "$fx/err")"
# main moves elsewhere: still held; the statement the file imports changes: sent again, once
printf 'x\n' > "$W/README.md"; printf 'theorem b : True := trivial\n' > "$W/statements/b.lean"; main_push elsewhere
merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 3 && $(posts) == 2 ]] || fail "14: sent again though its imports did not change (rc $rc) $(cat "$fx/err")"
printf 'theorem a : True := by trivial\n' > "$W/statements/a.lean"; main_push "the statement corrected"
merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(sent14) == '[["s400"],["s404"],["s401"]]' ]] || fail "14: the statement changed: $(sent14) (rc $rc) $(cat "$fx/err")"
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 3 && $(posts) == 3 ]] || fail "14: sent again after the second rejection (rc $rc) $(cat "$fx/err")"
# 6 h later: sent again
jq -c '.t -= 21700' "$R/hz1/results.jsonl" > "$fx/res14" && mv "$fx/res14" "$R/hz1/results.jsonl"
awk -F'\t' -v OFS='\t' '{ $1 -= 21700 } 1' "$R/hz1/held.tsv" > "$fx/held14"; mv "$fx/held14" "$R/hz1/held.tsv"
merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 4 && $(jq -sc '.[3].files | map(.id)' "$MOCK_LF/posts.log") == '["s402"]' ]] || fail "14: after 6 h: $(sent14) (rc $rc) $(cat "$fx/err")"
# a new merger (hz1/ is not kept): one send, the others held
rm -rf "$R/hz1"; load hz1 "$MERGER_SECRET"
for _ in 1 2 3; do MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > /dev/null 2> "$fx/err"; done
[[ $(posts) == 5 && $(jq -sc '.[4].files | map(.id)' "$MOCK_LF/posts.log") == '["s400"]' ]] || fail "14: a new merger: $(sent14) $(cat "$fx/err")"
ok "14 bytes hz1 rejected: one send for all the heads that carry them, again when an import changed or after 6 h"

# --- 15: two rejected files at one path, only one of which imports the statement that changes ---------------------------
fresh 15
MAIN=$(G -C "$O" rev-parse refs/heads/main)
WE='theorem OMA.solution : True := rejectme'
pr 500 1 "proofs/two.lean=$WD" > /dev/null; pr 501 1 "proofs/two.lean=$WD" > /dev/null; pr 502 1 "proofs/two.lean=$WE" > /dev/null
load hz1 "$MERGER_SECRET"
for _ in 1 2 3; do MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > /dev/null 2> "$fx/err"; done
[[ $(sent14) == '[["s500"],["s502"]]' ]] || fail "15: before: $(sent14) $(cat "$fx/err")"
awk -F'\t' -v OFS='\t' '{ $1 -= 7200 } 1' "$R/hz1/held.tsv" > "$fx/held15"; mv "$fx/held15" "$R/hz1/held.tsv"
G -C "$W" checkout -q --detach "$MAIN"; printf 'theorem a : True := by exact trivial\n' > "$W/statements/a.lean"; main_push "the statement corrected again"
merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(sent14) == '[["s500"],["s502"],["s501"]]' ]] || fail "15: the import changed: $(sent14) (rc $rc) $(cat "$fx/err")"
ok "15 other rejected bytes at the same path do not keep a head held once its own import changed"

if (( FAILS )); then echo "$FAILS failure(s)" >&2; exit 1; fi
echo "all merger hz1 cases passed"
