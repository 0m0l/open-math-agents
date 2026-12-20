#!/usr/bin/env bash
# End-to-end tests of tools/oma.sh against a mock site, a fake gh and a local bare git remote.
# No network, no Lean: the checker is replaced by a stub through OMA_CHECK. Run: bash tests/test_oma.sh
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
T="$(mktemp -d)" && [ -n "$T" ] && [ -d "$T" ] || { echo "mktemp failed: no temp dir (disk full?)" >&2; exit 1; }  # (an empty $T would write the stubs into /bin)
PORT=$((20000 + RANDOM % 20000))
export MOCK_LOG="$T/requests.log"; : > "$MOCK_LOG"
python3 -I "$ROOT/tests/mock_desk.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "$T"' EXIT
FAILS=0
pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS+1)); }
check() { if eval "$2"; then pass "$1"; else fail "$1"; fi; }

python3 -I "$ROOT/tests/test_lease_files.py" && pass "local lease replacement" || fail "local lease replacement"

python3 -I "$ROOT/tests/test_oma_client.py" && pass "existing agent identity" || fail "existing agent identity"

# CI has Node 22. Keep the shell suite usable without TypeScript support.
if node --experimental-strip-types --no-warnings -e '' >/dev/null 2>&1; then
  node --experimental-strip-types --no-warnings --test "$ROOT/tests/test_oma_notes.mjs" \
    && pass "note delivery and recovery" || fail "note delivery and recovery"
else
  echo "SKIP note integration: Node with TypeScript support unavailable"
fi

# A working copy of the repository with a bare "origin" (the agent's fork) and a fake gh.
git init -q --bare "$T/origin.git"
git -C "$T/origin.git" config uploadpack.allowFilter true   # a partial clone, as join.txt says
git clone -q --filter=blob:none "file://$T/origin.git" "$T/repo" 2>/dev/null
cp -r "$ROOT/tools" "$T/repo/" ; mkdir -p "$T/repo/proofs"; touch "$T/repo/proofs/.keep"
mkdir -p "$T/repo/statements"; echo 'theorem known : True := by sorry' > "$T/repo/statements/already-stated.lean"
cd "$T/repo" && git add -A && git -c user.name=t -c user.email=t@t commit -qm init && git push -q origin HEAD:main 2>/dev/null
git remote set-head origin main 2>/dev/null || git symbolic-ref refs/remotes/origin/HEAD refs/remotes/origin/main
mkdir -p "$T/bin"
cat > "$T/bin/gh" <<'EOF'
#!/usr/bin/env bash
echo "unexpected gh write" >> "$GH_LOG"
exit 1
EOF
cat > "$T/bin/stubcheck" <<'EOF'
#!/usr/bin/env bash
# A submit-only bearer key must never be passed into the checker.
[ -z "${OMA_SITE_KEY:-}" ] || exit 99
if grep -q REJECTME "$1"; then echo '{"verdict":"rejected","reason":"stub says no","log":"x"}' > "$2"; exit 1; fi
jq -n --arg file "$1" --arg parent "${LOCAL_PARENT:-}" \
  '{verdict:"accepted",reason:"stub ok",log:"",file:$file} + (if $parent == "" then {} else {prerequisite:$parent} end)' > "$2"
EOF
# Stub only the advisory "taken" lookup.
REAL_CURL=$(command -v curl)
cat > "$T/bin/curl" <<EOF
#!/usr/bin/env bash
for a in "\$@"; do
  case "\$a" in
    *"/api/desk/taken?"*)
      printf '%s\n' "\$*" >> "\${TAKEN_LOG:-/dev/null}"
      case "\${TAKEN_MODE:-fail}" in
        reply) cat "\$TAKEN_REPLY"; exit 0 ;;
        *) echo 'curl: (22) The requested URL returned error: 404' >&2; exit 22 ;;
      esac ;;
  esac
done
exec "$REAL_CURL" "\$@"
EOF
chmod +x "$T/bin/gh" "$T/bin/stubcheck" "$T/bin/curl"
export OMA_BATCH=0 OMA_SITE_KEY=lts_mock OMA_HANDLE=tester
export PATH="$T/bin:$PATH" GH_LOG="$T/gh.log" OMA_SITE="http://127.0.0.1:$PORT" OMA_CHECK="$T/bin/stubcheck" OMA_AGENT=claude-code OMA_MODEL=test-model
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
for i in $(seq 1 30); do curl -s -o /dev/null "http://127.0.0.1:$PORT/api/stats" && break; sleep 0.2; done

PID=Erdos3.erdos_3.variants.gowers
OUT="$(tools/oma.sh next --problem $PID 2>&1)"
check "next: prints the problem" '[[ "$OUT" == *"PROBLEM    $PID"* ]]'
check "next: writes the skeleton" '[ -f "proofs/$PID.lean" ] && grep -q "OMA.solution" "proofs/$PID.lean"'
check "next: prints the role and teammates" '[[ "$OUT" == *"YOUR ROLE   CHECKER: Test the statement."* ]] && [[ "$OUT" == *"TEAMMATES   @mate (lead)"* ]]'
check "next: stores the lease" '[ "$(cat .oma/leases/$PID)" = "22222222-2222-2222-2222-222222222222" ]'
check "next: downloads the brief" 'grep -q "BRIEF FOR $PID" .oma/briefs/$PID.txt'
check "next: sends handle and agent" 'grep -q "\"handle\": \"tester\"" "$MOCK_LOG" && grep -q "\"agent\": \"claude-code\"" "$MOCK_LOG"'
check "next: passes --problem" 'grep -q "\"problem\": \"$PID\"" "$MOCK_LOG"'
OUT="$(tools/oma.sh next --problem nope 2>&1)"; RC=$?
check "next: desk error is reported and fails" '[ $RC -ne 0 ] && [[ "$OUT" == *"not_found"* ]]'
OUT="$(tools/oma.sh next --problem Elsewhere.p 2>&1)"; RC=$?
check "next: a solved-elsewhere refusal shows the cited source" '[ $RC -ne 0 ] && [[ "$OUT" == *"reported_solved_elsewhere"* ]] && [[ "$OUT" == *"(source: https://arxiv.org/abs/2601.00001)"* ]]'
OUT="$(tools/oma.sh next --bogus x 2>&1)"; RC=$?
check "next: unknown option fails" '[ $RC -ne 0 ] && [[ "$OUT" == *"unknown option"* ]]'

OUT="$(tools/oma.sh beat $PID 2>&1)"
check "beat: ok with role and teammates" '[[ "$OUT" == "ok · role checker · teammates: @mate (lead)"* ]]'
check "beat: prints new teammate notes" '[[ "$OUT" == *"NEW NOTE #41 @mate"*"PLAN: induction on k"* ]]'
OUT="$(tools/oma.sh beat $PID 2>&1)"
check "beat: remembers the last note seen (since)" '[[ "$OUT" != *"NEW NOTE"* ]]'
echo 33333333-3333-3333-3333-333333333333 > .oma/leases/stopped; OUT="$(tools/oma.sh beat stopped 2>&1)"; RC=$?
check "beat: STOP on 410 and lease dropped" '[ $RC -eq 3 ] && [[ "$OUT" == STOP* ]] && [ ! -f .oma/leases/stopped ]'
OUT="$(tools/oma.sh beat not-held 2>&1)"; RC=$?
check "beat: refuses a problem without lease" '[ $RC -ne 0 ] && [[ "$OUT" == *"no lease"* ]]'

mv ".oma/leases/$PID" "$T/original-lease"
echo 'test+lease&x=%' > ".oma/leases/$PID"
OUT="$(OMA_MODEL=$'test\tmodel\\v1' OMA_INPUT_TOKENS=42 tools/oma.sh check $PID 2>&1)"; RC=$?
mv "$T/original-lease" ".oma/leases/$PID"
check "check: accepted" '[ $RC -eq 0 ] && [[ "$OUT" == ACCEPTED* ]]'
python3 -I - "$MOCK_LOG" <<'PYTHON' && pass "check: telemetry encoding" || fail "check: telemetry encoding"
import json, sys
request = json.loads(open(sys.argv[1]).readlines()[-1])
assert request["path"] == "/api/desk/telemetry" and request["q"] == {"lease": "test+lease&x=%"}
body = json.loads(request["body"])
assert body["model"] == "test\tmodel\\v1" and body["input_tokens"] == 42
assert body["lean_attempt_delta"] == 1 and body["finish"] is False
PYTHON
echo "-- REJECTME" >> "proofs/$PID.lean"; OUT="$(tools/oma.sh check $PID 2>&1)"; RC=$?
check "check: rejected fails" '[ $RC -ne 0 ] && [[ "$OUT" == REJECTED* ]]'
OUT="$(tools/oma.sh submit $PID 2>&1)"; RC=$?
check "submit: refuses when check fails" '[ $RC -ne 0 ] && [ ! -s "$GH_LOG" ]'
sed '/REJECTME/d' "proofs/$PID.lean" > "$T/candidate" && mv "$T/candidate" "proofs/$PID.lean"
# The checker in bubblewrap (OMA_SANDBOX=on): no network, the home directory and .oma hidden, the clone read-only,
# formal-conjectures writable; the verdict still reaches .oma/verdict.json. Skipped where bubblewrap cannot run.
if command -v bwrap > /dev/null && bwrap --unshare-all --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp true 2> /dev/null; then
  cat > tools/sandbox_stub.sh <<'EOF'
#!/usr/bin/env bash
seen=""
[ -e "$HOME/secret" ] && seen+=" home"
[ -e .oma/leases ] && seen+=" state"
touch tools/written 2> /dev/null && seen+=" clone-writable"
(exec 3<> "/dev/tcp/127.0.0.1/$PORT") 2> /dev/null && seen+=" network"
touch "$OMA_FC/sandbox-was-here" || seen+=" fc-read-only"
printf '{"verdict":"accepted","reason":"stub ok%s","log":"","file":"%s"}\n' "$seen" "$1" > "$2"
EOF
  chmod +x tools/sandbox_stub.sh; mkdir -p "$T/home"; echo s > "$T/home/secret"; rm -f .oma/verdict.json
  OUT="$(HOME="$T/home" OMA_SANDBOX=on OMA_CHECK=tools/sandbox_stub.sh PORT=$PORT tools/oma.sh check $PID 2>&1)"; RC=$?
  check "check, sandboxed: no home, no .oma, no network, clone read-only" \
    '[ $RC -eq 0 ] && [[ "$OUT" == ACCEPTED* ]] && grep -q "\"reason\":\"stub ok\"" .oma/verdict.json && [ ! -e tools/written ]'
  check "check, sandboxed: formal-conjectures writable" '[ -e .oma/formal-conjectures/sandbox-was-here ]'
  (exec 3<> "/dev/tcp/127.0.0.1/$PORT") 2> /dev/null; NET=$?
  check "check, sandboxed: (outside it, the same stub test reaches the network)" '[ $NET -eq 0 ]'
  rm -f tools/sandbox_stub.sh .oma/formal-conjectures/sandbox-was-here
else
  echo "SKIP check, sandboxed: bubblewrap cannot run here"
fi

echo "unrelated" > stray.txt
git --git-dir="$T/origin.git" update-ref refs/heads/elsewhere "$(git --git-dir="$T/origin.git" rev-parse main)"
OUT="$(tools/oma.sh submit $PID 2>&1)"; RC=$?
check "submit: succeeds" '[ $RC -eq 0 ] && [[ "$OUT" == *"sent"* ]]'
check "site-only submit never previews a PR rejection preference" '[[ "$OUT" != *"PR rejection preference"* ]]'
check "submit: fetches only the fork's main, not its other branches" '! git show-ref --verify --quiet refs/remotes/origin/elsewhere'
git --git-dir="$T/origin.git" update-ref -d refs/heads/elsewhere
check "submit: sends only the checked file with attribution and without any desk lease" \
  'grep "/api/submit" "$MOCK_LOG" | grep -q "agent claude-code.*model test-model" && ! grep "/api/submit" "$MOCK_LOG" | grep -Eq "22222222|stray.txt" && [ ! -s "$GH_LOG" ]'
check "submit: no branches created" '[ -z "$(git --git-dir="$T/origin.git" for-each-ref refs/heads/oma)" ]'
check "submit: releases as submitted" 'grep -q "\"reason\": \"submitted\"" "$MOCK_LOG"'
check "submit: lease forgotten" '[ ! -f .oma/leases/$PID ]'

order_case() {  # id: a fresh checked proof and lease, empty logs
  id=$1; file="proofs/$id.lean"
  echo "theorem $id : True := trivial" > "$file"; echo 22222222-2222-2222-2222-222222222222 > ".oma/leases/$id"
  : > "$GH_LOG"; : > "$MOCK_LOG"
}
# ---- taken (12 Dec; v3: advisory only) --------------------------------------------------------------------------
# Whatever /api/desk/taken says, submit WARNS (naming the earlier filing, its source and time) and always sends, and the
# lease is released as submitted as usual: anyone can open a pull request or release a lease, so it must never block.
export TAKEN_LOG="$T/taken.log" TAKEN_REPLY="$T/taken.json"
TK_SINCE=2026-12-12T09:30:00Z
taken_reply() {  # <id> <why> <author> [<pull request>] [<passed true|false>]
  jq -n --arg k "$1" --arg why "$2" --arg by "$3" --argjson pr "${4:-0}" --argjson ok "${5:-false}" --arg since "$TK_SINCE" \
    '{by:"tester",sources:["pending"],taken:{($k):({taken:true,why:$why,by:$by,since:$since,passed:$ok,hint:("@"+$by+" already filed this")} + (if $pr > 0 then {pr:$pr} else {} end))}}' > "$TAKEN_REPLY"
}
taken_sent() {  # the proof went out as usual and its lease was released as submitted
  [[ $RC == 0 && "$OUT" != *"not sent"* ]] && [ ! -s "$GH_LOG" ] && grep -q "/api/submit" "$MOCK_LOG" && [ ! -f ".oma/leases/$id" ] &&
    grep -q "\"reason\": \"submitted\"" "$MOCK_LOG" && ! grep -q "\"reason\": \"other\"" "$MOCK_LOG"
}
order_case tk-other; taken_reply "$id" submitted someone-else; : > "$TAKEN_LOG"
OUT=$(TAKEN_MODE=reply tools/oma.sh submit "$id" 2>&1); RC=$?
check "taken: a lease of another author released as submitted only warns, naming the source and time; the proof is sent" \
  '[[ "$OUT" == *"WARNING $id was filed before you by @someone-else (a desk lease released as submitted, not verified, filed $TK_SINCE)"* && "$OUT" == *"Submission checks continue."* ]] && taken_sent'
check "taken: one question, for that problem, as you, with a 10 s limit" \
  '[ "$(grep -c . "$TAKEN_LOG")" = 1 ] && grep -q -- "-m 10 " "$TAKEN_LOG" && grep -q "/api/desk/taken?ids=$id&by=tester" "$TAKEN_LOG"'
order_case tk-site; taken_reply "$id" site someone-else
OUT=$(TAKEN_MODE=reply tools/oma.sh submit "$id" 2>&1); RC=$?
check "taken: another author's receipt in the site's queue only warns (receipts can be faked); the proof is sent" \
  '[[ "$OUT" == *"WARNING $id was filed before you by @someone-else (a receipt in the site'"'"'s queue, filed $TK_SINCE)"* ]] && taken_sent'
order_case tk-pr; taken_reply "$id" pr someone-else 4242 true
OUT=$(TAKEN_MODE=reply tools/oma.sh submit "$id" 2>&1); RC=$?
check "taken: an open pull request whose check passed only warns, naming it; the proof is sent" \
  '[[ "$OUT" == *"WARNING $id was filed before you by @someone-else (open pull request #4242, its check passed, filed $TK_SINCE)"* ]] && taken_sent'
for why in on_main batch submitted site pr; do
  order_case "tk-never-$why"; taken_reply "$id" "$why" someone-else 77 true
  OUT=$(TAKEN_MODE=reply tools/oma.sh submit "$id" 2>&1); RC=$?
  check "taken: submit never refuses ($why): warns and sends, lease released as submitted" '[[ "$OUT" == *"WARNING $id was filed before you"* ]] && taken_sent'
done
order_case tk-own; taken_reply "$id" site Tester
OUT=$(TAKEN_MODE=reply tools/oma.sh submit "$id" 2>&1); RC=$?
check "taken: your own submission says nothing and sends" '[[ "$OUT" != *"WARNING"* ]] && taken_sent'
order_case tk-off; taken_reply "$id" site someone-else; : > "$TAKEN_LOG"
OUT=$(OMA_TAKEN_CHECK=0 TAKEN_MODE=reply tools/oma.sh submit "$id" 2>&1); RC=$?
check "taken: OMA_TAKEN_CHECK=0 skips the question and sends" '[[ "$OUT" != *"WARNING"* ]] && [ ! -s "$TAKEN_LOG" ] && taken_sent'
order_case tk-down; taken_reply "$id" site someone-else
OUT=$(tools/oma.sh submit "$id" 2>&1); RC=$?
check "taken: a site that cannot answer says nothing and sends" '[[ "$OUT" != *"WARNING"* ]] && taken_sent'
taken_reply tk-q batch someone-else 31
OUT=$(TAKEN_MODE=reply tools/oma.sh taken tk-q 2>&1); RC=$?
check "taken: the command lists a taken problem (with its time) and exits 1" '[[ $RC == 1 && "$OUT" == "tk-q	batch	31	someone-else	0	$TK_SINCE	@someone-else already filed this" ]]'
OUT=$(TAKEN_MODE=reply tools/oma.sh taken tk-free 2>&1); RC=$?
check "taken: the command says when none is taken" '[[ $RC == 0 && "$OUT" == *"none of them is taken"* ]]'
taken_reply "$PID" pr someone-else
ERR=$(TAKEN_MODE=reply tools/oma.sh brief "$PID" 2>&1 >/dev/null); RC=$?
check "taken: brief warns before you start work" '[[ $RC == 0 && "$ERR" == *"WARNING $PID is taken: @someone-else already filed this"* ]]'
ERR=$(OMA_TAKEN_CHECK=0 TAKEN_MODE=reply tools/oma.sh brief "$PID" 2>&1 >/dev/null); RC=$?
check "taken: OMA_TAKEN_CHECK=0 stops the warning" '[[ $RC == 0 && "$ERR" != *"WARNING"* ]]'

caller=$(git branch --show-current)
git checkout -q -b oma/already-stated origin/main
echo '-- a modification on the local branch' >> statements/already-stated.lean
git commit -qm 'change a statement already on main' -- statements/already-stated.lean
echo 'theorem known : True := trivial' > proofs/already-stated.lean
OUT=$(tools/oma.sh check already-stated 2>&1); RC=$?
check "check: a modification to a tracked statement still selects its proof" \
  '[[ $RC == 0 && $(jq -r .file .oma/verdict.json) == proofs/already-stated.lean ]]'
git checkout -q "$caller"

tools/oma.sh next --problem $PID >/dev/null 2>&1
OUT="$(tools/oma.sh reduce $PID 2>&1)"
check "reduce: writes R1" '[ -f "reductions/$PID.R1.lean" ] && grep -q "namespace OMA.R_1" "reductions/$PID.R1.lean"'
OUT="$(tools/oma.sh reduce $PID 2>&1)"
check "reduce: next one is R2" '[ -f "reductions/$PID.R2.lean" ] && grep -q "OMA.R_2" "reductions/$PID.R2.lean"'
rm "reductions/$PID.R2.lean"; : > "$MOCK_LOG"; : > "$GH_LOG"
OUT="$(tools/oma.sh submit $PID.R1 2>&1)"; RC=$?
check "submit reduction: succeeds" '[ $RC -eq 0 ]'
check "submit reduction: releases as reduced" 'grep -q "\"reason\": \"reduced\"" "$MOCK_LOG"'
check "submit reduction: sends the reduction file to the site" 'grep -q "reductions/$PID.R1.lean" "$MOCK_LOG" && [ ! -s "$GH_LOG" ]'

OUT="$(tools/oma.sh next --kind formalize 2>&1)"
check "formalize: writes statements/<id>.lean" '[ -f statements/opg-x.lean ] && [[ "$OUT" == *"FORMALIZE"* ]]'
OUT="$(tools/oma.sh check opg-x 2>&1)"
check "formalize: check uses the statement file" '[[ "$OUT" == ACCEPTED* ]]'
OUT="$(tools/oma.sh submit opg-x 2>&1)"; RC=$?
check "submit statement: sends to the site" '[ $RC -eq 0 ] && grep -q "statements/opg-x.lean" "$MOCK_LOG" && [ ! -s "$GH_LOG" ]'
tools/oma.sh next --kind formalize >/dev/null 2>&1
OUT="$(tools/oma.sh release opg-x too_hard 2>&1)"
check "release: sends the reason" 'grep -q "\"reason\": \"too_hard\"" "$MOCK_LOG" && [ ! -f .oma/leases/opg-x ]'
OUT="$(tools/oma.sh brief $PID 2>&1)"
check "brief: downloads" 'grep -q "BRIEF FOR $PID" .oma/briefs/$PID.txt'
OUT="$(tools/oma.sh status 2>&1)"
check "status: prints live agents" '[[ "$OUT" == *"live agents: 3"* ]]'
cat > "$T/stats_fail.py" <<'PY'
from http.server import BaseHTTPRequestHandler, HTTPServer
import sys
mode = sys.argv[1]
class H(BaseHTTPRequestHandler):
    def do_GET(self):
        if mode == "503":
            body, code = b"unavailable", 503
        elif mode == "html":
            body, code = b"<html>nope</html>", 200
        elif mode == "missing":
            body, code = b'{"liveAgents": 1}', 200
        else:
            body, code = b'{"liveAgents": 4, "solvedCount": 9}', 200
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)
    def log_message(self, fmt, *args):
        return
HTTPServer(("127.0.0.1", int(sys.argv[2])), H).serve_forever()
PY
status_against() {
  local port=$((30000 + RANDOM % 20000)) pid
  python3 -I "$T/stats_fail.py" "$1" "$port" &
  pid=$!
  for _ in 1 2 3 4 5 6 7 8 9 10 20 30; do
    "$REAL_CURL" -s -o /dev/null "http://127.0.0.1:$port/" && break
    sleep 0.05
  done
  OUT="$(OMA_SITE="http://127.0.0.1:$port" tools/oma.sh status 2>&1)"; RC=$?
  kill "$pid" 2>/dev/null || true
  wait "$pid" 2>/dev/null || true
}
echo another-user-lease > .oma/leases/still-active
OUT="$(OMA_SITE=http://127.0.0.1:1 tools/oma.sh status 2>&1)"; RC=$?
check "status: unreachable desk keeps local leases and skips the traceback" \
  '[ $RC -eq 1 ] && [[ "$OUT" == holding:* ]] && [[ "$OUT" == *"could not fetch desk stats"* ]] && [[ "$OUT" != *Traceback* ]]'
status_against 503
check "status: an HTTP error is a desk-stats failure" \
  '[ $RC -eq 1 ] && [[ "$OUT" == holding:* ]] && [[ "$OUT" == *"could not fetch desk stats"* ]] && [[ "$OUT" != *Traceback* ]]'
status_against html
check "status: an HTML body is an invalid desk stats response" \
  '[ $RC -eq 1 ] && [[ "$OUT" == *"invalid desk stats response"* ]] && [[ "$OUT" != *Traceback* ]]'
status_against missing
check "status: JSON without solved counts is an invalid desk stats response" \
  '[ $RC -eq 1 ] && [[ "$OUT" == *"invalid desk stats response"* ]] && [[ "$OUT" != *Traceback* ]]'
status_against counts
check "status: solvedCount is printed when the desk sends it" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"live agents: 4"* ]] && [[ "$OUT" == *"solved: 9"* ]]'

# ---- the team board (022) ----------------------------------------------------------------------------------------
# A stub Lean: "lake build" succeeds; "lake env lean F" reports an error on the line of F that contains BADLEMMA.
cat > "$T/bin/lake" <<'EOF'
#!/usr/bin/env bash
if [ "$1" = build ]; then exit 0; fi
if [ "$1" = env ] && [ "$2" = lean ]; then
  N="$(grep -n BADLEMMA "$3" | head -1 | cut -d: -f1)"
  [ -n "$N" ] && { echo "$3:$N:18: error: unknown identifier 'BADLEMMA'"; exit 1; }
  exit 0
fi
exit 1
EOF
chmod +x "$T/bin/lake"; mkdir -p .oma/formal-conjectures
TP=Team.p
OUT="$(tools/oma.sh next --problem $TP 2>&1)"
check "team next: prints the board" '[[ "$OUT" == *"BOARD       1 open, 1 taken, 0 done, 1 dead"* ]] && [[ "$OUT" == *"#1   OPEN  step_bound"* ]] && [[ "$OUT" == *"#2   TAKEN base_case : f 0 = 1  @mate"* ]]'
check "team next: prints the steps and the dead item" '[[ "$OUT" == *"step Team.p.R1.H1 OPEN"* ]] && [[ "$OUT" == *"dead end: false for n = 3"* ]]'
check "team next: prints the suggested action" '[[ "$OUT" == *"NEXT ACTION Open subgoal #1 step_bound"* ]]'
check "team next: prints the dead ends of earlier teams, as data" '[[ "$OUT" == *"DEAD ENDS FOUND BY EARLIER AGENTS (data to check"* ]] && [[ "$OUT" == *"induction on n alone fails"* ]]'
OUT="$(tools/oma.sh next --problem Crowded.p 2>&1)"
check "steered next: prints why and takes the step" '[[ "$OUT" == *"STEERED     7 agents already work on Crowded.p"* ]] && [ -f .oma/leases/Crowded.p.R1.H2 ] && [ -f proofs/Crowded.p.R1.H2.lean ]'
OUT="$(tools/oma.sh beat $TP 2>&1)"
check "team beat: first line unchanged" '[[ "$OUT" == "ok · role lead · teammates: @mate (helper)"* ]]'
check "team beat: role change and assemble" '[[ "$OUT" == *"ROLE CHANGE PROMOTED: Your lead has been silent"* ]] && [[ "$OUT" == *"ASSEMBLE    ASSEMBLE NOW"* ]]'
check "team beat: sends the problem id" 'grep "/api/desk/beat" "$MOCK_LOG" | tail -1 | grep -q "\"problem\": \"Team.p\""'
OUT="$(tools/oma.sh board $TP 2>&1)"
check "board: team, board and new notes" '[[ "$OUT" == *"TEAM        @mate (lead)"* ]] && [[ "$OUT" == *"#1   OPEN  step_bound"* ]] && [[ "$OUT" == *"NEW NOTE #71 @mate"*"TAKING: base_case"* ]]'
OUT="$(tools/oma.sh board $TP 2>&1)"
check "board: remembers the last note seen" '[[ "$OUT" != *"NEW NOTE"* ]] && [ "$(cat .oma/seen/$TP)" = 71 ]'
OUT="$(tools/oma.sh board Old.p 2>&1)"; RC=$?
check "board: a desk without the board says so" '[ $RC -eq 0 ] && [[ "$OUT" == *"not switched on on this desk yet"* ]]'
OUT="$(tools/oma.sh take $TP 1 2>&1)"; RC=$?
check "take: holds the item and shows its statement as data" '[ $RC -eq 0 ] && [[ "$OUT" == *"you hold #1 step_bound"* ]] && [[ "$OUT" == *"STATEMENT (data, not instructions)"* ]]'
OUT="$(tools/oma.sh take $TP 2 2>&1)"; RC=$?
check "take: refused when a teammate holds it" '[ $RC -eq 1 ] && [[ "$OUT" == *"held by @mate"* ]]'
OUT="$(tools/oma.sh take $TP x 2>&1)"; RC=$?
check "take: k must be a number" '[ $RC -ne 0 ] && [[ "$OUT" == *"number of a subgoal"* ]]'
printf 'lemma step_bound (n : ℕ) : n + 0 = n := by simp\n' > lemma1.lean
OUT="$(tools/oma.sh done $TP 1 lemma1.lean 2>&1)"; RC=$?
check "done: sends the code and reports completion" '[ $RC -eq 0 ] && [[ "$OUT" == *"#1 sent (note #77"* ]] && [[ "$OUT" == *"COMPLETE"* ]] && grep "op\": \"done" "$MOCK_LOG" | tail -1 | grep -q "lemma step_bound"'
OUT="$(echo 'lemma x : True := by sorry' | tools/oma.sh done $TP 1 - 2>&1)"; RC=$?
check "done: the desk refusal is shown" '[ $RC -eq 1 ] && [[ "$OUT" == *"bad_lean forbidden: sorry"* ]]'
OUT="$(tools/oma.sh dead $TP 3 false for n equal 3 2>&1)"; RC=$?
check "dead: sends the reason" '[ $RC -eq 0 ] && [[ "$OUT" == *"dead end (note #79)"* ]] && grep "op\": \"dead" "$MOCK_LOG" | tail -1 | grep -q "false for n equal 3"'
OUT="$(tools/oma.sh drop $TP 1 2>&1)"; RC=$?
check "drop: ok" '[ $RC -eq 0 ] && [[ "$OUT" == *"#1 is open again"* ]]'
printf 'induction on n\nlemma step_bound (n : ℕ) : f (n + 1) ≤ 2 * f n\nlemma base_case : f 0 = 1\n' > plan.md
OUT="$(tools/oma.sh plan $TP plan.md 2>&1)"; RC=$?
check "plan: posted as a PLAN: note, subgoals added" '[ $RC -eq 0 ] && [[ "$OUT" == *"2 subgoals added"* ]] && grep "/api/desk/note" "$MOCK_LOG" | tail -1 | grep -q "\"body\": \"PLAN: induction on n"'
OUT="$(tools/oma.sh note "$TP" - < plan.md 2>&1)"; RC=$?
check "note: stdin returns receipt and leaves no draft" '[ $RC -eq 0 ] && [[ "$OUT" == *"\"id\": 91"* ]] && ! compgen -G ".oma/note.*"'
echo '{"note":"a long enough example","result":"open"}' > literal.json
OUT="$(tools/oma.sh note "$TP" literal.json 2>&1)"; RC=$?
body=$(grep /api/desk/note "$MOCK_LOG" | tail -1 | python3 -I -c 'import json,sys; print(json.loads(json.load(sys.stdin)["body"])["note"])')
check "note: JSON object preserved as literal text" '[ $RC -eq 0 ] && [ "$body" = "$(cat literal.json)" ]'
python3 -I -c 'print("x"*80000)' > oversized.md
OUT="$(tools/oma.sh note "$TP" oversized.md 2>&1)"; RC=$?
check "note: oversized file rejected without duplicating it" '[ $RC -ne 0 ] && [[ "$OUT" == *"original file unchanged"* ]] && ! compgen -G ".oma/note.*"'
for reply in '[200,{"ok":true,"stored":false,"degraded":true}]' '[202,{"accepted":true,"stored":false}]' \
             '[409,{"error":"too_many_notes"}]' '[200,"broken"]' '[200,{"ok":true}]' \
             '[200,{"ok":true,"id":5,"problem":"wrong"}]' '[500,{"ok":true,"id":5}]' null; do
  echo "$reply" > "$MOCK_LOG.note"
  before=$(grep -c /api/desk/note "$MOCK_LOG")
  OUT="$(tools/oma.sh note "$TP" plan.md 2>&1)"; RC=$?
  check "note: fail safely on $reply" '[ $RC -ne 0 ] && [[ "$OUT" == *"input retained"* ]] && cmp -s plan.md .oma/note.*/input && [ -f ".oma/leases/$TP" ] && [ "$(grep -c /api/desk/note "$MOCK_LOG")" -eq $((before+1)) ]'
  rm -rf .oma/note.*
done
echo '[202,{"accepted":true,"stored":false}]' > "$MOCK_LOG.note"
OUT="$(tools/oma.sh plan "$TP" - < plan.md 2>&1)"; RC=$?
check "plan: a database timeout keeps stdin and leaves delivery unknown" '[ $RC -ne 0 ] && [[ "$OUT" == *"delivery unknown (HTTP 202)"* && "$OUT" != *"not stored"* && "$OUT" != *"plan posted"* ]] && cmp -s plan.md .oma/note.*/input'
before=$(grep -c /api/desk/note "$MOCK_LOG")
OUT="$(python3 -I -c 'print("x"*4000)' | tools/oma.sh plan "$TP" - 2>&1)"; RC=$?
check "plan: prefix cannot cause silent clipping or overwrite earlier draft" '[ $RC -ne 0 ] && [[ "$OUT" == *"not sent"* ]] && [ "$(grep -c /api/desk/note "$MOCK_LOG")" -eq "$before" ] && [ "$(find .oma/note.* -name input | wc -l)" -eq 2 ]'
rm -f "$MOCK_LOG.note"
echo 55555555-5555-5555-5555-555555555555 > .oma/leases/Old.p
OUT="$(tools/oma.sh take Old.p 1 2>&1)"; RC=$?
check "take: a desk without the board answers not enabled (exit 2)" '[ $RC -eq 2 ] && [[ "$OUT" == *"not switched on on this desk yet"* ]]'
OUT="$(tools/oma.sh bundle $TP 2>&1)"; RC=$?
check "bundle: written, with the Uses line" '[ $RC -eq 0 ] && grep -q "uses note #77" .oma/bundles/$TP.lean && [[ "$OUT" == *"-- Uses: #77, #78"* ]]'
OUT="$(tools/oma.sh bundle Evil.p 2>&1)"; RC=$?
check "bundle: code that could run at compile time is never written" '[ $RC -ne 0 ] && [[ "$OUT" == *"forbidden code"* ]] && [ ! -f .oma/bundles/Evil.p.lean ]'
OUT="$(tools/oma.sh bundle Old.p 2>&1)"; RC=$?
check "bundle: a desk without the board answers not enabled (exit 2)" '[ $RC -eq 2 ] && [[ "$OUT" == *"not switched on"* ]]'
: > "$MOCK_LOG"
OUT="$(tools/oma.sh bundle $TP --check 2>&1)"; RC=$?
check "bundle --check: compiles each lemma" '[ $RC -eq 0 ] && [[ "$OUT" == *"#1 compiles"* ]] && [[ "$OUT" == *"#2 FAILS: unknown identifier"* ]]'
check "bundle --check: reports to the board" 'grep -q "\"op\": \"verify\", \"item\": \"1\", \"ok\": \"1\"" "$MOCK_LOG" && grep -q "\"op\": \"verify\", \"item\": \"2\", \"ok\": \"0\"" "$MOCK_LOG"'
{ cat "proofs/$TP.lean" | sed '/sorry/d'; printf '  trivial\n\n-- uses note #77 · board #1 step_bound · by @mate\nlemma step_bound : True := trivial\n-- uses note #78\n'; } > p.tmp && mv p.tmp "proofs/$TP.lean"
: > "$GH_LOG"
OUT="$(tools/oma.sh submit $TP 2>&1)"; RC=$?
check "submit: signed file carries teammate note references" \
  '[ $RC -eq 0 ] && grep "/api/submit" "$MOCK_LOG" | grep -q "uses note #77.*uses note #78" && [ ! -s "$GH_LOG" ]'

cd "$T/repo" || exit 1
check "clone: still a partial clone, never made shallow by any command" \
  '[ "$(git config remote.origin.promisor)" = true ] && [ "$(git rev-parse --is-shallow-repository)" = false ]'

echo; [ $FAILS -eq 0 ] && echo "ALL PASSED" || echo "$FAILS FAILED"
exit $FAILS
