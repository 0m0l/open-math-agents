#!/usr/bin/env bash
# More than one checking server (LEANFAST_URLS, tools/leanfast_boxes.sh) against a local origin, the mock site
# (tests/mock_site.py) and two mock checking servers (tests/mock_leanfast.py: boxes A and B, each its own state):
#   1. LEANFAST_URLS unset: LEANFAST_URL alone, as before (tools/leanfast_boxes.sh not even read: the run works without
#      it), every call on A, none on B
#   2. LEANFAST_URLS "A,B": a claim's box is its slot (SHARD's number, LEANFAST_SLOT first) mod 2, every call of the
#      claim on that box: site-0 on A, site-1 on B, slot 3 on B; LEANFAST_URLS of one URL: that URL
#   3. the lane's box down: B unreachable, or B answering 503 to its capacity: this claim on A; both down: the lane's
#      own box kept (no claim sent anywhere); 3b. a 429 (box check or the claim's capacity): busy, not down, its
#      Retry-After waited out (bounded) and the same box kept; 4. LEANFAST_URLS parsing (spaces, newlines, empty
#      entries, a trailing /, twice, not a URL)
#   5. the site lane split: the claim job's box (lane site-1: B) in claim.json (lfBox), the work job's checks and the
#      land job's lookups on that box; without LEANFAST_URLS claim.json is as before (no lfBox); a work job whose
#      LEANFAST_URLS does not list the box (rented-lane's copy of rented-lane.yml before it passes the variable): nothing
#      sent anywhere (exit 9); the land job then: nothing looked up, every file back keeping its place
# Run: bash tests/test_site_multi_box.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
export MOCK_SITE="$fx/site" MOCK_LF_SECRET=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff
LTS1=$(printf '1%.0s' $(seq 64)); SLKEY=$(printf '2%.0s' $(seq 64))
export MOCK_LF_KEYS="{\"lts-1\": \"$LTS1\", \"lts-sitelane-1\": \"$SLKEY\"}"
LFA="$fx/lfa" LFB="$fx/lfb"
mkdir -p "$MOCK_SITE" "$LFA" "$LFB"
MOCK_PORT_FILE="$fx/site.port" python3 -I "$here/tests/mock_site.py" 0 & MOCK=$!
MOCK_LF="$LFA" MOCK_PORT_FILE="$fx/a.port" python3 -I "$here/tests/mock_leanfast.py" 0 & MOCKA=$!
MOCK_LF="$LFB" MOCK_PORT_FILE="$fx/b.port" python3 -I "$here/tests/mock_leanfast.py" 0 & MOCKB=$!
trap 'kill $MOCK $MOCKA $MOCKB 2>/dev/null; rm -rf "$fx"' EXIT
for _ in $(seq 1 100); do [[ -s $fx/site.port && -s $fx/a.port && -s $fx/b.port ]] && break; sleep 0.05; done
PORT=$(cat "$fx/site.port" 2>/dev/null); APORT=$(cat "$fx/a.port" 2>/dev/null); BPORT=$(cat "$fx/b.port" 2>/dev/null)
[[ $PORT =~ ^[0-9]+$ && $APORT =~ ^[0-9]+$ && $BPORT =~ ^[0-9]+$ ]] || { echo "FAIL: the mock servers did not start" >&2; exit 1; }
A="http://127.0.0.1:$APORT" B="http://127.0.0.1:$BPORT" DOWN="http://127.0.0.1:9"
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc NO_PROXY=127.0.0.1,localhost no_proxy=127.0.0.1,localhost
export BATCH_LIST_SHARE=0 BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 SITE_LIST_RETRY_SECONDS=0 SITE_MAIN_SYNC=0
export LEANFAST_URL=$A LEANFAST_KEY_ID=lts-1 LEANFAST_SECRET=$LTS1 SITE_REMOTE_WAVES=1 LEANFAST_PROBE_SECONDS=5
export SITE_SPLIT_MAIN_URL="file://$fx/origin.git"
unset OMA_NO_LOCAL_CHECKS SITE_NO_LOCAL_LEAN SITE_SPLIT LEANFAST_URLS LEANFAST_SLOT SHARD
up=0
for _ in $(seq 1 50); do curl -s -o /dev/null "$OMA_SITE/api/queue" && curl -s -o /dev/null "$A/v1/health" && curl -s -o /dev/null "$B/v1/health" && { up=1; break; }; sleep 0.2; done
(( up )) || { echo "FAIL: the mock servers did not answer" >&2; exit 1; }

mkdir -p "$fx/bin"
# gh: an empty search (no open batch); the split's land job: the work run of rented-lane.yml ($fx/runs.json), its
# artifact ($fx/arts.json, $fx/art.zip), the claim's run's jobs
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" search/issues "* ]]; then jq -r "\${!#}" <<< '{"total_count": 0, "incomplete_results": false, "items": []}'; exit \$?; fi
case "\$*" in
  "api repos/o/r/actions/runs/77/jobs?per_page=100") echo '{"jobs": [{"name": "site-claim", "status": "completed"}, {"name": "site-land", "status": "in_progress"}]}'; exit ;;
  "api repos/o/r/actions/workflows/rented-lane.yml/runs?event=workflow_dispatch&branch=rented-lane&created=%3E%3D"*"&per_page=100") cat "$fx/runs.json"; exit ;;
  "api repos/o/r/actions/runs/"[0-9]*"/artifacts?per_page=100") cat "$fx/arts.json"; exit ;;
  "api repos/o/r/actions/runs/"[0-9]*) id=\${*##*/}; jq -e --argjson i "\$id" '.workflow_runs[] | select(.id == \$i)' "$fx/runs.json" || exit 1; exit ;;
  "api repos/o/r/actions/artifacts/"[0-9]*"/zip") cat "$fx/art.zip"; exit ;;
esac
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"; export PATH="$fx/bin:$PATH"
# no check here, ever (land mode: the server's accept lands): a call fails the case
printf '%s\n' '#!/usr/bin/env bash' "echo \"\$*\" >> '$fx/calls'; exit 1" > "$fx/check.sh"; chmod +x "$fx/check.sh"; export CHECK="$fx/check.sh"

setup() {
  local m w f
  for m in "$A" "$B"; do curl -sf -o /dev/null -X POST "$m/mock/reset" || fail "a mock checking server did not start a new case"; done
  rm -rf "$fx/origin.git" "$fx/seed" "$fx/ws"* "$fx/bc"* "${MOCK_SITE:?}"/* "${LFA:?}"/* "${LFB:?}"/* "$fx/groups" "$fx/calls" \
    "$fx/claim.json" "$fx/out" "$fx/result.json" "$fx/runs.json" "$fx/arts.json" "$fx/art.zip" "$fx/zip" "$fx/repo"
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  git -C "$fx/origin.git" config uploadpack.allowFilter true; git -C "$fx/origin.git" config uploadpack.allowAnySHA1InWant true
  mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/data"; echo '{}' > "$fx/seed/data/catalog.json"
  echo "s2" > "$fx/seed/statements/s2.lean"; echo "s3" > "$fx/seed/statements/s3.lean"
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" git -C "$fx/seed" commit -qm main
  git -C "$fx/seed" push -q "file://$fx/origin.git" main
  for w in ws ws-claim ws-work ws-land; do
    f=blob:none; [[ $w != ws-work ]] || f=tree:0
    git clone -q --filter=$f --no-checkout "file://$fx/origin.git" "$fx/$w" 2>/dev/null; git -C "$fx/$w" checkout -q main
  done
  mkdir -p "$fx/repo/tools"
  cp "$here/tools/site_batch.sh" "$here/tools/site_batch_remote.sh" "$here/tools/site_split.sh" "$here/tools/batch_lib.sh" \
    "$here/tools/leanfast.py" "$here/tools/leanfast_boxes.sh" "$fx/repo/tools/"
  echo true > "$MOCK_SITE/live"; : > "$MOCK_SITE/report_releases"
  echo "lts-1:lts-sitelane-1" > "$LFA/read_grants"; echo "lts-1:lts-sitelane-1" > "$LFB/read_grants"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
}
ago() { date -u -d "@$(( $(date +%s) - $1 ))" +%Y-%m-%dT%H:%M:%S.%3NZ; }
cid() { echo "c$(date -u -d "@$(( $(date +%s) - $1 ))" +%Y%m%d%H%M%S)$2"; }
claim() {   # "<seq> <path> <handle> <content>" lines -> the mock site's next claim (one submission each)
  local seq p h c out="" b s k=0 cl
  while read -r seq p h c; do
    k=$(( k + 1 )); b=$(printf '%s' "$c" | git hash-object --stdin); s=$(printf '%s' "$c" | sha256sum | cut -d' ' -f1)
    cl=$(jq -nc --arg a "$(cid 3000 10)" '[$a]')
    out+=$(jq -nc --argjson q "$seq" --arg p "$p" --arg h "$h" --arg c "$c" --arg b "$b" --arg s "$s" --arg at "$(ago $(( 3600 - k )))" --argjson cl "$cl" \
      '{seq: $q, path: $p, gitBlob: $b, sha256: $s, content: $c, handle: $h, receivedAt: $at, submission: ("s" + ($q | tostring)), group: [$q], agent: "a", model: "m", claims: $cl, slow: 0, attempts: 1, runnerFaults: 0}')
    out+=$'\n'
  done
  jq -sc '.' <<< "$out" > "$MOCK_SITE/claim.json"
}
two() { claim <<'EOF'
11 proofs/s2.lean alice p-s2
12 statements/n1.lean bob n1
EOF
}
run() { RC=0; WS="$fx/ws" BC="$fx/bc" LANES=2 SITE_REMOTE_ACCEPT=land bash "$fx/repo/tools/site_batch.sh" > "$fx/out" 2> "$fx/err" || RC=$?; return $(( RC == 6 ? 0 : RC )); }
# calls <box dir> [<method> <path prefix>]: the requests that box had (those of a method and path, else all)
calls() { [[ -s $1/calls.log ]] || { echo 0; return; }; jq -s --arg m "${2:-}" --arg p "${3:-}" '[.[] | select(($m == "" or .method == $m) and (.path | startswith($p)))] | length' "$1/calls.log"; }
posts() { if [[ -s $1/posts.log ]]; then grep -c . "$1/posts.log"; else echo 0; fi; }
landed() { git --git-dir="$fx/origin.git" log --format=%s "$main0..main" | grep -c '^\[site\]' || true; }
reported() { jq -r --argjson s "$1" 'select(.seq == $s) | .outcome + " " + (.sha // .reason // "")' "$MOCK_SITE/reports.log" 2>/dev/null | tail -1; }
id_of() { printf '%s' "${1%/}" | sha256sum | cut -c1-16; }
# all_on <case> <box dir> <other box dir>: the claim landed, its capacity and POST on that box, nothing on the other
all_on() {
  (( RC == 0 && $(landed) == 1 )) || fail "$1: rc $RC, landed $(landed): $(tail -4 "$fx/err")"
  (( $(calls "$2" GET /v1/capacity) >= 1 && $(posts "$2") == 1 )) || fail "$1: the claim not on its box: $(calls "$2" GET /v1/capacity) capacity, $(posts "$2") POSTs"
  (( $(calls "$3") == 0 )) || fail "$1: $(calls "$3") requests on the other box"
  [[ ! -e $fx/calls ]] || fail "$1: checked here"
}

# 1. LEANFAST_URLS unset: as before. tools/leanfast_boxes.sh not read (the run works without the file), every call on
# A (LEANFAST_URL), no box chosen or logged
setup; two; rm -f "$fx/repo/tools/leanfast_boxes.sh"
SHARD=site-1 run
all_on "1 (no LEANFAST_URLS)" "$LFA" "$LFB"
! grep -q 'checking server: box\|LEANFAST_URLS' "$fx/err" || fail "1: a box chosen without LEANFAST_URLS: $(grep 'checking server' "$fx/err")"
CAP1=$(calls "$LFA" GET /v1/capacity)   # (the capacity calls of a claim as on main: nothing asked to choose a box)
# (LEANFAST_URLS empty: the same)
setup; two; rm -f "$fx/repo/tools/leanfast_boxes.sh"
LEANFAST_URLS="" SHARD=site-1 run
all_on "1b (LEANFAST_URLS empty)" "$LFA" "$LFB"

# 2. two boxes: each claim on its lane's box, every call of it there
setup; two; LEANFAST_URLS="$A,$B" SHARD=site-0 run
all_on "2 site-0" "$LFA" "$LFB"
grep -q "checking server: box 1 of 2 (LEANFAST_URLS, slot 0, id $(id_of "$A"))" "$fx/err" || fail "2 site-0: the box not logged: $(grep 'checking server' "$fx/err")"
setup; two; LEANFAST_URLS="$A,$B" SHARD=site-1 run
all_on "2 site-1" "$LFB" "$LFA"
[[ $(reported 11) == "landed "* && $(reported 12) == "landed "* ]] || fail "2 site-1: reported $(reported 11) / $(reported 12)"
# (a loop shard's number; LEANFAST_SLOT before SHARD)
setup; two; LEANFAST_URLS="$A $B" SHARD=3 run
all_on "2 shard 3" "$LFB" "$LFA"
setup; two; LEANFAST_URLS="$A,$B" LEANFAST_SLOT=site-2 SHARD=site-1 run
all_on "2 slot site-2" "$LFA" "$LFB"
# (one URL a line, every line read; an empty entry, A,,B, skipped: B is still box 2)
setup; two; LEANFAST_URLS="$A"$'\n'"$B" SHARD=site-1 run
all_on "2 newline list" "$LFB" "$LFA"
setup; two; LEANFAST_URLS="$A,,$B" SHARD=site-1 run
all_on "2 A,,B" "$LFB" "$LFA"
grep -q "checking server: box 2 of 2 (LEANFAST_URLS, slot 1" "$fx/err" || fail "2 A,,B: $(grep 'checking server' "$fx/err")"
# (CRLF lines, as pasted into the variable's textarea: every box kept)
setup; two; LEANFAST_URLS="$A"$'\r\n'"$B"$'\r\n' SHARD=site-1 run
all_on "2 CRLF list" "$LFB" "$LFA"
grep -q "checking server: box 2 of 2 (LEANFAST_URLS, slot 1" "$fx/err" || fail "2 CRLF: $(grep 'checking server' "$fx/err")"
# (no slot at all: box 1)
setup; two; LEANFAST_URLS="$A,$B" run
all_on "2 no slot" "$LFA" "$LFB"
# (one URL in LEANFAST_URLS: that one, whatever LEANFAST_URL says; nothing asked to choose it)
setup; two; LEANFAST_URL=$DOWN LEANFAST_URLS="$B" SHARD=site-0 run
all_on "2 one URL" "$LFB" "$LFA"
(( $(calls "$LFB" GET /v1/capacity) == CAP1 )) || fail "2 one URL: $(calls "$LFB" GET /v1/capacity) capacity calls, $CAP1 without LEANFAST_URLS"

# 3. the lane's box down: this claim on the other one; the next claim asks its own box again
setup; two; LEANFAST_URLS="$A,$DOWN" SHARD=site-1 run
all_on "3 unreachable" "$LFA" "$LFB"
grep -q 'checking server: box 2 of 2 did not answer usably: box 1 for this claim' "$fx/err" || fail "3: the fallback not logged: $(grep 'checking server' "$fx/err")"
setup; two; : > "$LFB/capdown"; LEANFAST_URLS="$A,$B" SHARD=site-1 run
all_on "3 503" "$LFA" "/nonexistent"
(( $(calls "$LFB") == 1 && $(calls "$LFB" GET /v1/capacity) == 1 && $(posts "$LFB") == 0 )) || fail "3 503: box B had $(calls "$LFB") requests, $(posts "$LFB") POSTs"
grep -q 'box 2 of 2: HTTP 503 to its capacity' "$fx/err" || fail "3 503: not logged: $(grep 'checking server' "$fx/err")"
# (B back: the next claim of lane site-1 on B again)
rm -f "$LFB/capdown"; claim <<< "13 statements/n2.lean carol n2"; nb=$(posts "$LFB"); na=$(posts "$LFA"); LEANFAST_URLS="$A,$B" SHARD=site-1 run
(( RC == 0 && $(posts "$LFB") == nb + 1 && $(posts "$LFA") == na )) || fail "3: the next claim not on its own box again: rc $RC, B $(posts "$LFB") A $(posts "$LFA")"
# (box A, the lane's own, down: site-0 on B)
setup; two; : > "$LFA/capdown"; LEANFAST_URLS="$A,$B" SHARD=site-0 run
(( RC == 0 && $(landed) == 1 && $(posts "$LFB") == 1 && $(posts "$LFA") == 0 )) || fail "3 A down: rc $RC, landed $(landed), B $(posts "$LFB") A $(posts "$LFA")"
# (an auth refusal, 401 (the hosted key not on box B): this claim on A, said loudly, box by number, no URL)
setup; two; echo 2 > "$LFB/auth401"; LEANFAST_URLS="$A,$B" SHARD=site-1 run   # (2: the client's own retry of a 401 too)
all_on "3 401" "$LFA" "/nonexistent"
(( $(posts "$LFB") == 0 )) || fail "3 401: sent to B"
grep -q 'leanfast box 2 of 2: HTTP 401 to its capacity: key missing on this box?' "$fx/err" && grep -q '^::warning title=leanfast box 2::HTTP 401' "$fx/err" &&
  ! grep -q "127.0.0.1:$BPORT\|127.0.0.1:$APORT" "$fx/err" || fail "3 401: not logged loudly, or a URL logged: $(grep -i 'leanfast box\|checking server' "$fx/err")"
# (every box down: the lane's own kept, nothing sent anywhere, nothing landed: as with one server down)
setup; two; : > "$LFA/capdown"; : > "$LFB/capdown"; LEANFAST_URLS="$A,$B" SHARD=site-1 run
grep -q 'checking server: no box answered: box 2 (this lane.s own) kept' "$fx/err" || fail "3 all down: not logged: $(grep 'checking server' "$fx/err")"
(( $(posts "$LFA") == 0 && $(posts "$LFB") == 0 && $(landed) == 0 )) || fail "3 all down: sent or landed: A $(posts "$LFA") B $(posts "$LFB") landed $(landed)"
(( $(calls "$LFA" GET /v1/capacity) == 1 && $(calls "$LFB" GET /v1/capacity) >= 2 )) || fail "3 all down: capacity calls A $(calls "$LFA" GET /v1/capacity) B $(calls "$LFB" GET /v1/capacity)"

# 3b. a 429 is a busy box, never a down one: its Retry-After waited out (LEANFAST_429_WAIT at most), the same box kept.
# On the box check: site-1's box B answers 429 (Retry-After 2): the claim on B after the wait, nothing on A
setup; two; echo 1 > "$LFB/cap429"; echo 2 > "$LFB/retryafter"; t0=$SECONDS; LEANFAST_URLS="$A,$B" SHARD=site-1 run
all_on "3b 429 box check" "$LFB" "$LFA"
grep -q 'HTTP 429 to its capacity (busy, not down): its Retry-After waited out (2s), the same box kept' "$fx/err" || fail "3b: the wait not logged: $(grep 'checking server' "$fx/err")"
(( SECONDS - t0 >= 2 )) || fail "3b: the Retry-After not waited out ($(( SECONDS - t0 )) s)"
# (on the claim's own capacity call, after a box check that passed: waited out, the same box asked again, the claim on B)
setup; two; echo 1 > "$LFB/cap429"; echo 1 > "$LFB/cap429skip"; echo 1 > "$LFB/retryafter"; LEANFAST_URLS="$A,$B" SHARD=site-1 run
all_on "3b 429 claim's capacity" "$LFB" "$LFA"
grep -q "HTTP 429 to the claim's capacity (busy, not down): its Retry-After waited out (1s), the same box asked again" "$fx/err" || fail "3b claim: not logged: $(grep 'checking server' "$fx/err")"
(( $(calls "$LFB" GET /v1/capacity) >= 3 )) || fail "3b claim: B asked $(calls "$LFB" GET /v1/capacity) times"
# (a long Retry-After: LEANFAST_429_WAIT bounds the wait)
setup; two; echo 1 > "$LFB/cap429"; echo 500 > "$LFB/retryafter"; t0=$SECONDS; LEANFAST_429_WAIT=1 LEANFAST_URLS="$A,$B" SHARD=site-1 run
all_on "3b bounded" "$LFB" "$LFA"
grep -q 'Retry-After waited out (1s)' "$fx/err" && (( SECONDS - t0 < 120 )) || fail "3b bounded: $(grep 'checking server' "$fx/err")"
# (one server, LEANFAST_URLS unset: as before, no wait of this file's, one capacity call)
setup; two; echo 1 > "$LFA/cap429"; rm -f "$fx/repo/tools/leanfast_boxes.sh"; run
! grep -q 'busy, not down' "$fx/err" && (( $(calls "$LFA" GET /v1/capacity) == 1 && $(calls "$LFB") == 0 )) || fail "3b one server: $(grep 'checking server' "$fx/err"), A capacity $(calls "$LFA" GET /v1/capacity)"

# 4. LEANFAST_URLS parsing: commas and spaces, a trailing /, a URL twice, an entry that is not a URL (left out, logged)
out=$(log() { echo "log: $*"; }; LEANFAST_URLS=" $A/ ,, $B"$'\n'"$A not-a-url;rm"$'\n\n'"http://x/\$(id)" ; source "$here/tools/leanfast_boxes.sh"; lf_boxes 2>&1)
[[ $(grep -v '^log:' <<< "$out") == "$A"$'\n'"$B" && $(grep -c '^log:' <<< "$out") == 2 ]] || fail "4: lf_boxes: $out"
for s in "site-0:0" "site-11:11" "7:7" ":0" "gate:0" "site-007:7"; do
  got=$(SHARD=${s%%:*}; unset LEANFAST_SLOT; source "$here/tools/leanfast_boxes.sh"; lf_slot)
  [[ $got == "${s##*:}" ]] || fail "4: slot of '${s%%:*}': $got"
done

# 5. The site lane split. run_claim/run_work/run_land as tests/test_site_lane_split.sh (the work job with the rented
# runner's own key)
sb() { bash "$fx/repo/tools/site_batch.sh"; }
run_claim() {
  RC=0; rm -f "$fx/out" "$fx/claim.json"
  WS="$fx/ws-claim" BC="$fx/bc-claim" SITE_SPLIT=claim SITE_SPLIT_CLAIM="$fx/claim.json" SITE_SPLIT_OUT="$fx/out" \
    SITE_DEADLINE=$(( $(date +%s) + 8400 )) sb > /dev/null 2> "$fx/err.claim" || RC=$?
  SHA=$(sed -n 's/^sha256=//p' "$fx/out" 2>/dev/null); CL=$(sed -n 's/^claim=//p' "$fx/out" 2>/dev/null)
  RCPTS=$(sed -n 's/^receipts=//p' "$fx/out" 2>/dev/null); NLOC=$(sed -n 's/^needloc=//p' "$fx/out" 2>/dev/null); CORR="77-1-$CL"
}
run_work() {
  RC=0; rm -f "$fx/result.json"
  LEANFAST_KEY_ID=lts-sitelane-1 LEANFAST_SECRET=$SLKEY WS="$fx/ws-work" BC="$fx/bc-work" SITE_SPLIT=work SITE_SPLIT_CLAIM="$fx/claim.json" \
    SITE_SPLIT_SHA256="$SHA" SITE_SPLIT_RESULT="$fx/result.json" sb > /dev/null 2> "$fx/err.work" || RC=$?
}
run_land() {
  RC=0
  jq -nc --arg t "rented-lane $CORR" --arg c "${WORK:-success}" '{total_count: 1, workflow_runs: [{id: 9001, display_title: $t, head_branch: "rented-lane",
    event: "workflow_dispatch", path: ".github/workflows/rented-lane.yml", status: "completed", conclusion: $c, repository: {full_name: "o/r"}, head_repository: {full_name: "o/r"}}]}' > "$fx/runs.json"
  rm -rf "$fx/zip" "$fx/art.zip"; mkdir -p "$fx/zip"
  if [[ -e $fx/result.json ]]; then
    cp "$fx/result.json" "$fx/zip/result.json"; (cd "$fx/zip" && zip -q "$fx/art.zip" result.json)
    jq -nc --argjson n "$(stat -c %s "$fx/art.zip")" '{total_count: 1, artifacts: [{id: 5, name: "site-result", size_in_bytes: $n, expired: false}]}' > "$fx/arts.json"
  else echo '{"total_count": 0, "artifacts": []}' > "$fx/arts.json"; fi
  WS="$fx/ws-land" BC="$fx/bc-land" SITE_SPLIT=land SITE_SPLIT_CLAIM="$fx/claim.json" SITE_SPLIT_SHA256="$SHA" \
    SITE_SPLIT_CLAIM_ID="$CL" SITE_SPLIT_RECEIPTS="$RCPTS" SITE_SPLIT_NEEDLOC="$NLOC" SITE_SPLIT_CORRELATION="$CORR" \
    SITE_SPLIT_OUT="$fx/land.out" SITE_SPLIT_POLL_SECONDS=1 SITE_DEADLINE=$(( $(date +%s) + 3000 )) sb > /dev/null 2> "$fx/err.land" || RC=$?
}
# 5a. LEANFAST_URLS unset: claim.json as before (no lfBox), every call on A
setup; two; run_claim
(( RC == 0 )) && [[ $SHA =~ ^[0-9a-f]{64}$ ]] || fail "5a claim: rc $RC $(tail -3 "$fx/err.claim")"
jq -e 'has("lfBox") | not' "$fx/claim.json" > /dev/null || fail "5a: lfBox without LEANFAST_URLS: $(jq -c .lfBox "$fx/claim.json")"
run_work; (( RC == 0 && $(posts "$LFA") == 1 && $(calls "$LFB") == 0 )) || fail "5a work: rc $RC, A $(posts "$LFA") B $(calls "$LFB"): $(tail -3 "$fx/err.work")"
run_land; (( RC == 0 && $(landed) == 1 && $(calls "$LFB") == 0 )) || fail "5a land: rc $RC, landed $(landed), B $(calls "$LFB"): $(tail -3 "$fx/err.land")"
# 5b. two boxes, lane site-1: the claim job's box B in claim.json; the work job's POSTs and the land job's lookups on B
setup; two; LEANFAST_URLS="$A,$B" LEANFAST_SLOT=site-1 run_claim
(( RC == 0 )) && [[ $(jq -r .lfBox "$fx/claim.json") == "$(id_of "$B")" ]] || fail "5b claim: rc $RC, lfBox $(jq -c .lfBox "$fx/claim.json" 2>/dev/null): $(tail -3 "$fx/err.claim")"
(( $(calls "$LFB" GET /v1/capacity) >= 1 && $(posts "$LFA") == 0 && $(posts "$LFB") == 0 )) || fail "5b claim: capacity on B $(calls "$LFB" GET /v1/capacity)"
na=$(calls "$LFA")
LEANFAST_URLS="$A,$B" run_work
(( RC == 0 && $(posts "$LFB") == 1 && $(posts "$LFA") == 0 && $(calls "$LFA") == na )) || fail "5b work: rc $RC, B $(posts "$LFB") A $(posts "$LFA"): $(tail -3 "$fx/err.work")"
jq -e 'select(.method == "POST" and (.path | startswith("/v1/batches")) and .key != "lts-sitelane-1")' "$LFB/calls.log" > /dev/null && fail "5b work: a POST with another key"
LEANFAST_URLS="$B $A" run_land   # (the list in another order: the box found by its id, never by its place)
(( RC == 0 && $(landed) == 1 && $(calls "$LFA") == na )) || fail "5b land: rc $RC, landed $(landed), A $(calls "$LFA"): $(tail -3 "$fx/err.land")"
jq -e 'select(.key == "lts-1" and .method == "GET" and (.path | startswith("/v1/batches/b_")))' "$LFB/calls.log" > /dev/null || fail "5b land: no lookup on B"
[[ $(reported 11) == "landed "* && $(reported 12) == "landed "* ]] || fail "5b land: reported $(reported 11) / $(reported 12)"
# 5c. the work job without LEANFAST_URLS (LEANFAST_URL is A): the claim's box is not its: nothing sent anywhere, exit 9;
# the land job without it either: nothing looked up, nothing landed, every file back keeping its place
setup; two; LEANFAST_URLS="$A,$B" LEANFAST_SLOT=site-1 run_claim
na=$(calls "$LFA"); nb=$(calls "$LFB")
run_work
(( RC == 9 && $(posts "$LFA") == 0 && $(posts "$LFB") == 0 && $(calls "$LFA") == na && $(calls "$LFB") == nb )) || fail "5c work: rc $RC, A $(posts "$LFA") B $(posts "$LFB")"
grep -q "the claim job's box (id $(id_of "$B")) is not one of this job's" "$fx/err.work" || fail "5c work: not logged: $(tail -3 "$fx/err.work")"
rm -f "$fx/result.json"; WORK=failure run_land
(( $(landed) == 0 && $(calls "$LFA") == na && $(calls "$LFB") == nb )) || fail "5c land: landed $(landed), A $(calls "$LFA") B $(calls "$LFB")"
[[ $(reported 11) == defer* && $(reported 12) == defer* ]] || fail "5c land: reported $(reported 11) / $(reported 12)"
# 5d. the claim job's box down (B): the claim on A, claim.json says A; the work job sends there
setup; two; : > "$LFB/capdown"; LEANFAST_URLS="$A,$B" LEANFAST_SLOT=site-1 run_claim
[[ $(jq -r .lfBox "$fx/claim.json") == "$(id_of "$A")" ]] || fail "5d claim: lfBox $(jq -c .lfBox "$fx/claim.json" 2>/dev/null)"
LEANFAST_URLS="$A,$B" run_work
(( RC == 0 && $(posts "$LFA") == 1 && $(posts "$LFB") == 0 )) || fail "5d work: rc $RC, A $(posts "$LFA") B $(posts "$LFB")"

if (( FAILS )); then echo "site multi box: $FAILS FAILED"; exit 1; fi
echo "site multi box: all passed"
