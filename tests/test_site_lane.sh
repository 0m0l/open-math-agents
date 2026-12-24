#!/usr/bin/env bash
# tools/site_lane.sh (batch-pr.yml's "site-<n>" jobs) against a mock site (tests/mock_site.py) and a stub
# tools/site_batch.sh: claims back to back while the queue is long, each with the lane's list of open batches, the loop's
# deadline rule and landing gap; nothing claimed while the queue is short, and the lane stops after a while; a claim
# with nothing to check is followed by the next at once, up to a bound; receipt numbers reused stop the lane with an
# error annotation; why the lane stopped is written to SITE_LANE_END_FILE. The workflow runs each lane as a run of its
# own (input lane, its own concurrency group): the loop's shard 0 starts the lanes, a lane whose time ran out starts its
# next run, and the loop's restart does not count the lanes' runs (the steps' scripts run against a stub gh).
# Run: bash tests/test_site_lane.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 BATCH_LIST_SHARE=0   # (each lists by itself, tests/test_open_share.sh covers sharing)
export LANE_DISPATCH_CHECK_SECONDS=0   # (the check of a dispatched lane's run at once: tests/test_lane_dispatch.sh covers its wait)
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done
echo true > "$MOCK_SITE/live"

mkdir -p "$fx/bin" "$fx/repo/tools" "$fx/ws"
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" search/issues "* ]]; then u=-; for a in "\$@"; do [[ \$a == *"updated:>="* ]] && u=\${a##*updated:>=}; done
  echo "x \$u" >> "$fx/searches"; [[ -e "$fx/search_sleep" ]] && sleep 1   # (the search's updated:>= bound recorded)
  # (\$fx/listfail: every listing's first search fails, from the third search on; the searches of the batches updated
  # since a list, updated:>=, still answer)
  [[ -e "$fx/listfail" && \$u == - ]] && (( \$(wc -l < "$fx/searches") > 2 )) && { echo "HTTP 403: secondary rate limit (test)" >&2; exit 1; }
  [[ -e "$fx/searchfail" ]] && { echo "HTTP 403: secondary rate limit (test)" >&2; exit 1; }
  f="$fx/search.json"; [[ -e "$fx/search2.json" ]] && (( \$(wc -l < "$fx/searches") > 2 )) && f="$fx/search2.json"   # (from the third search)
  jq -r "\${!#}" "\$f"; exit \$?; fi
# (3e to 3g: .github/site-ax-stop.sh. .github on main: the stop axstop, the replay's summary axreplay; the hold's tag, axhold.
# axfail: nothing can be read; axputfail: the stop cannot be written; axlost: the hold is made and the answer lost;
# axdelfail: it cannot be taken away)
p=" \$* "; q=""; for a in "\$@"; do [[ \$q != --jq ]] || jqf=\$a; q=\$a; done
if [[ \$p == *" repos/o/r/contents/.github?ref=main "* ]]; then echo read >> "$fx/axcalls"; [[ -e "$fx/axfail" ]] && exit 1
  { echo land-audit \$GITHUB_SHA; [[ ! -e "$fx/axstop" ]] || echo site-ax-lane-stop \$GITHUB_SHA
    [[ ! -e "$fx/axreplay" ]] || echo site-ax-replay "\$(git hash-object "$fx/axreplay")"; } | jq -R 'split(" ") | {name: .[0], sha: .[1]}' | jq -s . | jq -r "\$jqf"; exit; fi
if [[ \$p == *" repos/o/r/git/blobs/"* ]]; then echo blob >> "$fx/axcalls"; [[ ! -e "$fx/axfail" ]] || exit 1; cat "$fx/axreplay"; exit; fi
if [[ \$p == *" -X PUT repos/o/r/contents/.github/site-ax-lane-stop -f branch=main "* ]]; then echo write >> "$fx/axcalls"
  [[ -e "$fx/axputfail" || -e "$fx/axstop" ]] && exit 1
  for a in "\$@"; do [[ \$a != content=* ]] || base64 -d <<< "\${a#content=}" > "$fx/axstop"; done; exit 0; fi
if [[ \$p == *" repos/o/r/git/tags -f tag=oma-site-ax/in-use -f object=\$GITHUB_SHA "* ]]; then echo tag >> "$fx/axcalls"; echo "\$*" >> "$fx/axnote"; echo "\$\$ \$*" | sha1sum | jq -R '{sha: .[0:40]}' | jq -r "\$jqf"; exit; fi
if [[ \$p == *" repos/o/r/git/refs -f ref=refs/tags/oma-site-ax/in-use -f sha="* ]]; then echo hold >> "$fx/axcalls"
  ( set -C; echo "\${p##*-f sha=}" | tr -d ' ' > "$fx/axhold" ) 2> /dev/null || { echo '{"message":"Reference already exists"}'; exit 1; }
  [[ ! -e "$fx/axlost" ]] || exit 1; exit 0; fi
if [[ \$p == *" -X DELETE repos/o/r/git/refs/tags/oma-site-ax/in-use "* ]]; then echo free >> "$fx/axcalls"; [[ ! -e "$fx/axdelfail" ]] && rm "$fx/axhold"; exit; fi
if [[ \$p == *" repos/o/r/git/ref/tags/oma-site-ax/in-use "* ]]; then jq -R '{object: {sha: .}}' "$fx/axhold" 2> /dev/null | jq -er "\$jqf" || { echo '{"message":"Not Found"}'; echo "gh: Not Found (HTTP 404)" >&2; exit 1; }; exit 0; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"; export PATH="$fx/bin:$PATH" AX_STOP_PAUSE=0 GITHUB_SHA=1111111111111111111111111111111111111111
# one open batch, opened long ago, listing its file
cat > "$fx/search.json" <<'EOF'
{"total_count": 1, "incomplete_results": false, "items": [{"number": 7, "title": "[batch] 1 files", "user": {"login": "bob"},
 "created_at": "2026-11-01T00:00:00Z", "updated_at": "2026-11-01T00:00:00Z", "body": "| `proofs/x.lean` | x |"}]}
EOF
cp "$here/tools/site_lane.sh" "$here/tools/batch_lib.sh" "$fx/repo/tools/"
# the stub claim: records what it was given, then behaves as $fx/mode says (exit code, landed count)
cat > "$fx/repo/tools/site_batch.sh" <<EOF
#!/usr/bin/env bash
n=\$(( \$(cat "$fx/calls" 2>/dev/null || echo 0) + 1 )); echo "\$n" > "$fx/calls"
printf '%s %s %s %s %s\n' "\${SITE_DEADLINE:-none}" "\${SITE_OPEN_QUEUE_AT:-none}" "\${BATCH_PUSH_GAP:-none}" "\${BC}" \
  "\$( [[ -r \${SITE_OPEN_QUEUE:-/none} ]] && cat "\$SITE_OPEN_QUEUE" "\$SITE_OPEN_QUEUE.paths" | tr '\n\t' '  ' )" >> "$fx/given"
read -r rc landed < "$fx/mode"
case \$rc in
  5) echo "the site's receipt numbers are reused (its database restored?): receipt 3 landed on main as x; nothing lands until it is put right" >&2 ;;
  empty) echo "00:00:00 the site's queue is empty" >&2; rc=0 ;;
  refused) echo "open batches map: GitHub refused a fetch of heads (HTTP 429): no other one this map, those not here left unread" >&2
           mkdir -p "\$BATCH_MAP_KEEP"; printf 'oma-throttled 1 %s\n' "\$(date +%s)" > "\$BATCH_MAP_KEEP/.throttled"; rc=6 ;;
  9) echo "00:00:00 error: SITE_NO_LOCAL_LEAN=1 (no Lean on this runner) needs the checking server in land mode (...): nothing claimed, nothing checked" >&2 ;;
  forged) echo "00:00:00 statements/x.lean (receipt 1) times: checking server: nothing claimed" >&2
          echo "00:00:00 proofs/y.lean (receipt 2): rejected the site's queue is empty" >&2; rc=0 ;;
  remotelate) echo "00:00:00 the run's deadline is too near for the checking server to get this claim (SITE_CHECK_MAX 3600s, heads 300s, SITE_CLAIM_REMOTE_MIN 600s): nothing claimed" >&2; rc=0 ;;
  *) echo "00:00:00 claim c1\$n: 4 files, \$landed landed" >&2 ;;
esac
exit \$rc
EOF
lane() { rm -f "$fx/calls" "$fx/given" "$fx/searches" "$fx/why"; RC=0
  WS="$fx/ws" BC="$fx/bc" SITE_LANE_IDLE_SECONDS=1 SITE_LANE_ERROR_SECONDS=0 SITE_LANE_END_FILE="$fx/why" "$@" \
    bash "$fx/repo/tools/site_lane.sh" > "$fx/out" 2> "$fx/err" || RC=$?; }
calls() { cat "$fx/calls" 2>/dev/null || echo 0; }
why() { cat "$fx/why" 2>/dev/null || echo none; }

# 1. A long queue: claims back to back for the lane's time, each with the lane's list of open batches (listed once,
# not for every claim), the deadline after the lane's end (SITE_DEADLINE_AFTER_LOOP) and the landing gap.
echo '{"queued": 12000}' > "$MOCK_SITE/counts.json"; echo "0 2" > "$fx/mode"
t0=$(date +%s)
lane env SITE_LANE_SECONDS=3
(( RC == 0 )) || fail "the lane's exit: $RC ($(tail -3 "$fx/err"))"
(( $(calls) >= 3 )) || fail "claims back to back: $(calls) claims in 3 s"
[[ $(wc -l < "$fx/searches" 2>/dev/null) == 2 ]] || fail "the open batches listed once (two searches: by opening, then updated) for $(calls) claims: $(wc -l < "$fx/searches" 2>/dev/null) searches"
read -r d at gap bc listed < "$fx/given"
[[ $d =~ ^[0-9]+$ ]] && (( d - t0 >= 4200 && d - t0 <= 4210 )) || fail "the claim's deadline: $d (lane started $t0)"
[[ $at =~ ^[0-9]+$ ]] && (( at >= t0 && at <= t0 + 3 )) || fail "the list's time handed to the claim: $at"
[[ $gap == 150 ]] || fail "the landing gap: $gap"
[[ $bc == "$fx/bc.site" ]] || fail "the claim's work directory: $bc"
[[ $listed == *"7 bob 2026-11-01T00:00:00Z"*"proofs/x.lean"* ]] || fail "the list handed to the claim: $listed"
grep -q "site lane: $(calls) claims, $(( 2 * $(calls) )) files landed" "$fx/err" || fail "the lane's summary: $(tail -1 "$fx/err")"
[[ $(why) == time ]] || fail "why the lane stopped, its time out: $(why)"

# 1b. (18 Dec, site-0: 14,134 batches listed again for 28 minutes between two claims) the list kept between claims: the
# next claims' list (each claim here fails reading the map, exit 4, so the list is taken again before each) is the kept
# one brought up to date (one search of the batches updated since, not a listing: 2 searches), a batch opened since on
# it (#8), its time that search's start less SITE_LANE_LIST_LAG_SECONDS; SITE_LANE_LIST_KEEP_MINUTES=0: listed each time
jq '.items += [{number: 8, title: "[batch] 1 files", user: {login: "carol"}, created_at: "2026-12-18T00:00:00Z", updated_at: "2026-12-18T00:00:00Z", body: "| `proofs/z.lean` | z |"}] | .total_count = 2' \
  "$fx/search.json" > "$fx/search2.json"
echo "4 0" > "$fx/mode"; t0=$(date +%s)
lane env SITE_LANE_SECONDS=2 SITE_LANE_LIST_LAG_SECONDS=0
k=$(calls); s=$(wc -l < "$fx/searches" 2>/dev/null)
(( RC == 0 && k >= 3 )) && [[ $s == $(( k + 1 )) ]] || fail "the kept list: $k claims, $s searches (want $(( k + 1 )))"
read -r _ at1 _ _ l1 < <(sed -n 1p "$fx/given"); read -r _ at2 _ _ l2 < <(sed -n 2p "$fx/given")
(( at1 >= t0 && at1 <= t0 + 3 )) || fail "the kept list: the first list's time $at1 (from $t0)"
(( at2 >= at1 && at2 <= $(date +%s) )) || fail "the kept list: the time brought up to date $at2 (the first $at1)"
# (its time: the search's start less SITE_LANE_LIST_LAG_SECONDS, never before the kept list's own)
lane env SITE_LANE_SECONDS=2 SITE_LANE_LIST_LAG_SECONDS=100000
read -r _ at1 _ < <(sed -n 1p "$fx/given"); read -r _ at2 _ < <(sed -n 2p "$fx/given")
(( at2 == at1 )) || fail "the kept list, lag 100000 s: $at2, the first $at1"
[[ $l1 != *"8 carol"* && $l2 == *"7 bob"*"8 carol"*"proofs/z.lean"* && $l2 == *"7 proofs/x.lean"* ]] || fail "the kept list: $l1 / $l2"
grep -q "the list kept from .* brought up to date" "$fx/err" || fail "the kept list: no log line: $(grep 'open batches' "$fx/err" | head -3)"
lane env SITE_LANE_SECONDS=2 SITE_LANE_LIST_KEEP_MINUTES=0
k=$(calls); s=$(wc -l < "$fx/searches" 2>/dev/null)
(( k >= 2 )) && [[ $s == $(( 2 * k )) ]] || fail "SITE_LANE_LIST_KEEP_MINUTES=0: $k claims, $s searches (want $(( 2 * k )))"
# (19 Dec) each search brings the kept list up to date from the time the list was taken less 120 s, not from the last
# search's time: a batch the search index shows more than SITE_LANE_LIST_LAG_SECONDS late is still found by a later
# search (each search takes 1 s here, so the searches' own times move on)
touch "$fx/search_sleep"; echo "4 0" > "$fx/mode"
lane env SITE_LANE_SECONDS=8 SITE_LANE_LIST_LAG_SECONDS=0
rm -f "$fx/search_sleep"
read -r _ at1 _ < <(sed -n 1p "$fx/given"); want=$(date -u -d "@$(( at1 - 120 ))" +%Y-%m-%dT%H:%M:%SZ)
k=$(calls); ups=$(sed -n '3,$p' "$fx/searches" | awk '{print $2}' | sort -u)
(( RC == 0 && k >= 3 )) && [[ $ups == "$want" ]] || fail "the kept list searched from its own time ($want): $k claims, bounds $(echo $ups)"
rm -f "$fx/search2.json"; echo "0 2" > "$fx/mode"
# 1c. (19 Dec: GitHub's git slow, no shared list for an hour, every lane claim handed its files back, "the open batches
# could not be read (filing order)") no shared list can be had (every listing fails) and the kept list is over
# SITE_LANE_LIST_KEEP_MINUTES old (0 here): the kept list brought up to date (the search of the batches updated since
# its own time) while under SITE_LANE_LIST_KEEP_MAX_MINUTES, and handed to the claims; SITE_LANE_LIST_KEEP_MAX_MINUTES=0:
# not, and no claim
echo "4 0" > "$fx/mode"; touch "$fx/listfail"
lane env SITE_LANE_SECONDS=3 SITE_LANE_LIST_KEEP_MINUTES=0
k=$(calls)
(( RC == 0 && k >= 2 )) || fail "the kept list past its hour: $k claims"
grep -q "the open batches: no shared list could be had: 1, the list kept from .* min old) brought up to date" "$fx/err" ||
  fail "the kept list past its hour: no log line: $(grep 'open batches' "$fx/err" | tail -3)"
[[ $(sed -n 2p "$fx/given") == *"7 bob 2026-11-01T00:00:00Z"*"proofs/x.lean"* ]] || fail "the kept list past its hour, handed over: $(sed -n 2p "$fx/given")"
lane env SITE_LANE_SECONDS=3 SITE_LANE_LIST_KEEP_MINUTES=0 SITE_LANE_LIST_KEEP_MAX_MINUTES=0
(( RC == 0 && $(calls) == 1 )) || fail "SITE_LANE_LIST_KEEP_MAX_MINUTES=0: $(calls) claims (want 1: none once the list is gone)"
grep -q "the open batches could not all be listed: no claim until they are" "$fx/err" || fail "SITE_LANE_LIST_KEEP_MAX_MINUTES=0: $(grep 'open batches' "$fx/err" | tail -2)"
rm -f "$fx/listfail"
# 1d. No list at all (every search fails): no claim (a claim would only hand its files back), the lane looks again;
# SITE_LANE_CLAIM_WITHOUT_LIST=1: as before, the claim lists them itself
echo "0 2" > "$fx/mode"; touch "$fx/searchfail"
lane env SITE_LANE_SECONDS=3
(( RC == 0 && $(calls) == 0 )) || fail "no list: rc $RC, $(calls) claims (want none)"
grep -q "the open batches could not all be listed: no claim until they are (a claim would hand its files back)" "$fx/err" ||
  fail "no list: $(grep 'open batches' "$fx/err" | tail -2)"
[[ $(why) == time ]] || fail "no list: why the lane stopped: $(why)"
lane env SITE_LANE_SECONDS=2 SITE_LANE_CLAIM_WITHOUT_LIST=1
(( RC == 0 && $(calls) >= 1 )) && grep -q "the claim lists them itself" "$fx/err" || fail "SITE_LANE_CLAIM_WITHOUT_LIST=1: $(calls) claims"
[[ $(sed -n 1p "$fx/given") == *" none "* ]] || fail "SITE_LANE_CLAIM_WITHOUT_LIST=1: a list handed over: $(sed -n 1p "$fx/given")"
rm -f "$fx/searchfail"

# 2. A short queue: nothing claimed; the lane looks again, then stops once it has stayed short for the idle limit.
echo '{"queued": 10}' > "$MOCK_SITE/counts.json"
lane env SITE_LANE_SECONDS=30 SITE_LANE_MIN_QUEUED=500 SITE_LANE_IDLE_EXIT_MINUTES=0
(( RC == 0 && $(calls) == 0 )) || fail "a short queue: rc $RC, $(calls) claims"
grep -q "under 500 receipts for 0 minutes (10 now): the lane stops" "$fx/err" || fail "a short queue stops the lane: $(tail -2 "$fx/err")"
[[ $(why) == short ]] || fail "why the lane stopped, a short queue: $(why)"
# the queue's length unreadable (an older site): counted as long
rm -f "$MOCK_SITE/counts.json"
lane env SITE_LANE_SECONDS=2 SITE_LANE_IDLE_EXIT_MINUTES=0
(( $(calls) >= 1 )) || fail "the queue's length unreadable: no claim"
echo '{"queued": 12000}' > "$MOCK_SITE/counts.json"

# 3. Receipt numbers reused (exit 5): an error annotation on the run, and no further claim.
echo "5 0" > "$fx/mode"
lane env SITE_LANE_SECONDS=30
(( RC == 0 && $(calls) == 1 )) || fail "receipt numbers reused: rc $RC, $(calls) claims"
grep -q '^::error title=Site queue halted::site_batch.sh: .*receipt numbers are reused' "$fx/out" || fail "no error annotation: $(cat "$fx/out")"
[[ $(why) == halted ]] || fail "why the lane stopped, receipt numbers reused: $(why)"

# 3b. SITE_NO_LOCAL_LEAN=1 without the checking server in land mode (exit 9): an error annotation, the lane stops
# ("config": not started again by itself).
echo "9 0" > "$fx/mode"
lane env SITE_LANE_SECONDS=30
(( RC == 0 && $(calls) == 1 )) || fail "no local Lean, not land: rc $RC, $(calls) claims"
grep -q '^::error title=Site lane stopped::site_batch.sh: .*SITE_NO_LOCAL_LEAN=1' "$fx/out" || fail "no local Lean: no error annotation: $(cat "$fx/out")"
[[ $(why) == config ]] || fail "why the lane stopped, no local Lean: $(why)"
# 3c. The words the lane reads ("nothing claimed", "the site's queue is empty") count only as a whole line of the claim's
# own: inside another line (a file's text, a server's reason) they do not make the lane pause.
echo "forged 0" > "$fx/mode"
lane env SITE_LANE_SECONDS=2 SITE_LANE_IDLE_SECONDS=30
(( $(calls) >= 2 )) && ! grep -q "nothing to claim now" "$fx/err" || fail "a forged line made the lane pause: $(calls) claims, $(grep 'nothing to claim' "$fx/err")"

# 3d. The run's deadline too near for the checking server to get a claim (tools/site_batch.sh exits 0, nothing claimed):
# a later claim is only nearer it, so the lane ends (why time) after that one claim, never a claim loop to its end.
echo "remotelate 0" > "$fx/mode"; t0=$(date +%s)
lane env SITE_LANE_SECONDS=30 SITE_LANE_IDLE_SECONDS=30
(( RC == 0 && $(calls) == 1 && $(date +%s) - t0 < 20 )) || fail "the deadline too near for the checking server: rc $RC, $(calls) claims in $(( $(date +%s) - t0 )) s (want 1, at once)"
grep -q "too near for the checking server to get a claim: the lane ends" "$fx/err" || fail "the lane's end not logged: $(tail -2 "$fx/err")"
[[ $(why) == time ]] || fail "why the lane stopped, the deadline too near for the checking server: $(why)"

# 3e. SITE_AX_LANE: the lane it names, and no other, is given the new server's address and key, all three together, with
# every verdict checked here (SITE_REMOTE_CHECK_ONLY=1, check mode forced); anything missing or wrong: the usual server,
# as before, and one line that says why. No claim is ever given LEANFAST_AX_*, and no value is written to the log
echo "0 2" > "$fx/mode"
cp "$fx/repo/tools/site_batch.sh" "$fx/stub.keep"
python3 -I - "$fx/repo/tools/site_batch.sh" "$fx/remote" <<'EOF'
import sys
p, out = sys.argv[1:]
s = open(p).read().split("\n", 1)
line = ('printf "%s|" "$LEANFAST_URL" "$LEANFAST_KEY_ID" "$LEANFAST_SECRET" "${SITE_REMOTE_CHECK_ONLY:-0}" "$SITE_REMOTE_ACCEPT" '
        '"$SITE_REMOTE_FAULT" "$SITE_REMOTE_WAVES" "$SITE_ACCEPT_SHADOW" "$SITE_BATCH_MAX" "${SITE_REMOTE_WAIT_MAX:-unset}" '
        '"$(env | grep -c ^LEANFAST_AX_)" > "' + out + '"')
open(p, "w").write(s[0] + "\n" + line + "\n" + s[1])
EOF
mkdir -p "$fx/repo/.github"; cp "$here/.github/site-ax-stop.sh" "$fx/repo/.github/"
replay() { printf 'files=%s\nwrong=%s\nrerun_alone=%s\ndate=%s\n' "${1:-1000}" "${2:-0}" "${3:-12}" "${4:-2026-12-22}" > "$fx/axreplay"; }; replay
usual_s=$(printf 'ab%.0s' {1..32}); new_s=$(printf 'cd%.0s' {1..32})
# the lane site-5 with the new server set up, the arguments changing what they name (a busy machine: a lane whose second
# passed before its first claim says nothing about where a claim goes: again, with more time)
ax() { local s; for s in 1 5 20; do axrun "$s" "$@"; [[ ! -e $fx/remote ]] || return 0; done; }
axrun() { local s=$1; shift; rm -f "$fx/remote" "$fx/axcalls" "$fx/envs"
  lane env SITE_LANE_SECONDS="$s" SHARD=site-5 LEANFAST_URL=https://usual.example LEANFAST_KEY_ID=usual-key LEANFAST_SECRET="$usual_s" \
    SITE_REMOTE_WAVES=1 SITE_REMOTE_ACCEPT=land SITE_REMOTE_FAULT=defer SITE_ACCEPT_SHADOW=1 SITE_BATCH_MAX=200 SITE_NO_LOCAL_LEAN=0 \
    SITE_AX_LANE=site-5 LEANFAST_AX_URL=https://new.example:8443 LEANFAST_AX_KEY_ID=new-key LEANFAST_AX_SECRET="$new_s" "$@"; }
usual="https://usual.example|usual-key|$usual_s|0|land|defer|1|1|200|unset|0|"
ax
[[ $(cat "$fx/remote" 2>/dev/null) == "https://new.example:8443|new-key|$new_s|1|check|local|1|0|60|1800|0|" ]] || fail "SITE_AX_LANE: the claim was given $(cat "$fx/remote" 2>/dev/null)"
grep -q "every verdict of it is checked here" "$fx/err" || fail "SITE_AX_LANE: not said in the log"
ax SITE_BATCH_MAX=20 SITE_REMOTE_WAIT_MAX=900
[[ $(cat "$fx/remote" 2>/dev/null) == *"|20|900|0|" ]] || fail "SITE_AX_LANE: a smaller claim or a wait already set was changed: $(cat "$fx/remote" 2>/dev/null)"
for v in SITE_AX_LANE= SITE_AX_LANE=site-4 SITE_AX_LANE=site-55 "SITE_AX_LANE=site-5 "; do   # (off, or another lane: not a word)
  ax "$v"
  [[ $(cat "$fx/remote" 2>/dev/null) == "$usual" ]] || fail "$v: the claim was given $(cat "$fx/remote" 2>/dev/null)"
  ! grep -q SITE_AX_LANE "$fx/err" || fail "$v: $(grep SITE_AX_LANE "$fx/err")"
  [[ ! -e $fx/axcalls ]] || fail "$v: the stop was looked for with the switch off"
done
for v in LEANFAST_AX_URL= LEANFAST_AX_KEY_ID= LEANFAST_AX_SECRET= LEANFAST_AX_URL=http://new.example LEANFAST_AX_URL=https://u:p@new.example \
  LEANFAST_AX_URL=https://new.example/v1 "LEANFAST_AX_URL=https://new.example x" LEANFAST_AX_URL=https://USUAL.example:8443 LEANFAST_AX_KEY_ID=usual-key \
  "LEANFAST_AX_SECRET=$usual_s" LEANFAST_AX_SECRET=nothex LEANFAST_AX_SECRET=abcd SITE_NO_LOCAL_LEAN=1 OMA_NO_LOCAL_CHECKS=1 SITE_SPLIT=claim SITE_SECOND_TRY=0; do
  ax "$v"
  [[ $(cat "$fx/remote" 2>/dev/null) == "$usual" ]] || fail "$v: the claim was given $(cat "$fx/remote" 2>/dev/null)"
  (( $(grep -c "SITE_AX_LANE=site-5: the new checking server is not used, the lane keeps its usual one: " "$fx/err") == 1 )) || fail "$v: not said once: $(grep SITE_AX_LANE "$fx/err")"
  ! grep -qE "$usual_s|$new_s|new-key|usual-key|new\.example" "$fx/err" "$fx/out" || fail "$v: an address or a key in the log"
done
# 3f. The stop: a claim that met a wrong verdict leaves $SITE_AX_STOP_FILE (tools/site_batch.sh check_only_stop): the next
# claim has the usual server and every setting exactly as with the switch off, the stop is on main, and the lane's later
# runs keep the usual server until it is deleted; a stop that cannot be read counts as one, and one that cannot be
# written is an error annotation. (The stub claim writes its environment to $fx/envs, meets the wrong verdict when
# $fx/wrong is there, and runs $fx/during, if there: what happens on GitHub during the claim)
cat >> "$fx/remote.add" <<EOF
env | LC_ALL=C sort | grep -E '^[A-Za-z0-9_]+=' | grep -vE '^(_|SHLVL|BC|BATCH_MAIN_REF|OV_SB|SITE_(DEADLINE|OPEN_QUEUE_AT|LANE_OVERLAP(_POLL)?|CHECKED_FILE|LANDED_FILE|LAND_AFTER|OUTBOX_LIVE(_FILE)?))=' > "$fx/envs.\$(( \$(cat "$fx/calls" 2>/dev/null || echo 0) + 1 ))"
[[ ! -e "$fx/wrong" || -z \${SITE_AX_STOP_FILE:-} ]] || echo "a wrong verdict (test)" > "\$SITE_AX_STOP_FILE"
[[ -z \${SITE_AX_STOP_FILE:-} || -e "$fx/axhold" ]] || echo "no hold" >> "$fx/unheld"
[[ ! -e "$fx/during" ]] || source "$fx/during"
EOF
sed -i "1r $fx/remote.add" "$fx/repo/tools/site_batch.sh"
none() { rm -f "$fx"/envs.*; }
none; ax SITE_AX_LANE= SITE_LANE_SECONDS=8; cp "$fx/envs.1" "$fx/env.off"; [[ -s $fx/env.off && -s $fx/envs.2 ]] || fail "3f: the claims' environment was not kept"
for o in 0 1; do   # (one claim at a time, and the overlap)
  : > "$fx/wrong"; rm -f "$fx/axstop"; none
  ax SITE_LANE_SECONDS=8 SITE_LANE_OVERLAP=$o SITE_LANE_OVERLAP_POLL=1
  grep -q '^LEANFAST_URL=https://new.example:8443$' "$fx/envs.1" || fail "3f, overlap $o: the first claim was not the new server's"
  (( $(calls) >= 2 )) || fail "3f, overlap $o: $(calls) claims"
  for f in "$fx"/envs.*; do
    [[ $f == *.1 ]] || diff "$fx/env.off" "$f" > "$fx/diff" || fail "3f, overlap $o: ${f##*/}: not the settings of the switch off: $(sed -E 's/=.*//' "$fx/diff" | tr '\n' ' ')"
  done
  grep -q "a wrong verdict (test)" "$fx/axstop" 2>/dev/null || fail "3f, overlap $o: no stop on main"
  (( $(grep -c "the new checking server is stopped: the lane is back on its usual server" "$fx/err") == 1 )) || fail "3f, overlap $o: not said once"
  [[ ! -e $fx/axhold ]] || fail "3f, overlap $o: the hold was left once the stop was on main"
done
rm -f "$fx/wrong"; ax   # (the next run)
[[ $(cat "$fx/remote" 2>/dev/null) == "$usual" ]] || fail "3f: the stop on main was not kept to: $(cat "$fx/remote" 2>/dev/null)"
grep -q "SITE_AX_LANE=site-5: the new checking server is not used, .* nobody has cleared the stop" "$fx/err" || fail "3f: the stop on main was not said"
rm -f "$fx/axstop"; ax   # (cleared by a person)
[[ $(cat "$fx/remote" 2>/dev/null) == https://new.example:8443* ]] || fail "3f: a cleared stop still holds"
: > "$fx/axfail"; ax; rm -f "$fx/axfail"
[[ $(cat "$fx/remote" 2>/dev/null) == "$usual" ]] && grep -q "could not be read" "$fx/err" || fail "3f: an unreadable stop was taken as none: the claim was given $(cat "$fx/remote" 2>/dev/null)"
: > "$fx/wrong"; : > "$fx/axputfail"; none; ax SITE_LANE_SECONDS=8; rm -f "$fx/axputfail" "$fx/wrong"
grep -q '^::error title=New checking server, stop not saved::' "$fx/out" || fail "3f: a stop that could not be saved: no error annotation"
grep -q '^LEANFAST_URL=https://usual.example$' "$fx/envs.2" || fail "3f: a stop that could not be saved: not stopped for this run"
# (and the next run is off the new server all the same: the hold was left. Deleted by a person: used again)
on_new() { [[ $(cat "$fx/remote" 2>/dev/null) == https://new.example:8443* ]]; }
[[ -s $fx/axhold && ! -e $fx/axstop ]] || fail "3f: a stop that could not be saved left no hold"
ax; on_new && fail "3f: a stop that could not be saved: the next run used the new server"
grep -q "one that had it died or could not write its stop" "$fx/err" && [[ -s $fx/axhold ]] || fail "3f: the hold left was not said, or was taken away: $(grep SITE_AX "$fx/err")"
rm -f "$fx/axhold"; ax; on_new || fail "3f: the hold cleared by a person still holds"
# 3g. What the new server's lane needs, read again before every claim (Julian's review, 22 Dec). The replay's summary on
# main, in its one form, with none wrong:
rm -f "$fx/axreplay"; ax; on_new && fail "3g: used with no replay's summary"
(( $(grep -c "no summary of a replay of 1,000 files or more" "$fx/err") == 1 )) && ! grep -q hold "$fx/axcalls" || fail "3g: no summary: not said once, or the hold was taken: $(cat "$fx/axcalls")"
for v in "999" "0999" "1000.5" "1000 1" "1000 00" "1000 0 1001" "1000 0 -1" "1000 0 x" "1000 0 5 2026-02-30" "1000 0 5 2999-01-01" "1000 0 5 22-12-2026"; do
  replay $v; ax; on_new && fail "3g: a summary with '$v' was taken"
done
for v in 'files=1000\nwrong=0\nrerun_alone=1\n' 'files=1000\nwrong=0\nrerun_alone=1\ndate=2026-12-22' 'files=1000\r\nwrong=0\r\nrerun_alone=1\r\ndate=2026-12-22\r\n' \
  'wrong=0\nfiles=1000\nrerun_alone=1\ndate=2026-12-22\n' 'files=1000\nwrong=0\nrerun_alone=1\ndate=2026-12-22\nwrong=1\n' 'files=1000\nwrong=0 \nrerun_alone=1\ndate=2026-12-22\n' ''; do
  printf "$v" > "$fx/axreplay"; ax; on_new && fail "3g: a malformed summary was taken: $v"
done
replay 5000 0 0; ax; on_new || fail "3g: a good summary was refused"
# The hold: there before any claim of the new server's, gone at the lane's end; one run's at a time, and never another's
# taken away; its answer lost, still this run's; not taken away: said, and the next run does without the server
rm -f "$fx/unheld"; ax; on_new && [[ ! -e $fx/unheld && ! -e $fx/axhold ]] || fail "3g: a claim without the hold, or the hold left"
[[ $(sort "$fx/axcalls" | grep -vx read | uniq -c | awk '{print $1 $2}' | paste -sd,) == 1blob,1free,1hold,1tag ]] || fail "3g: requests: $(sort "$fx/axcalls" | uniq -c | paste -sd,)"
(( $(grep -cx read "$fx/axcalls") == $(calls) )) || fail "3g: $(grep -cx read "$fx/axcalls") reads for $(calls) claims"
echo 2222222222222222222222222222222222222222 > "$fx/axhold"; ax; on_new && fail "3g: two runs with the new server"
[[ $(cat "$fx/axhold") == 2222222222222222222222222222222222222222 ]] || fail "3g: another run's hold was taken away"
rm -f "$fx/axhold"; : > "$fx/axlost"; ax; rm -f "$fx/axlost"; on_new && [[ ! -e $fx/axhold ]] || fail "3g: the hold's answer lost: not used, or left"
: > "$fx/axdelfail"; ax; rm -f "$fx/axdelfail"; [[ -e $fx/axhold ]] && grep -q '^::warning title=New checking server, hold left::' "$fx/out" || fail "3g: a hold that could not be taken away was not said"
rm -f "$fx/axhold"
# Between two claims: a stop on main, or a summary taken away, holds from the next claim; what cannot be read, for that
# claim only (the stub's claim 1 brings it about, claim 2 puts the reading right)
for v in ": > '$fx/axstop'" "rm -f '$fx/axreplay'"; do
  printf '%s\n' "$v" > "$fx/during"; none; ax SITE_LANE_SECONDS=8; rm -f "$fx/during" "$fx/axstop"; replay
  grep -q '^LEANFAST_URL=https://new' "$fx/envs.1" && ! grep -q '^LEANFAST_URL=https://new' "$fx/envs.2" || fail "3g: not kept to from the next claim: $v"
done
printf '%s\n' "[[ -e '$fx/envs.2' ]] && rm -f '$fx/axfail' || : > '$fx/axfail'" > "$fx/during"; none; ax SITE_LANE_SECONDS=8; rm -f "$fx/during" "$fx/axfail"
[[ $(grep -h '^LEANFAST_URL=' "$fx/envs.1" "$fx/envs.2" "$fx/envs.3" | paste -sd' ') == "LEANFAST_URL=https://new.example:8443 LEANFAST_URL=https://usual.example LEANFAST_URL=https://new.example:8443" ]] ||
  fail "3g: a reading that failed once: $(grep -h '^LEANFAST_URL=' "$fx"/envs.[123] | paste -sd' ')"
rm -f "$fx/axhold"
# A run killed with the new server in use: the hold stays, the next run does without; the workflow's last step (Free the new
# checking server) takes it away, once a stop that the run met is on main
printf '%s\n' 'kill -KILL "$PPID"; exit 1' > "$fx/during"; axrun 8; [[ -s $fx/axhold ]] || fail "3g: a killed run left no hold"
rm -f "$fx/during"; cp "$fx/bc.ax-hold" "$fx/kept.hold"; ax; on_new && fail "3g: used after a run that died with it"
cp "$fx/kept.hold" "$fx/bc.ax-hold"; echo "a wrong verdict (killed)" > "$fx/bc.ax-stop"; rm -f "$fx/bc.ax-stop.saved"; : > "$fx/axputfail"
free() { bash "$fx/repo/.github/site-ax-stop.sh" free "$fx/bc.ax-hold" "$fx/bc.ax-stop"; }
free; [[ $? == 1 && -s $fx/axhold ]] || fail "3g: the hold was taken away with the stop not on main"
rm -f "$fx/axputfail"; free && [[ ! -e $fx/axhold ]] && grep -q killed "$fx/axstop" || fail "3g: the last step did not write the stop, or left the hold"
free || fail "3g: the last step after a clean end"; rm -f "$fx/axstop" "$fx"/bc.ax-*
mv "$fx/stub.keep" "$fx/repo/tools/site_batch.sh"

# 4. Nothing reached a check (exit 6): the next claim at once, SITE_LANE_EMPTY_CLAIMS in a row, then a pause.
echo "6 0" > "$fx/mode"
lane env SITE_LANE_SECONDS=2 SITE_LANE_EMPTY_CLAIMS=3 SITE_LANE_IDLE_SECONDS=3
(( $(calls) == 3 )) || fail "claims with nothing to check: $(calls) before the pause (want 3)"
grep -q "3 claims in a row with nothing to check" "$fx/err" || fail "the pause after empty claims: $(tail -2 "$fx/err")"
# (22 Dec) nothing to check while GitHub refuses the open batches' heads (HTTP 429: every receipt waits behind a batch not
# read): the next claim after the pause, not at once (it deferred up to 20 claims' receipts, and listed the heads and
# fetched main for each), and none counted as empty. The lane still ends at its time, and an old pause changes nothing
echo "refused 0" > "$fx/mode"
lane env SITE_LANE_SECONDS=6 SITE_LANE_EMPTY_CLAIMS=2 SITE_LANE_IDLE_SECONDS=30 BATCH_MAP_KEEP="$fx/keep" BATCH_MAP_THROTTLE_SECONDS=2
(( $(calls) >= 2 && $(calls) <= 4 )) || fail "claims while GitHub refuses: $(calls) in 6 s with a pause of 2 s (want 2 to 4)"
grep -q "the next claim in [12]s" "$fx/err" && ! grep -q "claims in a row with nothing to check" "$fx/err" || fail "the pause while GitHub refuses: $(tail -2 "$fx/err")"
t0=$(date +%s); lane env SITE_LANE_SECONDS=2 BATCH_MAP_KEEP="$fx/keep" BATCH_MAP_THROTTLE_SECONDS=300
(( $(calls) == 1 && $(date +%s) - t0 <= 12 )) || fail "a pause past the lane's end: $(calls) claims, $(( $(date +%s) - t0 )) s"
echo "6 0" > "$fx/mode"   # (a claim that says nothing of it: as before, whatever the pause)
lane env SITE_LANE_SECONDS=2 SITE_LANE_EMPTY_CLAIMS=3 SITE_LANE_IDLE_SECONDS=3 BATCH_MAP_KEEP="$fx/keep" BATCH_MAP_THROTTLE_SECONDS=300
(( $(calls) == 3 )) || fail "empty claims during a pause they do not come from: $(calls) (want 3)"
# a queue with nothing claimable: a pause after the claim
echo "empty 0" > "$fx/mode"
lane env SITE_LANE_SECONDS=2 SITE_LANE_IDLE_SECONDS=3
(( $(calls) == 1 )) || fail "an empty claim: $(calls) claims (want 1, then the pause)"
[[ $(why) == time ]] || fail "why the lane stopped after a pause: $(why)"
# without SITE_LANE_END_FILE nothing is written (and the lane is as before)
lane env -u SITE_LANE_END_FILE SITE_LANE_SECONDS=1
(( RC == 0 )) && [[ $(why) == none ]] || fail "no SITE_LANE_END_FILE: rc $RC, $(why)"

# 4b. SITE_LANE_OVERLAP=1: the next claim is taken and checked while the one before lands, at most two at once, landing
# in the order they were claimed (tools/site_batch.sh SITE_LAND_AFTER, honoured by this stub as the real one does); a
# failure in either claim never loses the other; 0 (and unset, every case above) is one claim at a time, as before.
# The stub: STUB_CHECK s of checks, then <n>.checked; STUB_GAP s before it looks at the previous claim's marker (waits for
# it STUB_STUCK s at most: "stuck"); STUB_LAND s of landing; $fx/omode line n: check (fails in its checks), land (fails
# while landing), killed (hangs while landing, its pids in $fx/pids: the test kills it and its shell), slow (lands
# STUB_SLOW s), late (waits STUB_LATE s more before it looks at the previous claim's marker).
cp "$fx/repo/tools/site_batch.sh" "$fx/stub-plain.sh"
cat > "$fx/repo/tools/site_batch.sh" <<EOF
#!/usr/bin/env bash
n=\$(( \$(cat "$fx/calls" 2>/dev/null || echo 0) + 1 )); echo "\$n" > "$fx/calls"
ev() { echo "\$1 \$n" >> "$fx/events"; }
v() { [[ -v \$1 ]] && echo "\${!1:-none}" || echo unset; }
ev start; echo "\$n \${BC} \$(v SITE_LAND_AFTER) \$(v SITE_CHECKED_FILE) \$(v SITE_LANDED_FILE) \$(v BATCH_MAIN_REF) \$(v SITE_OUTBOX_LIVE_FILE)" >> "$fx/given"
[[ -z \${SITE_OUTBOX_LIVE_FILE:-} ]] || echo "c\$n" > "\$SITE_OUTBOX_LIVE_FILE"
fail=\$(sed -n "\${n}p" "$fx/omode" 2>/dev/null)
sleep "\${STUB_CHECK:-1}"
[[ \$fail == check ]] && { ev end; echo "00:00:00 cannot fetch main" >&2; exit 1; }
ev checked; [[ -z \${SITE_CHECKED_FILE:-} ]] || : > "\$SITE_CHECKED_FILE"
sleep "\${STUB_GAP:-0}"; [[ \$fail == late ]] && sleep "\${STUB_LATE:-0}"
t=0; while [[ -n \${SITE_LAND_AFTER:-} && ! -e \$SITE_LAND_AFTER ]]; do
  sleep 0.1; t=\$(( t + 1 )); (( t < \${STUB_STUCK:-100} * 10 )) || { ev stuck; break; }
done
ev land
[[ \$fail == killed ]] && { echo "\$\$ \$PPID" > "$fx/pids"; sleep 60; }
if [[ \$fail == slow ]]; then sleep "\${STUB_SLOW:-2}"; else sleep "\${STUB_LAND:-2}"; fi
[[ \$fail == land ]] && { ev end; echo "00:00:00 cannot commit" >&2; exit 1; }
ev landed; [[ -z \${SITE_LANDED_FILE:-} ]] || : > "\$SITE_LANDED_FILE"
sleep 0.3; ev end; echo "00:00:00 claim c\$n: 4 files, 2 landed" >&2; exit 0
EOF
at() { grep -nx "$1" "$fx/events" | head -1 | cut -d: -f1; }   # the line of an event (empty: none)
before() { local a b; a=$(at "$1"); b=$(at "$2"); [[ -n $a && -n $b ]] && (( a < b )); }
most() {   # the most claims running at once
  awk '$1 == "start" { r++; if (r > m) m = r } $1 == "end" { r-- } END { print m + 0 }' "$fx/events"; }
fifo() {   # each claim's landing starts only once the one before has ended its landing (landed, or ended)
  local k; for (( k = 2; k <= $(calls); k++ )); do
    [[ -z $(at "land $k") ]] && continue
    { before "landed $(( k - 1 ))" "land $k" || before "end $(( k - 1 ))" "land $k"; } || return 1
  done; }
evs() { tr '\n' ' ' < "$fx/events"; }
given() { sed -n "${1}p" "$fx/given"; }
echo '{"queued": 12000}' > "$MOCK_SITE/counts.json"
rm -f "$fx/events" "$fx/omode"
lane env SITE_LANE_OVERLAP=1 SITE_LANE_OVERLAP_POLL=1 SITE_LANE_SECONDS=9 STUB_CHECK=1 STUB_LAND=3
(( RC == 0 )) || fail "overlap: the lane's exit: $RC ($(tail -3 "$fx/err"))"
(( $(calls) >= 3 )) || fail "overlap: $(calls) claims in 9 s"
before "start 2" "landed 1" && before "checked 2" "landed 1" || fail "overlap: the second claim not checked while the first lands: $(evs)"
(( $(most) == 2 )) || fail "overlap: $(most) claims at once (want 2 at most, and 2 reached)"
fifo || fail "overlap: the landings out of claim order: $(evs)"
! grep -q '^stuck' "$fx/events" || fail "overlap: a claim waited for a marker that never came: $(evs)"
[[ -z $(at "start 3") ]] || before "end 1" "start 3" || fail "overlap: a third claim started while the first still ran: $(evs)"
# slots by turn (work directory, main's ref), markers by the claim's number, the live-claim file
[[ $(given 1) == "1 $fx/bc.site.0 none $fx/bc.ov/1.checked $fx/bc.ov/1.landed refs/batch/main-s0 $fx/bc.ov/live/1" ]] || fail "overlap: claim 1: $(given 1)"
[[ $(given 2) == "2 $fx/bc.site.1 $fx/bc.ov/1.landed $fx/bc.ov/2.checked $fx/bc.ov/2.landed refs/batch/main-s1 $fx/bc.ov/live/2" ]] || fail "overlap: claim 2: $(given 2)"
[[ $(given 3) == "3 $fx/bc.site.0 $fx/bc.ov/2.landed "* ]] || fail "overlap: claim 3: $(given 3)"
[[ -z $(ls "$fx/bc.ov/live") ]] || fail "overlap: live-claim files left: $(ls "$fx/bc.ov/live")"
grep -q "site lane: $(calls) claims, $(( 2 * $(calls) )) files landed" "$fx/err" || fail "overlap: the lane's summary: $(tail -1 "$fx/err")"
[[ $(grep -c '^end ' "$fx/events") == "$(calls)" ]] || fail "overlap: a claim still running when the lane ended: $(evs)"
[[ $(why) == time ]] || fail "overlap: why the lane stopped: $(why)"
# A lands and is reaped while B, checked, has not looked at A's marker yet (STUB_GAP); C then starts in A's slot.
# r1 named the markers by slot, so C's start removed A's marker under B: B and C waited for each other. Now B lands
# after A, C after B, none stuck.
rm -f "$fx/events" "$fx/omode"
lane env SITE_LANE_OVERLAP=1 SITE_LANE_OVERLAP_POLL=1 SITE_LANE_SECONDS=8 STUB_CHECK=1 STUB_LAND=0.5 STUB_GAP=3 STUB_STUCK=6
before "end 1" "start 3" && [[ -n $(at "landed 3") ]] || fail "overlap A/B/C: the sequence did not happen: $(evs)"
! grep -q '^stuck' "$fx/events" && fifo || fail "overlap A/B/C: a claim waited for a marker removed under it: $(evs)"
# Claim 2 ends early (its checks fail) while claim 1 still lands: claim 3, claimed then, lands after claim 1, the newest
# claim still running. r2 pruned every marker below (oldest running - 1) when claim 1 ended, 1.landed with them: claim 3,
# looking at it only then (late), waited its whole bound (stuck) and gave its files back. Now each running claim's own
# wait target is kept: claim 3 lands at once.
rm -f "$fx/events"; printf 'slow\ncheck\nlate\n' > "$fx/omode"
t0=$(date +%s)
lane env SITE_LANE_OVERLAP=1 SITE_LANE_OVERLAP_POLL=1 SITE_LANE_SECONDS=6 STUB_CHECK=1 STUB_LAND=0.5 STUB_SLOW=5 STUB_LATE=8 STUB_STUCK=8
[[ $(given 3) == "3 $fx/bc.site.1 $fx/bc.ov/1.landed "* ]] && before "end 2" "start 3" && before "start 3" "landed 1" \
  && before "end 1" "land 3" || fail "overlap 1/2/3: the sequence did not happen: $(evs) / $(given 3)"
! grep -q '^stuck' "$fx/events" && [[ -n $(at "landed 3") ]] && (( $(date +%s) - t0 < 25 )) \
  || fail "overlap 1/2/3: claim 3 waited for claim 1's marker pruned under it: $(evs)"
grep -q "claim 3 started in slot 1 (it lands after claim 1: FIFO)" "$fx/err" || fail "overlap 1/2/3: claim 3's start: $(grep 'claim 3' "$fx/err")"
grep -q "claim 1 ended (exit 0): its landing ended [0-9]*s after its checks" "$fx/err" || fail "overlap 1/2/3: the landing's time not logged: $(grep 'claim 1' "$fx/err")"
# the first claim fails while it lands: the second still lands (once the first ended), and the lane goes on
rm -f "$fx/events"; printf 'land\n' > "$fx/omode"
lane env SITE_LANE_OVERLAP=1 SITE_LANE_OVERLAP_POLL=1 SITE_LANE_SECONDS=5 STUB_CHECK=1 STUB_LAND=2
[[ -n $(at "landed 2") ]] && before "end 1" "land 2" || fail "overlap: the first claim's failed landing lost the second: $(evs)"
grep -q "the claim failed (exit 1)" "$fx/err" || fail "overlap: the failed claim not read: $(tail -3 "$fx/err")"
# the second claim fails in its checks: the first still lands, and the third lands after the first
rm -f "$fx/events"; printf '\ncheck\n' > "$fx/omode"
lane env SITE_LANE_OVERLAP=1 SITE_LANE_OVERLAP_POLL=1 SITE_LANE_SECONDS=6 STUB_CHECK=1 STUB_LAND=3
[[ -n $(at "landed 1") && -z $(at "land 2") && -n $(at "landed 3") ]] && fifo || fail "overlap: a failed check lost another claim: $(evs)"
# the first claim's run and its slot's shell killed while it lands (no exit status written): the lane takes it as
# failed, writes its markers, and the second claim lands; the lane neither hangs nor waits for it
rm -f "$fx/events" "$fx/pids"; printf 'killed\n' > "$fx/omode"
( for k in $(seq 1 100); do [[ -s $fx/pids ]] && break; sleep 0.1; done; read -r p pp < "$fx/pids"; kill -9 "$pp" "$p" ) &
kw=$!
t0=$(date +%s)
lane env SITE_LANE_OVERLAP=1 SITE_LANE_OVERLAP_POLL=1 SITE_LANE_SECONDS=5 STUB_CHECK=1 STUB_LAND=1 STUB_STUCK=20
wait "$kw"
(( $(date +%s) - t0 < 30 )) && [[ -n $(at "landed 2") ]] && ! grep -q '^stuck' "$fx/events" || fail "overlap: a killed claim's shell held the lane or the next claim: $(evs)"
grep -q "claim 1: its run ended without an exit status" "$fx/err" || fail "overlap: the killed claim not read: $(grep 'claim 1' "$fx/err" | tail -2)"
# the same, and the killed claim's pid in use again by another process (here a sleep the test runs, its <n>.pid saying
# so with another start time): not taken for the claim, which is read as ended at once
rm -f "$fx/events" "$fx/pids"; printf 'killed\n' > "$fx/omode"
( for k in $(seq 1 100); do [[ -s $fx/pids ]] && break; sleep 0.1; done; read -r p pp < "$fx/pids"
  sleep 40 & echo "$! 1" > "$fx/bc.ov/1.pid"; echo "$!" > "$fx/sleeper"; kill -9 "$pp" "$p" ) &
kw=$!
t0=$(date +%s)
lane env SITE_LANE_OVERLAP=1 SITE_LANE_OVERLAP_POLL=1 SITE_LANE_SECONDS=5 STUB_CHECK=1 STUB_LAND=1 STUB_STUCK=20
wait "$kw"; kill "$(cat "$fx/sleeper")" 2> /dev/null
(( $(date +%s) - t0 < 30 )) && [[ -n $(at "landed 2") ]] && grep -q "claim 1: its run ended without an exit status" "$fx/err" \
  || fail "overlap: a pid used again kept a killed claim alive: $(evs)"
# The slot's shell killed right after its claim started (the claim's <n>.pid written in that instant): the shell is
# checked first and <n>.pid read after, so the claim is followed, not taken as ended (r3 read <n>.pid first: empty
# then, the claim untracked). ov_reap alone, its shell's death and the claim's <n>.pid simulated together.
( eval "$(sed -n '/^ov_reap() {/,/^}/p' "$here/tools/site_lane.sh")"; declare -F ov_reap > /dev/null || exit 3
  BC="$fx/ur"; rm -rf "$BC.ov"; mkdir -p "$BC.ov/live"; claims=1; : > "$fx/ur.log"
  sleep 30 & cp=$!
  log() { echo "$*" >> "$fx/ur.log"; }; post_claim() { echo "post $1" >> "$fx/ur.log"; }
  ov_alive() {   # (the shell, 999999: found dead, its claim's <n>.pid written meanwhile)
    if [[ $1 == 999999 ]]; then echo "$cp st" > "$BC.ov/1.pid"; return 1; fi; [[ $1 == "$cp" && $2 == st ]]; }
  OV_PID=(999999); OV_PST=(x); OV_N=(1); OV_SLOT=(0); OV_AFTER=("")
  ov_reap; kill "$cp" 2> /dev/null
  [[ ${OV_N[*]} == 1 ]] && ! grep -q 'without an exit status' "$fx/ur.log" ) ||
  fail "overlap: a claim started as its shell was killed went untracked: $(cat "$fx/ur.log" 2> /dev/null)"
rm -rf "$fx/ur.ov" "$fx/ur.log"
# off (SITE_LANE_OVERLAP=0): one claim at a time, in the lane's one work directory, no marker, as before
rm -f "$fx/events" "$fx/omode"
lane env SITE_LANE_OVERLAP=0 SITE_LANE_SECONDS=4 STUB_CHECK=0.5 STUB_LAND=0.5
(( $(calls) >= 2 && $(most) == 1 )) || fail "overlap off: $(calls) claims, $(most) at once"
! grep -qv " $fx/bc.site unset unset unset unset unset$" "$fx/given" || fail "overlap off: a claim's work directory or markers: $(head -2 "$fx/given")"
cp "$fx/stub-plain.sh" "$fx/repo/tools/site_batch.sh"

# 4c. SITE_LANE_PURGE_MINUTES: the queue's purge, in the background, only in the lane whose turn it is, once a turn, as
# --main-sync in delta mode with a work directory of its own; none when unset, 0, in another lane or without a lane's name
cp "$fx/repo/tools/site_batch.sh" "$fx/stub-plain2.sh"
{ echo '#!/usr/bin/env bash'
  echo 'if [[ ${1:-} == --main-sync ]]; then echo "${SITE_MAIN_SYNC_MODE:-none} ${SITE_DEADLINE:-none} ${BC##*.}" >> "'"$fx"'/purges"; exit 0; fi'
  tail -n +2 "$fx/stub-plain2.sh"; } > "$fx/repo/tools/site_batch.sh"
echo "0 1" > "$fx/mode"; echo '{"queued": 12000}' > "$MOCK_SITE/counts.json"
turn() { echo "site-$(( ($(date +%s) / 36000 + ${1:-0}) % 6 ))"; }   # (turns of 600 minutes: no turn ends in the test but at a multiple of 10 h)
for ov in 0 1; do
  rm -f "$fx/purges"; SITE_LANE_OVERLAP=$ov SITE_LANE_PURGE_MINUTES=600 SHARD=$(turn) SITE_LANE_SECONDS=4 lane; sleep 0.5
  [[ $(wc -l < "$fx/purges" 2> /dev/null) == 1 && $(cat "$fx/purges") =~ ^delta\ [0-9]+\ site-main$ ]] || fail "4c overlap=$ov: its turn: $(cat "$fx/purges" 2>&1)"
  for v in "600 $(turn 1)" "0 $(turn)" "600 gate" "600 "; do
    rm -f "$fx/purges"; SITE_LANE_OVERLAP=$ov SITE_LANE_PURGE_MINUTES=${v%% *} SHARD=${v#* } SITE_LANE_SECONDS=2 lane; sleep 0.3
    [[ ! -e $fx/purges ]] || fail "4c overlap=$ov [$v]: a purge: $(cat "$fx/purges")"
  done
done
# the lane ends early (receipt numbers reused) while its purge runs: the purge is stopped with everything under it, one in a
# session of its own and one that ignores TERM too, so what reads the lane's output (the job's | tee) ends with the lane
{ echo '#!/usr/bin/env bash'
  echo 'if [[ ${1:-} == --main-sync ]]; then setsid bash -c '"'"'trap "" TERM; echo $$ >> "$0"; sleep 40; sleep 40'"'"' "'"$fx"'/purge.pids" & sleep 40 & echo "$$ $!" >> "'"$fx"'/purge.pids"; wait; exit 0; fi'
  echo '[[ -s "'"$fx"'/purge.pids" ]] || sleep 1'
  tail -n +2 "$fx/stub-plain2.sh"; } > "$fx/repo/tools/site_batch.sh"
echo "5 0" > "$fx/mode"
for ov in 0 1; do
  rm -f "$fx/purge.pids" "$fx/calls" "$fx/why"; t0=$(date +%s)
  WS="$fx/ws" BC="$fx/bc" SITE_LANE_IDLE_SECONDS=1 SITE_LANE_ERROR_SECONDS=0 SITE_LANE_END_FILE="$fx/why" SITE_LANE_OVERLAP=$ov SITE_LANE_PURGE_MINUTES=600 \
    SHARD=$(turn) SITE_LANE_SECONDS=30 bash "$fx/repo/tools/site_lane.sh" 2>&1 | cat > "$fx/err"
  took=$(( $(date +%s) - t0 ))
  [[ $(why) == halted && $(wc -w < "$fx/purge.pids") == 3 ]] || fail "4c overlap=$ov: the early end: $(why), purge: $(cat "$fx/purge.pids" 2>&1)"
  (( took < 25 )) || fail "4c overlap=$ov: the lane's output held $took s"
  sleep 1   # (the KILL of the last one takes effect; ended, not yet reaped by its new parent, is ended)
  for p in $(cat "$fx/purge.pids"); do [[ $(ps -o stat= -p "$p") == [!Z]* ]] && { fail "4c overlap=$ov: process $p of the purge still runs"; kill -KILL "$p"; }; done
  grep -q "the queue's purge: stopped with the lane" "$fx/err" || fail "4c overlap=$ov: no line for the stop"
done
cp "$fx/stub-plain2.sh" "$fx/repo/tools/site_batch.sh"

# 5. The workflow: each lane is a run of its own (input lane: matrix [lane], group batch-pr-<lane>, named "batch-pr site
# lane <lane>"); the loop's matrix is the six shards; a maintainer's run is one job in the group batch-pr, as before.
mkdir -p "$fx/wf"
python3 -I - "$here/.github/workflows/batch-pr.yml" "$fx/wf" <<'EOF' || fail "batch-pr.yml"
import json, sys, yaml
w = yaml.safe_load(open(sys.argv[1]))
assert w["concurrency"] == {"group": "${{ inputs.lane && format('batch-pr-{0}', inputs.lane) || 'batch-pr' }}", "cancel-in-progress": False}, w["concurrency"]
assert w["run-name"] == "${{ inputs.lane && format('batch-pr site lane {0}', inputs.lane) || github.workflow }}", w["run-name"]
assert "lane" in w[True]["workflow_dispatch"]["inputs"]   # "on" reads as True
job = w["jobs"]["batch"]
assert job["env"]["SITE_LANES"] == "site-0 site-1 site-2 site-3 site-4 site-5 site-6"
m = job["strategy"]["matrix"]["shard"]
assert "inputs.lane && format('[{0}]', toJSON(inputs.lane))" in m and "'[0]'" in m and "'[0, 1, 2, 3, 4, 5]'" in m and "site-" not in m, m
# Mirror preparation stays before checkout; exhausted retries recover before checkout-dependent setup, otherwise
# the fallback follows artifact/cache validation. All mirror steps are skipped with OMA_MIRROR_URL unset.
assert job["env"]["OMA_MIRROR_URL"] == "${{ vars.OMA_MIRROR_URL || '' }}", job["env"]["OMA_MIRROR_URL"]
mirror_ids = ("mirror_boot", "mirror", "mirror_cache", "mirror_cache_use")
mirror = [s for s in job["steps"] if s.get("id") in mirror_ids]
assert [s.get("id") for s in mirror] == ["mirror_boot", "mirror", "mirror_cache", "mirror_cache_use"], [s.get("id") for s in mirror]
on = "${{ env.OMA_MIRROR_URL != '' }}"
fallback = on[:-3] + " && steps.co3.outcome != 'failure' && steps.stagger.outputs.past != '1' && steps.ws_reuse.outputs.ok != '1' }}"
missed = fallback[:-3] + " && (steps.mirror.outcome != 'success' || steps.mirror.outputs.ok != '1') }}"
assert [s["if"] for s in mirror] == [on, fallback, missed, missed[:-3] + " && steps.mirror_cache.outputs.cache-matched-key != '' }}"], [s["if"] for s in mirror]
ids = [s.get("id") for s in job["steps"]]
assert ids.index("mirror_boot") == 6 and ids.index("co1") < ids.index("ws_art") < ids.index("ws_left") < ids.index("ws_reuse") < ids.index("mirror")
assert all(s["continue-on-error"] is True and s["timeout-minutes"] <= 25 for s in mirror[1:]), mirror[1:]
recovery_ids = ("co_mirror", "co_cache", "co_cache_use", "co_ready")
recovery = [s for s in job["steps"] if s.get("id") in recovery_ids]
recover = on[:-3] + " && steps.co3.outcome == 'failure' }}"
missed_recovery = recover[:-3] + " && (steps.co_mirror.outcome != 'success' || steps.co_mirror.outputs.ok != '1') }}"
assert [s["if"] for s in recovery] == [recover, missed_recovery, missed_recovery[:-3] + " && steps.co_cache.outputs.cache-matched-key != '' }}", recover]
assert ids[ids.index("co3") + 1:ids.index("co3") + 5] == list(recovery_ids)
assert all(s["continue-on-error"] is True for s in recovery[:3]) and "continue-on-error" not in recovery[3]
assert "steps.co_cache_use.outputs.ok == '1'" in recovery[3]["env"]["READY"]   # ws_ok alone cannot supply tools
assert ids.index("co_ready") < ids.index("stagger") < ids.index("fc") < ids.index("ws_art")
job["steps"] = [s for s in job["steps"] if s.get("id") not in (*mirror_ids, *recovery_ids)]
steps = {s.get("name"): s for s in job["steps"]}
names = [s.get("name") or s.get("uses") for s in job["steps"]]
assert names[:7] == ["Rented runner, this repository's main only", "The job's start", "Lean on this runner (SITE_NO_LOCAL_LEAN)", "The site lane asked for", "Start the site lanes", "Stagger the checkout", "actions/checkout@v4"], names
# (22 Dec) the job's start is noted before the checkout and its wait; the checkouts spread out, a maintainer's run at once;
# git waits out an HTTP 429 of the checkout itself
assert steps["The job's start"]["run"].strip() == 'date +%s > "$RUNNER_TEMP/job-start"' and "if" not in steps["The job's start"], steps["The job's start"]
assert steps["Stagger the checkout"]["if"] == "${{ !inputs.pr && !inputs.dry_run && !inputs.credit_only && !inputs.site_release }}", steps["Stagger the checkout"]
assert job["steps"][6]["env"] == {"GIT_HTTP_MAX_RETRIES": "3", "GIT_HTTP_RETRY_AFTER": "60", "GIT_HTTP_MAX_RETRY_TIME": "300"}, job["steps"][6]
# A refused checkout is done again after a pause, twice; OFF still fails on the third failure.
co = job["steps"][6:11]
assert names[7:11] == ["Main could not be read, wait before try 2", "actions/checkout@v4", "Main could not be read, wait before try 3", "actions/checkout@v4"], names
assert [c.get("id") for c in co] == ["co1", None, "co2", None, "co3"] and [c.get("continue-on-error") for c in co] == [True, None, True, None, "${{ env.OMA_MIRROR_URL != '' }}"], co
assert "if" not in co[0], co[0]   # checkout supplies main_clone.sh in both modes
assert [c["if"] for c in co[1:]] == ["${{ steps.co1.outcome == 'failure' }}"] * 2 + ["${{ steps.co2.outcome == 'failure' }}"] * 2, co
assert co[0]["with"] == co[2]["with"] == co[4]["with"] and co[0]["env"] == co[2]["env"] == co[4]["env"], co
# the rented runner's guard: first, only off GitHub-hosted runners (hosted runs unchanged)
guard = steps["Rented runner, this repository's main only"]
assert guard["if"] == "${{ runner.environment != 'github-hosted' }}", guard
assert guard["env"] == {"EVENT": "${{ github.event_name }}", "REF": "${{ github.ref }}", "REPOSITORY": "${{ github.repository }}"}, guard["env"]
# SITE_NO_LOCAL_LEAN: first, from the runner's kind (and the variable); no Lean tree set up with it on
nolocal = steps["Lean on this runner (SITE_NO_LOCAL_LEAN)"]
assert nolocal["id"] == "nolocal" and nolocal["env"]["KIND"] == "${{ runner.environment }}", nolocal
assert nolocal["env"]["CHECKS_HERE"] == "${{ (inputs.pr || inputs.dry_run) && '1' || '' }}", nolocal["env"]
assert "SITE_NO_LOCAL_LEAN" not in steps["Check and land the batch"]["env"]   # (from GITHUB_ENV, never overridden)
lean = [s for s in job["steps"] if s.get("name") == "Pinned formal-conjectures" or "lean-mnt-v1" in str(s.get("with", {}).get("key", "")) or "lean-pinned-v1" in str(s.get("with", {}).get("key", ""))]
assert len(lean) == 3 and all("steps.nolocal.outputs.nolocal != '1'" in s.get("if", "") for s in lean), lean
# (round 12, Antigravity 6) the sandbox (sudo, apt, the AppArmor sysctl, the bwrap self-test) only with Lean here; the
# work directory always, and with SITE_NO_LOCAL_LEAN on without any of those (its script run below)
workdir, sandbox = steps["Work directory"], steps["Sandbox (bubblewrap)"]
assert sandbox["if"] == "${{ steps.nolocal.outputs.nolocal != '1' }}", sandbox
assert all(w in sandbox["run"] for w in ("apt-get install", "kernel.apparmor_restrict_unprivileged_userns", "bwrap --unshare-all")), sandbox["run"]
assert "if" not in workdir and workdir["env"] == {"NOLOCAL": "${{ steps.nolocal.outputs.nolocal }}"}, workdir
assert not any(w in workdir["run"] for w in ("apt", "sysctl", "bwrap")), workdir["run"]
assert names.index("Work directory") + 1 == names.index("Sandbox (bubblewrap)") < names.index("Pinned formal-conjectures"), names
check, start = steps["The site lane asked for"], steps["Start the site lanes"]
assert check["if"] == "${{ inputs.lane }}"
assert start["if"] == "${{ matrix.shard == 0 && !inputs.lane && !inputs.pr && !inputs.dry_run && !inputs.credit_only && !inputs.site_release }}"
assert start["continue-on-error"] is True and start["timeout-minutes"] <= 3
work = steps["Check and land the batch"]
assert work["env"]["SHARD"] == "${{ matrix.shard }}"
# (a new checking server on one lane) its address and key reach only the run of the lane SITE_AX_LANE names, never as the
# usual server's
ax_on = "inputs.lane && inputs.lane == vars.SITE_AX_LANE"
assert work["env"]["SITE_AX_LANE"] == "${{ vars.SITE_AX_LANE || '' }}", work["env"].get("SITE_AX_LANE")
assert [work["env"][k] for k in ("LEANFAST_AX_URL", "LEANFAST_AX_KEY_ID", "LEANFAST_AX_SECRET")] == [
  "${{ %s && secrets.LEANFAST_AX_URL || '' }}" % ax_on, "${{ %s && secrets.LEANFAST_AX_KEY_ID || '' }}" % ax_on, "${{ %s && secrets.LEANFAST_AX_SECRET || '' }}" % ax_on], work["env"]
assert not any("_AX_" in str(v) for k, v in work["env"].items() if "_AX_" not in k), work["env"]
assert open(sys.argv[1]).read().count("secrets.LEANFAST_AX_") == 3 and "vars.LEANFAST_AX" not in open(sys.argv[1]).read()   # (a variable is printed in the log)
# (one such job at a time, any other job in a group of its own; a run cancelled with the server in use frees it, right
# after the work and whatever became of it)
assert job["concurrency"] == {"group": "${{ %s && 'site-ax' || format('batch-pr-job-{0}-{1}-{2}', github.run_id, github.run_attempt, matrix.shard) }}" % ax_on, "cancel-in-progress": False}, job.get("concurrency")
free = steps["Free the new checking server"]
assert names.index("Free the new checking server") == names.index("Check and land the batch") + 1 and free["continue-on-error"] is True, names
assert free["if"] == "${{ always() && steps.work.outcome != 'skipped' && %s }}" % ax_on and free["run"] == 'bash .github/site-ax-stop.sh free "$BC.ax-hold" "$BC.ax-stop"', free
# (22 Dec, Julian's review: the lane it names must run. A job of its own: red when it does not, which no step's
# continue-on-error hides; no job needs it, so red stops nothing; skipped, no runner, while the variable is unset)
assert "AX_LANE" not in start["env"] and "AX_LANE" not in start["run"], start
axj = w["jobs"]["ax_lane"]; axs = axj["steps"][0]
assert set(axj) == {"if", "runs-on", "timeout-minutes", "permissions", "steps"} and len(axj["steps"]) == 1 and set(axs) == {"name", "env", "run"}, axj
assert axj["if"] == "${{ github.repository == 'lefttosolve2/open-math-agents' && vars.SITE_AX_LANE && " + start["if"].removeprefix("${{ matrix.shard == 0 && "), axj["if"]
assert axj["runs-on"] == "ubuntu-latest" and axj["permissions"] == {"actions": "read"} and "secrets." not in json.dumps(axj), axj
assert axs["env"] == {"GH_TOKEN": "${{ github.token }}", "AX_LANE": "${{ vars.SITE_AX_LANE }}", "LANE_COUNT": start["env"]["LANE_COUNT"], "SPLIT": "${{ vars.SITE_LANE_SPLIT == '1' && vars.RENTED_RUNNER_LABEL && '1' || '' }}"}, axs["env"]
assert not any("ax_lane" in ([j["needs"]] if isinstance(j.get("needs"), str) else j.get("needs", [])) or "needs.ax_lane" in json.dumps(j) for j in w["jobs"].values())
assert [n for n, j in w["jobs"].items() if "always()" in str(j.get("if")) or "failure()" in str(j.get("if"))] == ["setup_retry", "site_final"] and w["jobs"]["setup_retry"]["needs"] == "batch"
run = work["run"]
assert run.index("CREDIT_ONLY == 1") < run.index("$SHARD == site-*") < run.index("BATCH_SHARDS=6"), run
assert 'SITE_LANE_MINUTES=200 SITE_LANE_SECONDS=$lane_s SITE_LANE_END_FILE="$RUNNER_TEMP/lane-end" bash tools/site_lane.sh' in run
# the loop's start spread out: after the work directory and the sandbox (the restarts' budget counts from the job's
# start), before the first read of GitHub (the pinned formal-conjectures, the clone of main); a maintainer's run does not
# wait; each shard's loop shortened by its wait
stagger = steps["Stagger the loop's start"]
assert names.index("Sandbox (bubblewrap)") < names.index("Stagger the loop's start") < names.index("Pinned formal-conjectures") < names.index("Main with history, for the checks and the batch commit"), names
assert stagger["if"] == "${{ !inputs.pr && !inputs.dry_run && !inputs.credit_only && !inputs.site_release }}", stagger
assert stagger["env"]["SHARD"] == "${{ matrix.shard }}" and stagger["timeout-minutes"] <= 50, stagger
assert "BATCH_LOOP_MINUTES=$(( 200 - (${LOOP_START_DELAY:-0} + 59) / 60 )) BATCH_SHARDS=6" in run, run
nxt, again = steps["Start the next loop"], steps["Start this lane again"]
assert "!inputs.lane && !startsWith(format('{0}', matrix.shard), 'site-')" in nxt["if"]
assert "inputs.lane && startsWith(format('{0}', matrix.shard), 'site-')" in again["if"] and "!cancelled()" in again["if"]
assert again["env"]["LANE"] == "${{ matrix.shard }}"
# (also after a run that failed before its work, a clone say: the step is not skipped then, and knows the work's outcome,
# the job's status and whether this run was itself started after such a failure)
assert "steps.work.outcome" not in again["if"], again["if"]
assert again["env"]["WORK"] == "${{ steps.work.outcome }}" and again["env"]["JOB"] == "${{ job.status }}" and again["env"]["AFTER_FAILURE"] == "${{ inputs.after_failure }}", again["env"]
assert "after_failure" in w[True]["workflow_dispatch"]["inputs"]
# (19 Dec) a lane dispatched with dry_run, pr, credit_only or site_release fails before the checkout: no tools there,
# tools/site_lanes.sh past would exit 127 (not 1) and the lane be started again; the step stops first then, in bash
ar, g = again["run"], "[[ -f tools/site_lanes.sh ]] || {"
assert again.get("shell") == "bash", again.get("shell")
assert ar.count(g) == 1 and ar.index(g) < ar.index('bash tools/site_lanes.sh past "$LANE"') and "exit 0; }" in ar[ar.index(g):ar.index('bash tools/site_lanes.sh past')], ar
# main's clone saved for the next jobs by the loop's shard 0 and by a site lane's run, today's key not restored
room = steps["Room for main's cached clone"]
assert "(format('{0}', matrix.shard) == '0' && !inputs.lane || startsWith(format('{0}', matrix.shard), 'site-'))" in room["if"] and "cache-hit != 'true'" in room["if"] and room["continue-on-error"] is True, room["if"]
assert steps["Room for main's cached clone"]["id"] == "ws_room" and [s for s in job["steps"] if s.get("id") == "ws_cache_save"][0]["if"] == "${{ steps.ws_room.outputs.save == '1' }}"
# the step scripts, for the stub gh below
root = sys.argv[1].rsplit("/.github/", 1)[0]
sub = lambda r: r.replace("${{ github.repository }}", "o/r").replace("${{ github.run_id }}", "9").replace("bash tools/site_lanes.sh", f"bash {root}/tools/site_lanes.sh").replace("bash tools/lane_dispatch.sh", f"bash {root}/tools/lane_dispatch.sh").replace("[[ -f tools/site_lanes.sh ]]", f"[[ -f {root}/tools/site_lanes.sh ]]")
# (the lane's restart as it runs with no checkout: its tools/ paths left relative)
bare = again["run"].replace("${{ github.repository }}", "o/r").replace("${{ github.run_id }}", "9")
assert "${{" not in bare, bare
open(f"{sys.argv[2]}/again_bare.sh", "w").write(bare)
# the lanes shard 0 started, checked once the job has its tools (after the checkout): a run that failed to start
# dispatched again once (tools/lane_dispatch.sh); best effort
started = steps["Check the site lanes started"]
assert started["if"] == start["if"] and started["continue-on-error"] is True and started["timeout-minutes"] <= 5, started
assert names.index("Start the site lanes") < names.index("Check the site lanes started") and job["steps"][names.index("Check the site lanes started") - 1]["uses"].startswith("actions/checkout@"), names
assert "bash tools/lane_dispatch.sh check" in again["run"] and "|| true" in again["run"]
# the merger (backlog.yml): the same guard, first, with the same script
b = yaml.safe_load(open(sys.argv[1].replace("batch-pr.yml", "backlog.yml")))["jobs"]["merge"]
assert b["steps"][0] == guard, b["steps"][0]
for n, f in ((check, "check"), (start, "start"), (axs, "axlane"), (started, "started"), (nxt, "next"), (again, "again"), (nolocal, "nolocal"), (guard, "guard"), (workdir, "workdir"), (stagger, "stagger"), (steps["Main with history, for the checks and the batch commit"], "clone"), (room, "room")):
    assert "${{" not in sub(n["run"]), n["run"]
    open(f"{sys.argv[2]}/{f}.sh", "w").write(sub(n["run"]).replace("/mnt/oma", "${MNT_OMA:?}"))
EOF
# a stub gh: "run list" answers the runs in $fx/runs.json through the step's --jq filter; "workflow run" is recorded
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ \$1 == run && \$2 == list ]]; then [[ -r "$fx/runs.json" ]] || exit 1; jq -r "\${!#}" "$fx/runs.json"; exit \$?; fi
if [[ \$1 == workflow && \$2 == run ]]; then echo "\$*" >> "$fx/dispatched"; exit 0; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
runs() { printf '[%s]\n' "$(IFS=,; echo "$*")" > "$fx/runs.json"; }
# The loop uses createdAt to distinguish a fresh queued run from a stranded
# one. A missing timestamp makes jq fail and starts the production retry loop.
recent_run=$(date -u +%FT%TZ)
run() { printf '{"databaseId": %s, "status": "%s", "displayTitle": "%s", "createdAt": "%s"}' "$1" "$2" "$3" "${4:-$recent_run}"; }
step() { local f=$1; shift; rm -f "$fx/dispatched"; RC=0   # as Actions runs a step: bash -e
  env -u OMA_NO_LOCAL_CHECKS RUNNER_TEMP="$fx/rt" SITE_LANES="site-0 site-1 site-2 site-3 site-4 site-5 site-6" "$@" bash -e "$fx/wf/$f.sh" > "$fx/out" 2>&1 || RC=$?; }
dispatched() { cat "$fx/dispatched" 2>/dev/null; }
mkdir -p "$fx/rt"
# Stagger the loop's start: shard s waits s steps (BATCH_STAGGER_SECONDS, 60; junk: 60; at most 120; 0: none); the wait is
# handed to the work step (LOOP_START_DELAY). (sleep stubbed: it records its seconds)
mkdir -p "$fx/nosleep"; printf '#!/usr/bin/env bash\necho "$1" >> "%s"\n' "$fx/slept" > "$fx/nosleep/sleep"; chmod +x "$fx/nosleep/sleep"
for c in "0 60 0" "3 60 180" "5 60 300" "4 0 0" "2 junk 120" "1 999 120" "site-1 0 0"; do
  read -r sh st want <<< "$c"; rm -f "$fx/slept"; : > "$fx/rt/env"
  step stagger PATH="$fx/nosleep:$PATH" GITHUB_ENV="$fx/rt/env" GITHUB_OUTPUT="$fx/rt/out" SHARD="$sh" STEP="$st"
  got=$(cat "$fx/slept" 2> /dev/null || echo 0)
  (( RC == 0 )) && [[ $got == "$want" ]] && grep -qx "LOOP_START_DELAY=$want" "$fx/rt/env" ||
    fail "stagger: shard $sh, step $st: rc $RC, slept $got (want $want), $(cat "$fx/rt/env")"
done
# (23 Dec) a site lane waits for its own second of the minute, 8 s after the lane before it, 59 s at most, whatever the step:
# no two lanes, started together or not, read GitHub within 8 s of each other. A lane past SITE_LANE_COUNT ends at once
# (past=1: no clone, no claim)
mkdir -p "$fx/clock"; printf '#!/usr/bin/env bash\n[[ $1 == +%%s ]] && { cat "%s"; exit 0; }\nexec %s "$@"\n' "$fx/now" "$(command -v date)" > "$fx/clock/date"; chmod +x "$fx/clock/date"
stag() { rm -f "$fx/slept"; : > "$fx/rt/env"; : > "$fx/rt/out"; echo "$1" > "$fx/now"; shift
  step stagger PATH="$fx/clock:$fx/nosleep:$PATH" GITHUB_ENV="$fx/rt/env" GITHUB_OUTPUT="$fx/rt/out" "$@"; got=$(cat "$fx/slept" 2> /dev/null || echo 0); }
for c in "site-0 60 1800000000 0" "site-0 60 1800000001 59" "site-1 60 1800000000 8" "site-2 60 1800000010 6" "site-3 120 1800000059 25" \
         "site-5 60 1800000040 0" "site-5 60 1800000041 59" "site-4 0 1800000000 0" "site-3 junk 1800000000 24"; do
  read -r sh st now want <<< "$c"
  LOOP_START_DELAY=225 stag "$now" SHARD="$sh" STEP="$st" LANE_COUNT=6
  (( RC == 0 )) && [[ $got == "$want" && ! -s $fx/rt/out ]] && grep -qx "LOOP_START_DELAY=$(( 225 + want ))" "$fx/rt/env" ||
    fail "lane's second: $sh, step $st, at $now: rc $RC, slept $got (want $want), $(cat "$fx/rt/env" "$fx/rt/out")"
done
# a lane that has to clone main whole (no usable cached clone) waits for its clone slot first (tools/site_lanes.sh slot: 5
# steps wide, a cycle of 4; less than half a window into its own: at once; site-0 2.5 steps, site-1 5.5), a shard does not;
# with the cached clone: no wait, no clone
printf '#!/usr/bin/env bash\necho "$*" >> "%s"\n' "$fx/cloned" > "$fx/clock/git"; chmod +x "$fx/clock/git"
for c in "site-0 60 1800000000 150" "site-1 60 1800000000 330" "site-1 30 1800000000 165" "site-2 60 1800000000 0" "site-2 60 1800000149 0" \
         "site-2 60 1800000150 1050" "site-2 60 1800001199 1" "site-3 60 1800000000 300" "site-4 60 1800000000 600" "site-5 60 1800000000 900" \
         "site-5 120 1800000000 1800" "site-3 0 1800000000 0" "site-3 junk 1800000000 300" "3 60 1800000150 0" "site-6 60 1800000150 0"; do
  read -r sh st now want <<< "$c"
  for reused in "" 1; do
    rm -f "$fx/slept" "$fx/cloned"; echo "$now" > "$fx/now"; w=$want n=1; [[ -z $reused ]] || w=0 n=0
    step clone PATH="$fx/clock:$fx/nosleep:$PATH" WS="$fx/rt/ws" SHARD="$sh" STEP="$st" REUSED="$reused"
    got=$(cat "$fx/slept" 2> /dev/null || echo 0)
    cl=0; [[ ! -e $fx/cloned ]] || cl=$(grep -c '^clone ' "$fx/cloned")
    (( RC == 0 && cl == n )) && [[ $got == "$w" ]] ||
      fail "clone slot: $sh, step $st, at $now, reused [$reused]: rc $RC, slept $got (want $w), $(cat "$fx/cloned" 2> /dev/null) $(cat "$fx/out")"
  done
done
# (site-6: at 7 it goes on; at any other count it is past)
stag 1800000150 SHARD=site-6 STEP=60 LANE_COUNT=7
(( RC == 0 )) && [[ $got == 18 && ! -s $fx/rt/out ]] && grep -qx "LOOP_START_DELAY=18" "$fx/rt/env" || fail "site-6 at SITE_LANE_COUNT 7: rc $RC, slept $got, $(cat "$fx/rt/out") $(cat "$fx/out")"
for c in "site-2 -" "site-6 -" "site-6 6" "site-6 99" "site-6 junk" "site-7 7" "site-5 5" "site-7 6" "site-1 1" "site-3 junk"; do
  read -r sh n <<< "$c"; if [[ $n == - ]]; then stag 1800000150 SHARD="$sh" STEP=60; else stag 1800000150 SHARD="$sh" STEP=60 LANE_COUNT="$n"; fi
  (( RC == 0 )) && [[ $got == 0 && $(cat "$fx/rt/out") == past=1 && ! -s $fx/rt/env ]] && grep -q 'past SITE_LANE_COUNT' "$fx/out" ||
    fail "stagger past SITE_LANE_COUNT $n: $sh: rc $RC, slept $got, $(cat "$fx/rt/out") $(cat "$fx/out")"
done
# SITE_NO_LOCAL_LEAN: on unless GitHub-hosted (an unknown kind: on); with it on, the job stops for a pull request's
# run or a dry run, and without the checking server in land mode; it goes on in land mode, the switch in the job's env
nl_step() { : > "$fx/rt/env"; : > "$fx/rt/out"; step nolocal GITHUB_ENV="$fx/rt/env" GITHUB_OUTPUT="$fx/rt/out" "$@"; }
land=(WAVES=1 ACCEPT=land SECOND_TRY=1 URL=https://x KEYS=1 VAR= CHECKS_HERE=)
nl_step "${land[@]}" KIND=github-hosted
(( RC == 0 )) && grep -qx 'SITE_NO_LOCAL_LEAN=0' "$fx/rt/env" && grep -qx 'nolocal=0' "$fx/rt/out" || fail "nolocal step, hosted: rc $RC $(cat "$fx/rt/env")"
nl_step "${land[@]}" KIND=self-hosted
(( RC == 0 )) && grep -qx 'SITE_NO_LOCAL_LEAN=1' "$fx/rt/env" && grep -qx 'nolocal=1' "$fx/rt/out" || fail "nolocal step, self-hosted, land: rc $RC $(cat "$fx/out")"
nl_step "${land[@]}" KIND=
(( RC == 0 )) && grep -qx 'SITE_NO_LOCAL_LEAN=1' "$fx/rt/env" || fail "nolocal step, unknown runner: not on"
nl_step "${land[@]}" KIND=github-hosted VAR=1
(( RC == 0 )) && grep -qx 'SITE_NO_LOCAL_LEAN=1' "$fx/rt/env" || fail "nolocal step, the variable: not on"
for bad in ACCEPT=check WAVES=0 URL= KEYS= SECOND_TRY=0 CHECKS_HERE=1; do
  nl_step "${land[@]}" KIND=self-hosted "$bad"
  (( RC == 1 )) && grep -q '^::error title=batch-pr::SITE_NO_LOCAL_LEAN=1' "$fx/out" || fail "nolocal step, self-hosted, $bad: rc $RC $(cat "$fx/out")"
done
nl_step WAVES=0 ACCEPT=check SECOND_TRY=1 URL= KEYS= VAR= CHECKS_HERE=1 KIND=github-hosted
(( RC == 0 )) || fail "nolocal step, hosted, check mode and a pull request: rc $RC"
# (round 12, Antigravity 9) the variable read as the switches: anything but empty or 0 turns it on (true, yes, 2 too)
for v in 1 true yes 2 on; do
  nl_step "${land[@]}" KIND=github-hosted VAR=$v
  (( RC == 0 )) && grep -qx 'SITE_NO_LOCAL_LEAN=1' "$fx/rt/env" && grep -qx 'nolocal=1' "$fx/rt/out" || fail "nolocal step, the variable '$v': not on ($(cat "$fx/rt/env"))"
done
nl_step "${land[@]}" KIND=github-hosted VAR=0
(( RC == 0 )) && grep -qx 'SITE_NO_LOCAL_LEAN=0' "$fx/rt/env" || fail "nolocal step, the variable 0: not off"
# (round 12, Antigravity 6) the work directory: with SITE_NO_LOCAL_LEAN on, no sudo (nor apt, sysctl, bwrap: not in the
# step at all); off, as before (sudo makes /mnt/oma)
mkdir -p "$fx/sbin"; printf '%s\n' '#!/usr/bin/env bash' "echo \"\$*\" >> '$fx/sudo.log'" 'exec "$@"' > "$fx/sbin/sudo"; chmod +x "$fx/sbin/sudo"
for nl in 1 0; do
  rm -rf "${fx:?}/mnt" "$fx/sudo.log"
  step workdir NOLOCAL=$nl MNT_OMA="$fx/mnt/oma" BC="$fx/mnt/oma/batch" PATH="$fx/sbin:$PATH"
  (( RC == 0 )) && [[ -d $fx/mnt/oma/batch ]] || fail "work directory, nolocal=$nl: rc $RC $(cat "$fx/out")"
  if (( nl )); then [[ ! -e $fx/sudo.log ]] || fail "work directory, nolocal=1: sudo ran: $(cat "$fx/sudo.log")"
  else grep -q '^mkdir -p ' "$fx/sudo.log" || fail "work directory, nolocal=0: no sudo mkdir"; fi
done
# OMA_NO_LOCAL_CHECKS=1, from the runner's own environment (no step sets it): on whatever the runner's kind or the
# variable; land mode forced (SITE_REMOTE_ACCEPT=check is no error), the server itself still required; 0: off
for kind in github-hosted self-hosted; do
  nl_step "${land[@]}" KIND=$kind ACCEPT=check OMA_NO_LOCAL_CHECKS=1
  (( RC == 0 )) && grep -qx 'SITE_NO_LOCAL_LEAN=1' "$fx/rt/env" && grep -qx 'nolocal=1' "$fx/rt/out" && grep -q 'SITE_REMOTE_ACCEPT=land and SITE_REMOTE_FAULT=defer are forced' "$fx/out" ||
    fail "nolocal step, OMA_NO_LOCAL_CHECKS=1 on $kind: rc $RC $(cat "$fx/out")"
done
nl_step "${land[@]}" KIND=github-hosted OMA_NO_LOCAL_CHECKS=yes
(( RC == 0 )) && grep -qx 'SITE_NO_LOCAL_LEAN=1' "$fx/rt/env" || fail "nolocal step, OMA_NO_LOCAL_CHECKS=yes: not on"
nl_step "${land[@]}" KIND=github-hosted OMA_NO_LOCAL_CHECKS=0
(( RC == 0 )) && grep -qx 'SITE_NO_LOCAL_LEAN=0' "$fx/rt/env" || fail "nolocal step, OMA_NO_LOCAL_CHECKS=0: not off"
for bad in WAVES=0 URL= KEYS= SECOND_TRY=0 CHECKS_HERE=1; do
  nl_step "${land[@]}" KIND=github-hosted OMA_NO_LOCAL_CHECKS=1 "$bad"
  (( RC == 1 )) && grep -q '^::error title=batch-pr::SITE_NO_LOCAL_LEAN=1' "$fx/out" || fail "nolocal step, OMA_NO_LOCAL_CHECKS=1, $bad: rc $RC $(cat "$fx/out")"
done
# the rented runner's guard (batch-pr.yml and backlog.yml): this repository's schedule, dispatch or push on main only
for ev in schedule workflow_dispatch push; do
  step guard EVENT=$ev REF=refs/heads/main REPOSITORY=lefttosolve2/open-math-agents
  (( RC == 0 )) || fail "rented guard: $ev on main refused: $(cat "$fx/out")"
done
for bad in "EVENT=pull_request REF=refs/heads/main" "EVENT=pull_request_target REF=refs/heads/main" "EVENT=pull_request REF=refs/pull/7/merge" \
    "EVENT=push REF=refs/heads/dev" "EVENT=workflow_dispatch REF=refs/heads/dev" "EVENT=schedule REF=refs/tags/v1" "EVENT=issue_comment REF=refs/heads/main" \
    "EVENT= REF=refs/heads/main" "EVENT=schedule REF=refs/heads/main REPOSITORY=someone/open-math-agents" "EVENT=schedule REF=refs/heads/main REPOSITORY="; do
  # shellcheck disable=SC2086  # (word-split on purpose: NAME=value pairs)
  step guard REPOSITORY=lefttosolve2/open-math-agents $bad
  (( RC == 1 )) && grep -q '^::error title=Rented runner::' "$fx/out" || fail "rented guard: $bad let through: rc $RC $(cat "$fx/out")"
done
# runs-on: every job of batch-pr.yml GitHub-hosted, the batch job included, whatever the repository variables say (it
# holds main's write access, the site's OIDC token and main's caches); the merger (backlog.yml) too. A rented runner
# (the repository variable RENTED_RUNNER_LABEL) runs only the site lane split's work job, in .github/workflows/rented-lane.yml
# (dispatched only, on the branch rented-lane: never main's cache scope). The expressions evaluated: && and || return an
# operand, as GitHub's do; an empty string is false. Every other job of every workflow (.yml and .yaml, as parsed) runs
# on ubuntu-latest.
python3 -I - "$here/.github/workflows/batch-pr.yml" "$here/.github/workflows/backlog.yml" "$here/.github/workflows/rented-lane.yml" <<'PY' || fail "runs-on"
import json, re, sys, yaml
def ev(expr, inputs, vars):
    e = expr.strip()
    assert e.startswith("${{") and e.endswith("}}"), e
    e = e[3:-2].strip()
    py = e.replace("&&", " and ").replace("||", " or ")
    names = set(re.findall(r"[A-Za-z_][A-Za-z_.]*", re.sub(r"'[^']*'", "", py)))
    assert names <= {"and", "or", "inputs.lane", "vars.RENTED_RUNNER_LABEL", "vars.MERGER_RUNNER_LABEL", "fromJSON", "format", "toJSON"}, names
    py = py.replace("inputs.lane", "I").replace("vars.RENTED_RUNNER_LABEL", "V").replace("vars.MERGER_RUNNER_LABEL", "M")
    fmt = lambda f, *a: re.sub(r"\{(\d+)\}", lambda m: str(a[int(m.group(1))]), f)
    return eval(py, {"I": inputs.get("lane", ""), "V": vars.get("RENTED_RUNNER_LABEL", ""), "M": vars.get("MERGER_RUNNER_LABEL", ""), "fromJSON": json.loads, "toJSON": json.dumps, "format": fmt})
bpj = yaml.safe_load(open(sys.argv[1]))["jobs"]
bl = yaml.safe_load(open(sys.argv[2]))["jobs"]["merge"]["runs-on"]
assert bl == "ubuntu-latest", ("the merger must always be GitHub-hosted", bl)
for job, spec in bpj.items():
    if job == "gate":   # (the site gate: a call of site-gate.yml, every job of which is checked below)
        assert spec.get("uses") == "./.github/workflows/site-gate.yml" and "runs-on" not in spec, spec
        continue
    assert spec["runs-on"] == "ubuntu-latest", ("every job of batch-pr.yml GitHub-hosted", job, spec["runs-on"])
lbl = {"RENTED_RUNNER_LABEL": "lts-rented"}
# (the split's work job, rented-lane.yml: the rented label; its own checks: tests/test_site_lane_split.sh)
rl = yaml.safe_load(open(sys.argv[3]))
wj = rl["jobs"]["work"]; sw = wj["runs-on"]
assert ev(sw, {"lane": "site-0"}, lbl) == ["self-hosted", "lts-rented"] and ev(sw, {}, {"RENTED_RUNNER_LABEL": 'a"b'}) == ["self-hosted", 'a"b'], sw   # (quoted: toJSON)
assert ev(sw, {}, {"MERGER_RUNNER_LABEL": "lts-rented"}) == "ubuntu-latest", sw   # (no other variable moves it)
# (and it holds no permission but actions: read (site-claim, from the claim's run), and no secret but the rented
# runner's own key on the checking server, lts-sitelane-1; the run's token only for that download)
assert wj["permissions"] == {"actions": "read"} and rl["permissions"] == {"actions": "read"}, (wj.get("permissions"), rl.get("permissions"))
assert set(re.findall(r"secrets\.([A-Za-z0-9_]+)", json.dumps(wj))) == {"LEANFAST_SITELANE_KEY_ID", "LEANFAST_SITELANE_SECRET"}, re.findall(r"secrets\.\w+", json.dumps(wj))
assert not re.search(r"secrets\[|toJSON\(\s*secrets", json.dumps(wj)), "the work job reads secrets another way"
tok = [s for s in wj["steps"] if "github.token" in json.dumps(s)]
assert len(tok) == 1 and tok[0]["uses"].startswith("actions/download-artifact@") and tok[0]["with"]["github-token"] == "${{ github.token }}", tok
# (dispatched only, on rented-lane)
assert list(rl.get(True, rl.get("on"))) == ["workflow_dispatch"], rl.get(True)
# (its key's secrets are the environment rented-check's: the work job, and no other job of any workflow, names that
# environment or those secrets, nor holds them another way: a workflow-wide env, a reusable workflow's secrets)
assert wj.get("environment") == "rented-check", wj.get("environment")
import glob as _g, os as _o
SL = re.compile(r"LEANFAST_SITELANE_|rented-check")
for w in sorted(_g.glob(_o.path.join(_o.path.dirname(sys.argv[1]), "*.y*ml"))):
    y = yaml.safe_load(open(w))
    top = {k: v for k, v in y.items() if k != "jobs"}
    assert not SL.search(json.dumps(top, default=str)), ("the rented runner's key or environment outside its job", w)
    for job, spec in (y.get("jobs") or {}).items():
        if (_o.path.basename(w), job) == ("rented-lane.yml", "work"):
            continue
        assert not SL.search(json.dumps(spec, default=str)), ("the rented runner's key or environment in another job", w, job)
import glob, os
wd = os.path.dirname(sys.argv[1])
ws = sorted(glob.glob(os.path.join(wd, "*.yml")) + glob.glob(os.path.join(wd, "*.yaml")))
assert len(ws) > 2 and all(a in ws for a in sys.argv[1:4]), ws
for w in ws:
    t = open(w).read()
    if os.path.basename(w) != "rented-lane.yml":
        # (batch-pr.yml reads the variable only as the split's switch, never for a runner)
        assert "vars.RENTED_RUNNER_LABEL" not in t or os.path.basename(w) == "batch-pr.yml", w
        assert not re.search(r"runs-on:.*(self-hosted|vars\.)", t), ("only rented-lane.yml may leave GitHub-hosted runners", w)
    # (every job of every workflow GitHub-hosted, as parsed: a runs-on in any YAML form, a list or a block, included;
    # the one exception rented-lane.yml's work job, checked above)
    for job, spec in (yaml.safe_load(t).get("jobs") or {}).items():
        if (os.path.basename(w), job) == ("batch-pr.yml", "gate"):   # (a call of site-gate.yml, in this loop too)
            assert spec.get("uses") == "./.github/workflows/site-gate.yml", spec
        elif (os.path.basename(w), job) != ("rented-lane.yml", "work"):
            assert spec.get("runs-on") == "ubuntu-latest", ("every job but rented-lane.yml's work runs on ubuntu-latest", w, job, spec.get("runs-on"))
PY
# OMA_NO_LOCAL_CHECKS comes from the runner's own environment: no workflow sets, clears or overrides it (no env: key of
# that name at any level, no env: from an expression, no write to GITHUB_ENV, no unset/export/assignment in a step),
# and no tool assigns or unsets it. SITE_NO_LOCAL_LEAN, as the nolocal step sets it: no env: key of it anywhere (a
# step's env would override GITHUB_ENV), and the nolocal step's line the only write of it to GITHUB_ENV. (Round 12,
# Antigravity 8: a write is any step that names GITHUB_ENV and either switch, quoted or not, in any form: echo, printf,
# a heredoc, a group, a variable holding the file's name)
python3 -I - "$here" <<'PY' || fail "OMA_NO_LOCAL_CHECKS or SITE_NO_LOCAL_LEAN overridden somewhere"
import glob, os, re, sys, yaml
root = sys.argv[1]
SW = re.compile(r"OMA_NO_LOCAL_CHECKS|SITE_NO_LOCAL_LEAN")
NOLOCAL_STEP = ("batch-pr.yml", "Lean on this runner (SITE_NO_LOCAL_LEAN)")
NOLOCAL_WRITE = 'echo "nolocal=$on" >> "$GITHUB_OUTPUT"; echo "SITE_NO_LOCAL_LEAN=$on" >> "$GITHUB_ENV"'
setters = re.compile(r"(unset|export|declare|typeset|local|readonly|env\s+-u|env\s+--unset)\b[^\n#]*\bOMA_NO_LOCAL_CHECKS\b|(^|[\s;&|(])OMA_NO_LOCAL_CHECKS=|env\s+(-i|--ignore-environment)\b", re.M)
# (round 13: the name double-quoted, as the first quoted word after the command: strip() would drop it)
qsetters = re.compile(r'(unset|export|declare|typeset|local|readonly|env\s+-u|env\s+--unset)\b[^\n#"]*"OMA_NO_LOCAL_CHECKS\b', re.M)
def lines(text):   # (comment lines left out)
    return [l for l in text.splitlines() if not l.lstrip().startswith("#")]
def strip(text):   # (double-quoted strings left out too: messages may name the switch)
    return "\n".join(re.sub(r'"[^"\n]*"', '""', l) for l in lines(text))
def scan(name, doc):
    bad = []
    def walk(o, step):
        if isinstance(o, dict):
            if "run" in o and isinstance(o["run"], str): step = (name, o.get("name") or o.get("id") or o["run"][:40])
            for k, v in o.items():
                if k == "env" and isinstance(v, dict):
                    bad.extend(f"{name}: env: {key}" for key in v if SW.search(str(key)))
                if k == "env" and isinstance(v, str): bad.append(f"{name}: env from an expression ({v})")
                if k == "run" and isinstance(v, str):
                    code = lines(v)
                    if any("GITHUB_ENV" in l for l in code) and any(SW.search(l) for l in code):
                        writes = [l.strip() for l in code if "GITHUB_ENV" in l]
                        if step != NOLOCAL_STEP or writes != [NOLOCAL_WRITE] or any("OMA_NO_LOCAL_CHECKS" in l for l in writes):
                            bad.append(f"{name}: {step[1]}: GITHUB_ENV and a switch in one step: {writes}")
                    bad.extend(f"{name}: {m.group(0)}" for m in setters.finditer(strip(v)))
                    bad.extend(f"{name}: {m.group(0)}" for m in qsetters.finditer("\n".join(lines(v))))
                walk(v, step)
        elif isinstance(o, list):
            for v in o: walk(v, step)
    walk(doc, None)
    return bad
# the scanner itself, on overrides it must catch (each alone) and on the nolocal step it must let through
step = lambda run, **kw: {"jobs": {"j": {"steps": [dict({"name": "x", "run": run}, **kw)]}}}
caught = [
    step('echo "OMA_NO_LOCAL_CHECKS=0" >> "$GITHUB_ENV"'), step("echo OMA_NO_LOCAL_CHECKS=0 >> $GITHUB_ENV"),
    step("printf 'SITE_NO_LOCAL_LEAN=0\\n' >> \"$GITHUB_ENV\""), step('cat >> "$GITHUB_ENV" <<EOF\nOMA_NO_LOCAL_CHECKS=0\nEOF'),
    step('{\n  echo "SITE_NO_LOCAL_LEAN=0"\n} >> "$GITHUB_ENV"'), step('f=$GITHUB_ENV\necho "OMA_NO_LOCAL_CHECKS=" >> "$f"'),
    step("true", env={"OMA_NO_LOCAL_CHECKS": "0"}), step("true", env={"SITE_NO_LOCAL_LEAN": "0"}),
    {"env": {"OMA_NO_LOCAL_CHECKS": 0}, "jobs": {}}, {"jobs": {"j": {"env": {"SITE_NO_LOCAL_LEAN": ""}, "steps": []}}},
    step("true", env="${{ fromJSON(vars.E) }}"), step("unset OMA_NO_LOCAL_CHECKS"), step("env -u OMA_NO_LOCAL_CHECKS bash x"),
    step('export OMA_NO_LOCAL_CHECKS=0'), step('unset "OMA_NO_LOCAL_CHECKS"'), step("unset 'OMA_NO_LOCAL_CHECKS'"),
    step('export "OMA_NO_LOCAL_CHECKS=0"'), step('declare -x "OMA_NO_LOCAL_CHECKS=0"'), step('env -u "OMA_NO_LOCAL_CHECKS" bash x'),
    step("env --unset=OMA_NO_LOCAL_CHECKS bash x"), step("env --unset OMA_NO_LOCAL_CHECKS bash x"),
    step('env --unset="OMA_NO_LOCAL_CHECKS" bash x'), step("env --ignore-environment bash x"),
    {"jobs": {"j": {"steps": [{"name": NOLOCAL_STEP[1], "run": NOLOCAL_WRITE + '\necho "OMA_NO_LOCAL_CHECKS=0" >> "$GITHUB_ENV"'}]}}},
]
for d in caught:
    assert scan("batch-pr.yml", d), d
ok = {"jobs": {"j": {"steps": [{"name": NOLOCAL_STEP[1], "run": 'oma=0; [[ ${OMA_NO_LOCAL_CHECKS:-0} == 0 ]] || oma=1\n' + NOLOCAL_WRITE + '\necho "SITE_NO_LOCAL_LEAN=1: no Lean"'}]}}}
assert not scan("batch-pr.yml", ok), scan("batch-pr.yml", ok)
assert scan("other.yml", ok)   # (that step's write, in any other workflow: caught)
bad = []
wfs = glob.glob(f"{root}/.github/workflows/*.y*ml") + glob.glob(f"{root}/.github/actions/**/*.y*ml", recursive=True)
assert len(wfs) > 5, wfs
assert f"{root}/.github/workflows/rented-lane.yml" in wfs, "the scan covers rented-lane.yml"
for f in wfs:
    bad += scan(os.path.basename(f), yaml.safe_load(open(f)))
for f in ("batch_pr.sh", "site_batch.sh", "site_batch_remote.sh", "site_split.sh", "site_lane.sh", "batch_lib.sh", "check.sh", "batch_check.sh"):
    t = open(f"{root}/tools/{f}").read()
    bad += [f"{f}: {m.group(0)}" for m in setters.finditer(strip(t))]
    bad += [f"{f}: {m.group(0)}" for m in qsetters.finditer("\n".join(lines(t)))]
    # (the checkers write other variables to GITHUB_ENV, BV_CHANGED, and refuse on the switch: there, a GITHUB_ENV line
    # that names it)
    envl = [l for l in lines(t) if "GITHUB_ENV" in l]
    if any("OMA_NO_LOCAL_CHECKS" in l for l in envl) or f not in ("check.sh", "batch_check.sh") and envl and any("OMA_NO_LOCAL_CHECKS" in l for l in lines(t)):
        bad.append(f"{f}: GITHUB_ENV and OMA_NO_LOCAL_CHECKS")
assert not bad, bad
PY
# the lane asked for: one of site-0 to site-6 alone
step check LANE=site-1 OTHER=; (( RC == 0 )) || fail "lane site-1 refused: $(cat "$fx/out")"
step check LANE=site-5 OTHER=; (( RC == 0 )) || fail "lane site-5 refused: $(cat "$fx/out")"
step check LANE=site-6 OTHER=; (( RC == 0 )) || fail "lane site-6 refused: $(cat "$fx/out")"
for bad in site-7 SITE-0 "site-0 site-1" site- ""; do
  step check LANE="$bad" OTHER=; (( RC != 0 )) && grep -q '^::error' "$fx/out" || fail "lane '$bad' accepted: $(cat "$fx/out")"
done
step check LANE=site-0 OTHER=1; (( RC != 0 )) || fail "a lane with a pull request's number accepted"
# shard 0 starts the lanes that have no run queued or running (completed runs and the loop's own runs do not count)
runs "$(run 1 in_progress 'batch-pr site lane site-1')" "$(run 2 completed 'batch-pr site lane site-0')" "$(run 3 in_progress batch-pr)"
step start
(( RC == 0 )) && [[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main -f lane=site-0" ]] || fail "lanes started: rc $RC, $(dispatched) ($(cat "$fx/out"))"
runs "$(run 1 queued 'batch-pr site lane site-1')" "$(run 2 pending 'batch-pr site lane site-0')"
step start; (( RC == 0 )) && [[ -z $(dispatched) ]] || fail "lanes already queued started again: $(dispatched)"
# SITE_LANE_COUNT (default 2): the first that many lanes; 6: all six; 7: site-6 too; junk: 2; 0: 1; over 7: 6
runs
for c in "6 site-0,site-1,site-2,site-3,site-4,site-5" "3 site-0,site-1,site-2" "junk site-0,site-1" "0 site-0" "7 site-0,site-1,site-2,site-3,site-4,site-5,site-6" "99 site-0,site-1,site-2,site-3,site-4,site-5" "- site-0,site-1"; do
  read -r n want <<< "$c"; if [[ $n == - ]]; then step start; else step start LANE_COUNT="$n"; fi
  got=$(dispatched | sed 's/.*lane=//' | paste -sd, -)
  (( RC == 0 )) && [[ $got == "$want" ]] || fail "SITE_LANE_COUNT $n: started $got (want $want; rc $RC)"
done
runs "$(run 1 in_progress 'batch-pr site lane site-4')"
# (the job ax_lane: SITE_AX_LANE names a lane that is not one of them, that has no run, or the runs cannot be listed: an
# error; a run going or queued: not a word. A name that cannot run: at once; else asked 16 times, 30 s apart)
axlane() { rm -f "$fx/slept"; step axlane PATH="$fx/nosleep:$PATH" "$@"; got=$(grep -c '^::error title=SITE_AX_LANE::' "$fx/out"); slept=$(cat "$fx/slept" 2>/dev/null | wc -l); }
all=(); for l in 0 1 2 3 4 5 6 7 9; do all+=("$(run "$l" in_progress "batch-pr site lane site-$l")"); done; runs "${all[@]}"
for c in "2|site-5|1" "2|site-1|0" "6|site-5|0" "6|site-9|1" "2|Site-1|1" "junk|site-2|1" "0|site-0|0" "99|site-5|0" "6|site-6|1" "7|site-6|0" "7|site-5|0" "7|site-7|1" "99|site-6|1" "6|site-4 site-5|1" "6|site-5 |1" "6|gate|1"; do
  IFS='|' read -r n l want <<< "$c"; axlane LANE_COUNT="$n" AX_LANE="$l"
  (( RC == want && got == want && slept == 0 )) && [[ -z $(dispatched) ]] || fail "ax_lane '$l' with $n lanes: rc $RC, $got errors, $slept waits"
done
axlane LANE_COUNT=6 AX_LANE=site-5 SPLIT=1; (( RC == 1 && got == 1 && slept == 0 )) && grep -q '^::error.*the site lane split is on' "$fx/out" || fail "ax_lane under the split: rc $RC, $got errors"
runs "$(run 1 queued 'batch-pr site lane site-5')"; axlane LANE_COUNT=6 AX_LANE=site-5; (( RC == 0 && slept == 0 )) || fail "ax_lane: a queued run not taken: rc $RC"
runs "$(run 1 in_progress 'batch-pr site lane site-4')" "$(run 2 completed 'batch-pr site lane site-5')" "$(run 3 in_progress batch-pr)"
axlane LANE_COUNT=6 AX_LANE=site-5; (( RC == 1 && got == 1 && slept == 15 )) && grep -q '^::error.*site-5 has no run queued or running' "$fx/out" || fail "ax_lane, no run of it: rc $RC, $got errors, $slept waits"
mv "$fx/runs.json" "$fx/runs.off"; axlane LANE_COUNT=6 AX_LANE=site-5
(( RC == 1 && got == 1 && slept == 15 )) && grep -q '^::error.*could not be listed' "$fx/out" || fail "ax_lane, the runs unreadable: rc $RC, $got errors, $slept waits"
# (refused twice, or the lane started a moment later: asked again, and green)
printf '#!/usr/bin/env bash\necho "$1" >> "%s"\n(( $(wc -l < "%s") < 2 )) || cp "%s" "%s"\n' "$fx/slept" "$fx/slept" "$fx/runs.late" "$fx/runs.json" > "$fx/late.sleep"; mkdir -p "$fx/late"; mv "$fx/late.sleep" "$fx/late/sleep"; chmod +x "$fx/late/sleep"
runs "$(run 1 in_progress 'batch-pr site lane site-5')"; mv "$fx/runs.json" "$fx/runs.late"
for v in none other; do
  if [[ $v == other ]]; then mv "$fx/runs.off" "$fx/runs.json"; else rm -f "$fx/runs.json"; fi
  rm -f "$fx/slept"; step axlane PATH="$fx/late:$PATH" LANE_COUNT=6 AX_LANE=site-5; (( RC == 0 && $(wc -l < "$fx/slept") == 2 )) && ! grep -q '^::error' "$fx/out" || fail "ax_lane, $v at first: rc $RC, $(cat "$fx/out")"
done
runs "$(run 1 in_progress 'batch-pr site lane site-4')"
step start LANE_COUNT=6; [[ $(dispatched | sed 's/.*lane=//' | paste -sd, -) == site-0,site-1,site-2,site-3,site-5 ]] || fail "SITE_LANE_COUNT 6 beside a running site-4: $(dispatched)"
rm -f "$fx/runs.json"   # the runs cannot be listed: nothing started, and the shard goes on
step start; (( RC == 0 )) && [[ -z $(dispatched) ]] || fail "the runs unreadable: rc $RC, $(dispatched)"
# the loop's restart does not count the lanes' runs (a lane may run for hours beside the loop)
echo $(( $(date +%s) - 3600 )) > "$fx/rt/work-start"
# The fixtures expect one attempt. On a broken stub, fail the assertions
# immediately instead of sleeping until the workflow's production deadline.
echo $(( $(date +%s) - 292 * 60 )) > "$fx/rt/job-start"
runs "$(run 9 in_progress batch-pr)" "$(run 1 in_progress 'batch-pr site lane site-0')" "$(run 2 pending 'batch-pr site lane site-1')"
step next PR=
(( RC == 0 )) && [[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main" ]] || fail "the loop not restarted beside a lane: $(dispatched) ($(cat "$fx/out"))"
runs "$(run 9 in_progress batch-pr)" "$(run 1 in_progress 'batch-pr site lane site-0')" "$(run 4 queued batch-pr)"
step next PR=
(( RC == 0 )) && [[ -z $(dispatched) ]] && grep -q 'another batch-pr run is queued or running' "$fx/out" ||
  fail "a fresh queued loop must prevent dispatch: $(dispatched) ($(cat "$fx/out"))"
runs "$(run 9 in_progress batch-pr)" "$(run 4 queued batch-pr 2020-01-01T00:00:00Z)"
step next PR=
(( RC == 0 )) && [[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main" ]] || fail "stale queued loop blocked a new run"
# a lane whose time ran out starts its next run, unless one of the same lane is queued or running
echo time > "$fx/rt/lane-end"
runs "$(run 9 in_progress 'batch-pr site lane site-0')" "$(run 1 in_progress 'batch-pr site lane site-1')" "$(run 3 queued batch-pr)"
step again LANE=site-0
(( RC == 0 )) && [[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main -f lane=site-0" ]] || fail "the lane's next run: $(dispatched) ($(cat "$fx/out"))"
runs "$(run 9 in_progress 'batch-pr site lane site-0')" "$(run 5 pending 'batch-pr site lane site-0')"
step again LANE=site-0; (( RC == 0 )) && [[ -z $(dispatched) ]] || fail "the lane's next run already queued, started again: $(dispatched)"
runs "$(run 9 in_progress 'batch-pr site lane site-0')"   # nothing else: only the reason holds the next run back
for w in short halted; do
  echo "$w" > "$fx/rt/lane-end"; step again LANE=site-0
  (( RC == 0 )) && [[ -z $(dispatched) ]] || fail "the lane restarted after '$w': rc $RC, $(dispatched)"
done
# a lane past SITE_LANE_COUNT (default 2) is not started again; within it, it is
echo time > "$fx/rt/lane-end"
step again LANE=site-3; (( RC == 0 )) && [[ -z $(dispatched) ]] && grep -q 'past SITE_LANE_COUNT' "$fx/out" || fail "site-3 restarted past SITE_LANE_COUNT 2: $(dispatched)"
step again LANE=site-3 LANE_COUNT=6; (( RC == 0 )) && [[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main -f lane=site-3" ]] || fail "site-3 under SITE_LANE_COUNT 6: $(dispatched) ($(cat "$fx/out"))"
step again LANE=site-6 LANE_COUNT=7; (( RC == 0 )) && [[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main -f lane=site-6" ]] || fail "site-6 under SITE_LANE_COUNT 7: $(dispatched) ($(cat "$fx/out"))"
step again LANE=site-6 LANE_COUNT=6; (( RC == 0 )) && [[ -z $(dispatched) ]] || fail "site-6 restarted past SITE_LANE_COUNT 6: $(dispatched)"
step again LANE=site-5 LANE_COUNT=5; (( RC == 0 )) && [[ -z $(dispatched) ]] || fail "site-5 restarted past SITE_LANE_COUNT 5: $(dispatched)"
rm -f "$fx/rt/lane-end"; step again LANE=site-0
(( RC == 0 )) && [[ -z $(dispatched) ]] || fail "the lane restarted with no reason written: rc $RC, $(dispatched) ($(cat "$fx/out"))"

# (18 Dec, site-1) a lane's next run that failed to start (startup_failure, its run-name read or not): dispatched again
# once, ~60 s on (tools/lane_dispatch.sh, at once here); a run of it queued, in progress or a success: not; the runs
# unreadable for the check: the step's success all the same
echo time > "$fx/rt/lane-end"
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ \$1 == run && \$2 == list ]]; then
  n=\$(( \$(cat "$fx/lists" 2>/dev/null || echo 0) + 1 )); echo \$n > "$fx/lists"
  f="$fx/runs.json"; (( n > 1 )) && [[ -e "$fx/runs2.json" ]] && f="$fx/runs2.json"
  [[ -r \$f ]] || exit 1; jq -r "\${!#}" "\$f"; exit \$?
fi
if [[ \$1 == workflow && \$2 == run ]]; then echo "\$*" >> "$fx/dispatched"; exit 0; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
fresh=$(date -u +%FT%TZ -d '+5 seconds')
run2() { printf '{"databaseId": %s, "status": "%s", "conclusion": "%s", "displayTitle": "%s", "createdAt": "%s"}' "$1" "$2" "$3" "$4" "$fresh"; }
for c in "startup_failure batch-pr%20site%20lane%20site-0 2" "startup_failure batch-pr 2" "- batch-pr%20site%20lane%20site-0 1" "success batch-pr%20site%20lane%20site-0 1" "startup_failure batch-pr%20site%20lane%20site-1 1"; do
  read -r co ti want <<< "$c"; ti=${ti//%20/ }
  rm -f "$fx/lists"; runs "$(run 9 in_progress 'batch-pr site lane site-0')"
  if [[ $co == - ]]; then printf '[%s]\n' "$(run2 10 queued '' "$ti")" > "$fx/runs2.json"; else printf '[%s]\n' "$(run2 10 completed "$co" "$ti")" > "$fx/runs2.json"; fi
  step again LANE=site-0
  (( RC == 0 )) && [[ $(dispatched | grep -c 'lane=site-0$') == "$want" ]] || fail "the lane's next run, then $co '$ti': rc $RC, $(dispatched) ($(cat "$fx/out"))"
done
rm -f "$fx/lists"; runs "$(run 9 in_progress 'batch-pr site lane site-0')"; printf 'not json' > "$fx/runs2.json"
step again LANE=site-0; (( RC == 0 )) && [[ $(dispatched | wc -l) == 1 ]] && grep -q 'could not be read: the dispatch left as it is' "$fx/out" || fail "the check unreadable: rc $RC ($(cat "$fx/out"))"
rm -f "$fx/runs2.json"
# shard 0: the lanes it started (Start the site lanes: $RUNNER_TEMP/lanes-started), checked after the checkout
rm -f "$fx/rt/lanes-started"; runs; step start LANE_COUNT=2
[[ $(cut -d' ' -f1 "$fx/rt/lanes-started" 2>/dev/null | paste -sd, -) == site-0,site-1 ]] || fail "lanes-started: $(cat "$fx/rt/lanes-started" 2>/dev/null)"
runs "$(run2 10 completed startup_failure 'batch-pr site lane site-1')" "$(run2 11 in_progress '' 'batch-pr site lane site-0')"
step started
(( RC == 0 )) && [[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main -f lane=site-1" ]] || fail "shard 0's check: rc $RC, $(dispatched) ($(cat "$fx/out"))"
rm -f "$fx/rt/lanes-started"; step started; (( RC == 0 )) && [[ -z $(dispatched) ]] || fail "shard 0's check, nothing started: rc $RC"

# (18 Dec, site-0 run 50399548144: the clone of main timed out twice) a lane's run that failed before its work (the work
# step skipped: no claim taken) starts the lane's next run once, ~60 s on (LANE_FAILURE_WAIT), marked after_failure=1;
# a run so started that fails so too: not again (a warning); the work skipped on a run that did not fail (past
# SITE_LANE_COUNT, its clone slot): not; the work failed (no reason written): left to the loop, as before
rm -f "$fx/rt/lane-end" "$fx/runs2.json"
runs "$(run 9 in_progress 'batch-pr site lane site-0')"
step again LANE=site-0 WORK=skipped JOB=failure AFTER_FAILURE= LANE_FAILURE_WAIT=0
(( RC == 0 )) && [[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main -f lane=site-0 -f after_failure=1" ]] && grep -q 'failed before its work (no claim taken)' "$fx/out" ||
  fail "a run failed before its work: rc $RC, $(dispatched) ($(cat "$fx/out"))"
step again LANE=site-0 WORK=skipped JOB=failure AFTER_FAILURE=1 LANE_FAILURE_WAIT=0
(( RC == 0 )) && [[ -z $(dispatched) ]] && grep -q '::warning title=batch-pr::the lane site-0 failed before its work again' "$fx/out" || fail "a second early failure in a row restarted: rc $RC, $(dispatched)"
step again LANE=site-0 WORK=skipped JOB=success AFTER_FAILURE= LANE_FAILURE_WAIT=0
(( RC == 0 )) && [[ -z $(dispatched) ]] || fail "the work skipped on a run that did not fail: restarted ($(dispatched))"
step again LANE=site-0 WORK=failure JOB=failure AFTER_FAILURE= LANE_FAILURE_WAIT=0
(( RC == 0 )) && [[ -z $(dispatched) ]] || fail "the work failed, no reason: restarted ($(dispatched))"
step again LANE=site-3 WORK=skipped JOB=failure AFTER_FAILURE= LANE_FAILURE_WAIT=0
(( RC == 0 )) && [[ -z $(dispatched) ]] || fail "an early failure past SITE_LANE_COUNT: restarted ($(dispatched))"
runs "$(run 9 in_progress 'batch-pr site lane site-0')" "$(run 5 pending 'batch-pr site lane site-0')"
step again LANE=site-0 WORK=skipped JOB=failure AFTER_FAILURE= LANE_FAILURE_WAIT=0
(( RC == 0 )) && [[ -z $(dispatched) ]] || fail "an early failure beside a queued run of the lane: restarted ($(dispatched))"
echo time > "$fx/rt/lane-end"; runs "$(run 9 in_progress 'batch-pr site lane site-0')"
step again LANE=site-0 WORK=success JOB=success AFTER_FAILURE=1
[[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main -f lane=site-0" ]] || fail "a run that ran its work: the chain not reset: $(dispatched)"
# (19 Dec) a lane dispatched with dry_run, pr, credit_only or site_release fails before the checkout (no tools/): not
# started again (tools/site_lanes.sh past would exit 127, not 1, and the lane be dispatched again)
mkdir -p "$fx/nocheckout"; rm -f "$fx/rt/lane-end"; runs "$(run 9 in_progress 'batch-pr site lane site-0')"
pushd "$fx/nocheckout" > /dev/null
step again_bare LANE=site-0 WORK=skipped JOB=failure AFTER_FAILURE= LANE_FAILURE_WAIT=0
popd > /dev/null
(( RC == 0 )) && [[ -z $(dispatched) ]] && grep -q 'no checkout here' "$fx/out" || fail "a lane's run with no checkout: rc $RC, started again: $(dispatched) ($(cat "$fx/out"))"
# main's clone saved by the first job to finish it (the room step): today's key there already, not saved again
mkdir -p "$fx/room/bin" "$fx/room/ws/.git/objects/pack"; echo x > "$fx/room/ws/.git/HEAD"
cat > "$fx/room/bin/gh" <<EOF
#!/usr/bin/env bash
[[ \$1 == api ]] || exit 1
cat "$fx/room/caches"
EOF
chmod +x "$fx/room/bin/gh"
printf '1 1000 2026-12-18T00:00:00Z refs/heads/main oma-ws-v1-20261217\n' > "$fx/room/caches"
: > "$fx/room/out"; step room PATH="$fx/room/bin:$PATH" WS="$fx/room/ws" KEY=oma-ws-v1-20261218 MAX_GB=7 GITHUB_OUTPUT="$fx/room/out"
(( RC == 0 )) && grep -qx 'save=1' "$fx/room/out" || fail "room: today's key not there: not saved ($(cat "$fx/out"))"
printf '2 1000 2026-12-18T01:00:00Z refs/heads/main oma-ws-v1-20261218\n' >> "$fx/room/caches"
: > "$fx/room/out"; step room PATH="$fx/room/bin:$PATH" WS="$fx/room/ws" KEY=oma-ws-v1-20261218 MAX_GB=7 GITHUB_OUTPUT="$fx/room/out"
(( RC == 0 )) && ! grep -q 'save=1' "$fx/room/out" && grep -q 'saved already by another job' "$fx/out" || fail "room: today's key there: saved again ($(cat "$fx/out"))"

(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "site lane: all checks passed"
