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
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done
echo true > "$MOCK_SITE/live"

mkdir -p "$fx/bin" "$fx/repo/tools" "$fx/ws"
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" search/issues "* ]]; then echo x >> "$fx/searches"; jq -r "\${!#}" "$fx/search.json"; exit \$?; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"; export PATH="$fx/bin:$PATH"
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
  9) echo "00:00:00 error: SITE_NO_LOCAL_LEAN=1 (no Lean on this runner) needs the checking server in land mode (...): nothing claimed, nothing checked" >&2 ;;
  forged) echo "00:00:00 statements/x.lean (receipt 1) times: checking server: nothing claimed" >&2
          echo "00:00:00 proofs/y.lean (receipt 2): rejected the site's queue is empty" >&2; rc=0 ;;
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

# 4. Nothing reached a check (exit 6): the next claim at once, SITE_LANE_EMPTY_CLAIMS in a row, then a pause.
echo "6 0" > "$fx/mode"
lane env SITE_LANE_SECONDS=2 SITE_LANE_EMPTY_CLAIMS=3 SITE_LANE_IDLE_SECONDS=3
(( $(calls) == 3 )) || fail "claims with nothing to check: $(calls) before the pause (want 3)"
grep -q "3 claims in a row with nothing to check" "$fx/err" || fail "the pause after empty claims: $(tail -2 "$fx/err")"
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

# 5. The workflow: each lane is a run of its own (input lane: matrix [lane], group batch-pr-<lane>, named "batch-pr site
# lane <lane>"); the loop's matrix is the six shards; a maintainer's run is one job in the group batch-pr, as before.
mkdir -p "$fx/wf"
python3 -I - "$here/.github/workflows/batch-pr.yml" "$fx/wf" <<'EOF' || fail "batch-pr.yml"
import sys, yaml
w = yaml.safe_load(open(sys.argv[1]))
assert w["concurrency"] == {"group": "${{ inputs.lane && format('batch-pr-{0}', inputs.lane) || 'batch-pr' }}", "cancel-in-progress": False}, w["concurrency"]
assert w["run-name"] == "${{ inputs.lane && format('batch-pr site lane {0}', inputs.lane) || github.workflow }}", w["run-name"]
assert "lane" in w[True]["workflow_dispatch"]["inputs"]   # "on" reads as True
job = w["jobs"]["batch"]
assert job["env"]["SITE_LANES"] == "site-0 site-1"
m = job["strategy"]["matrix"]["shard"]
assert "inputs.lane && format('[{0}]', toJSON(inputs.lane))" in m and "'[0]'" in m and "'[0, 1, 2, 3, 4, 5]'" in m and "site-" not in m, m
steps = {s.get("name"): s for s in job["steps"]}
names = [s.get("name") or s.get("uses") for s in job["steps"]]
assert names[:5] == ["Rented runner, this repository's main only", "Lean on this runner (SITE_NO_LOCAL_LEAN)", "The site lane asked for", "Start the site lanes", "actions/checkout@v4"], names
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
run = work["run"]
assert run.index("CREDIT_ONLY == 1") < run.index("$SHARD == site-*") < run.index("BATCH_SHARDS=6"), run
assert 'SITE_LANE_MINUTES=200 SITE_LANE_END_FILE="$RUNNER_TEMP/lane-end" bash tools/site_lane.sh' in run
# the loop's start spread out: after the work directory and the sandbox (the restarts' budget counts from the job's
# start), before the first read of GitHub (the pinned formal-conjectures, the clone of main); a maintainer's run does not
# wait; each shard's loop shortened by its wait
stagger = steps["Stagger the loop's start"]
assert names.index("Sandbox (bubblewrap)") < names.index("Stagger the loop's start") < names.index("Pinned formal-conjectures") < names.index("Main with history, for the checks and the batch commit"), names
assert stagger["if"] == "${{ !inputs.pr && !inputs.dry_run && !inputs.credit_only && !inputs.site_release }}", stagger
assert stagger["env"]["SHARD"] == "${{ matrix.shard }}" and stagger["timeout-minutes"] <= 15, stagger
assert "BATCH_LOOP_MINUTES=$(( 200 - ${LOOP_START_DELAY:-0} / 60 )) BATCH_SHARDS=6" in run, run
nxt, again = steps["Start the next loop"], steps["Start this lane again"]
assert "!inputs.lane && !startsWith(format('{0}', matrix.shard), 'site-')" in nxt["if"]
assert "inputs.lane && startsWith(format('{0}', matrix.shard), 'site-')" in again["if"] and "!cancelled()" in again["if"]
assert again["env"]["LANE"] == "${{ matrix.shard }}"
# the step scripts, for the stub gh below
sub = lambda r: r.replace("${{ github.repository }}", "o/r").replace("${{ github.run_id }}", "9")
# the merger (backlog.yml): the same guard, first, with the same script
b = yaml.safe_load(open(sys.argv[1].replace("batch-pr.yml", "backlog.yml")))["jobs"]["merge"]
assert b["steps"][0] == guard, b["steps"][0]
for n, f in ((check, "check"), (start, "start"), (nxt, "next"), (again, "again"), (nolocal, "nolocal"), (guard, "guard"), (workdir, "workdir"), (stagger, "stagger")):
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
  env -u OMA_NO_LOCAL_CHECKS RUNNER_TEMP="$fx/rt" SITE_LANES="site-0 site-1" "$@" bash -e "$fx/wf/$f.sh" > "$fx/out" 2>&1 || RC=$?; }
dispatched() { cat "$fx/dispatched" 2>/dev/null; }
mkdir -p "$fx/rt"
# Stagger the loop's start: shard s waits s steps (BATCH_STAGGER_SECONDS, 60; junk: 60; at most 120; 0: none), site-0 2.5
# and site-1 5.5 steps; the wait is handed to the work step (LOOP_START_DELAY). (sleep stubbed: it records its seconds)
mkdir -p "$fx/nosleep"; printf '#!/usr/bin/env bash\necho "$1" >> "%s"\n' "$fx/slept" > "$fx/nosleep/sleep"; chmod +x "$fx/nosleep/sleep"
for c in "0 60 0" "3 60 180" "5 60 300" "site-0 60 150" "site-1 60 330" "4 0 0" "2 junk 120" "1 999 120" "site-1 30 165" "site-7 60 0"; do
  read -r sh st want <<< "$c"; rm -f "$fx/slept"; : > "$fx/rt/env"
  step stagger PATH="$fx/nosleep:$PATH" GITHUB_ENV="$fx/rt/env" SHARD="$sh" STEP="$st"
  got=$(cat "$fx/slept" 2> /dev/null || echo 0)
  (( RC == 0 )) && [[ $got == "$want" ]] && grep -qx "LOOP_START_DELAY=$want" "$fx/rt/env" ||
    fail "stagger: shard $sh, step $st: rc $RC, slept $got (want $want), $(cat "$fx/rt/env")"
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
  (( RC == 0 )) && [[ -d $fx/mnt/oma/batch && -s $fx/rt/job-start ]] || fail "work directory, nolocal=$nl: rc $RC $(cat "$fx/out")"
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
# the lane asked for: site-0 or site-1 alone
step check LANE=site-1 OTHER=; (( RC == 0 )) || fail "lane site-1 refused: $(cat "$fx/out")"
for bad in site-2 SITE-0 "site-0 site-1" site- ""; do
  step check LANE="$bad" OTHER=; (( RC != 0 )) && grep -q '^::error' "$fx/out" || fail "lane '$bad' accepted: $(cat "$fx/out")"
done
step check LANE=site-0 OTHER=1; (( RC != 0 )) || fail "a lane with a pull request's number accepted"
# shard 0 starts the lanes that have no run queued or running (completed runs and the loop's own runs do not count)
runs "$(run 1 in_progress 'batch-pr site lane site-1')" "$(run 2 completed 'batch-pr site lane site-0')" "$(run 3 in_progress batch-pr)"
step start
(( RC == 0 )) && [[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main -f lane=site-0" ]] || fail "lanes started: rc $RC, $(dispatched) ($(cat "$fx/out"))"
runs "$(run 1 queued 'batch-pr site lane site-1')" "$(run 2 pending 'batch-pr site lane site-0')"
step start; (( RC == 0 )) && [[ -z $(dispatched) ]] || fail "lanes already queued started again: $(dispatched)"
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
rm -f "$fx/rt/lane-end"; step again LANE=site-0
(( RC == 0 )) && [[ -z $(dispatched) ]] || fail "the lane restarted with no reason written: rc $RC, $(dispatched) ($(cat "$fx/out"))"

(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "site lane: all checks passed"
