#!/usr/bin/env bash
# The dispatcher's side of the intake batch (tools/merger_intake.sh, switch .github/merger-intake): one GraphQL read for
# the queued pull requests (and one for their files' bytes) writes $ROOT/intake/<pr>.<head>.json for the reviews of
# check-proof and batch checker rows; done rows and fresh records are not read again; a 429 or gitmon answer halves
# the admission rate for each 5-minute window it is seen in; nothing at all happens while the switch is off. Round 1
# review: reads at most every 60 s, doubled per limited read; only gh's error output or GraphQL's error type counts as
# limited (never pull request content); the bucket's token is taken only when a review starts; the main pointer is not
# written while off.
# Round 2: a dropped head's marker outlives the 15-minute cleanup; the read honours GitHub backoff and admissions.
# Round 3: the marker stays while a row names its head and crosses a merger hand-over (merger-state); the read is
# bounded by the free review slots, in queue order. Round 5: main is read every 60 s only while a review could take a
# queued row now (else 120 s, as with the switch off). Round 6: that capacity (intake_capacity) is the one count for the
# read and the refresh: it counts the running reviews itself and gives none under budget_low, the order wait or an
# empty queue; the 60 s refresh also needs a queued row that would use a record. Round 7: only rows the dispatcher would
# select count (its own eligibility filter, merger_pick.sh): not a head the durable writer owns, nor a second row of a
# green head already under review. Round 8: the free slots are those the dispatcher's own admission check
# (can_admit_review_slot) would fill: past SLOTS only in ordering mode under a live extra-slots grant.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
fail() { echo "FAIL: $*" >&2; cat "$ROOT/merger_out.txt" >&2 2>/dev/null || :; exit 1; }
ROOT=$fixture REPO=example/test
export REPO ROOT
mkdir -p "$ROOT/base/.github" "$ROOT/base/tools" "$ROOT/done"
cp "$here/tools/merger_intake.py" "$here/tools/current_revisions.py" "$ROOT/base/tools/"
source "$here/tools/merger_workers.sh"   # (merger_loop.sh sources both before merger_intake.sh)
source "$here/tools/merger_pick.sh"
source "$here/tools/merger_intake.sh"
: > "$ROOT/merger_out.txt"

H7=$(printf 'a%.0s' {1..40}) H8=$(printf 'b%.0s' {1..40}) H9=$(printf 'c%.0s' {1..40})
# gh: answers both queries like GitHub, and logs each query
gh() {
  local q="" a
  for a in "$@"; do [[ $a == query=* ]] && q=${a#query=}; done
  printf '%s\n' "$q" >> "$ROOT/gh.log"
  if [[ -e $ROOT/limited ]]; then echo 'gh: gitmon refuses to schedule us (HTTP 429)' >&2; return 1; fi
  python3 -I - "$q" <<'PY'
import hashlib, json, os, re, sys
q = sys.argv[1]
heads = {"7": "a", "8": "b", "9": "c", "10": "e"}
repo = {"nameWithOwner": "example/test", "ref": {"name": "main", "target": {"oid": "d" * 40}}}
assert len(re.findall(r"\bbody\b", q)) == q.count("pullRequest(")
assert len(re.findall(r"\bbyteSize\b", q)) == q.count("object(")
for n, number in re.findall(r"p([0-9]+):pullRequest\(number:([0-9]+)\)", q):
    assert n == number
    head = heads[n] * 40
    files = [{"path": "proofs/P%s.lean" % n, "changeType": "ADDED"}]
    if n == "10":   # two files: no record, a marker
        files.append({"path": "proofs/Q.lean", "changeType": "ADDED"})
    repo["p" + n] = {"number": int(n), "state": "OPEN", "isDraft": False, "baseRefName": "main", "headRefOid": head,
        "createdAt": "2026-12-13T10:00:00Z", "title": "t", "body": "gh: (HTTP 429) gitmon RATE_LIMITED secondary rate limit gitmon refuses to schedule us: fail-fast:network",
        "url": "https://github.com/example/test/pull/" + n,
        "changedFiles": len(files), "author": {"__typename": "User", "login": "u"},
        "labels": {"totalCount": 0, "nodes": [], "pageInfo": {"hasNextPage": False}},
        "files": {"totalCount": len(files), "nodes": files}}
for n, expression in re.findall(r'b([0-9]+):object\(expression:"([^"]+)"\)', q):
    assert expression == heads[n] * 40 + ":proofs/P%s.lean" % n
    text = "theorem t%s : True := trivial" % n
    d = text.encode()
    repo["b" + n] = {"__typename": "Blob", "oid": hashlib.sha1(b"blob %d\0" % len(d) + d).hexdigest(),
                     "byteSize": len(d), "isBinary": False, "isTruncated": False, "text": text}
reply = {"data": {"repository": repo}}
if os.path.exists(os.environ["ROOT"] + "/partial"):
    alias = "p9" if "p8" in repo else "b7"
    assert alias in repo
    reply["errors"] = [{"path": ["repository", alias]}]
print(json.dumps(reply))
sys.exit(int("errors" in reply))
PY
}
export -f gh
QL=("1	$H7	1	u	t	success	check-proof #7	"
    "2	$H8	1	u	t	success	batch #8	batch"
    "3	$H9	1	u	t	success	check-proof #9	")
QI=0
TARGET_SLOTS=8 SLOTS=8 RUNNING_REVIEWS=0   # (merger_loop.sh: review_worker_target, running_reviews)
wait_batch() { [[ -z $INTAKE_PID ]] || wait "$INTAKE_PID" || :; }
# busy <n>: reviews running in slots 1..n (live processes: intake counts the running reviews itself, running_reviews)
busy() {
  local i
  for i in "${!SPID[@]}"; do [[ -z ${SPID[$i]} ]] || { kill "${SPID[$i]}" 2>/dev/null || :; wait "${SPID[$i]}" 2>/dev/null || :; }; done
  SPID=(); for (( i = 1; i <= $1; i++ )); do sleep 300 & SPID[$i]=$!; done
  RUNNING_REVIEWS=$1
}
trap 'busy 0; rm -rf "$fixture"' EXIT

# off: nothing read
NOW=$(date +%s)
# the review slots, all copied at the tools in use and idle (merger_loop.sh: sync_slot, ready_review_slot)
TOOLS_REV=t SLOT_REFRESH_AGE=3600; declare -A SYNCED=() SYNCED_AT=() SYNC_PIDS=(); SPID=()
for i in {1..8}; do mkdir -p "$ROOT/base_$i"; SYNCED[$i]=t SYNCED_AT[$i]=$NOW; done
intake_batch "$NOW"; wait_batch
[[ ! -e $ROOT/gh.log && ! -d $ROOT/intake ]] || fail "read while the switch is off"
intake_bucket_admits "$NOW" || fail "bucket holds while the switch is off"
# off: the refresh hook writes nothing (byte-identical to main)
git init -q -b main "$fixture/main" && git -C "$fixture/main" -c user.name=t -c user.email=t@t commit -q --allow-empty -m m
rm -rf "$ROOT/base/.git" && cp -r "$fixture/main/.git" "$ROOT/base/.git"
intake_note_main "$ROOT"
[[ ! -e $ROOT/intake-main ]] || fail "intake-main written while the switch is off"

echo "use 4102444800" > "$ROOT/base/.github/merger-intake"
touch "$ROOT/done/3.1"   # row 3 is being reviewed already
intake_batch "$NOW"; wait_batch
[[ -s $ROOT/intake/7.$H7.json ]] || fail "no record for #7"
# a batch checker row ("batch #8", kind batch) gets its record too, under its pull request's number
[[ -s $ROOT/intake/8.$H8.json ]] || fail "no record for the batch row #8"
[[ ! -e $ROOT/intake/9.$H9.json ]] || fail "a done row was read"
[[ $(grep -c . "$ROOT/gh.log") == 2 ]] || fail "expected two queries"
jq -e '.blob.text == "theorem t7 : True := trivial" and .files == [{"filename":"proofs/P7.lean","status":"added"}] and
  .pr_json.user.login == "u" and .pr_json.head.sha == ("a" * 40)' "$ROOT/intake/7.$H7.json" >/dev/null || fail "record"
jq -e '.blob.text == "theorem t8 : True := trivial" and .files == [{"filename":"proofs/P8.lean","status":"added"}] and
  .pr_json.number == 8 and .pr_json.head.sha == ("b" * 40)' "$ROOT/intake/8.$H8.json" >/dev/null || fail "batch record"
grep -q "intake: written 2 of 2" "$ROOT/merger_out.txt" || fail "no summary"
# pull request content saying "HTTP 429" (the body above) is not GitHub limiting the intake read
[[ ! -e $ROOT/intake-429 ]] || fail "a pull request body throttled the merger"
[[ ! -e $ROOT/gh-failfast.tsv ]] || fail "a pull request body paused admissions (fail-fast)"

# a fresh record is not read again; within 60 s nothing is read, even with a row to read (#9, no longer done)
rm -f "$ROOT/done/3.1"
for t in 0 15 30 59; do
  INTAKE_SCAN=0; intake_batch "$(( NOW + t ))"; wait_batch
  [[ $(grep -c . "$ROOT/gh.log") == 2 ]] || fail "read again ${t}s after the last read"
done
INTAKE_SCAN=0
MERGER_INTAKE_EVERY=15 intake_batch "$(( NOW + 30 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == 2 ]] || fail "MERGER_INTAKE_EVERY below 60 s taken"
INTAKE_SCAN=0
MERGER_INTAKE_MAX_AGE=240 intake_batch "$(( NOW + 60 ))"; wait_batch   # (#7's record: still fresh at +60 s)
[[ -s $ROOT/intake/9.$H9.json ]] || fail "no record for #9"
grep -q 'p9:pullRequest' "$ROOT/gh.log" && ! grep -q 'p7:pullRequest(number:7){number state isDraft baseRefName headRefOid createdAt' <(tail -n 2 "$ROOT/gh.log") ||
  fail "a fresh record was read again"

# the review side takes the record (intake_record) only for its own head
PR=7 HEAD_SHA=$H7 GITHUB_WORKSPACE=$ROOT
intake_record >/dev/null || fail "own record refused"
HEAD_SHA=$H9; ! intake_record >/dev/null 2>&1 || fail "another head's record taken"
HEAD_SHA=$H7; MERGER_INTAKE_MAX_AGE=1 EPOCHSECONDS=$(( NOW + 30 )) intake_record >/dev/null 2>&1 && fail "stale record taken"

# a row the answer covered but that gives no record (two files) gets a marker and is not read again
QL+=("4	$(printf 'e%.0s' {1..40})	1	u	t	success	check-proof #10	")
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 200 ))"; wait_batch
[[ -e $ROOT/intake/10.$(printf 'e%.0s' {1..40}).none && ! -e $ROOT/intake/10.$(printf 'e%.0s' {1..40}).json ]] ||
  fail "two-file row: no marker"
n0=$(grep -c . "$ROOT/gh.log")
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 260 ))"; wait_batch
! grep -q 'p10:' <(tail -n +$(( n0 + 1 )) "$ROOT/gh.log") || fail "a marked row was read again"
# a dropped record (intake_drop) is refused and not read again
PR=7 HEAD_SHA=$H7 GITHUB_WORKSPACE=$ROOT
intake_drop >/dev/null
! intake_record >/dev/null 2>&1 || fail "a dropped record was taken"
# (a head left to the leader without a record is marked the same way, also where the intake never made its directory)
( GITHUB_WORKSPACE=$ROOT/no-intake; intake_drop >/dev/null; [[ -e $ROOT/no-intake/intake/7.$H7.off ]] ) || fail "no marker without the intake's directory"
# Round 2: the marker outlives the 15-minute cleanup of records (a pull ref can be missing for days): its head is
# not read again into a record that the review's retry would take (and defer again on the missing ref)
touch -d '20 minutes ago' "$ROOT/intake/7.$H7.off"
n0=$(grep -c . "$ROOT/gh.log")
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 320 ))"; wait_batch
[[ -e $ROOT/intake/7.$H7.off ]] || fail "the 15-minute cleanup deleted a dropped head's marker"
! grep -q 'p7:' <(tail -n +$(( n0 + 1 )) "$ROOT/gh.log") || fail "a dropped head was read again after 15 minutes"
[[ ! -e $ROOT/intake/7.$H7.json ]] || fail "a dropped head got a record again"
# Round 3: no expiry while a row can still retry it: a week-old marker of a queued head stays (a pull ref can be
# missing for longer); so does one that only a review row awaiting its retry names (review-rows); a marker of a head
# no row names goes after a day
touch -d '8 days ago' "$ROOT/intake/7.$H7.off"
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 400 ))"; wait_batch
[[ -e $ROOT/intake/7.$H7.off ]] || fail "the marker of a still-queued head expired"
! grep -q 'p7:' <(tail -n +$(( n0 + 1 )) "$ROOT/gh.log") || fail "a dropped head was read again after a week"
HX=$(printf 'f%.0s' {1..40})
ORDER_ROWS=$fixture/review-rows; mkdir -p "$ORDER_ROWS"
printf '5\t%s\t1\tu\tt\tsuccess\tcheck-proof #11\t\n' "$HX" > "$ORDER_ROWS/5.1"
touch -d '8 days ago' "$ROOT/intake/11.$HX.off" "$ROOT/intake/12.$(printf '9%.0s' {1..40}).off"
touch -d '2 hours ago' "$ROOT/intake/13.$(printf '8%.0s' {1..40}).off"
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 400 ))"; wait_batch
[[ -e $ROOT/intake/11.$HX.off ]] || fail "the marker of a head awaiting its retry (review-rows) expired"
[[ ! -e $ROOT/intake/12.$(printf '9%.0s' {1..40}).off ]] || fail "an old marker of a head no row names kept"
[[ -e $ROOT/intake/13.$(printf '8%.0s' {1..40}).off ]] || fail "a marker younger than a day deleted"
# ... and the markers cross a hand-over: state_save writes them to merger-state, state_load restores them (times kept)
sed -n '/^state_save() {/,/^LAST_STATE=0/p' "$here/tools/merger_loop.sh" > "$fixture/state.sh"
(
  source "$fixture/state.sh"
  iso() { date -u -d "@$1" +%FT%TZ; }
  git init -q --bare "$fixture/remote"
  runner() {
    export ROOT="$fixture/$1" ORDER_ROWS="$fixture/$1/review-rows" CREDIT_RETRY_FILE="$fixture/$1/credit_retry.txt"
    mkdir -p "$ROOT/base/tools" "$ROOT/remerge" "$ROOT/done" "$ORDER_ROWS"
    git -C "$ROOT/base" init -q; git -C "$ROOT/base" remote add origin "file://$fixture/remote"
    cp "$here/tools/credit_retries.py" "$here/tools/merger_turn.py" "$ROOT/base/tools/"
    touch "$ROOT/queue.tsv" "$ROOT/vlog.txt" "$ROOT/merger_out.txt" "$CREDIT_RETRY_FILE"
  }
  END=$(( $(date +%s) + 600 ))
  runner first
  state_save >/dev/null
  # none: the checkpoint is as it was before (switch off, or nothing dropped)
  ! git -C "$fixture/remote" ls-tree --name-only merger-state | grep -qx intake-off.tsv || fail "an empty marker list saved"
  mkdir -p "$ROOT/intake"; : > "$ROOT/intake/7.$H7.off"; touch -d '3 days ago' "$ROOT/intake/7.$H7.off"
  : > "$ROOT/intake/7.$H7.json"; : > "$ROOT/intake/x.off"
  state_save >/dev/null
  runner next
  state_load >/dev/null
  [[ -e $ROOT/intake/7.$H7.off && ! -e $ROOT/intake/7.$H7.json && ! -e $ROOT/intake/x.off ]] || fail "markers not restored"
  (( $(stat -c %Y "$ROOT/intake/7.$H7.off") == $(stat -c %Y "$fixture/first/intake/7.$H7.off") )) || fail "marker time lost"
) || exit 1
rm -f "$ROOT/intake/"*.off
unset ORDER_ROWS

# Round 2: the read honours the dispatcher's admissions: nothing while GitHub backoff pauses admissions
# (GH_BACKOFF_UNTIL) or holds them at its cap, or the bucket is empty; never more rows than could be admitted
source "$here/tools/merger_backoff.sh"
rm -f "$ROOT/intake/"*.json "$ROOT/intake/"*.none "$ROOT/done/"*
n0=$(grep -c . "$ROOT/gh.log")
GH_BACKOFF_UNTIL=$(( NOW + 1000 )); INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == "$n0" ]] || fail "read while GitHub backoff paused admissions"
GH_BACKOFF_UNTIL=0 GH_BACKOFF_CAP=4; busy 4; INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == "$n0" ]] || fail "read while admissions are held at the backoff cap"
busy 0; INTAKE_TOKENS=0 INTAKE_TOKENS_AT=$(( NOW + 500 )) INTAKE_RATE_AT=$(( NOW + 500 ))
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == "$n0" ]] || fail "read with no admission token"
INTAKE_TOKENS=-1 GH_BACKOFF_CAP=1; INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == $(( n0 + 2 )) ]] || fail "no read with a free admission"
[[ $(head -n $(( n0 + 1 )) "$ROOT/gh.log" | tail -n 1 | grep -o 'pullRequest(number' | wc -l) == 1 ]] ||
  fail "more pull requests read than the backoff cap admits"
GH_BACKOFF_CAP=0 GH_BACKOFF_UNTIL=0 INTAKE_TOKENS=-1 INTAKE_RATE_AT=0 INTAKE_RATE_NOW=0
# Round 3: the read is bounded by the free review slots, not the configured ones: every slot busy, nothing is read;
# one free, only the next row the dispatcher would start; a row that already has its record takes its slot too
rm -f "$ROOT/intake/"*.json "$ROOT/intake/"*.none
n0=$(grep -c . "$ROOT/gh.log")
busy 8; INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == "$n0" ]] || fail "read with every review slot taken"
echo 3 > "$ROOT/slots_cap"; busy 3
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == "$n0" ]] || fail "read with the slots_cap reached"
rm -f "$ROOT/slots_cap"; busy 7
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == $(( n0 + 2 )) && -s $ROOT/intake/7.$H7.json ]] || fail "no read with one free slot"
[[ $(head -n $(( n0 + 1 )) "$ROOT/gh.log" | tail -n 1 | grep -o 'pullRequest(number' | wc -l) == 1 ]] ||
  fail "more pull requests read than free slots"
n0=$(grep -c . "$ROOT/gh.log"); touch -d "@$(( NOW + 500 ))" "$ROOT/intake/7.$H7.json"   # (fresh at that time)
busy 6; INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
grep -q 'p8:' <(tail -n +$(( n0 + 1 )) "$ROOT/gh.log") || fail "the batch row #8 not read with two free slots"
! grep -qE 'p(7|9):' <(tail -n +$(( n0 + 1 )) "$ROOT/gh.log") || fail "read past the free slots (#7 has its record)"
n0=$(grep -c . "$ROOT/gh.log"); touch -d "@$(( NOW + 500 ))" "$ROOT/intake/8.$H8.json"
busy 5; INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
grep -q 'p9:' <(tail -n +$(( n0 + 1 )) "$ROOT/gh.log") || fail "#9 not read with three free slots"
! grep -qE 'p(7|8):' <(tail -n +$(( n0 + 1 )) "$ROOT/gh.log") || fail "a fresh record read again (three free slots)"
busy 0
# Both reads return partial data with an error. Keep the healthy peer and leave failed aliases retryable.
rm -f "$ROOT/intake/"*.json "$ROOT/intake/"*.none
touch "$ROOT/partial"
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
rm "$ROOT/partial"
[[ -s $ROOT/intake/8.$H8.json ]] || fail "healthy peer lost after partial answers"
[[ ! -e $ROOT/intake/7.$H7.json && ! -e $ROOT/intake/7.$H7.none ]] || fail "failed blob used or marked"
[[ ! -e $ROOT/intake/9.$H9.json && ! -e $ROOT/intake/9.$H9.none ]] || fail "failed pull request used or marked"
# Round 4: only slots ready to start a review now count (the read used to run before ready_review_slot): slots being
# copied, copied at older tools, too old or still running a review start nothing this pass, so nothing is read for them
rm -f "$ROOT/intake/"*.json "$ROOT/intake/"*.none
n0=$(grep -c . "$ROOT/gh.log")
sleep 30 & SPID[1]=$!
SYNC_PIDS[2]=1; SYNCED[3]=old; SYNCED_AT[4]=$(( NOW - 4000 )); rm -rf "$ROOT/base_5"
unset 'SYNCED[6]' 'SYNCED[7]' 'SYNCED[8]'
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == "$n0" ]] || fail "read with no review slot ready"
[[ $(intake_ready_slots "$(( NOW + 500 ))") == 0 ]] || fail "a slot not ready was counted"
SYNCED[8]=t   # one ready slot: the next row only
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == $(( n0 + 2 )) ]] || fail "no read with one ready slot"
[[ $(head -n $(( n0 + 1 )) "$ROOT/gh.log" | tail -n 1 | grep -o 'pullRequest(number' | wc -l) == 1 ]] ||
  fail "more pull requests read than ready slots"
REVIEW_DISK_PAUSED=1
[[ $(intake_ready_slots "$(( NOW + 500 ))") == 0 ]] || fail "ready slots counted while reviews are paused for disk"
REVIEW_DISK_PAUSED=0
kill "${SPID[1]}" 2>/dev/null || :; wait "${SPID[1]}" 2>/dev/null || :
SYNC_PIDS=(); mkdir -p "$ROOT/base_5"
for i in {1..8}; do SYNCED[$i]=t SYNCED_AT[$i]=$NOW; done
[[ $(intake_ready_slots "$(( NOW + 500 ))") == 8 ]] || fail "ready slots: $(intake_ready_slots "$(( NOW + 500 ))")"

# 429: the read notes it; each 5-minute window with one halves the rate (240 -> 120 -> 60), at least 4
INTAKE_LAST=0 INTAKE_SCAN=0; rm -f "$ROOT/intake/"*.json "$ROOT/intake/"*.none; touch "$ROOT/limited"
intake_batch "$NOW"; wait_batch
[[ -s $ROOT/intake-429 ]] || fail "429 not noted"
# a gitmon fail-fast refusal of the intake read is also noted for the dispatcher at once (gh-failfast.tsv, as the
# workers' note_failfast): main's github_failfast_update then pauses new admissions
[[ $(grep -cE '^[1-9][0-9]{9}$' "$ROOT/gh-failfast.tsv" 2>/dev/null) == 1 ]] || fail "fail-fast refusal not noted"
(
  source "$here/tools/merger_backoff.sh"
  echo "use $(( $(date -u +%s) + 3600 ))" > "$ROOT/base/.github/merger-github-backoff"
  t=$(date -u +%s); github_failfast_update "$t"
  rm -f "$ROOT/base/.github/merger-github-backoff"
  (( GH_FF_UNTIL >= t + 20 )) || fail "the intake's fail-fast refusal did not pause admissions ($GH_FF_UNTIL)"
)
# and the next read waits twice as long (120 s), then 240 s after a second one
n0=$(grep -c . "$ROOT/gh.log")
INTAKE_SCAN=0; intake_batch "$(( NOW + 60 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == "$n0" ]] || fail "read 60 s after a limited read"
INTAKE_SCAN=0; intake_batch "$(( NOW + 120 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == $(( n0 + 1 )) ]] || fail "not read 120 s after a limited read"
[[ $(intake_every "$ROOT" "$(( NOW + 120 ))") == 240 ]] || fail "second limited read: $(intake_every "$ROOT" "$(( NOW + 120 ))")"
[[ $(intake_every "$ROOT" "$(( NOW + 4000 ))") == 60 ]] || fail "backoff not lifted"
rm -f "$ROOT/limited"
# a GraphQL error typed RATE_LIMITED counts too
printf '{"errors":[{"type":"RATE_LIMITED","message":"x"}]}' > "$fixture/a"; : > "$fixture/a.err"
rm -f "$ROOT/intake-429"
eval "gh() { cat $(printf %q "$fixture/a"); return 1; }"; export -f gh
echo q > "$fixture/q"; intake_graphql "$ROOT" "$fixture/q" "$fixture/a.out" || :
[[ -s $ROOT/intake-429 ]] || fail "RATE_LIMITED not noted"
[[ $(grep -c . "$ROOT/gh-failfast.tsv") == 2 ]] || fail "a RATE_LIMITED answer noted as a fail-fast refusal"
unset -f gh
printf '%s\n' "$NOW" > "$ROOT/intake-429"
[[ $(intake_rate "$ROOT" "$NOW") == 120 ]] || fail "rate not halved: $(intake_rate "$ROOT" "$NOW")"
echo "$(( NOW - 400 ))" >> "$ROOT/intake-429"
[[ $(intake_rate "$ROOT" "$NOW") == 60 ]] || fail "two windows: $(intake_rate "$ROOT" "$NOW")"
[[ $(intake_rate "$ROOT" "$(( NOW + 2000 ))") == 240 ]] || fail "not lifted"
for w in 2 3 4 5; do echo "$(( NOW - 300 * w - 10 ))" >> "$ROOT/intake-429"; done
[[ $(MERGER_INTAKE_RATE=100 intake_rate "$ROOT" "$NOW") == 4 ]] || fail "floor"
# the bucket: 32 at once, then the rate (60 a minute: one a second)
printf '%s\n' "$NOW" "$(( NOW - 400 ))" > "$ROOT/intake-429"
INTAKE_TOKENS=-1 INTAKE_RATE_AT=0
# asking takes nothing (a pass that then picks no row loses no token); each started review takes one
n=0; for _ in $(seq 40); do intake_bucket_admits "$NOW" && n=$(( n + 1 )); done
[[ $n == 40 ]] || fail "asking took tokens: $n of 40"
n=0; for _ in $(seq 40); do intake_bucket_admits "$NOW" && { intake_bucket_take; n=$(( n + 1 )); }; done
[[ $n == 32 ]] || fail "burst $n"
intake_bucket_admits "$(( NOW + 1 ))" && intake_bucket_take || fail "no token after a second"
! intake_bucket_admits "$(( NOW + 1 ))" || fail "two tokens in a second"

# the dispatcher's main, noted for the reviews after a refresh; refresh every 60 s while on
intake_note_main "$ROOT"
read -r oid at < "$ROOT/intake-main"
[[ $oid == "$(git -C "$ROOT/base" rev-parse HEAD)" && $at =~ ^[0-9]{10}$ ]] || fail "main not noted"
# Round 5: 60 s only while a review could take a queued row now (intake_capacity); with no capacity, 120 s as off
T=$(( NOW + 100 ))
[[ $(intake_refresh_every "$T") == 60 ]] || fail "refresh interval"
intake_refresh_every "$T" >/dev/null; [[ $INTAKE_REFRESH_EVERY == 60 ]] || fail "interval not kept in the shell"
busy 8
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh every 60 s with every review slot taken"
busy 0; SYNCED_AT=()
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh every 60 s with no review slot ready"
for i in {1..8}; do SYNCED_AT[$i]=$NOW; done
GH_BACKOFF_UNTIL=$(( T + 60 ))
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh every 60 s while GitHub backoff admits nothing"
GH_BACKOFF_UNTIL=0; INTAKE_TOKENS=0 INTAKE_TOKENS_AT=$T
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh every 60 s with the bucket empty"
[[ $(intake_refresh_every "$(( T + 2 ))") == 60 ]] || fail "refresh interval once the bucket refilled"
grep -q 'intake_refresh_every "$NOW"' "$here/tools/merger_loop.sh" &&
  grep -q 'REFRESH_EVERY=${INTAKE_REFRESH_EVERY:-120}' "$here/tools/merger_loop.sh" ||
  fail "merger_loop.sh does not pass the time to intake_refresh_every"
# Round 6: one capacity (intake_capacity) for the read and the refresh: 120 s while new reviews are paused for the
# budget or the order wait, with no row (or only batch rows) queued, and with the reviews running now (not the last
# pass's count) filling every slot
T=$(( T + 2 ))
[[ $(intake_refresh_every "$T") == 60 ]] || fail "refresh interval (round 6)"
: > "$ROOT/budget_low"
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh every 60 s while budget_low pauses new reviews"
[[ $(intake_capacity "$T") == 0 ]] || fail "capacity while budget_low"
rm -f "$ROOT/budget_low"
ORDER_ADMIT_AFTER=$(( T + 30 ))
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh every 60 s during the order wait"
ORDER_ADMIT_AFTER=0
SAVED_QI=$QI SAVED_QL=("${QL[@]}")
QI=${#QL[@]}
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh every 60 s with the queue empty"
[[ $(intake_capacity "$T") == 0 ]] || fail "capacity with the queue empty"
# (a row that uses no record: a run titled otherwise, e.g. an old copy of check-proof titled with the PR's title)
QL=("2	$H8	1	u	t	success	Prove P8	") QI=0
[[ $(intake_capacity "$T") == 1 ]] || fail "capacity not bounded by the queued rows"
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh every 60 s with only rows that use no record"
QL=("2	$H8	1	u	t	success	Prove P8	" "3	$H9	1	u	t	success	check-proof #9	") QI=0
[[ $(intake_refresh_every "$T") == 60 ]] || fail "refresh interval with a check-proof row queued"
QL=("2	$H8	1	u	t	success	batch #8	batch") QI=0
[[ $(intake_refresh_every "$T") == 60 ]] || fail "refresh interval with a batch row queued"
# intake_queued: "pr head" for check-proof rows (kind empty) and batch rows (kind batch), the number from the title
# of the row's own kind (each =~ sets BASH_REMATCH afresh: group 1 for both); a title of the other kind, or none of
# them, is not read; a done row is not read
H12=$(printf '1%.0s' {1..40}) H13=$(printf '2%.0s' {1..40})
QL=("2	$H8	1	u	t	success	batch #8	" "3	$H9	1	u	t	success	check-proof #9	batch"
    "4	$H12	1	u	t	success	batch #12	batch" "5	$H13	1	u	t	success	check-proof #13	"
    "6	$H7	1	u	t	success	batch #7	batch")
QI=0; touch "$ROOT/done/6.1"
[[ $(intake_queued 8) == "12 $H12"$'\n'"13 $H13" ]] || fail "intake_queued: $(intake_queued 8 | tr '\n' ' ')"
rm -f "$ROOT/done/6.1"
# ... a checking server's accept (batch verdict "checker": "remote") is read like any batch row: a record stands only
# for the pull request reads, and the land audit's hold is decided from the batch verdict itself (merger_loop.sh
# verdict: done/landhold; verdict_one.sh land_audit_hold), whether the review read its pull request through a record
mkdir -p "$ROOT/batch/4"; printf '%s\n' '{"verdict":"accepted","checker":"remote"}' > "$ROOT/batch/4/verdict.json"
[[ $(intake_queued 8 | head -n 1) == "12 $H12" ]] || fail "a checking server's accept not read"
rm -rf "$ROOT/batch"
QL=("2	$H8	1	u	t	success	batch #8	batch" "3	$H9	1	u	t	success	check-proof #9	") QI=0
# live running reviews: the dispatcher asks before its own running_reviews (merger_loop.sh), so the count it holds is
# the last pass's; intake_capacity counts them itself
RUNNING_REVIEWS=0 HANDOFF_LIMIT=0
for i in {1..8}; do sleep 30 & SPID[$i]=$!; done
SYNCED_AT=(); for i in {1..8}; do SYNCED_AT[$i]=$T; done
[[ $(intake_capacity "$T") == 0 ]] || fail "capacity counts a stale RUNNING_REVIEWS"
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh every 60 s with every slot running (stale count)"
[[ $RUNNING_REVIEWS == 0 ]] || fail "refresh changed the dispatcher's running count"
for i in {1..8}; do kill "${SPID[$i]}" 2>/dev/null || :; wait "${SPID[$i]}" 2>/dev/null || :; done
SPID=()
RUNNING_REVIEWS=8   # the last pass's count, all since finished
[[ $(intake_refresh_every "$T") == 60 ]] || fail "refresh stuck at 120 s on a stale RUNNING_REVIEWS"
RUNNING_REVIEWS=0
# Round 7: capacity 1 while the dispatcher selects nothing (merger_pick.sh's filter): the only queued row's head is
# owned by the durable writer, or is a green head already under review: capacity 0, refresh 120 s, nothing read
OMA_ORDER_MODE=use
QL=("11	$H9	1	u	t	success	check-proof #9	") QI=0
DURABLE_WRITER_HEADS=(["9.$H9"]=1)
[[ $(intake_capacity "$T") == 0 ]] || fail "capacity 1 for a head the durable writer owns (dispatcher selects nothing)"
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh every 60 s for a head the durable writer owns"
[[ -z $(intake_queued 8) ]] || fail "a head the durable writer owns would be read"
DURABLE_WRITER_HEADS=(["7.$H7"]=1) DURABLE_WRITER_RUNS=(["11.1"]=$H9)   # (load_durable_writer_hints fills both)
[[ $(intake_capacity "$T") == 0 ]] || fail "capacity 1 for a run the durable writer owns"
DURABLE_WRITER_HEADS=() DURABLE_WRITER_RUNS=()
# ... a blocked row ahead of a selectable one: only the one the dispatcher would start is counted and read
DURABLE_WRITER_HEADS=(["9.$H9"]=1)
QL=("11	$H9	1	u	t	success	check-proof #9	" "12	$H7	1	u	t	success	check-proof #7	") QI=0
[[ $(intake_capacity "$T") == 1 ]] || fail "capacity counts a row the durable writer owns"
[[ $(intake_queued 1) == "7 $H7" ]] || fail "the next row the dispatcher would start is not the one read"
[[ $QI == 0 && ${QL[0]} == "11	$H9	1	u	t	success	check-proof #9	" ]] || fail "the queue was changed"
DURABLE_WRITER_HEADS=()
# ... a green head under review in a running slot: its rows wait (SLOT_HEADS)
QL=("11	$H9	1	u	t	success	check-proof #9	") QI=0
sleep 30 & SPID[1]=$!; SLOT_HEADS[1]="9.$H9"
[[ $(intake_capacity "$T") == 0 ]] || fail "capacity 1 for a head already under review (dispatcher selects nothing)"
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh every 60 s for a head already under review"
[[ ${SLOT_HEADS[1]} == "9.$H9" ]] || fail "SLOT_HEADS changed"
kill "${SPID[1]}" 2>/dev/null || :; wait "${SPID[1]}" 2>/dev/null || :
# (that review finished: its slot clears the head before it picks)
[[ $(intake_capacity "$T") == 1 ]] || fail "a finished review's head still blocks its rows"
SPID=(); SLOT_HEADS=()
# ... two rows of one green head: the second waits for the first's review, so one slot's worth
QL=("11	$H9	1	u	t	success	check-proof #9	" "12	$H9	1	u	t	success	check-proof #9	") QI=0
[[ $(intake_capacity "$T") == 1 ]] || fail "capacity counts a second row of a head the first row puts under review"
[[ $(intake_queued 8 | wc -l) == 1 ]] || fail "a head read twice"
[[ $(intake_refresh_every "$T") == 60 ]] || fail "refresh interval with a selectable row"
# Round 8: slots are counted by the dispatcher's own admission check (can_admit_review_slot): past SLOTS, a slot takes
# a review only in ordering mode (OMA_ORDER_MODE=use), under an unexpired extra_slots_until grant (45 s, written by
# the budget poller) and before TRIAL_END and ORDER_END. Repro: grant expired, the baseline slots all busy, extra
# slots ready: the dispatcher admits none, so intake reads nothing and refreshes every 120 s.
QL=("11	$H9	1	u	t	success	check-proof #9	" "12	$H7	1	u	t	success	check-proof #7	") QI=0
RT=$(date +%s)
SLOTS=4 TARGET_SLOTS=8 LIVE_SLOT_LIMIT=8 HIGH_SLOT=8 TRIAL_END=$(( RT + 1000 )) ORDER_END=$(( RT + 1000 ))
echo 8 > "$ROOT/slots_cap"
busy 4
echo "$(( RT - 10 ))" > "$ROOT/extra_slots_until"
! can_admit_review_slot 5 || fail "fixture: the dispatcher admits past SLOTS on an expired grant"
[[ $(intake_capacity "$T") == 0 ]] || fail "capacity $(intake_capacity "$T") on an expired extra-slots grant (dispatcher admits 0)"
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh every 60 s on an expired extra-slots grant"
rm -f "$ROOT/intake/"*.json "$ROOT/intake/"*.none; n0=$(grep -c . "$ROOT/gh.log")
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$T"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == "$n0" ]] || fail "read on an expired extra-slots grant"
rm -f "$ROOT/extra_slots_until"
[[ $(intake_capacity "$T") == 0 ]] || fail "capacity with no extra-slots grant"
echo "$(( RT + 40 ))" > "$ROOT/extra_slots_until"
[[ $(intake_capacity "$T") == 2 ]] || fail "capacity $(intake_capacity "$T") under a live grant (2 rows, 4 extra slots)"
[[ $(intake_refresh_every "$T") == 60 ]] || fail "refresh interval under a live grant"
OMA_ORDER_MODE=observe
[[ $(intake_capacity "$T") == 0 ]] || fail "capacity past SLOTS outside ordering mode"
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh every 60 s past SLOTS outside ordering mode"
OMA_ORDER_MODE=use TRIAL_END=$(( RT - 1 ))
[[ $(intake_capacity "$T") == 0 ]] || fail "capacity past SLOTS after the worker trial ended"
TRIAL_END=$(( RT + 1000 )) ORDER_END=$(( RT - 1 ))
[[ $(intake_capacity "$T") == 0 ]] || fail "capacity past SLOTS after the ordering trial ended"
ORDER_END=$(( RT + 1000 )); echo "$(( RT - 10 ))" > "$ROOT/extra_slots_until"
busy 3   # a baseline slot free: one review, whatever the grant
[[ $(intake_capacity "$T") == 1 ]] || fail "capacity $(intake_capacity "$T") with one baseline slot free (expired grant)"
# (rebase on main: the admission pass starts no review in the job's last MERGER_ADMIT_STOP_BEFORE_END seconds, 180)
SAVED_END=${END-}; END=$(( RT + 100 ))
[[ $(intake_capacity "$T") == 0 ]] || fail "capacity $(intake_capacity "$T") in the job's last 180 s (dispatcher admits 0)"
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh every 60 s in the job's last 180 s"
END=$(( RT + 1000 ))
[[ $(intake_capacity "$T") == 1 ]] || fail "capacity before the job's last 180 s"
if [[ -n $SAVED_END ]]; then END=$SAVED_END; else unset END; fi
busy 0; rm -f "$ROOT/extra_slots_until" "$ROOT/slots_cap"
SLOTS=8 TARGET_SLOTS=8; unset LIVE_SLOT_LIMIT HIGH_SLOT TRIAL_END ORDER_END
unset OMA_ORDER_MODE
RUNNING_REVIEWS=0 QI=$SAVED_QI QL=("${SAVED_QL[@]}")
echo off > "$ROOT/base/.github/merger-intake"
[[ $(intake_refresh_every "$T") == 120 ]] || fail "refresh interval while off"
echo "use 1000000000" > "$ROOT/base/.github/merger-intake"
! intake_mode "$ROOT" >/dev/null || fail "expired switch on"
echo "test_merger_intake: ok"
