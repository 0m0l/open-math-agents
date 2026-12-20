#!/usr/bin/env bash
# The site's main observed without a clone (tools/site_batch.sh --main-observe; docs/pr-ledger-put.md section 7): against
# a local origin, a blob-less clone and the mock site (tests/mock_site.py, whose main_state and main_sync keep the store's
# rules). Main still at the site's commit: ONE ls-remote (protocol v2) of refs/heads/main, no fetch, and ONE empty
# main_sync call from that commit to itself (a confirmation: observedAt moved forward, gen kept), observed no later than
# the ls-remote; main moved: never a confirmation of the site's commit, main fetched and a delta sent (one call), never a
# full load (no index: left to --main-sync); a delta of more than MS_MAX_CALLS calls left to --main-sync, nothing left
# pending, sized before any blob is fetched and not asked again for the same two commits; another sync in progress left to it; the record moved between its read and the confirmation: refused by the
# site, nothing written; main's tip unreadable, or the record unreadable: nothing sent; --main-sync's lock held: a
# confirmation still sent (it takes no lock), a delta left to it; SITE_MAIN_SYNC=0: nothing; no ref written in the
# checkout's git dir.
# Run: bash tests/test_main_observe.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
MOCK_THREADS=1 python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; [[ -n ${LOCKP:-} ]] && kill $LOCKP 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc SITE_PURGE=0
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done
echo true > "$MOCK_SITE/live"

git init -q --bare -b main "$fx/origin.git"
git -C "$fx/origin.git" config uploadpack.allowFilter true
git -C "$fx/origin.git" config uploadpack.allowAnySHA1InWant true
git init -q -b main "$fx/seed"; mkdir -p "$fx/seed/statements" "$fx/seed/proofs"
commit() { git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm "$1" && git -C "$fx/seed" push -q "file://$fx/origin.git" main; }
echo "theorem s1 : True" > "$fx/seed/statements/s1.lean"
printf 'theorem p1 : True := by\n  trivial\n' > "$fx/seed/proofs/s1.lean"
commit one
git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
mkdir -p "$fx/repo/tools"; cp "$here/tools/site_batch.sh" "$here/tools/batch_lib.sh" "$here/tools/main_sync.py" "$here/tools/prooflen.py" "$fx/repo/tools/"
# (every git call of the run logged, then the real git: which commands ran, and with which settings)
realgit=$(command -v git); mkdir -p "$fx/bin"
printf '#!/bin/bash\nprintf "%%s\\n" "$*" >> "%s/git.log"\nexec "%s" "$@"\n' "$fx" "$realgit" > "$fx/bin/git"; chmod +x "$fx/bin/git"

next_second() {   # (as tests/test_main_sync.sh: never in the very second the record was observed)
  local o; o=$(jq -r '.observedAt // empty' "$MOCK_SITE/main.json" 2> /dev/null) && [[ -n $o ]] && o=$(date -u -d "$o" +%s 2> /dev/null) || return 0
  while (( $(date -u +%s) == o )); do sleep 0.1; done
}
run() { RC=0; next_second; : > "$fx/git.log"; PATH="$fx/bin:$PATH" WS="$fx/ws" BC="$fx/bc" bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; }
runo() { run --main-observe; }
calls() { [[ -f $MOCK_SITE/main_sync.log ]] && wc -l < "$MOCK_SITE/main_sync.log" || echo 0; }
states() { grep -c '"action": "main_state"' "$MOCK_SITE/requests.log" 2> /dev/null || echo 0; }
fetches() { grep -cE '(^| )fetch( |$)' "$fx/git.log" 2> /dev/null; }
record() {   # <commit> <observedAt> [pending] [pendingAt]: the site's record
  jq -nc --arg c "$1" --arg o "$2" --arg p "${3:-}" --arg pa "${4:-}" \
    '{commit: (if $c == "" then null else $c end), syncedAt: $o, observedAt: $o, gen: 7, pending: (if $p == "" then null else $p end),
      pendingAt: (if $pa == "" then null else $pa end), syncId: (if $p == "" then null else "msync0001" end), seq: (if $p == "" then 0 else 1 end)}' > "$MOCK_SITE/main.json"
}
old=2026-01-01T00:00:00Z

# 0. the index loaded in full (--main-sync), as the loop's shard 0 does at its start
run --main-sync
main1=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main1" ]] || fail "setup: no full load: $(grep 'main index' "$fx/err")"

# 1. main still at the site's commit: one ls-remote (protocol v2, refs/heads/main only), no fetch, one confirmation
record "$main1" "$old"; gen0=$(jq -r .gen "$MOCK_SITE/main.json")
n=$(calls); s=$(states); t0=$(date -u +%Y-%m-%dT%H:%M:%SZ)
runo
t1=$(date -u +%Y-%m-%dT%H:%M:%SZ)
(( RC == 0 && $(calls) == n + 1 && $(states) == s + 1 )) || fail "1: exit $RC, $(( $(calls) - n )) main_sync and $(( $(states) - s )) main_state calls: $(cat "$fx/err")"
tail -1 "$MOCK_SITE/main_sync.log" | jq -e --arg c "$main1" --arg a "$t0" --arg b "$t1" '.base == $c and .commit == $c and .added == 0 and .removed == 0 and
  .reset == false and .more == false and .seq == 1 and (.syncId | test("^[A-Za-z0-9_-]{8,64}$")) and .observedAt >= $a and .observedAt <= $b' > /dev/null ||
  fail "1: not one confirmation of $main1 observed during the run: $(tail -1 "$MOCK_SITE/main_sync.log")"
jq -e --arg c "$main1" --arg a "$t0" --argjson g "$gen0" '.commit == $c and .pending == null and .observedAt >= $a and .gen == $g' "$MOCK_SITE/main.json" > /dev/null ||
  fail "1: the record is not confirmed (observedAt moved, gen kept): $(cat "$MOCK_SITE/main.json")"
grep -q 'protocol.version=2 ls-remote origin refs/heads/main' "$fx/git.log" || fail "1: no protocol v2 ls-remote of refs/heads/main: $(cat "$fx/git.log")"
(( $(fetches) == 0 )) || fail "1: main was fetched while it had not moved: $(grep -E '(^| )fetch( |$)' "$fx/git.log")"
grep -q "main observe: main is the site's ${main1:0:12} (ls-remote): confirmed" "$fx/err" || fail "1: not logged: $(cat "$fx/err")"
[[ -z $(git -C "$fx/ws" for-each-ref refs/batch) ]] || fail "1: a ref written in the checkout's git dir"
[[ ! -e $fx/bc/main_sync ]] || fail "1: its work dir was left behind"
! grep -q '"oidc"' "$MOCK_SITE/main_sync.bodies" || grep -q '"oidc": *"test-oidc"' "$MOCK_SITE/main_sync.bodies" || fail "1: a call without the token"
# (a record observed later than this run: the confirmation never moves it back; the mock's plain max, as the store's)
fut=$(date -u -d '+30 sec' +%Y-%m-%dT%H:%M:%SZ); record "$main1" "$fut"
n=$(calls); runo
(( $(calls) == n + 1 )) && [[ $(jq -r .observedAt "$MOCK_SITE/main.json") == "$fut" ]] || fail "1b: a newer observation moved back: $(cat "$MOCK_SITE/main.json")"
record "$main1" "$old"

# 2. main moved: never a confirmation of the site's commit; main fetched, one delta sent from it, observed then
printf 'theorem p1 : True := trivial\n' > "$fx/seed/proofs/s1.lean"
echo "theorem s2 : True" > "$fx/seed/statements/s2.lean"
commit two
main2=$(git --git-dir="$fx/origin.git" rev-parse main)
n=$(calls); t0=$(date -u +%Y-%m-%dT%H:%M:%SZ)
runo
(( RC == 0 && $(calls) == n + 1 )) || fail "2: exit $RC, $(( $(calls) - n )) calls: $(grep 'main ' "$fx/err")"
! tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log" | jq -e --arg c "$main1" 'select(.commit == $c)' > /dev/null 2>&1 || fail "2: the site's commit confirmed though main moved"
tail -1 "$MOCK_SITE/main_sync.log" | jq -e --arg b "$main1" --arg c "$main2" --arg a "$t0" '.base == $b and .commit == $c and .reset == false and .more == false and .observedAt >= $a' > /dev/null ||
  fail "2: no delta $main1 -> $main2: $(tail -1 "$MOCK_SITE/main_sync.log")"
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main2" && $(jq -r '."proofs/s1.lean".blob' "$MOCK_SITE/main_files.json") == $(git -C "$fx/seed" rev-parse main:proofs/s1.lean) &&
   $(jq -r '."statements/s2.lean".blob' "$MOCK_SITE/main_files.json") == $(git -C "$fx/seed" rev-parse main:statements/s2.lean) ]] ||
  fail "2: the index is not main's: $(jq -c . "$MOCK_SITE/main.json")"
(( $(fetches) >= 1 )) || fail "2: main moved and was not fetched"
[[ -z $(git -C "$fx/ws" for-each-ref refs/batch) ]] || fail "2: a ref written in the checkout's git dir"

# 3. a delta of more than MS_MAX_CALLS calls: left to --main-sync, nothing sent, nothing left pending
for i in 1 2 3; do echo "theorem t$i : True" > "$fx/seed/statements/t$i.lean"; done
commit three
n=$(calls); MAIN_SYNC_CHUNK=1 MS_MAX_CALLS=2 runo
(( $(calls) == n )) && [[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main2" && $(jq -r '.pending // ""' "$MOCK_SITE/main.json") == "" ]] &&
  grep -q "a delta of 3 calls: left to the next --main-sync run" "$fx/err" || fail "3: a long delta: $(( $(calls) - n )) calls: $(grep 'main ' "$fx/err")"
main3=$(git --git-dir="$fx/origin.git" rev-parse main)
n=$(calls); runo
(( $(calls) == n + 1 )) && [[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main3" ]] || fail "3b: the delta in one call: $(grep 'main ' "$fx/err")"

# 3c. (20 Dec review) a delta too long for MS_MAX_CALLS is sized before any blob is fetched: no blob fetch (main_sync.py
# --stdin), nothing sent, logged once; the next observation of the same two commits asks GitHub nothing (no fetch of
# main either) and logs nothing; with room for it (the default cap), it is sent
for i in 1 2 3; do printf 'theorem q%d : True := by\n  trivial\n' "$i" > "$fx/seed/proofs/q$i.lean"; done
commit threec
main3c=$(git --git-dir="$fx/origin.git" rev-parse main)
n=$(calls); MAIN_SYNC_CHUNK=1 MS_MAX_CALLS=2 runo
(( RC == 0 && $(calls) == n )) && grep -q "a delta of 3 calls: left to the next --main-sync run" "$fx/err" && ! grep -q -- '--stdin' "$fx/git.log" ||
  fail "3c: a long delta sized after its blobs: exit $RC, $(( $(calls) - n )) calls, $(grep -c -- '--stdin' "$fx/git.log") blob fetches: $(grep 'main ' "$fx/err")"
MAIN_SYNC_CHUNK=1 MS_MAX_CALLS=2 runo
(( RC == 0 && $(calls) == n && $(fetches) == 0 )) && ! grep -q "main index" "$fx/err" ||
  fail "3c: the same long delta asked again: exit $RC, $(fetches) fetches: $(grep 'main ' "$fx/err")"
runo
(( $(calls) == n + 1 )) && [[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main3c" ]] || fail "3c: the delta with room for it: $(grep 'main ' "$fx/err")"
main3=$main3c

# 4. no index: nothing sent (a full load is --main-sync's)
record "" "$old"
n=$(calls); runo
(( $(calls) == n )) && grep -q "the site holds no index: left to --main-sync" "$fx/err" || fail "4: no index: $(( $(calls) - n )) calls: $(grep 'main ' "$fx/err")"

# 5. another job's sync in progress (even to main's tip): left to it
record "$main2" "$old" "$main3" "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
n=$(calls); runo
(( $(calls) == n )) && grep -q "a sync to ${main3:0:12} is in progress: left to it" "$fx/err" || fail "5: a sync in progress: $(( $(calls) - n )) calls: $(grep 'main ' "$fx/err")"

# 6. the record moves between its read and the confirmation (another shard published): the site refuses it, nothing written
record "$main3" "$old"
jq -nc --arg c "$main2" --arg o "$old" '{commit: $c, syncedAt: $o, observedAt: $o, gen: 9, pending: null, pendingAt: null, syncId: null, seq: 0}' > "$MOCK_SITE/main_swap.json"
: > "$MOCK_SITE/main_swap.armed"
n=$(calls); runo
(( RC != 0 && $(calls) == n + 1 )) && jq -e --arg c "$main2" --arg o "$old" '.commit == $c and .observedAt == $o and .gen == 9' "$MOCK_SITE/main.json" > /dev/null &&
  grep -q "the confirmation of ${main3:0:12} answered base_mismatch" "$fx/err" || fail "6: a confirmation of a record that moved: exit $RC: $(cat "$MOCK_SITE/main.json"): $(grep 'main ' "$fx/err")"
rm -f "$MOCK_SITE/main_swap.json" "$MOCK_SITE/main_swap.armed"

# 7. main's tip unreadable (origin gone): nothing read from the site, nothing sent
record "$main3" "$old"
mv "$fx/origin.git" "$fx/origin.away"
n=$(calls); s=$(states); runo
(( RC != 0 && $(calls) == n && $(states) == s )) && grep -q "main's tip could not be read (ls-remote): nothing sent" "$fx/err" || fail "7: no tip: exit $RC: $(grep 'main ' "$fx/err")"
mv "$fx/origin.away" "$fx/origin.git"

# 8. the record unreadable (503): nothing sent
: > "$MOCK_SITE/main_state_error"
n=$(calls); runo
(( RC != 0 && $(calls) == n )) && grep -q "the site's record could not be read: nothing sent" "$fx/err" || fail "8: record unreadable: exit $RC: $(grep 'main ' "$fx/err")"
rm -f "$MOCK_SITE/main_state_error"

# 9. --main-sync's lock held (a --main-sync stalled in its fetch, say): main unchanged, the confirmation needs no lock
# and is sent; main moved, the fetch and the delta are --main-sync's: left to it, nothing sent; the lock free again,
# the delta
( exec 8> "$fx/ws/.git/oma-main-sync.flock"; flock 8; exec sleep 30 ) & LOCKP=$!   # (the lock held by that very process)
for i in $(seq 1 20); do flock -n "$fx/ws/.git/oma-main-sync.flock" true 2> /dev/null || break; sleep 0.1; done
n=$(calls); runo
(( RC == 0 && $(calls) == n + 1 && $(fetches) == 0 )) && grep -q "main observe: main is the site's ${main3:0:12} (ls-remote): confirmed" "$fx/err" ||
  fail "9a: the lock held, main unchanged: exit $RC: $(grep 'main ' "$fx/err")"
echo "theorem s4 : True" > "$fx/seed/statements/s4.lean"; commit four
main4=$(git --git-dir="$fx/origin.git" rev-parse main)
n=$(calls); runo
(( RC == 0 && $(calls) == n && $(fetches) == 0 )) && [[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main3" ]] &&
  grep -q "main observe: main moved (${main3:0:12} -> ${main4:0:12}); a --main-sync (or another observation) runs on this checkout: left to it" "$fx/err" ||
  fail "9b: the lock held, main moved: exit $RC, $(( $(calls) - n )) calls: $(grep 'main ' "$fx/err")"
kill $LOCKP 2> /dev/null; wait $LOCKP 2> /dev/null; LOCKP=""
n=$(calls); runo
(( RC == 0 && $(calls) == n + 1 )) && [[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main4" ]] || fail "9c: the lock free, no delta: $(grep 'main ' "$fx/err")"

# 10. SITE_MAIN_SYNC=0: nothing, not even main's tip read
n=$(calls); SITE_MAIN_SYNC=0 runo
(( $(calls) == n )) && ! grep -q ls-remote "$fx/git.log" || fail "10: SITE_MAIN_SYNC=0 still observed"

# 11. no time before the deadline: nothing
n=$(calls); SITE_DEADLINE=$(( $(date +%s) + 10 )) runo
(( $(calls) == n )) && grep -q "main observe: no time before the deadline" "$fx/err" || fail "11: no time: $(grep 'main ' "$fx/err")"

# 12. the observation after the confirmation of a moved main is again one ls-remote and one call
n=$(calls); runo
(( RC == 0 && $(calls) == n + 1 && $(fetches) == 0 )) || fail "12: main unchanged since the delta: exit $RC, $(( $(calls) - n )) calls, $(fetches) fetches"

(( FAILS == 0 )) && echo "test_main_observe: all passed" || { echo "test_main_observe: $FAILS failed"; exit 1; }
