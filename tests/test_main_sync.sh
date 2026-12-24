#!/usr/bin/env bash
# The site's index of main, the batch job's side (tools/site_batch.sh main_sync, tools/main_sync.py) against a local
# origin, a blob-less clone and the mock site (tests/mock_site.py, whose main_state and main_sync keep the store's rules):
# a full load (--main-sync only: a claim run never sends one; every regular statements/, reductions/, proofs/ file, its
# blob, normLen for proofs as tools/prooflen.py counts it, addedAt from the job's first-addition index of main's whole
# history (added_index), null for proofs; a symlink is never in the index); deltas from the recorded commit (added,
# replaced, removed; a path removed and added again, even added and removed between two syncs, gets its first
# first-parent addition, in first-parent order even when the commit dates go back; a full load says the same); an
# unchanged main confirms the index in one call; chunks (reset first, more until the last, one sync id, numbered), a
# 400 KB chunk sent (never in a command's arguments), a chunk whose answer is lost sent again and not applied twice; the
# record read through main_state, never taken for "none" when unreadable; a site's commit not in the clone: main fetched
# again, then left alone while recent, a full load once stale; a site's commit newer than main: left alone (observed after
# this fetch), or, main rolled back below it, the index invalidated and the older tip loaded in full; one that
# diverged (two shards across a rewrite of main): main fetched again first, the newer index kept; a site's commit
# reached through a merge's second parent: a full load; another job's sync in progress left alone, a stale one taken
# over by --main-sync only, bound to that sync; the time budget (SITE_MAIN_SYNC_SECONDS, SITE_DEADLINE; a slow site or a
# token that never comes stopped at the budget, the claim going on); a delta of more than 5 calls left to --main-sync;
# normLen from a full clone too, cached by blob (a cache line cut short never believed), a blob read short never
# counted, an unknown one read again later (backfill); no first-addition index: addedAt null; SITE_MAIN_SYNC=0 sends
# nothing. A base_mismatch after main was rewritten and published again: main fetched again in that round, never a
# full load of an earlier round's fetch. --main-sync in a git dir of its own: never stopped by the checkout's locks, nor
# taking any there; stale locks it left removed; real concurrent fetches (a claim's, --main-sync's) all succeed. A
# shallow clone: its first-addition index "partial", no addedAt sent from it; unshallowed, built again, complete. An
# ancestor rollback published by another shard after a base_mismatch: never undone from an older fetch (observedAt
# strictly ordered, the job's side and the site's; also in the same second). A stalled fetch and a child it left (also
# a leader that ends on TERM, its helper ignoring it, at ms_bounded's deadline with the lock held): no process of it
# outlives its time, and the lock is free.
# Run: bash tests/test_main_sync.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
MOCK_THREADS=1 python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done
echo true > "$MOCK_SITE/live"

git init -q --bare -b main "$fx/origin.git"
git -C "$fx/origin.git" config uploadpack.allowFilter true
git -C "$fx/origin.git" config uploadpack.allowAnySHA1InWant true
git init -q -b main "$fx/seed"; mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/reductions" "$fx/seed/data"
commit() {   # <ISO time> <message>: everything in the seed, committed at that time and pushed
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="$1" GIT_AUTHOR_DATE="$1" git -C "$fx/seed" commit -qm "$2" &&
    git -C "$fx/seed" push -q "file://$fx/origin.git" main
}
echo "theorem s1 : True" > "$fx/seed/statements/s1.lean"
echo "theorem s2 : True" > "$fx/seed/statements/s2.lean"
echo "theorem g1 : True" > "$fx/seed/statements/g1.lean"   # (removed before the first full load, added again after it)
printf 'theorem p1 : True := by\n  -- a comment\n  trivial /- block /- nested -/ -/\n  exact "-- not a comment"\n' > "$fx/seed/proofs/s1.lean"
echo "{}" > "$fx/seed/data/catalog.json"; echo "x" > "$fx/seed/statements/README.md"
ln -s s1.lean "$fx/seed/statements/link.lean"   # a symlink: never in the index
commit 2026-11-01T00:00:00Z one
echo "reduction" > "$fx/seed/reductions/s2.R1.lean"
printf 'theorem p2 : True := by\r\n  trivial -- done\r\n' > "$fx/seed/proofs/s2.lean"
git -C "$fx/seed" rm -q statements/g1.lean
commit 2026-11-02T00:00:00Z two
# a merge on main: its first-parent time is when its files reached main, not the side branch's commit time
git -C "$fx/seed" checkout -q -b side
echo "theorem s3 : True" > "$fx/seed/statements/s3.lean"; commit 2026-10-01T00:00:00Z side
side1=$(git -C "$fx/seed" rev-parse HEAD)
git -C "$fx/seed" checkout -q main
GIT_COMMITTER_DATE=2026-11-03T00:00:00Z GIT_AUTHOR_DATE=2026-11-03T00:00:00Z git -C "$fx/seed" merge -q --no-ff -m merge side
git -C "$fx/seed" push -q "file://$fx/origin.git" main
git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
[[ $(git -C "$fx/ws" config --get remote.origin.promisor) == true ]] || fail "the test clone is not a partial clone"
mkdir -p "$fx/repo/tools"; cp "$here/tools/site_batch.sh" "$here/tools/batch_lib.sh" "$here/tools/main_sync.py" "$here/tools/prooflen.py" "$fx/repo/tools/"

# (a run never starts in the very second the site's record was observed: two observations of different commits in one
# second are unordered, so its sync would be left alone; real runs follow each other by minutes)
next_second() {
  local o; o=$(jq -r '.observedAt // empty' "$MOCK_SITE/main.json" 2> /dev/null) && [[ -n $o ]] && o=$(date -u -d "$o" +%s 2> /dev/null) || return 0
  while (( $(date -u +%s) == o )); do sleep 0.1; done
}
run() { RC=0; next_second; WS="$fx/ws" BC="$fx/bc" bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; }
runm() { run --main-sync; }
calls() { [[ -f $MOCK_SITE/main_sync.log ]] && wc -l < "$MOCK_SITE/main_sync.log" || echo 0; }
f() { jq -r --arg p "$1" ".[\$p].$2" "$MOCK_SITE/main_files.json"; }
plen() { git -C "$fx/seed" show "main:$1" > "$fx/len.lean"; python3 -I "$here/tools/prooflen.py" "$fx/len.lean"; }
now_iso() { date -u +%Y-%m-%dT%H:%M:%SZ; }
record() {   # <commit> [observedAt, default 5 s ago: before the job's fetch] [pending] [pendingAt] [syncId] [seq]: the site's record
  jq -nc --arg c "$1" --arg o "${2:-$(date -u -d '-5 sec' +%Y-%m-%dT%H:%M:%SZ)}" --arg p "${3:-}" --arg pa "${4:-}" --arg s "${5:-}" --argjson k "${6:-0}" \
    '{commit: (if $c == "" then null else $c end), syncedAt: $o, observedAt: $o, gen: 7, pending: (if $p == "" then null else $p end),
      pendingAt: (if $pa == "" then null else $pa end), syncId: (if $s == "" then null else $s end), seq: $k}' > "$MOCK_SITE/main.json"
}
body() { jq -c --arg p "$1" 'select(.added) | .added[] | select(.path == $p)' "$MOCK_SITE/main_sync.bodies" | tail -1; }

# 0. a claim run with no index: no full load (left to --main-sync); the record read through main_state
run
[[ $(calls) == 0 ]] && grep -q "a full load is needed: left to the next --main-sync run" "$fx/err" || fail "a claim run sent a full load: $(grep 'main index' "$fx/err")"
grep -q '"action": "main_state"' "$MOCK_SITE/requests.log" || fail "the record was not read through main_state"

# 1. a full load (--main-sync)
runm
grep -q "main index: .* (full load, 1 call(s))" "$fx/err" || fail "no full load: $(grep 'main index' "$fx/err")"
main1=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main1" ]] || fail "the recorded commit is not main"
[[ $(jq -r 'keys | join(" ")' "$MOCK_SITE/main_files.json") == "proofs/s1.lean proofs/s2.lean reductions/s2.R1.lean statements/s1.lean statements/s2.lean statements/s3.lean" ]] ||
  fail "files (a symlink in?): $(jq -c keys "$MOCK_SITE/main_files.json")"
[[ $(f proofs/s1.lean blob) == $(git -C "$fx/seed" rev-parse main:proofs/s1.lean) ]] || fail "blob of proofs/s1.lean"
[[ $(f proofs/s1.lean normLen) == $(plen proofs/s1.lean) ]] || fail "normLen of proofs/s1.lean: $(f proofs/s1.lean normLen) vs $(plen proofs/s1.lean)"
[[ $(f proofs/s2.lean normLen) == $(plen proofs/s2.lean) ]] || fail "normLen of proofs/s2.lean (CRLF): $(f proofs/s2.lean normLen) vs $(plen proofs/s2.lean)"
[[ $(f statements/s1.lean normLen) == null ]] || fail "a statement has a normLen"
[[ $(f statements/s1.lean addedAt) == 2026-11-01T00:00:00Z ]] || fail "addedAt s1: $(f statements/s1.lean addedAt)"
[[ $(f reductions/s2.R1.lean addedAt) == 2026-11-02T00:00:00Z ]] || fail "addedAt s2.R1: $(f reductions/s2.R1.lean addedAt)"
[[ $(f statements/s3.lean addedAt) == 2026-11-03T00:00:00Z ]] || fail "addedAt of a merged file is not the merge's: $(f statements/s3.lean addedAt)"
[[ $(f proofs/s1.lean addedAt) == null ]] || fail "a proof's addedAt is sent (no decision uses it: null): $(f proofs/s1.lean addedAt)"
[[ $(f statements/g1.lean blob) == null ]] || fail "a path removed before the full load is in the index"
head -n 1 "$fx"/ws/.git/oma-main-sync/oma-added/"$(git --git-dir="$fx/origin.git" rev-parse main)" 2> /dev/null | grep -qx "#oma-added complete" ||
  fail "the full load did not use (build) the job's first-addition index, marked complete, in its own git dir"
! grep -q '"gone"' "$MOCK_SITE/main_sync.bodies" || fail "gone sent"
jq -e 'select(.reset == true and .base == null and .more == false and .seq == 1 and .expect == null and (.syncId | test("^[A-Za-z0-9_-]{8,64}$")))' "$MOCK_SITE/main_sync.log" > /dev/null || fail "the full load is not one reset call"
tail -1 "$MOCK_SITE/main_sync.log" | jq -e --arg t "$(now_iso)" '.observedAt <= $t and .observedAt > "2026-01-01"' > /dev/null || fail "observedAt: $(tail -1 "$MOCK_SITE/main_sync.log")"
ls "$fx"/ws/.git/oma-main-sync/oma-normlen.*.tsv > /dev/null 2>&1 || fail "no normLen cache"
[[ -z $(git -C "$fx/ws" for-each-ref refs/batch/main-full) ]] || fail "--main-sync wrote a ref in the checkout's git dir"
[[ ! -e $fx/bc/main_sync ]] || fail "the sync's work dir was left behind"

# 2. main unchanged: one empty call confirms it (a claim run)
n=$(calls); run
[[ $(calls) == $((n + 1)) ]] || fail "unchanged main: $(( $(calls) - n )) calls"
tail -1 "$MOCK_SITE/main_sync.log" | jq -e --arg c "$main1" '.base == $c and .commit == $c and .added == 0 and .removed == 0 and .reset == false' > /dev/null ||
  fail "unchanged main: $(tail -1 "$MOCK_SITE/main_sync.log")"

# 3. a delta (a claim run): a shorter proof replaces one, a statement removed, a new proof, a file outside the index, a
# symlink become a file, the statement removed before the full load added again
printf 'theorem p1 : True := trivial\n' > "$fx/seed/proofs/s1.lean"
git -C "$fx/seed" rm -q statements/s2.lean
echo "theorem p3 : True := trivial" > "$fx/seed/proofs/s3.lean"
echo "y" > "$fx/seed/data/other.json"
rm "$fx/seed/statements/link.lean"; echo "theorem link : True" > "$fx/seed/statements/link.lean"
echo "theorem g1 : True" > "$fx/seed/statements/g1.lean"
commit 2026-11-04T00:00:00Z three
main2=$(git --git-dir="$fx/origin.git" rev-parse main)
n=$(calls); run
grep -q "main index: .* (from ${main1:0:12}, 1 call(s))" "$fx/err" || fail "no delta: $(grep 'main index' "$fx/err")"
tail -1 "$MOCK_SITE/main_sync.log" | jq -e --arg b "$main1" --arg c "$main2" '.base == $b and .commit == $c and .added == 4 and .removed == 1' > /dev/null ||
  fail "delta: $(tail -1 "$MOCK_SITE/main_sync.log")"
[[ $(f statements/s2.lean blob) == null ]] || fail "a removed statement is still in the index"
[[ $(f proofs/s1.lean normLen) == $(plen proofs/s1.lean) ]] || fail "the replaced proof's normLen"
[[ $(f proofs/s1.lean blob) == $(git -C "$fx/seed" rev-parse main:proofs/s1.lean) ]] || fail "the replaced proof's blob"
[[ $(f proofs/s1.lean addedAt) == null && $(f proofs/s3.lean addedAt) == null ]] || fail "proofs' addedAt: $(f proofs/s1.lean addedAt) $(f proofs/s3.lean addedAt)"
# (a symlink become a file: the path's first addition, as the job's filed-early check reads it, the symlink's)
[[ $(f statements/link.lean addedAt) == 2026-11-01T00:00:00Z ]] || fail "a symlink become a file: its addedAt $(f statements/link.lean addedAt)"
[[ $(f proofs/s3.lean normLen) == $(plen proofs/s3.lean) ]] || fail "the new proof's normLen"
[[ $(f statements/link.lean blob) == $(git -C "$fx/seed" rev-parse main:statements/link.lean) ]] || fail "a symlink become a file is not in the index"
[[ $(f statements/g1.lean addedAt) == 2026-11-01T00:00:00Z ]] || fail "a path removed before the full load and added again: not its first first-parent addition: $(f statements/g1.lean addedAt)"

# 3b. removed and added again across syncs, the dates going back: the first first-parent addition's time is kept
git -C "$fx/seed" rm -q statements/s3.lean; commit 2026-11-05T00:00:00Z four
run
[[ $(f statements/s3.lean blob) == null ]] || fail "s3 removed: still in the index"
echo "theorem s3 : True -- again" > "$fx/seed/statements/s3.lean"; echo "theorem s9 : True" > "$fx/seed/statements/s9.lean"
commit 2026-10-20T00:00:00Z "five (a committer date that goes back)"
run
[[ $(f statements/s3.lean addedAt) == 2026-11-03T00:00:00Z ]] || fail "removed and added again: $(f statements/s3.lean addedAt) (expected its first time)"
[[ $(f statements/s9.lean addedAt) == 2026-10-20T00:00:00Z ]] || fail "s9: $(f statements/s9.lean addedAt)"
main3=$(git --git-dir="$fx/origin.git" rev-parse main)
# (a full load says the same: the first addition in first-parent order, from the whole history)
cp "$MOCK_SITE/main_files.json" "$fx/expected.json"
record "$main3" 2026-01-01T00:00:00Z "$main3" 2026-01-01T00:00:00Z stale-sync-1 3   # (a stale sync in progress: taken over)
n=$(calls); run
[[ $(calls) == "$n" ]] && grep -q "left half-written: left to the next --main-sync run" "$fx/err" || fail "a claim run took a stale sync over: $(grep 'main index' "$fx/err")"
runm
grep -q "(full load" "$fx/err" || fail "a stale sync was not taken over: $(grep 'main index' "$fx/err")"
jq -se 'map(select(.reset)) | last | .expectSync == {syncId: "stale-sync-1", seq: 3}' "$MOCK_SITE/main_sync.log" > /dev/null || fail "the takeover is not bound to the sync it read: $(tail -1 "$MOCK_SITE/main_sync.log")"
git -C "$fx/ws/.git/oma-main-sync" rev-parse -q --verify refs/batch/main-full-sync > /dev/null || fail "a stale sync taken over without fetching main again"
cmp -s <(jq -S . "$fx/expected.json") <(jq -S . "$MOCK_SITE/main_files.json") ||
  fail "the full load's index differs from the deltas': $(diff <(jq -S . "$fx/expected.json") <(jq -S . "$MOCK_SITE/main_files.json") | head -5)"

# 4. chunks: a full load in calls of 2 entries (reset only first, more until the last, one sync id, seq 1..n); a lost
# answer (chunk 2 applied, answered 500) sent again, not applied twice; the same index
echo '{}' > "$MOCK_SITE/main.json"; echo 2 > "$MOCK_SITE/main_drop_answer"
n=$(calls); MAIN_SYNC_CHUNK=2 runm
k=$(( $(calls) - n ))
grep -q "main index: .* (full load, [0-9]* call(s))" "$fx/err" || fail "no chunked full load: $(grep 'main index' "$fx/err")"
tail -"$k" "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | .seq]' | grep -q '^\[1,2,2,3,' || fail "chunk 2 not sent again: $(tail -"$k" "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | .seq]')"
tail -"$k" "$MOCK_SITE/main_sync.log" | jq -se 'map(.syncId) | unique | length == 1' > /dev/null || fail "chunks of one load with several ids"
tail -"$k" "$MOCK_SITE/main_sync.log" | jq -se '(.[0].reset == true) and (map(select(.reset)) | length == 1) and (.[-1].more == false) and (.[:-1] | all(.more))' > /dev/null ||
  fail "chunks: $(tail -"$k" "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | [.seq, .reset, .more]]')"
cmp -s <(jq -S . "$fx/expected.json") <(jq -S . "$MOCK_SITE/main_files.json") || fail "the chunked full load differs from the deltas' index"
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main3" ]] || fail "after the chunks: $(cat "$MOCK_SITE/main.json")"

# 5. another job's sync in progress: left to it; one of unreadable age: left alone too
record "$main1" "" "$main2" "$(now_iso)"
n=$(calls); runm
[[ $(calls) == "$n" ]] && grep -q "another job's sync" "$fx/err" || fail "a sync in progress was not left alone"
record "$main1" "" "$main2" ""
runm
[[ $(calls) == "$n" ]] && grep -q "unreadable age" "$fx/err" || fail "a sync in progress with no time: $(grep 'main index' "$fx/err")"

# 6. the record cannot be read (main_state 503): nothing sent, never a full load
record "$main3"; : > "$MOCK_SITE/main_state_error"
n=$(calls); runm
[[ $(calls) == "$n" ]] && grep -q "record could not be read: nothing sent" "$fx/err" || fail "an unreadable record: $(grep 'main index' "$fx/err")"
rm -f "$MOCK_SITE/main_state_error"

# 7. the site's commit is not in the clone (nor on main once fetched again): recent, left alone; stale, a full load
# (expect: the record it replaces)
fake=0123456789012345678901234567890123456789
record "$fake"; n=$(calls); runm
[[ $(calls) == "$n" ]] && grep -q "not on main as fetched, and recent: left alone" "$fx/err" || fail "an unknown recent commit: $(grep 'main index' "$fx/err")"
git -C "$fx/ws/.git/oma-main-sync" rev-parse -q --verify refs/batch/main-full-sync > /dev/null || fail "main was not fetched again"
record "$fake" 2026-01-01T00:00:00Z; runm
tail -1 "$MOCK_SITE/main_sync.log" | jq -e --arg x "$fake" '.reset == true and .expect == $x' > /dev/null && [[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main3" ]] ||
  fail "an unknown stale commit: $(grep 'main index' "$fx/err") $(tail -1 "$MOCK_SITE/main_sync.log")"

# 8. the site's commit is newer than this fetch (main is its ancestor), and observed after it (here: a record ahead of
# this job's clock): left alone, never a full load to an older commit, nor an invalidation (--main-sync: after its
# fetch again; a claim run as it is)
git -C "$fx/seed" checkout -q -b ahead; echo "theorem n : True" > "$fx/seed/statements/n.lean"
git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm ahead; git -C "$fx/seed" push -q "file://$fx/origin.git" ahead
git -C "$fx/seed" checkout -q main
git -C "$fx/ws" fetch -q origin ahead 2>/dev/null
ahead=$(git -C "$fx/seed" rev-parse ahead)
record "$ahead" "$(date -u -d '+120 sec' +%Y-%m-%dT%H:%M:%SZ)"; n=$(calls); runm
[[ $(calls) == "$n" && $(jq -r .commit "$MOCK_SITE/main.json") == "$ahead" ]] && grep -q "is newer than this fetch" "$fx/err" ||
  fail "a newer site commit: $(grep 'main index' "$fx/err")"
run
[[ $(calls) == "$n" && $(jq -r .commit "$MOCK_SITE/main.json") == "$ahead" ]] && grep -q "is newer than this fetch" "$fx/err" ||
  fail "a newer site commit (a claim run): $(grep 'main index' "$fx/err")"

# 8b. main rolled back below the published commit: C published, main reset to its parent R. --main-sync observes R
# (fetched again, in a second after C's observation), invalidates C's generation (guarded by its commit and gen, and
# the observation), then loads R in full; a claim run observing R after C invalidates it alone (no full load: left to
# --main-sync), and nothing reads C's index meanwhile
R8=$(git --git-dir="$fx/origin.git" rev-parse main)
echo "theorem rb8 : True" > "$fx/seed/statements/rb8.lean"; commit 2026-11-06T12:00:00Z rb8; C8=$(git -C "$fx/seed" rev-parse HEAD)
record "$R8"; runm
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$C8" ]] || fail "8b: C not published: $(grep 'main index' "$fx/err")"
rollback8() { git -C "$fx/seed" reset -q --hard "$R8" && git -C "$fx/seed" push -q -f "file://$fx/origin.git" main; }
rollback8; g=$(jq -r .gen "$MOCK_SITE/main.json"); n=$(calls); runm
tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | if .invalidate then ["invalidate", .commit, .main, .gen] else [.reset, .commit] end]' > "$fx/seq8"
grep -qx "\[\[\"invalidate\",\"$C8\",\"$R8\",$g\],\[true,\"$R8\"\]\]" "$fx/seq8" && [[ $(jq -r .commit "$MOCK_SITE/main.json") == "$R8" ]] &&
  grep -q "the index invalidated" "$fx/err" && [[ $(f statements/rb8.lean blob) == null ]] ||
  fail "8b: not (C invalidated, then R loaded in full): $(cat "$fx/seq8"): $(grep 'main index' "$fx/err")"
# (a claim run: the generation invalidated, no full load; --main-sync then loads R)
git -C "$fx/seed" reset -q --hard "$C8"; git -C "$fx/seed" push -q -f "file://$fx/origin.git" main; runm
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$C8" ]] || fail "8b: C not published again: $(grep 'main index' "$fx/err")"
git -C "$fx/ws" fetch -q origin "+refs/heads/main:refs/batch/main" 2> /dev/null   # (C in the claim's clone: an earlier claim's fetch)
rollback8
jq --arg o "$(date -u -d '-60 sec' +%Y-%m-%dT%H:%M:%SZ)" '.observedAt = $o' "$MOCK_SITE/main.json" > "$MOCK_SITE/m.tmp" && mv "$MOCK_SITE/m.tmp" "$MOCK_SITE/main.json"
n=$(calls); run
[[ $(jq -r .commit "$MOCK_SITE/main.json") == null && $(jq -r .observedCommit "$MOCK_SITE/main.json") == "$R8" ]] &&
  tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | .invalidate == true]' | grep -qx '\[true\]' && grep -q "a full load is needed: left to the next --main-sync run" "$fx/err" ||
  fail "8b: a claim run did not (only) invalidate: $(tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log"): $(grep 'main index' "$fx/err")"
runm
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$R8" ]] && tail -1 "$MOCK_SITE/main_sync.log" | jq -e '.reset == true' > /dev/null || fail "8b: R not loaded after the claim run's invalidation: $(grep 'main index' "$fx/err")"

# 9. the site's commit reached through a merge's second parent: no delta from it (a claim run leaves it to --main-sync)
record "$side1"; n=$(calls); run
[[ $(calls) == "$n" ]] && grep -q "a full load is needed" "$fx/err" || fail "a second-parent base: $(grep 'main index' "$fx/err")"
runm
tail -1 "$MOCK_SITE/main_sync.log" | jq -e --arg x "$side1" '.reset == true and .expect == $x' > /dev/null || fail "a second-parent base: no full load"

# 10. the site's record moved since the job read it (another job synced): the first call is refused (base_mismatch),
# the job reads the record again and sends from it
record "$main3"; n=$(calls)
WS="$fx/ws" BC="$fx/bc" ROOT="$fx/repo" bash -c '
  source /dev/stdin <<< "$(sed -n "/^log() /p; /^grp_stop() {/,/^}/p; /^run_grp() {/,/^}/p; /^token() {/,/^}/p; /^added_index() {/,/^}/p; /^MS_DIR=/,/^main_sync_run()/p" "$0")"
  G=(git -C "$WS"); SITE=$OMA_SITE; mkdir -p "$BC"; MAIN_OBSERVED=$(date +%s); ms_end=$(( $(date +%s) + 60 )); MAIN_REF=refs/batch/main
  eval "orig_$(declare -f main_api)"
  main_api() {   # (the record moves to $2 just before the first chunk reaches the site)
    if [[ $1 == */chunks/0001.json && ! -e $BC/moved ]]; then
      : > "$BC/moved"; jq --arg c "$MOVED_TO" ".commit = \$c" "$MOCK_SITE/main.json" > "$MOCK_SITE/m.tmp" && mv "$MOCK_SITE/m.tmp" "$MOCK_SITE/main.json"
    fi
    orig_main_api "$1"
  }
  MOVED_TO=$2; "${G[@]}" update-ref refs/batch/main "$1"
  main_sync delta' "$fx/repo/tools/site_batch.sh" "$main3" "$main2" 2> "$fx/err" || fail "main_sync after a moved record: $(cat "$fx/err")"
tail -2 "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | .base]' | grep -qx "\[\"$main3\",\"$main2\"\]" || fail "moved record: $(tail -2 "$MOCK_SITE/main_sync.log" | jq -c '[.base, .commit]')"
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main3" ]] || fail "moved record: not synced after reading it again"

# 11. a production-sized chunk (~400 KB, past Linux's 128 KB for one argument): sent on stdin (main_sync's calls and queue_api)
for i in $(seq 1 1300); do printf 'theorem t : True\n' > "$fx/seed/statements/$(printf 'long%04d%0180d' "$i" 0).lean"; done
commit 2026-11-06T00:00:00Z big
n=$(calls); run
tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log" | jq -se 'map(.added) | add == 1300' > /dev/null &&
  tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log" | jq -se 'map(.bytes) | max > 300000' > /dev/null && grep -q "(from ${main3:0:12}, 2 call(s))" "$fx/err" ||
  fail "a 400 KB chunk: $(grep 'main index' "$fx/err") $(tail -1 "$MOCK_SITE/main_sync.log")"
jq -nc '{action: "credit", results: [range(0; 9000) | {seq: ., credit: "owed"}]}' > "$fx/big.json"
WS="$fx/ws" BC="$fx/bc" bash -c 'source /dev/stdin <<< "$(sed -n "/^log() /p; /^token() {/,/^}/p; /^queue_api() {/,/^}/p" "$0")"
  SITE=$OMA_SITE; queue_api "$(cat "$1")" > /dev/null' "$fx/repo/tools/site_batch.sh" "$fx/big.json" 2> "$fx/err" && [[ $(wc -l < "$MOCK_SITE/credits.log") -ge 9000 ]] ||
  fail "queue_api with a $(wc -c < "$fx/big.json")-byte body: $(cat "$fx/err")"

# 12. the time budget: SITE_MAIN_SYNC_SECONDS=0, or a deadline that leaves no room besides a claim's checks: nothing
# sent; --main-sync with less than SITE_MAIN_SYNC_FULL_MIN before SITE_DEADLINE: no full load
echo "theorem t2 : True" > "$fx/seed/statements/t2.lean"; commit 2026-11-07T00:00:00Z t2
n=$(calls); SITE_MAIN_SYNC_SECONDS=0 run
[[ $(calls) == "$n" ]] || fail "SITE_MAIN_SYNC_SECONDS=0 still synced"
SITE_DEADLINE=$(( $(date +%s) + 3600 + 30 )) run
[[ $(calls) == "$n" ]] && grep -q "no time for a sync before this claim's checks" "$fx/err" || fail "a near deadline: $(grep 'main index' "$fx/err")"
echo '{}' > "$MOCK_SITE/main.json"
SITE_DEADLINE=$(( $(date +%s) + 100 )) runm
[[ $(calls) == "$n" ]] && grep -q "no time for one in this run" "$fx/err" || fail "a full load with no time: $(grep 'main index' "$fx/err")"

# 13. normLen from a full clone (no promisor setting), and from the cache; a blob read short is never counted
git clone -q --no-checkout "file://$fx/origin.git" "$fx/full" 2>/dev/null
c=$(git -C "$fx/full" rev-parse origin/main)
python3 -I "$here/tools/main_sync.py" "$fx/full" "$c" - "$fx/plan" abcdefgh12 2026-11-07T00:00:00Z > /dev/null || fail "plan in a full clone"
jq -e --argjson l "$(plen proofs/s1.lean)" '.added[] | select(.path == "proofs/s1.lean") | .normLen == $l' "$fx/plan/0001.json" > /dev/null || fail "no normLen in a full clone"
cache=$(ls "$fx"/full/.git/oma-normlen.*.tsv) && b=$(git -C "$fx/full" rev-parse "$c:proofs/s1.lean") && grep -q "^$b	" "$cache" || fail "the cache has no proofs/s1.lean"
sed -i "s/^$b	.*/$b	4242/" "$cache"; rm -rf "$fx/plan"
python3 -I "$here/tools/main_sync.py" "$fx/full" "$c" - "$fx/plan" abcdefgh12 2026-11-07T00:00:00Z > /dev/null
jq -e '.added[] | select(.path == "proofs/s1.lean") | .normLen == 4242' "$fx/plan/0001.json" > /dev/null || fail "the cache was not used"
python3 -I - "$here/tools" "$fx/full" "$b" <<'EOF' || fail "a blob read short was counted"
import io, subprocess, sys
sys.path.insert(0, sys.argv[1]); import main_sync
class P:
    pid = 2 ** 30   # (above any pid_max: no such process group, so stopping it is a no-op)
    def __init__(self, out): self.stdin, self.stdout = io.BytesIO(), io.BytesIO(out)
    def poll(self): return 0
    def kill(self): pass
    def wait(self): return 0
oid = sys.argv[3]
for out in [f"{oid} blob 100\n".encode() + b"x" * 10,          # truncated
            f"{oid} tree 3\nabc\n".encode(),                     # not a blob
            f"{'f' * 40} blob 3\nabc\n".encode(),                # another object
            f"{oid} blob 3\nabcX".encode()]:                     # no newline after it
    subprocess.Popen = lambda *a, **k: P(out)
    assert main_sync.read_blobs(sys.argv[2], [oid], None) == {}, out
subprocess.Popen = lambda *a, **k: P(f"{oid} blob 3\nabc\n".encode())
assert main_sync.read_blobs(sys.argv[2], [oid], None) == {oid: 3}
EOF

# 13b. a cache cut short (its last line without its newline) is not believed, and is published again whole; no
# first-addition index (MAIN_SYNC_ADDED_INDEX unset): every addedAt null (unknown), never a guess
printf '%s\t4242\n%s\t7' "$(printf 'e%.0s' {1..40})" "$b" > "$cache"; rm -rf "$fx/plan"
python3 -I "$here/tools/main_sync.py" "$fx/full" "$c" - "$fx/plan" abcdefgh12 2026-11-07T00:00:00Z > /dev/null
jq -e --argjson l "$(plen proofs/s1.lean)" '.added[] | select(.path == "proofs/s1.lean") | .normLen == $l' "$fx/plan/0001.json" > /dev/null ||
  fail "a cache line cut short was believed: $(jq -c '.added[] | select(.path == "proofs/s1.lean")' "$fx/plan/0001.json")"
[[ $(tail -c 1 "$cache" | od -An -c | tr -d ' ') == '\n' ]] && grep -q "^$b	$(plen proofs/s1.lean)$" "$cache" || fail "the cache was not published again whole: $(tail -c 80 "$cache")"
[[ -z $(ls -A "$fx/full/.git" | grep '^\.oma-normlen') ]] || fail "a temporary cache file left behind"
jq -e '[.added[] | select(.path | startswith("statements/")) | .addedAt] | length > 0 and all(. == null)' "$fx/plan/0001.json" > /dev/null ||
  fail "addedAt with no first-addition index: not null"
python3 -I - "$here/tools" "$fx/full" <<'EOF' || fail "the first-addition index as main_sync.py reads it"
import os, sys, tempfile
sys.path.insert(0, sys.argv[1]); import main_sync
a, b = "a" * 40, "b" * 40
fd, p = tempfile.mkstemp(); os.write(fd, f"#oma-added complete\nstatements/x.lean\t{a}\t1700000000\nstatements/y.lean\t{b}\t1700000001\nreductions/z.lean\t{a}\t17".encode()); os.close(fd)
ix = main_sync.added_index(p, {b})   # (b: where a shallow history begins: maybe added earlier)
assert ix == {"statements/x.lean": "2023-11-14T22:13:20Z", "statements/y.lean": None}, ix   # (a line cut short: not read)
assert main_sync.added_index(p + ".none", set()) is None and main_sync.added_index(None, set()) is None
for head in ["#oma-added partial " + "c" * 40 + "\n", ""]:   # (a shallow clone's index, or one with no first line: not believed)
    with open(p, "w") as f: f.write(head + "statements/x.lean\t" + a + "\t1700000000\n")
    assert main_sync.added_index(p, set()) is None, head
EOF

# 15. a path added and removed between two syncs (absent at both ends of that delta), added again later: its addedAt is
# still its first first-parent addition (from the job's index of main's whole history, never the delta's interval)
echo '{}' > "$MOCK_SITE/main.json"; runm
echo "theorem z1 : True" > "$fx/seed/statements/z1.lean"; commit 2026-11-08T00:00:00Z z1-added
git -C "$fx/seed" rm -q statements/z1.lean; commit 2026-11-09T00:00:00Z z1-removed
run
[[ $(f statements/z1.lean blob) == null ]] || fail "z1 (added and removed between syncs) in the index"
echo "theorem z1 : True -- again" > "$fx/seed/statements/z1.lean"; commit 2026-11-10T00:00:00Z z1-again
run
[[ $(f statements/z1.lean addedAt) == 2026-11-08T00:00:00Z ]] || fail "added, removed between syncs, added again: addedAt $(f statements/z1.lean addedAt) (expected 2026-11-08)"

# 16. a delta of more than 5 calls: left by a claim run to --main-sync, which sends it
for i in 1 2 3 4 5 6 7 8 9 10 11; do echo "theorem m$i : True" > "$fx/seed/statements/many$i.lean"; done; commit 2026-11-11T00:00:00Z many
n=$(calls); MAIN_SYNC_CHUNK=2 run
[[ $(calls) == "$n" ]] && grep -q "a delta of 6 calls: left to the next --main-sync run" "$fx/err" || fail "a 6-call delta in a claim run: $(grep 'main index' "$fx/err")"
MAIN_SYNC_CHUNK=2 runm
grep -q "(from .*, 6 call(s))" "$fx/err" || fail "a 6-call delta in --main-sync: $(grep 'main index' "$fx/err")"

# 17. normLen of a proof whose blob was not fetched (no time left for it: a sync of 30 s keeps its last 25 for the
# calls): null, then read again by a later sync of the same main (main_state's unknownLens: a bounded backfill)
echo "theorem p9 : True := by trivial" > "$fx/seed/proofs/p9.lean"; commit 2026-11-12T00:00:00Z p9
SITE_MAIN_SYNC_SECONDS=30 run
[[ $(f proofs/p9.lean blob) == $(git -C "$fx/seed" rev-parse main:proofs/p9.lean) && $(f proofs/p9.lean normLen) == null ]] ||
  fail "a blob not fetched: $(jq -c '.["proofs/p9.lean"]' "$MOCK_SITE/main_files.json") $(grep 'main index' "$fx/err")"
run
[[ $(f proofs/p9.lean normLen) == $(plen proofs/p9.lean) ]] || fail "the unknown length not read again (main unchanged): $(f proofs/p9.lean normLen)"
tail -1 "$MOCK_SITE/main_sync.log" | jq -e '.base == .commit and .added == 1 and .removed == 0' > /dev/null || fail "backfill: $(tail -1 "$MOCK_SITE/main_sync.log")"

# 18. the whole sync of a claim run is bounded (SITE_MAIN_SYNC_SECONDS), and the claim then goes on: a slow site
echo 30 > "$MOCK_SITE/main_state_delay"
t0=$(date +%s); SITE_MAIN_SYNC_SECONDS=10 run; dt=$(( $(date +%s) - t0 ))
rm -f "$MOCK_SITE/main_state_delay"
(( dt <= 16 )) && grep -q "the site's queue is empty" "$fx/err" || fail "a slow site held the claim run ${dt}s: $(grep -v '^$' "$fx/err" | tail -3)"
grep -q "record could not be read" "$fx/err" || fail "a slow site: $(grep 'main index' "$fx/err")"
# ... and a token that never comes (the call ignoring its own time): stopped at the budget, nothing of it left running
SLP="97.$$"  # unique to this run, so a suite running beside it is not counted
SLP=$SLP WS="$fx/ws" BC="$fx/bc2" ROOT="$fx/repo" bash -c '
  source /dev/stdin <<< "$(sed -n "/^log() /p; /^grp_stop() {/,/^}/p; /^run_grp() {/,/^}/p; /^added_index() {/,/^}/p; /^MS_DIR=/,/^main_sync_run()/p; /^kill_bounded() {/,/^}/p; /^ms_bounded() {/,/^}/p" "$0")"
  G=(git -C "$WS"); SITE=$OMA_SITE; mkdir -p "$BC"; MAIN_OBSERVED=$(date +%s); MAIN_REF=refs/batch/main
  token() { command sleep "$SLP"; echo late; }
  t0=$(date +%s); ms_bounded delta 12; echo "took $(( $(date +%s) - t0 ))" >&2' "$fx/repo/tools/site_batch.sh" 2> "$fx/err"
dt=$(sed -n 's/^took //p' "$fx/err")
[[ $dt =~ ^[0-9]+$ ]] && (( dt <= 13 )) && grep -q "ran out of its 12 s: stopped" "$fx/err" || fail "a token that never comes: $(cat "$fx/err")"
sleep 0.5; ! pgrep -f "sleep $SLP" > /dev/null || fail "the stopped sync left a process running: $(pgrep -af "sleep $SLP")"

# 19. two shards across a rewrite of main, both commits in the clone: shard B published the rewritten main D; shard A,
# whose fetch is older (C, before the rewrite), finds D "diverged": main is fetched again and D kept, never replaced
cold=$(git --git-dir="$fx/origin.git" rev-parse main)
git -C "$fx/seed" checkout -q -b rewrite main~1; echo "theorem rw : True" > "$fx/seed/statements/rw.lean"
git -C "$fx/seed" add -A; GIT_COMMITTER_DATE=2026-11-13T00:00:00Z git -C "$fx/seed" commit -qm rewrite
git -C "$fx/seed" push -q -f "file://$fx/origin.git" rewrite:main; git -C "$fx/seed" checkout -q main; git -C "$fx/seed" reset -q --hard rewrite
D=$(git --git-dir="$fx/origin.git" rev-parse main)
git -C "$fx/ws" fetch -q origin "+refs/heads/main:refs/shardb" 2> /dev/null   # (D in the clone, as shard B's sync left it)
record "$D"; n=$(calls)
shard_a() {   # main_sync full, as shard A with its older fetch C of main
  WS="$fx/ws" BC="$fx/bc3" ROOT="$fx/repo" bash -c '
    source /dev/stdin <<< "$(sed -n "/^log() /p; /^grp_stop() {/,/^}/p; /^run_grp() {/,/^}/p; /^token() {/,/^}/p; /^SYNC_FETCH=/p; /^added_index() {/,/^}/p; /^MS_DIR=/,/^main_sync_run()/p" "$0")"
    G=(git -C "$WS"); SITE=$OMA_SITE; mkdir -p "$BC"; MAIN_OBSERVED=$(date +%s); ms_end=$(( $(date +%s) + 400 )); MAIN_REF=refs/batch/main-full
    "${G[@]}" update-ref "$MAIN_REF" "$1"; "${G[@]}" update-ref -d "$MAIN_REF-sync"; main_sync full' "$fx/repo/tools/site_batch.sh" "$cold" 2> "$fx/err"
}
shard_a
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$D" ]] || fail "a newer rewritten main replaced by an older fetch: $(jq -r .commit "$MOCK_SITE/main.json") (D $D)"
! tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log" | grep -q '"reset": true' || fail "a reset was sent over the newer index: $(grep 'main index' "$fx/err")"
# (main cannot be fetched again: nothing replaces D either)
git -C "$fx/ws" remote set-url origin "file://$fx/nowhere.git"; n=$(calls); shard_a
git -C "$fx/ws" remote set-url origin "file://$fx/origin.git"
[[ $(calls) == "$n" && $(jq -r .commit "$MOCK_SITE/main.json") == "$D" ]] || fail "D replaced with main not fetched again: $(grep 'main index' "$fx/err")"

# 19b. ... and once more after the record moves: shard A's first round fetches main again (D, the same: a confirmation
# is sent); before it reaches the site, main is rewritten again (E) and shard B publishes E (base_mismatch). The second
# round finds E diverged from A's D: it fetches main AGAIN (E), never full-loads its round-1 D over E
cat > "$fx/rewrite2.sh" <<EOF2
git -C "$fx/seed" checkout -q -b rewrite2 main~1 && echo "theorem rw2 : True" > "$fx/seed/statements/rw2.lean" &&
git -C "$fx/seed" add -A && GIT_COMMITTER_DATE=2026-11-14T00:00:00Z git -C "$fx/seed" commit -qm rewrite2 &&
git -C "$fx/seed" push -q -f "file://$fx/origin.git" rewrite2:main && git -C "$fx/seed" checkout -q main &&
git -C "$fx/seed" reset -q --hard rewrite2 && git -C "$fx/ws" fetch -q origin "+refs/heads/main:refs/shardb2" &&
jq --arg c "\$(git --git-dir="$fx/origin.git" rev-parse main)" '.commit = \$c' "$MOCK_SITE/main.json" > "$MOCK_SITE/m.tmp" && mv "$MOCK_SITE/m.tmp" "$MOCK_SITE/main.json"
EOF2
record "$D"; n=$(calls)
WS="$fx/ws" BC="$fx/bc3" ROOT="$fx/repo" bash -c '
  source /dev/stdin <<< "$(sed -n "/^log() /p; /^grp_stop() {/,/^}/p; /^run_grp() {/,/^}/p; /^token() {/,/^}/p; /^SYNC_FETCH=/p; /^added_index() {/,/^}/p; /^MS_DIR=/,/^main_sync_run()/p" "$0")"
  G=(git -C "$WS"); SITE=$OMA_SITE; mkdir -p "$BC"; MAIN_OBSERVED=$(date +%s); ms_end=$(( $(date +%s) + 400 )); MAIN_REF=refs/batch/main-full
  eval "orig_$(declare -f main_api)"
  main_api() {   # (main rewritten again and E published just before the first chunk reaches the site)
    if [[ $1 == */chunks/0001.json && ! -e $BC/moved ]]; then : > "$BC/moved"; bash "$RW" > "$BC/rw.log" 2>&1 || echo "rewrite2 failed: $(cat "$BC/rw.log")" >&2; fi
    orig_main_api "$1"
  }
  RW=$2; "${G[@]}" update-ref "$MAIN_REF" "$1"; "${G[@]}" update-ref -d "$MAIN_REF-sync"; main_sync full' "$fx/repo/tools/site_batch.sh" "$cold" "$fx/rewrite2.sh" 2> "$fx/err"
E=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $E != "$D" && $(jq -r .commit "$MOCK_SITE/main.json") == "$E" ]] || fail "after a base_mismatch, an older fetch replaced the newer rewritten main: $(jq -r .commit "$MOCK_SITE/main.json") (E $E, D $D): $(grep 'main index' "$fx/err")"
! tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log" | grep -q '"reset": true' || fail "a reset was sent over E after a base_mismatch: $(grep 'main index' "$fx/err")"
grep -q "record moved: read again" "$fx/err" && [[ $(git -C "$fx/ws" rev-parse refs/batch/main-full-sync) == "$E" ]] || fail "19b: no base_mismatch, or main not fetched again in round 2: $(cat "$fx/err")"
rm -f "$fx/bc3/moved"

# 19c. an ancestor rollback (main S -> R -> C, first parent): shard A fetched C and prepared S -> C; before it reaches
# the site, main is reset to R and shard B, fetching after the reset, publishes R (S -> R). A's chunk: base_mismatch.
# A reads R again: R is on C's first-parent chain, but observed after A's fetch: --main-sync fetches main again (R: a
# confirmation), never sends R -> C over B's newer observation; a claim run (no fetch) leaves it alone; and the site
# refuses such a sync anyway (observedAt monotonic: the mock as lib/submitstore.ts)
S=$(git --git-dir="$fx/origin.git" rev-parse main)
echo "theorem rr : True" > "$fx/seed/statements/rr.lean"; commit 2026-11-14T01:00:00Z rr; Rr=$(git -C "$fx/seed" rev-parse HEAD)
echo "theorem cc : True" > "$fx/seed/statements/cc.lean"; commit 2026-11-14T02:00:00Z cc; Cc=$(git -C "$fx/seed" rev-parse HEAD)
git -C "$fx/ws" fetch -q origin "+refs/heads/main:refs/shardc" 2> /dev/null   # (C in the clone: A's fetch)
cat > "$fx/rollback.sh" <<EOF2
git -C "$fx/seed" reset -q --hard $Rr && git -C "$fx/seed" push -q -f "file://$fx/origin.git" main &&
jq --arg c $Rr --arg o "\$(date -u -d "@\${RB_AT:-\$(date +%s)}" +%Y-%m-%dT%H:%M:%SZ)" '.commit = \$c | .observedCommit = \$c | .observedAt = \$o | .syncedAt = \$o' "$MOCK_SITE/main.json" > "$MOCK_SITE/m.tmp" && mv "$MOCK_SITE/m.tmp" "$MOCK_SITE/main.json"
EOF2
shard_rb() {   # <mode>: main_sync as shard A, its fetch of C 5 s old; main rolled back to R and R published before its first chunk
  WS="$fx/ws" BC="$fx/bc6" ROOT="$fx/repo" bash -c '
    source /dev/stdin <<< "$(sed -n "/^log() /p; /^grp_stop() {/,/^}/p; /^run_grp() {/,/^}/p; /^token() {/,/^}/p; /^SYNC_FETCH=/p; /^added_index() {/,/^}/p; /^MS_DIR=/,/^main_sync_run()/p" "$0")"
    G=(git -C "$WS"); SITE=$OMA_SITE; mkdir -p "$BC"; MAIN_OBSERVED=$(( $(date +%s) - 5 )); ms_end=$(( $(date +%s) + 400 ))
    [[ -z ${RB_SAME:-} ]] || export RB_AT=$MAIN_OBSERVED   # (B observes R in the very second A observed C)
    MAIN_REF=refs/batch/main-full; [[ $3 == full ]] || MAIN_REF=refs/batch/main
    eval "orig_$(declare -f main_api)"
    main_api() {
      if [[ $1 == */chunks/0001.json && -n $RB && ! -e $BC/moved ]]; then : > "$BC/moved"; bash "$RB" > "$BC/rb.log" 2>&1 || echo "rollback failed: $(cat "$BC/rb.log")" >&2; fi
      orig_main_api "$1"
    }
    RB=$2; "${G[@]}" update-ref "$MAIN_REF" "$1"; "${G[@]}" update-ref -d "$MAIN_REF-sync"; main_sync "$3"' "$fx/repo/tools/site_batch.sh" "$Cc" "${RB-$fx/rollback.sh}" "$1" 2> "$fx/err"
  rm -f "$fx/bc6/moved"
}
record "$S" "$(date -u -d '-60 sec' +%Y-%m-%dT%H:%M:%SZ)"; n=$(calls)
shard_rb full
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$Rr" ]] || fail "19c: an older fetch brought C back over the rolled-back R: $(jq -r .commit "$MOCK_SITE/main.json") (R $Rr, C $Cc): $(grep 'main index' "$fx/err")"
tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | [.base, .commit]]' | grep -qx "\[\[\"$S\",\"$Cc\"\],\[\"$Rr\",\"$Rr\"\]\]" ||
  fail "19c: not (S -> C refused, then a confirmation of R): $(tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log" | jq -c '[.base, .commit, .observedAt]'): $(grep 'main index' "$fx/err")"
grep -q "record moved: read again" "$fx/err" && [[ $(git -C "$fx/ws" rev-parse refs/batch/main-full-sync) == "$Rr" ]] ||
  fail "19c: main not fetched again after the record moved: $(grep 'main index' "$fx/err")"
# (a claim run, which fetches nothing again: R observed after its fetch of C, so left alone, nothing sent)
record "$Rr"; n=$(calls); RB= shard_rb delta
[[ $(calls) == "$n" && $(jq -r .commit "$MOCK_SITE/main.json") == "$Rr" ]] && grep -q "observed on main after this fetch" "$fx/err" ||
  fail "19c: a claim run sent R -> C from a fetch older than R's: $(tail -1 "$MOCK_SITE/main_sync.log"): $(grep 'main index' "$fx/err")"
# (the site's side: R -> C observed before R's record, sent as it is: refused, nothing written)
o=$(jq -r .observedAt "$MOCK_SITE/main.json")
jq -nc --arg r "$Rr" --arg c "$Cc" --arg o "$(date -u -d "$o -30 sec" +%Y-%m-%dT%H:%M:%SZ)" \
  '{action: "main_sync", oidc: "test-oidc", commit: $c, base: $r, syncId: "sync-rollback-1", seq: 1, observedAt: $o, reset: false, more: false, added: [], removed: []}' |
  curl -s -H 'Content-Type: application/json' --data-binary @- "$OMA_SITE/api/queue" | jq -e '.result == "base_mismatch"' > /dev/null &&
  [[ $(jq -r .commit "$MOCK_SITE/main.json") == "$Rr" ]] || fail "19c: the site took an older observation over a newer one"
# 19d. the same, B observing R in the SAME second as A observed C (whole seconds: unordered): --main-sync fetches again
# (a later second: R, a confirmation), never R -> C; a claim run leaves it alone; the site refuses R -> C from that second
git -C "$fx/seed" reset -q --hard "$Cc"; git -C "$fx/seed" push -q -f "file://$fx/origin.git" main
record "$S" "$(date -u -d '-60 sec' +%Y-%m-%dT%H:%M:%SZ)"; n=$(calls)
RB_SAME=1 shard_rb full
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$Rr" ]] || fail "19d: a fetch of the same second brought C back over R: $(grep 'main index' "$fx/err")"
tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | [.base, .commit]]' | grep -qx "\[\[\"$S\",\"$Cc\"\],\[\"$Rr\",\"$Rr\"\]\]" ||
  fail "19d: not (S -> C refused, then a confirmation of R): $(tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log" | jq -c '[.base, .commit, .observedAt]'): $(grep 'main index' "$fx/err")"
git -C "$fx/seed" reset -q --hard "$Cc"; git -C "$fx/seed" push -q -f "file://$fx/origin.git" main
record "$S" "$(date -u -d '-60 sec' +%Y-%m-%dT%H:%M:%SZ)"; n=$(calls)
RB_SAME=1 shard_rb delta
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$Rr" ]] && grep -q "observed on main after this fetch" "$fx/err" &&
  tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | [.base, .commit]]' | grep -qx "\[\[\"$S\",\"$Cc\"\]\]" ||
  fail "19d: a claim run sent R -> C from the same second: $(tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log"): $(grep 'main index' "$fx/err")"
o=$(jq -r .observedAt "$MOCK_SITE/main.json")
jq -nc --arg r "$Rr" --arg c "$Cc" --arg o "$o" \
  '{action: "main_sync", oidc: "test-oidc", commit: $c, base: $r, syncId: "sync-rollback-2", seq: 1, observedAt: $o, reset: false, more: false, added: [], removed: []}' |
  curl -s -H 'Content-Type: application/json' --data-binary @- "$OMA_SITE/api/queue" | jq -e '.result == "base_mismatch"' > /dev/null &&
  [[ $(jq -r .commit "$MOCK_SITE/main.json") == "$Rr" ]] || fail "19d: the site took an observation of the same second of another commit"
git -C "$fx/seed" reset -q --hard "$Rr"; git -C "$fx/seed" push -q -f "file://$fx/origin.git" main

# 20. git locks: --main-sync works in a git dir of its own (borrowing the checkout's objects), so the locks a claim's
# fetch holds in the checkout (its commit graph, written on fetch here as in the batch job; refs/remotes/origin/main;
# refs/batch/...) never stop it, and it takes none there; the lock files a stopped run of it left in its own git dir are
# removed (and only those)
gd="$fx/ws/.git"; sd="$gd/oma-main-sync"
git -C "$fx/ws" config fetch.writeCommitGraph true; git -C "$fx/ws" commit-graph write --reachable --split 2> /dev/null
mkdir -p "$gd/objects/info/commit-graphs" "$gd/refs/remotes/origin" "$gd/refs/batch" "$sd/refs/batch"
held=("$gd/objects/info/commit-graphs/commit-graph-chain.lock" "$gd/refs/remotes/origin/main.lock" "$gd/refs/batch/main-full.lock"
      "$gd/refs/batch/main-full-sync.lock" "$gd/shallow.lock" "$gd/packed-refs.lock")
for l in "${held[@]}"; do : > "$l"; done
stale=("$sd/refs/batch/main-full.lock" "$sd/refs/batch/main-full-sync.lock" "$sd/packed-refs.lock" "$sd/shallow.lock" "$sd/config.lock")
for l in "${stale[@]}"; do : > "$l"; done
echo 1111111111111111111111111111111111111111 > "$sd/refs/batch/main-full-sync"   # (a ref of its own whose commit is gone)
Eh=$(jq -r .commit "$MOCK_SITE/main.json")
echo "theorem lk : True" > "$fx/seed/statements/lk.lean"; commit 2026-11-15T00:00:00Z lk
lk=$(git --git-dir="$fx/origin.git" rev-parse main)
runm
grep -q "main index: ${lk:0:12} (from ${Eh:0:12}, 1 call(s))" "$fx/err" && [[ $(jq -r .commit "$MOCK_SITE/main.json") == "$lk" ]] ||
  fail "--main-sync with the checkout's locks held, and stale ones in its own git dir: $(grep -v '^$' "$fx/err" | tail -3)"
for l in "${held[@]}"; do [[ -e $l ]] || fail "--main-sync removed a lock it did not take: $l"; done
for l in "${stale[@]}"; do [[ ! -e $l ]] || fail "a stale lock left in its own git dir: $l"; done
[[ $(GIT_NO_LAZY_FETCH=1 git -C "$sd" rev-parse -q --verify refs/batch/main-full-sync) != 1111111111111111111111111111111111111111 ]] || fail "a ref to a missing commit kept"
rm -f "${held[@]}"
[[ $(git -C "$fx/ws/.git/oma-main-sync" config --get fetch.writeCommitGraph) == false && $(git -C "$fx/ws/.git/oma-main-sync" config --get gc.auto) == 0 ]] ||
  fail "its own git dir: $(git -C "$sd" config -l | tr '\n' ' ')"
# ... and real concurrent fetches: --main-sync six times in a row in the background while a claim fetches main into
# refs/batch/main (its commit graph written) twenty times, and claim runs (their delta syncs), new commits arriving
# meanwhile: every fetch and every run succeeds
( for i in 1 2 3 4 5 6; do
    WS="$fx/ws" BC="$fx/bcbg" bash "$fx/repo/tools/site_batch.sh" --main-sync > /dev/null 2>> "$fx/bg.err" || echo "run $i: rc $?" >> "$fx/bg.err"
  done ) & bg=$!
cf=0
for i in $(seq 1 20); do
  echo "theorem cc$i : True" > "$fx/seed/statements/cc$i.lean"; commit "2026-11-16T00:$(printf %02d "$i"):00Z" "cc$i" 2> /dev/null
  git -C "$fx/ws" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" 2>> "$fx/fg.err" || { cf=$((cf + 1)); echo "claim fetch $i failed" >> "$fx/fg.err"; }
  if (( i % 5 == 0 )); then run; [[ $RC == 0 ]] && grep -q "the site's queue is empty" "$fx/err" || { cf=$((cf + 1)); echo "claim run $i: $(tail -3 "$fx/err")" >> "$fx/fg.err"; }; fi
done
wait "$bg"
(( cf == 0 )) || fail "a claim's fetch failed while --main-sync ran: $(cat "$fx/fg.err")"
! grep -qE "rc [0-9]|cannot fetch main|could not be set up|lock" "$fx/bg.err" || fail "--main-sync failed beside a claim's fetches: $(grep -E 'rc |cannot|lock' "$fx/bg.err" | head -3)"
[[ $(grep -c "main index: " "$fx/bg.err") -ge 6 ]] || fail "the background syncs: $(tail -3 "$fx/bg.err")"
[[ -z $(find "$gd" "$sd" -name '*.lock' 2> /dev/null) ]] || fail "a lock left: $(find "$gd" -name '*.lock')"

# 21. a shallow clone: its first-addition index is "partial" and no addedAt is sent from it (a path added, removed
# before where the history begins, and added again would otherwise be sent as added the second time, as if known);
# once the clone is unshallowed, the partial index (of that commit, or as a base for a newer one) is never reused: built
# again from the whole history
git init -q --bare -b main "$fx/o2.git"; git -C "$fx/o2.git" config uploadpack.allowFilter true; git -C "$fx/o2.git" config uploadpack.allowAnySHA1InWant true
git init -q -b main "$fx/s2"; mkdir -p "$fx/s2/statements"
c2() { git -C "$fx/s2" add -A && GIT_COMMITTER_DATE="$1" GIT_AUTHOR_DATE="$1" git -C "$fx/s2" commit -qm "$2" && git -C "$fx/s2" push -q "file://$fx/o2.git" main 2> /dev/null; }
echo "theorem q : True" > "$fx/s2/statements/q.lean"; c2 2026-09-01T00:00:00Z q-added
echo "theorem k : True" > "$fx/s2/statements/k.lean"; c2 2026-09-02T00:00:00Z k-added
git -C "$fx/s2" rm -q statements/q.lean; c2 2026-09-03T00:00:00Z q-removed
echo 1 > "$fx/s2/x1"; c2 2026-09-04T00:00:00Z x1; echo 2 > "$fx/s2/x2"; c2 2026-09-05T00:00:00Z x2
echo "theorem q : True -- again" > "$fx/s2/statements/q.lean"; c2 2026-09-06T00:00:00Z q-again
echo 3 > "$fx/s2/x3"; c2 2026-09-07T00:00:00Z x3
C2=$(git -C "$fx/s2" rev-parse HEAD)
git clone -q --depth 3 --filter=blob:none --no-checkout "file://$fx/o2.git" "$fx/ws2" 2> /dev/null
[[ $(git -C "$fx/ws2" rev-parse --is-shallow-repository) == true ]] || fail "21: the clone is not shallow"
runm2() { RC=0; WS="$fx/ws2" BC="$fx/bc4" bash "$fx/repo/tools/site_batch.sh" --main-sync > "$fx/out" 2> "$fx/err" || RC=$?; }
echo '{}' > "$MOCK_SITE/main.json"; runm2
grep -q "(full load" "$fx/err" && [[ $(f statements/q.lean blob) != null ]] || fail "21: no full load of the shallow clone: $(grep 'main index' "$fx/err")"
[[ $(f statements/q.lean addedAt) == null ]] || fail "a shallow clone's addedAt sent as known: q $(f statements/q.lean addedAt) (first added 2026-09-01)"
head -n 1 "$fx/ws2/.git/oma-main-sync/oma-added/$C2" | grep -q '^#oma-added partial [0-9a-f]\{40\}$' || fail "the shallow clone's index not marked partial: $(head -n 1 "$fx/ws2/.git/oma-main-sync/oma-added/$C2")"
git -C "$fx/ws2" fetch -q --unshallow origin 2> /dev/null
[[ $(git -C "$fx/ws2" rev-parse --is-shallow-repository) == false ]] || fail "21: not unshallowed"
echo '{}' > "$MOCK_SITE/main.json"; runm2
[[ $(f statements/q.lean addedAt) == 2026-09-01T00:00:00Z && $(f statements/k.lean addedAt) == 2026-09-02T00:00:00Z ]] ||
  fail "after unshallowing, the partial index reused: q $(f statements/q.lean addedAt) k $(f statements/k.lean addedAt)"
head -n 1 "$fx/ws2/.git/oma-main-sync/oma-added/$C2" | grep -qx '#oma-added complete' || fail "the index not built again, complete"
# (a newer main: extended from the complete index; a partial one of an older commit is never its base)
printf '#oma-added partial %040d\nstatements/q.lean\t%s\t1788000000\n' 0 "$C2" > "$fx/ws2/.git/oma-main-sync/oma-added/$C2"
touch -d '+1 minute' "$fx/ws2/.git/oma-main-sync/oma-added/$C2"
echo "theorem r : True" > "$fx/s2/statements/r.lean"; c2 2026-09-08T00:00:00Z r-added
echo '{}' > "$MOCK_SITE/main.json"; runm2
[[ $(f statements/q.lean addedAt) == 2026-09-01T00:00:00Z && $(f statements/r.lean addedAt) == 2026-09-08T00:00:00Z ]] ||
  fail "a partial index used as a base after unshallowing: q $(f statements/q.lean addedAt) r $(f statements/r.lean addedAt)"
# (the claim's own index, in the checkout's git dir, is marked the same way)
WS="$fx/ws2" BC="$fx/bc5" G=(git -C "$fx/ws2") bash -c 'G=(git -C "$WS"); source /dev/stdin <<< "$(sed -n "/^grp_stop() {/,/^}/p; /^run_grp() {/,/^}/p; /^added_index() {/,/^}/p" "$0")"; mkdir -p "$BC"; added_index "$1"' \
  "$fx/repo/tools/site_batch.sh" "$C2" > "$fx/out" 2> "$fx/err" && head -n 1 "$(cat "$fx/out")" | grep -qx '#oma-added complete' || fail "the claim's index: $(cat "$fx/out" "$fx/err")"

# 22. a fetch that outlives its time leaves nothing running: every blob fetch of main_sync.py, and every bounded git
# call of the sync (run_grp), runs in a process group of its own, stopped whole (TERM, then KILL) at its time; a fake
# fetch that stalls and starts a child that ignores TERM (as a git-remote-https helper left behind would run on): no
# process of it survives, within the bound; main_sync.py stopped (TERM) during such a fetch stops it too
realgit=$(command -v git); mkdir -p "$fx/fakebin"
cat > "$fx/fakebin/git" <<EOF2
#!/bin/bash
for a in "\$@"; do
  if [[ \$a == fetch ]]; then
    ( trap '' TERM; exec -a oma-stalled-helper-$PORT sleep 300 ) &
    trap '' TERM; exec -a oma-stalled-fetch-$PORT sleep 300
  fi
done
exec "$realgit" "\$@"
EOF2
chmod +x "$fx/fakebin/git"
alive() { pgrep -f "oma-stalled-(helper|fetch)-$PORT" > /dev/null; }
git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws3" 2> /dev/null
c3=$(git -C "$fx/ws3" rev-parse origin/main)
t0=$(date +%s)
n=$(PATH="$fx/fakebin:$PATH" MAIN_SYNC_DEADLINE=$(( t0 + 6 )) python3 -I "$here/tools/main_sync.py" "$fx/ws3" "$c3" - "$fx/ch22" sync-stalled-22 "$(now_iso)" 2> "$fx/err")
dt=$(( $(date +%s) - t0 ))
sleep 0.3
[[ $n =~ ^[1-9] ]] && (( dt <= 9 )) || fail "22: main_sync.py with a stalled fetch: $n in $dt s: $(cat "$fx/err")"
jq -e '[.added[] | select(.path | startswith("proofs/")) | .normLen] | all(. == null)' "$fx/ch22/0001.json" > /dev/null || fail "22: a length read with no blob fetched"
! alive || { fail "22: a stalled fetch (or its child) outlived main_sync.py's timeout: $(pgrep -af "oma-stalled-.*-$PORT")"; pkill -KILL -f "oma-stalled-.*-$PORT"; }
# (main_sync.py stopped by TERM while it waits on the fetch: the fetch's group stopped with it)
PATH="$fx/fakebin:$PATH" python3 -I "$here/tools/main_sync.py" "$fx/ws3" "$c3" - "$fx/ch22b" sync-stalled-22b "$(now_iso)" > /dev/null 2>&1 & py=$!
for i in $(seq 1 50); do alive && break; sleep 0.1; done
alive || fail "22: the fake fetch did not start"
sleep 0.3; kill -TERM "$py"; t0=$(date +%s); wait "$py"; dt=$(( $(date +%s) - t0 )); sleep 0.3
(( dt <= 3 )) && ! alive || { fail "22: main_sync.py stopped (TERM) left its fetch running ($dt s): $(pgrep -af "oma-stalled-.*-$PORT")"; pkill -KILL -f "oma-stalled-.*-$PORT"; }
# (run_grp, the shell's bounded git calls: mgit, ms_t, ai_t, the initial and repeated fetches, main_sync.py itself)
WS="$fx/ws3" bash -c 'source /dev/stdin <<< "$(sed -n "/^grp_stop() {/,/^}/p; /^run_grp() {/,/^}/p" "$0")"; t0=$EPOCHSECONDS
  run_grp 2 1 "$1/git" -C "$WS" fetch origin; echo "rc $? took $(( EPOCHSECONDS - t0 ))"' "$fx/repo/tools/site_batch.sh" "$fx/fakebin" > "$fx/out" 2> "$fx/err"
sleep 0.3
grep -qE '^rc 124 took [2-4]$' "$fx/out" && ! alive || { fail "22: run_grp: $(cat "$fx/out" "$fx/err") $(pgrep -af "oma-stalled-.*-$PORT")"; pkill -KILL -f "oma-stalled-.*-$PORT"; }
# (and a sync stopped by ms_bounded at its budget while main_sync.py's fetch stalls: nothing of it left)
echo '{}' > "$MOCK_SITE/main.json"
PATH="$fx/fakebin:$PATH" WS="$fx/ws3" BC="$fx/bc7" ROOT="$fx/repo" SITE_MAIN_SYNC_FULL_MIN=0 bash -c '
  source /dev/stdin <<< "$(sed -n "/^log() /p; /^grp_stop() {/,/^}/p; /^run_grp() {/,/^}/p; /^token() {/,/^}/p; /^SYNC_FETCH=/p; /^added_index() {/,/^}/p; /^MS_DIR=/,/^main_sync_run()/p; /^kill_bounded() {/,/^}/p; /^ms_bounded() {/,/^}/p" "$0")"
  G=(git -C "$WS"); SITE=$OMA_SITE; mkdir -p "$BC"; MAIN_OBSERVED=$(date +%s); MAIN_REF=refs/remotes/origin/main
  t0=$(date +%s); ms_bounded full 30; echo "took $(( $(date +%s) - t0 ))" >&2' "$fx/repo/tools/site_batch.sh" 2> "$fx/err"
sleep 0.3
dt=$(sed -n 's/^took //p' "$fx/err")
[[ $dt =~ ^[0-9]+$ ]] && (( dt <= 31 )) && ! alive || { fail "22: ms_bounded with a stalled blob fetch: $dt s, $(pgrep -af "oma-stalled-.*-$PORT"): $(grep 'main index' "$fx/err")"; pkill -KILL -f "oma-stalled-.*-$PORT"; }

# 22b. a fetch whose leader ends on TERM while its helper ignores TERM (git gone, its git-remote-https living on), in
# --main-sync's own fetch again (ms_refetch, mgit), with its lock (fd 9) held by the caller: at mgit's own time, and at
# ms_bounded's deadline (the call's own time made longer than the budget): no process of it survives, none was given fd
# 9, and once the caller is gone the lock is free (flock -n)
mkdir -p "$fx/fakebin2"
cat > "$fx/fakebin2/git" <<EOF2
#!/bin/bash
for a in "\$@"; do
  if [[ \$a == fetch ]]; then
    ( trap '' TERM; exec -a oma-stalled-helper-$PORT sleep 300 ) &
    exec -a oma-stalled-fetch-$PORT sleep 300
  fi
done
exec "$realgit" "\$@"
EOF2
chmod +x "$fx/fakebin2/git"
for how in own deadline; do
  record 2222222222222222222222222222222222222222   # (not in the clone, recent: --main-sync fetches main again)
  rm -f "$fx/lock22"
  PATH="$fx/fakebin2:$PATH" WS="$fx/ws3" BC="$fx/bc8" ROOT="$fx/repo" HOW=$how bash -c '
    source /dev/stdin <<< "$(sed -n "/^log() /p; /^grp_stop() {/,/^}/p; /^run_grp() {/,/^}/p; /^token() {/,/^}/p; /^SYNC_FETCH=/p; /^added_index() {/,/^}/p; /^MS_DIR=/,/^main_sync_run()/p; /^kill_bounded() {/,/^}/p; /^ms_bounded() {/,/^}/p" "$0")"
    exec 9> "$1"; flock -n 9 || { echo "no lock" >&2; exit 3; }
    G=(git -C "$WS"); SITE=$OMA_SITE; mkdir -p "$BC"; MAIN_OBSERVED=$(date +%s); MAIN_REF=refs/remotes/origin/main
    [[ $HOW == own ]] || ms_secs() { echo 300; }   # (a call whose own time is past the budget: only ms_bounded stops it)
    t0=$(date +%s); ms_bounded full 20; echo "took $(( $(date +%s) - t0 ))" >&2' "$fx/repo/tools/site_batch.sh" "$fx/lock22" 2> "$fx/err"
  dt=$(sed -n 's/^took //p' "$fx/err")
  sleep 0.3
  [[ $dt =~ ^[0-9]+$ ]] && (( dt <= 21 )) && ! alive && flock -n "$fx/lock22" true ||
    { fail "22b ($how): $dt s, left: $(pgrep -af "oma-stalled-.*-$PORT"), lock: $(flock -n "$fx/lock22" true && echo free || echo held): $(grep 'main index' "$fx/err")"; pkill -KILL -f "oma-stalled-.*-$PORT"; }
  if [[ $how == own ]]; then ! grep -q "ran out of its" "$fx/err" && grep -q "relate could not be read" "$fx/err"
  else grep -q "ran out of its 20 s: stopped" "$fx/err"; fi || fail "22b ($how): stopped where it should not be, or not stopped: $(grep 'main index' "$fx/err")"
done
# (run_grp itself (its subshell) stopped by TERM while its command runs: its group stopped before it exits, the helper too)
WS="$fx/ws3" bash -c 'source /dev/stdin <<< "$(sed -n "/^grp_stop() {/,/^}/p; /^run_grp() {/,/^}/p" "$0")"
  run_grp 300 2 "$1/git" -C "$WS" fetch origin & r=$!; sleep 1; kill -TERM $(pgrep -P "$r"); wait "$r"; echo "rc $?"' "$fx/repo/tools/site_batch.sh" "$fx/fakebin2" > "$fx/out" 2> "$fx/err"
sleep 0.3
grep -qx 'rc 143' "$fx/out" && ! alive || { fail "22b: run_grp stopped by TERM left its group: $(cat "$fx/out" "$fx/err") $(pgrep -af "oma-stalled-.*-$PORT")"; pkill -KILL -f "oma-stalled-.*-$PORT"; }

# 23. the purge after a long sync (a full load takes ~10 minutes; the site offers candidates only from an index
# observed within 5): --main-sync fetches main again, in a later second, and syncs once more as a claim run would, ONE
# call at most (a confirmation, or a one-chunk delta: never left pending), before the purge (SITE_PURGE_REOBSERVE=0:
# any sync counts as long); a short sync (the default 120 s): no second observation; a larger delta: nothing sent
mn=$(git --git-dir="$fx/origin.git" rev-parse main)
pact() { jq -r 'select(.method == "POST") | .action' "$MOCK_SITE/requests.log" | grep -nE '^(main_sync|purge_candidates)$' | tail -n "$1" | cut -d: -f2 | paste -sd,; }
record "$mn"
n=$(calls); runm
[[ $(calls) == $((n + 1)) ]] || fail "23: a short --main-sync observed main again: $(( $(calls) - n )) calls: $(grep 'main index' "$fx/err")"
# (a) main unchanged: a confirmation, observed later, sent before the purge's first offer
record "$mn"
n=$(calls); SITE_PURGE_REOBSERVE=0 runm
o1=$(tail -n 2 "$MOCK_SITE/main_sync.log" | head -n 1 | jq -r .observedAt); o2=$(tail -n 1 "$MOCK_SITE/main_sync.log" | jq -r .observedAt)
[[ $(calls) == $((n + 2)) ]] && tail -n 2 "$MOCK_SITE/main_sync.log" | jq -se --arg c "$mn" 'all(.base == $c and .commit == $c and .reset == false)' > /dev/null &&
  [[ $o2 > $o1 ]] && [[ $(jq -r .observedAt "$MOCK_SITE/main.json") == "$o2" ]] && [[ $(pact 3) == main_sync,main_sync,purge_candidates ]] ||
  fail "23a: no confirmation observed later before the purge: $(( $(calls) - n )) calls, $o1 / $o2, order $(pact 3): $(grep 'main index' "$fx/err")"
# (b) main moved during the first sync (pushed just before the second fetch of main): a one-chunk delta to it
mkdir -p "$fx/fakebin23"
cat > "$fx/fakebin23/git" <<EOF2
#!/bin/bash
if [[ " \$* " == *" +refs/heads/main:refs/batch/main-full "* ]]; then
  k=\$(( \$(cat "$fx/fetch23" 2>/dev/null || echo 0) + 1 )); echo \$k > "$fx/fetch23"
  (( k == 2 )) && [[ -x $fx/advance23 ]] && "$fx/advance23" > /dev/null 2>&1
fi
exec "$realgit" "\$@"
EOF2
chmod +x "$fx/fakebin23/git"
printf '#!/bin/bash\nfor i in "$@"; do echo "theorem r$i : True" > "%s/seed/statements/r23$i.lean"; done\ncd "%s/seed" && "%s" add -A && GIT_COMMITTER_DATE=2026-11-20T00:00:00Z GIT_AUTHOR_DATE=2026-11-20T00:00:00Z "%s" commit -qm r23 && "%s" push -q "file://%s/origin.git" main\n' \
  "$fx" "$fx" "$realgit" "$realgit" "$realgit" "$fx" > "$fx/advance23.sh"
printf '#!/bin/bash\nexec bash "%s/advance23.sh" a\n' "$fx" > "$fx/advance23"; chmod +x "$fx/advance23"
record "$mn"; rm -f "$fx/fetch23"
n=$(calls); PATH="$fx/fakebin23:$PATH" SITE_PURGE_REOBSERVE=0 runm
mn2=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $mn2 != "$mn" && $(calls) == $((n + 2)) ]] && tail -n 1 "$MOCK_SITE/main_sync.log" | jq -e --arg b "$mn" --arg c "$mn2" '.base == $b and .commit == $c and .reset == false and .more == false' > /dev/null &&
  [[ $(jq -r .commit "$MOCK_SITE/main.json") == "$mn2" && $(jq -r '.pending // ""' "$MOCK_SITE/main.json") == "" ]] ||
  fail "23b: main moved during the sync: no one-chunk delta to it before the purge: $(( $(calls) - n )) calls: $(grep 'main index' "$fx/err")"
# (c) main moved by more than one chunk: nothing sent, nothing left pending, the index as the first sync left it
printf '#!/bin/bash\nexec bash "%s/advance23.sh" b c d\n' "$fx" > "$fx/advance23"
record "$mn2"; rm -f "$fx/fetch23"
n=$(calls); PATH="$fx/fakebin23:$PATH" MAIN_SYNC_CHUNK=1 SITE_PURGE_REOBSERVE=0 runm
[[ $(calls) == $((n + 1)) && $(jq -r .commit "$MOCK_SITE/main.json") == "$mn2" && $(jq -r '.pending // ""' "$MOCK_SITE/main.json") == "" ]] &&
  grep -q "a delta of [2-9] calls: left to the next --main-sync run" "$fx/err" ||
  fail "23c: a multi-chunk delta before the purge: $(( $(calls) - n )) calls, $(jq -c '{commit, pending}' "$MOCK_SITE/main.json"): $(grep 'main index' "$fx/err")"
rm -f "$fx/advance23"
# (d) SITE_PURGE=0: no second observation
record "$(git --git-dir="$fx/origin.git" rev-parse main)"
n=$(calls); SITE_PURGE_REOBSERVE=0 SITE_PURGE=0 runm
[[ $(calls) == $((n + 1)) ]] || fail "23d: SITE_PURGE=0 still observed main again for the purge"
# (e) too little time before SITE_DEADLINE: no second observation
n=$(calls); SITE_PURGE_REOBSERVE=0 SITE_DEADLINE=$(( $(date +%s) + 25 )) runm
[[ $(calls) == $((n + 1)) ]] && grep -q "no time to observe main again before the purge" "$fx/err" || fail "23e: a second observation with no time for it: $(grep 'main index' "$fx/err")"

# 14. SITE_MAIN_SYNC=0: nothing sent
record "$main1" 2026-01-01T00:00:00Z
n=$(calls); SITE_MAIN_SYNC=0 run; SITE_MAIN_SYNC=0 runm
[[ $(calls) == "$n" ]] || fail "SITE_MAIN_SYNC=0 still synced"

(( FAILS == 0 )) && echo "test_main_sync: all passed" || { echo "test_main_sync: $FAILS failed"; exit 1; }
