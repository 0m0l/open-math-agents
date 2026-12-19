#!/usr/bin/env bash
# tools/batch_lib.sh shared_open_batches: one job lists the open batches for all (list_open_batches, stubbed here) and
# shares the list as a tag; the others take it with git and bring it up to date (the batches updated since: gh search,
# stubbed). Against local bare repositories as GitHub (the jobs' checkouts partial clones, as batch-pr.yml's). Checks:
# the first job lists and publishes; another job takes the fresh list, adding a batch reopened since (and does not use
# it when that search fails); a listing under way (a lock younger than the lease, also from the previous slot): a stale
# list taken, or the new list awaited, or listed here when none comes; a freed lock or an expired one: taken over; a list
# failing its checks: the next older one; a list dated ahead: ignored; a clock off GitHub's: not published;
# a refused lock, BATCH_LIST_SHARE=0: listed here; tags unreadable (each read's tries, within the wait; also the read
# after a lock push failed): 1 and a warning, never listed here; pruning keeps the newest list; a failed listing returns 1.
# Run: bash tests/test_open_share.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REPO=o/r BATCH_LIST_SHARE_POLL=1 BATCH_LIST_GAP=0 GIT_TERMINAL_PROMPT=0 GIT_CONFIG_GLOBAL=/dev/null
unset GH_TOKEN BATCH_LIST_SHARE
export BATCH_LIST_SHARE_WAIT=8 BATCH_LIST_SHARE_SYNC_RETRY=0 BATCH_LIST_SHARE_LS_BACKOFF=0   # (a case that waits by mistake fails, not hangs)
# gh: the search of updated batches, from $T/updated.json (the --jq filter applied), counted; $T/ghfail: it fails
mkdir -p "$T/bin"; cat > "$T/bin/gh" <<SH
#!/usr/bin/env bash
echo x >> "$T/ghcalls"; [[ -f $T/ghfail ]] && exit 1
[[ -f $T/ghfailonce ]] && { rm -f "$T/ghfailonce"; exit 1; }
jq -r "\${!#}" "$T/updated.json"
SH
chmod +x "$T/bin/gh"
# git: its ls-remote calls counted ($T/lscount); those whose number is a line of $T/lsfail fail
cat > "$T/bin/git" <<SH
#!/usr/bin/env bash
case " \$* " in *" ls-remote "*)
  n=\$(( \$(cat "$T/lscount" 2>/dev/null || echo 0) + 1 )); echo \$n > "$T/lscount"
  [[ -f $T/lsfail ]] && grep -qx "\$n" "$T/lsfail" && { echo "fatal: unreadable (test)" >&2; exit 128; } ;;
esac
exec $(command -v git) "\$@"
SH
chmod +x "$T/bin/git"; export PATH="$T/bin:$PATH"
lsfail() { echo 0 > "$T/lscount"; printf '%s\n' "$@" > "$T/lsfail"; }   # the reads (from 1, from now) that fail
echo '{"total_count": 0, "incomplete_results": false, "items": []}' > "$T/updated.json"
source "$here/tools/batch_lib.sh"
git init -q --bare "$T/origin.git"; git -C "$T/origin.git" config uploadpack.allowFilter true
git -C "$T/origin.git" config uploadpack.allowAnySHA1InWant true
s0=$(git init -q "$T/seed" && git -C "$T/seed" -c user.name=t -c user.email=t@t commit -q --allow-empty -m seed && git -C "$T/seed" push -q "$T/origin.git" HEAD:refs/heads/main)
mkws() { git clone -q --filter=blob:none --no-checkout "file://$T/origin.git" "$1" 2>/dev/null || { git init -q "$1"; git -C "$1" remote add origin "file://$T/origin.git"; }; }
mkws "$T/ws1"; mkws "$T/ws2"; mkws "$T/ws3"
printf '101 alice 2026-12-01T00:00:00Z\n205 bob 2026-12-02T00:00:00Z\n' > "$T/fixture"
printf '101\tproofs/a.lean\n205\tproofs/b.lean\n' > "$T/fixture.paths"
echo 0 > "$T/calls"
list_open_batches() {
  echo $(( $(cat "$T/calls") + 1 )) > "$T/calls"
  [[ -f $T/listfail ]] && { : > "$1"; : > "$1.paths"; return 1; }
  cp "$T/fixture" "$1" && cp "$T/fixture.paths" "$1.paths"
}
_sob_clock_ok() { [[ ! -f $T/clockbad ]]; }
calls() { cat "$T/calls"; }
ghcalls() { [[ -f $T/ghcalls ]] && wc -l < "$T/ghcalls" || echo 0; }
tags() { git -C "$T/origin.git" for-each-ref --format='%(refname)' 'refs/tags/oma-open-batches/'; }
put_list() {  # $1 at, $2 meta (optional, else right), $3 queue file (optional): a list published as another job would
  local ws=$T/ws3 q p m tr c qf=${3:-$T/fixture}
  q=$(git -C "$ws" hash-object -w "$qf"); p=$(git -C "$ws" hash-object -w "$T/fixture.paths")
  m=$(printf '%s\n' "${2:-at $1 count $(wc -l < "$qf")}" | git -C "$ws" hash-object -w --stdin)
  tr=$(printf '100644 blob %s\tmeta\n100644 blob %s\tpaths\n100644 blob %s\tqueue\n' "$m" "$p" "$q" | git -C "$ws" mktree)
  c=$(git -C "$ws" -c user.name=t -c user.email=t@t commit-tree "$tr" -m "open batches listed at $1: $(wc -l < "$qf")")
  git -C "$ws" push -q origin "$c:refs/tags/oma-open-batches/list/$1"
}
put_lock() {  # $1 slot, $2 when taken (default: now)
  local ws=$T/ws3 e c d=${2:-$(date +%s)}
  e=$(git -C "$ws" hash-object -t tree -w /dev/null)
  c=$(GIT_COMMITTER_DATE="@$d +0000" git -C "$ws" -c user.name=t -c user.email=t@t commit-tree "$e" -m "lock $RANDOM")
  git -C "$ws" push -q origin "$c:refs/tags/oma-open-batches/lock/$1"
}
clear_tags() { for r in $(tags); do git -C "$T/origin.git" update-ref -d "$r"; done; }
S=600; now() { date +%s; }
busy() { put_lock "$(( $(now) / S ))"; }   # a listing under way (this slot's lock, taken now)

# 1. no list yet: this job takes the lock, lists, publishes
WS=$T/ws1; t0=$(now)
shared_open_batches "$T/o1" 2> "$T/log1" || fail "1: returned 1"
[[ $(calls) == 1 ]] || fail "1: listed $(calls) times, want 1"
cmp -s "$T/o1" "$T/fixture" && cmp -s "$T/o1.paths" "$T/fixture.paths" || fail "1: list differs"
(( OPEN_LIST_AT >= t0 && OPEN_LIST_AT <= $(now) )) || fail "1: OPEN_LIST_AT $OPEN_LIST_AT"
tags | grep -qx "refs/tags/oma-open-batches/list/$OPEN_LIST_AT" || fail "1: no list tag: $(tags | tr '\n' ' ')"
tags | grep -q "/lock/" || fail "1: no lock tag"
grep -q "listed and shared" "$T/log1" || fail "1: log: $(cat "$T/log1")"
[[ $(ghcalls) == 0 ]] || fail "1: its own list brought up to date"
first=$OPEN_LIST_AT

# 2. another job (a partial clone made before the list): the fresh list taken, and #300, reopened since, added
jq -n '{total_count: 2, incomplete_results: false, items: [
  {number: 300, title: "[batch] 1 files from @carol", user: {login: "carol"}, created_at: "2026-11-30T00:00:00Z", updated_at: "2026-12-07T00:00:00Z",
   body: "| File | P |\n|---|---|\n| `proofs/c.lean` | p |"},
  {number: 205, title: "[batch] x", user: {login: "bob"}, created_at: "2026-12-02T00:00:00Z", updated_at: "2026-12-07T00:00:01Z",
   body: "| File | P |\n|---|---|\n| `proofs/b.lean` | p |\n| `proofs/b2.lean` | p |"}]}' > "$T/updated.json"
WS=$T/ws2
shared_open_batches "$T/o2" 2> "$T/log2" || fail "2: returned 1: $(cat "$T/log2")"
[[ $(calls) == 1 ]] || fail "2: listed again"
[[ $(cat "$T/o2") == $'300 carol 2026-11-30T00:00:00Z\n101 alice 2026-12-01T00:00:00Z\n205 bob 2026-12-02T00:00:00Z' ]] || fail "2: list: $(cat "$T/o2")"
[[ $(sort "$T/o2.paths") == $'101\tproofs/a.lean\n205\tproofs/b.lean\n205\tproofs/b2.lean\n300\tproofs/c.lean' ]] ||
  fail "2: files (#300 added, #205's edited description): $(cat "$T/o2.paths")"
[[ $OPEN_LIST_AT == "$first" ]] || fail "2: OPEN_LIST_AT $OPEN_LIST_AT, want $first"
[[ $(ghcalls) == 1 ]] || fail "2: $(ghcalls) searches, want 1"
grep -q "#300 updated since the shared list: added" "$T/log2" || fail "2: log: $(cat "$T/log2")"
git -C "$T/ws2" for-each-ref 'refs/oma/' | grep -q . && fail "2: a local ref left behind"
echo '{"total_count": 0, "incomplete_results": false, "items": []}' > "$T/updated.json"
# 2a. that search failing once: tried again
touch "$T/ghfailonce"; g0=$(ghcalls); shared_open_batches "$T/o2a" 2> "$T/log2a" || fail "2a: returned 1: $(cat "$T/log2a")"
[[ $(( $(ghcalls) - g0 )) == 2 ]] || fail "2a: $(( $(ghcalls) - g0 )) searches, want 2"
# 2b. that search failing, the list under BATCH_LIST_SHARE_SECONDS old: used as it is
touch "$T/ghfail"; shared_open_batches "$T/o2b" 2> "$T/log2b" || fail "2b: returned 1: $(cat "$T/log2b")"
cmp -s "$T/o2b" "$T/fixture" || fail "2b: list differs"; grep -q "used as it is" "$T/log2b" || fail "2b: log: $(cat "$T/log2b")"
# 2c. that search failing, the list older (taken meanwhile, a listing under way): not used (1, empty)
clear_tags; put_list "$(( $(now) - 1800 ))"; busy
shared_open_batches "$T/o2c" 2> "$T/log2c" && fail "2c: returned 0"
[[ -s $T/o2c ]] && fail "2c: list left"; [[ $(calls) == 1 ]] || fail "2c: listed"; rm -f "$T/ghfail"; clear_tags

# 3. the list stale, a listing under way: the stale list taken (no listing, no wait)
clear_tags; old=$(( $(now) - 1800 )); put_list "$old"; busy
WS=$T/ws1; s0=$(now); shared_open_batches "$T/o3" 2> "$T/log3" || fail "3: returned 1"
[[ $(calls) == 1 ]] || fail "3: listed"
[[ $OPEN_LIST_AT == "$old" ]] || fail "3: OPEN_LIST_AT $OPEN_LIST_AT, want $old"
(( $(now) - s0 < 10 )) || fail "3: waited"
grep -q "meanwhile" "$T/log3" || fail "3: log: $(cat "$T/log3")"
# 3b. the slot's edge: the previous slot's lock taken 30 s ago, no list since: under way, no new lock taken
clear_tags; put_list "$old"; L=$(( $(now) / S - 1 )); put_lock "$L" "$(( (L + 1) * S - 30 ))"
shared_open_batches "$T/o3b" 2> "$T/log3b" || fail "3b: returned 1"
[[ $(calls) == 1 ]] || fail "3b: listed beside a listing under way"
[[ $(tags | grep -c /lock/) == 1 ]] || fail "3b: a second lock taken: $(tags | tr '\n' ' ')"
# 3c. that lock older than the lease (BATCH_LIST_SECONDS + 180), no list since: its job is gone, this one lists
clear_tags; put_list "$old"; L=$(( $(now) / S - 3 )); put_lock "$L" "$(( L * S + 1 ))"
BATCH_LIST_SECONDS=60 shared_open_batches "$T/o3c" 2> "$T/log3c" || fail "3c: returned 1"
[[ $(calls) == 2 ]] || fail "3c: listed $(calls), want 2"
tags | grep -q "/list/$OPEN_LIST_AT\$" || fail "3c: not shared"

# 4. a listing under way, the only list too old (over BATCH_LIST_SHARE_MAX): awaited, then listed here
clear_tags; put_list "$(( $(now) - 7000 ))"; busy; cp "$T/fixture" "$T/o4"; cp "$T/fixture.paths" "$T/o4.paths"
BATCH_LIST_SHARE_WAIT=3 shared_open_batches "$T/o4" 2> "$T/log4" && fail "4: returned 0"
[[ -s $T/o4 || -s $T/o4.paths ]] && fail "4: an earlier list left in place after a failure"
[[ $(calls) == 2 ]] || fail "4: listed beside a listing under way"
grep -q "a listing still under way: not listed here" "$T/log4" || fail "4: log: $(cat "$T/log4")"
# 4a. the lock expired (lease) during the wait, no list: listed here at the end of the wait... by taking the next lock
clear_tags; put_list "$(( $(now) - 7000 ))"; L=$(( ($(now) - 300) / 60 )); put_lock "$L" "$(( L * 60 + 1 ))"
BATCH_LIST_SECONDS=1 BATCH_LIST_SHARE_SECONDS=60 BATCH_LIST_SHARE_WAIT=3 shared_open_batches "$T/o4a" 2> "$T/log4a" || fail "4a: returned 1: $(cat "$T/log4a")"
[[ $(calls) == 3 ]] || fail "4a: the expired lock not taken over: $(cat "$T/log4a")"
echo 3 > "$T/calls"
# 4b. the lister's listing fails (it deletes its lock): a waiting job takes the next lock and lists, without waiting it out
clear_tags; slot=$(( $(now) / S )); put_lock "$slot"
( sleep 2; git -C "$T/origin.git" update-ref -d "refs/tags/oma-open-batches/lock/$slot" ) &
s0=$(now); BATCH_LIST_SHARE_WAIT=60 shared_open_batches "$T/o4b" 2> "$T/log4b" || fail "4b: returned 1"
wait
[[ $(calls) == 4 ]] || fail "4b: listed $(calls), want 4: $(cat "$T/log4b")"
(( $(now) - s0 < 30 )) || fail "4b: waited it out"
tags | grep -q /list/ || fail "4b: not shared"
# 4c. a lister whose listing fails frees its lock
clear_tags; touch "$T/listfail"; shared_open_batches "$T/o4c" 2> /dev/null && fail "4c: returned 0"
tags | grep -q /lock/ && fail "4c: the lock kept after a failed listing"; rm -f "$T/listfail"; echo 4 > "$T/calls"

# 5. a listing under way, no list: the new list, published while this job waits, is taken
clear_tags; busy; at5=$(now)
( sleep 2; put_list "$at5" ) &
BATCH_LIST_SHARE_WAIT=20 shared_open_batches "$T/o5" 2> "$T/log5" || fail "5: returned 1"
wait
[[ $(calls) == 4 ]] || fail "5: listed"
[[ $OPEN_LIST_AT == "$at5" ]] || fail "5: OPEN_LIST_AT $OPEN_LIST_AT, want $at5"

# 6. the fresh list fails its checks (meta count wrong), a listing under way: the next older list taken
clear_tags; old6=$(( $(now) - 900 )); put_list "$old6"; at6=$(now); put_list "$at6" "at $at6 count 9"; busy
WS=$T/ws2; shared_open_batches "$T/o6" 2> "$T/log6" || fail "6: returned 1"
[[ $(calls) == 4 ]] || fail "6: listed"
[[ $OPEN_LIST_AT == "$old6" ]] || fail "6: OPEN_LIST_AT $OPEN_LIST_AT, want $old6"
grep -q "fails its checks" "$T/log6" || fail "6: log: $(cat "$T/log6")"
# 6b. a bad line, no other list, no lock: not taken, listed here
clear_tags; printf '101 alice 2026-12-01T00:00:00Z\nnot-a-line\n' > "$T/bad"; put_list "$(now)" "" "$T/bad"
WS=$T/ws1; shared_open_batches "$T/o6b" 2> "$T/log6b" || fail "6b: returned 1"
[[ $(calls) == 5 ]] || fail "6b: a bad line taken"; cmp -s "$T/o6b" "$T/fixture" || fail "6b: list differs"

# 6c. a fresh list with no batch: not taken (listed here)
clear_tags; : > "$T/empty"; put_list "$(now)" "" "$T/empty"; c0=$(calls)
shared_open_batches "$T/o6c" 2> "$T/log6c" || fail "6c: returned 1"
[[ $(calls) == $(( c0 + 1 )) ]] || fail "6c: an empty list taken"; grep -q "or is empty" "$T/log6c" || fail "6c: log: $(cat "$T/log6c")"
# 6d. a listing that shrank under half of the newest shared list: not used nor shared, the lock freed
clear_tags; seq 101 110 | sed 's/$/ u 2026-12-01T00:00:00Z/' > "$T/ten"; put_list "$(( $(now) - 1500 ))" "" "$T/ten"; c0=$(calls)
shared_open_batches "$T/o6d" > "$T/out6d" 2> "$T/log6d" && fail "6d: returned 0"
[[ $(calls) == $(( c0 + 1 )) ]] || fail "6d: not listed"; [[ -s $T/o6d ]] && fail "6d: the shrunk list used"
[[ $(tags | grep -c /list/) == 1 ]] || fail "6d: the shrunk list shared"; tags | grep -q /lock/ && fail "6d: lock kept"
grep -q "^::warning title=Open batches::" "$T/out6d" || fail "6d: no warning: $(cat "$T/out6d")"
# 6e. a real drop (that list over BATCH_LIST_SHARE_SHRINK_SECONDS old): the smaller listing used and shared
clear_tags; put_list "$(( $(now) - 1900 ))" "" "$T/ten"; c0=$(calls)
shared_open_batches "$T/o6e" 2> "$T/log6e" || fail "6e: returned 1: $(cat "$T/log6e")"
cmp -s "$T/o6e" "$T/fixture" || fail "6e: list differs"; [[ $(tags | grep -c /list/) == 2 ]] || fail "6e: not shared"
# 6f. a listing here (no lock: this clock off) that shrank: not used either
clear_tags; put_list "$(( $(now) - 1500 ))" "" "$T/ten"; touch "$T/clockbad"; BATCH_LIST_SHARE_MAX=600 shared_open_batches "$T/o6f" > /dev/null 2> "$T/log6f" && fail "6f: returned 0"
[[ -s $T/o6f ]] && fail "6f: the shrunk list used"; rm -f "$T/clockbad"
echo 5 > "$T/calls"

# 7. a list dated an hour ahead: ignored (and kept by pruning: never the newest)
clear_tags; put_list "$(( $(now) + 3600 ))"
shared_open_batches "$T/o7" 2> "$T/log7" || fail "7: returned 1"
[[ $(calls) == 6 ]] || fail "7: a list dated ahead taken"
(( OPEN_LIST_AT <= $(now) )) || fail "7: OPEN_LIST_AT $OPEN_LIST_AT"

# 8. this clock off GitHub's: listed, not published
clear_tags; touch "$T/clockbad"; s0=$(now); shared_open_batches "$T/o8" 2> "$T/log8" || fail "8: returned 1"
[[ $(calls) == 7 ]] || fail "8: not listed"; tags | grep -q . && fail "8: a tag written: $(tags)"
(( $(now) - s0 < 5 )) || fail "8: waited"
grep -q "no lock taken" "$T/log8" || fail "8: log: $(cat "$T/log8")"; rm -f "$T/clockbad"

# 9. the tags unreadable (origin gone), after its tries: not listed here (GitHub's search limit), 1, outputs empty
mkws "$T/ws4"; git -C "$T/ws4" remote set-url origin "$T/nowhere.git"; echo stale > "$T/o9"
WS=$T/ws4; shared_open_batches "$T/o9" > /dev/null 2> "$T/log9" && fail "9: returned 0"
[[ $(calls) == 7 ]] || fail "9: listed $(calls), want 7"
[[ ! -s $T/o9 && ! -s $T/o9.paths && -z $OPEN_LIST_AT ]] || fail "9: outputs not empty"
grep -q "could not be read: not listed here" "$T/log9" || fail "9: log: $(cat "$T/log9")"

# 10. the lock cannot be written (a hook refuses every push): no list comes, listed here after the wait
clear_tags; cp -r "$T/origin.git" "$T/ro.git"; printf '#!/bin/sh\nexit 1\n' > "$T/ro.git/hooks/pre-receive"; chmod +x "$T/ro.git/hooks/pre-receive"
mkws "$T/ws5"; git -C "$T/ws5" remote set-url origin "file://$T/ro.git"
WS=$T/ws5; s0=$(now); BATCH_LIST_SHARE_WAIT=60 shared_open_batches "$T/o10" 2> "$T/log10" || fail "10: returned 1"
[[ $(calls) == 8 ]] || fail "10: listed $(calls), want 8"
(( $(now) - s0 < 10 )) || fail "10: waited for a lock that is refused"
grep -q "the lock could not be written" "$T/log10" || fail "10: log: $(cat "$T/log10")"
# 10b. the list refused but the lock taken: the lock freed after listing (the next job does not wait out the lease)
clear_tags; rm -rf "$T/ro2.git"; cp -r "$T/origin.git" "$T/ro2.git"
printf '#!/bin/sh\nwhile read o n r; do case $r in refs/tags/oma-open-batches/list/*) exit 1;; esac; done\nexit 0\n' > "$T/ro2.git/hooks/pre-receive"
chmod +x "$T/ro2.git/hooks/pre-receive"; mkws "$T/ws6"; git -C "$T/ws6" remote set-url origin "file://$T/ro2.git"
WS=$T/ws6; shared_open_batches "$T/o10b" 2> "$T/log10b" || fail "10b: returned 1"
git -C "$T/ro2.git" for-each-ref 'refs/tags/oma-open-batches/' | grep -q . && fail "10b: a lock left: $(git -C "$T/ro2.git" for-each-ref 'refs/tags/')"
echo 9 > "$T/calls"

# 10c. another lock active once this job's is taken (two jobs either side of a slot's edge): _sob_other_lock
clear_tags; WS=$T/ws1; N=$(( $(now) / S )); put_lock "$(( N - 1 ))" "$(( N * S - 5 ))"; put_lock "$N"
_sob_other_lock "$N" "$S" 1080 2>/dev/null || fail "10c: the other (earlier) lock not seen"
_sob_other_lock "$(( N - 1 ))" "$S" 1080 2>/dev/null || fail "10c: the other (later) lock not seen"
put_list "$(( N * S ))"; _sob_other_lock "$(( N - 1 ))" "$S" 1080 2>/dev/null && fail "10c: a lock with its list counted"
clear_tags; put_lock "$(( N - 5 ))" "$(( (N - 5) * S + 1 ))"; put_lock "$N"
_sob_other_lock "$N" "$S" 1080 2>/dev/null && fail "10c: an expired lock counted"
put_lock "$(( N + 1000 ))"; _sob_other_lock "$N" "$S" 1080 2>/dev/null && fail "10c: a lock dated ahead counted"
clear_tags
# 10d. a batch updated twice in the search, its table removed the second time: it holds every receipt (no files)
clear_tags; put_list "$(now)"; echo 9 > "$T/calls"
jq -n '{total_count: 2, incomplete_results: false, items: [
  {number: 205, title: "[batch] x", user: {login: "bob"}, created_at: "2026-12-02T00:00:00Z", updated_at: "2026-12-07T00:00:01Z",
   body: "| File | P |\n|---|---|\n| `proofs/b9.lean` | p |"},
  {number: 205, title: "[batch] x", user: {login: "bob"}, created_at: "2026-12-02T00:00:00Z", updated_at: "2026-12-07T00:00:05Z", body: "none"}]}' > "$T/updated.json"
WS=$T/ws2; shared_open_batches "$T/o10d" 2> "$T/log10d" || fail "10d: returned 1"
[[ $(cat "$T/o10d.paths") == $'101\tproofs/a.lean' ]] || fail "10d: files: $(cat "$T/o10d.paths")"
echo '{"total_count": 0, "incomplete_results": false, "items": []}' > "$T/updated.json"; clear_tags

# 11. BATCH_LIST_SHARE=0: listed, nothing shared
WS=$T/ws1; BATCH_LIST_SHARE=0 shared_open_batches "$T/o11" 2> /dev/null || fail "11: returned 1"
[[ $(calls) == 10 ]] || fail "11: not listed"; tags | grep -q . && fail "11: tags written"

# 12. the lister deletes tags over BATCH_LIST_SHARE_KEEP (3600 s) old, but the newest list
clear_tags; put_list "$(( $(now) - 20000 ))"; put_list "$(( $(now) - 15000 ))"; put_lock "$(( ($(now) - 20000) / S ))" "$(( $(now) - 20000 ))"
shared_open_batches "$T/o12" 2> "$T/log12" || fail "12: returned 1"
[[ $(calls) == 11 ]] || fail "12: not listed"
left=$(tags | sort | tr '\n' ' ')
[[ $(tags | grep -c /list/) == 1 && $(tags | grep -c /lock/) == 1 ]] || fail "12: tags left: $left"
tags | grep -qx "refs/tags/oma-open-batches/list/$OPEN_LIST_AT" || fail "12: the new list deleted: $left"
clear_tags; put_list "$(( $(now) - 20000 ))"; _sob_prune 2>/dev/null
[[ $(tags | grep -c /list/) == 1 ]] || fail "12b: the newest list deleted"

# 12c. the old tags cannot be deleted (a hook refuses deletes): a warning, the listing still used and shared
clear_tags; rm -rf "$T/nd.git"; cp -r "$T/origin.git" "$T/nd.git"
printf '#!/bin/sh\nwhile read o n r; do [ "$n" = 0000000000000000000000000000000000000000 ] && exit 1; done\nexit 0\n' > "$T/nd.git/hooks/pre-receive"
chmod +x "$T/nd.git/hooks/pre-receive"; mkws "$T/ws7"; git -C "$T/ws7" remote set-url origin "file://$T/nd.git"
WS=$T/ws7; git -C "$T/ws3" push -q "file://$T/nd.git" "$(git -C "$T/ws3" hash-object -t tree -w /dev/null | xargs -I{} git -C "$T/ws3" -c user.name=t -c user.email=t@t commit-tree {} -m old):refs/tags/oma-open-batches/lock/$(( ($(now) - 20000) / S ))"
c0=$(calls); shared_open_batches "$T/o12c" > "$T/out12c" 2> "$T/log12c" || fail "12c: returned 1"
[[ $(calls) == $(( c0 + 1 )) ]] || fail "12c: not listed"
grep -q "^::warning title=Open batches::1 old shared-list tags" "$T/out12c" || fail "12c: no warning: $(cat "$T/out12c")"
WS=$T/ws1

# 13. the listing fails: 1, and nothing shared
clear_tags; touch "$T/listfail"
shared_open_batches "$T/o13" 2> /dev/null && fail "13: returned 0"
tags | grep -q /list/ && fail "13: a list shared"; rm -f "$T/listfail"

# 14. the first read of the tags fails, the second works: the shared list taken, not listed here
clear_tags; WS=$T/ws2; put_list "$(now)"; c0=$(calls); lsfail 1
shared_open_batches "$T/o14" 2> "$T/log14" || fail "14: returned 1: $(cat "$T/log14")"
[[ $(calls) == "$c0" ]] || fail "14: listed here"; [[ $(cat "$T/lscount") == 2 ]] || fail "14: reads $(cat "$T/lscount"), want 2"
grep -q "the shared list from" "$T/log14" || fail "14: log: $(cat "$T/log14")"

# 15. every read fails (3 tries): 1, a warning, outputs empty, not listed here
clear_tags; c0=$(calls); lsfail 1 2 3 4 5 6 7 8 9; echo stale > "$T/o15"; echo stale > "$T/o15.paths"
shared_open_batches "$T/o15" > "$T/out15" 2> "$T/log15" && fail "15: returned 0"
[[ $(calls) == "$c0" ]] || fail "15: listed here"; [[ $(cat "$T/lscount") == 3 ]] || fail "15: reads $(cat "$T/lscount"), want 3"
[[ ! -s $T/o15 && ! -s $T/o15.paths && -z $OPEN_LIST_AT && $OPEN_LIST_LOCAL == 0 ]] || fail "15: outputs"
grep -q "could not be read: not listed here" "$T/log15" || fail "15: log: $(cat "$T/log15")"
grep -q "^::warning title=Open batches::the shared open-batch list tags could not be read" "$T/out15" || fail "15: no warning"

# 15b. the reads fail within a short wait (a claim's): no try past it
lsfail 1 2 3 4 5 6 7 8 9; s0=$(now)
BATCH_LIST_SHARE_WAIT=6 BATCH_LIST_SHARE_LS_BACKOFF=4 shared_open_batches "$T/o15b" > /dev/null 2> /dev/null && fail "15b: returned 0"
(( $(now) - s0 <= 7 )) || fail "15b: $(( $(now) - s0 )) s for a 6 s wait"; [[ $(calls) == "$c0" ]] || fail "15b: listed here"

# 16. the lock refused, then its read fails (taken by another job or not: unknown): 1, not listed here
clear_tags; WS=$T/ws5; c0=$(calls); lsfail 2
shared_open_batches "$T/o16" > /dev/null 2> "$T/log16" && fail "16: returned 0"
[[ $(calls) == "$c0" ]] || fail "16: listed here: $(cat "$T/log16")"
grep -q "could not be read: not listed here" "$T/log16" || fail "16: log: $(cat "$T/log16")"
rm -f "$T/lsfail"; WS=$T/ws1

if (( FAILS )); then echo "$FAILS failures"; exit 1; fi
echo "ok: shared open-batch list"
