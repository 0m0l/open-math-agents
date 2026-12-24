#!/usr/bin/env bash
# tools/batch_lib.sh build_open_paths with the open batches' heads shared (_open_heads_take, _open_heads_publish,
# BATCH_HEADS_SHARE): a job that lists refs/pull/*/head publishes the heads of its list's batches as a tag; another job
# takes them (no listing of every pull request's head), and fetches by name only the heads of batches new or updated
# since. Against a local bare repository as GitHub, the jobs' checkouts partial clones (as batch-pr.yml's). Checks: the
# first job lists and shares; a second takes the shared heads (no full listing; the same map); a batch updated since
# (<queue>.updated) or new since: its head read again by name, its files as now; a batch with no head: the fetch fails,
# listed as before (no second tag while a young one exists), and one shared as having none ("nohead") taken as such;
# shared heads too old, failing their checks, or too many to read again: listed (and shared again when old);
# BATCH_HEADS_SHARE=0: listed, nothing read or shared; the tags
# shared_open_batches has just read (SOB_REFS) used without another read; the batches updated since a shared list
# written by _sob_reconcile; the pull requests updated since the shared heads read at each map from the REST list
# (not the search index; paged back to the heads' time, the first page read again after several; required: it failing,
# listed here); old heads tags pruned, the newest kept. A blocker whose head came from the tag
# (open_blocker_first): read again by name before it turns a file away (one that has the file still: turned away, as
# before; one force-pushed without it since: not; a later one that has it: that one), at most BATCH_HEADS_RECHECK_MAX
# fetches a map, then one listing; unreadable: "cannot tell" (tried again later). Off by default (BATCH_HEADS_SHARE
# unset or not 1: listed, nothing read or shared, every blocker as the map says).
# Run: bash tests/test_open_heads.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REPO=o/r GIT_TERMINAL_PROMPT=0 GIT_CONFIG_GLOBAL=/dev/null BATCH_MAP_RETRY_SLEEP=0 BATCH_LIST_SHARE_LS_BACKOFF=0
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GH_TOKEN BATCH_HEADS_SHARE BATCH_HEADS_SHARE_SECONDS BATCH_HEADS_SHARE_REREAD BATCH_HEADS_RECHECK_MAX GIT_NO_LAZY_FETCH
export BATCH_HEADS_SHARE=1   # (off by default: on for 1-14, off again in 15)
# git: each ls-remote of every pull request's head counted ($T/full), each read of the tags too ($T/tagls), each
# fetch of pull request heads by name ($T/byname)
mkdir -p "$T/bin"; cat > "$T/bin/git" <<SH
#!/usr/bin/env bash
case " \$* " in
  *" ls-remote "*"refs/pull/*/head"*) echo x >> "$T/full" ;;
  *" ls-remote "*"--tags"*) echo x >> "$T/tagls" ;;
  *" fetch "*"refs/pull/"*) echo x >> "$T/byname" ;;
esac
exec $(command -v git) "\$@"
SH
chmod +x "$T/bin/git"; export PATH="$T/bin:$PATH"
full() { [[ -f $T/full ]] && wc -l < "$T/full" || echo 0; }
tagls() { [[ -f $T/tagls ]] && wc -l < "$T/tagls" || echo 0; }
byname() { [[ -f $T/byname ]] && wc -l < "$T/byname" || echo 0; }
# gh: the search of updated batches (_sob_reconcile) from $T/updated.json; the REST list of pull requests
# (_open_heads_updated: repos/o/r/pulls?...&per_page=<pp>&page=<p>) from $T/pulls.json, newest update first (none updated
# unless a case says so; $T/pulls.swap: the list after the first page served, a pull request updated meanwhile); each
# call's arguments in $T/gh.args; $T/ghfail: every call fails, $T/pullsfail.<p>: page <p> fails
cat > "$T/bin/gh" <<SH
#!/usr/bin/env bash
printf '%s\n' "\$*" >> "$T/gh.args"
[[ ! -e "$T/ghfail" ]] || exit 1
case "\$*" in
  *"/pulls?"*)
    p=\$(sed -E 's/.*[?&]page=([0-9]+).*/\1/' <<< "\$*"); pp=\$(sed -E 's/.*[?&]per_page=([0-9]+).*/\1/' <<< "\$*")
    [[ ! -e "$T/pullsfail.\$p" ]] || exit 1
    jq --argjson p "\$p" --argjson pp "\$pp" '.[(\$p - 1) * \$pp : \$p * \$pp]' "$T/pulls.json" | jq -r "\${!#}" || exit 1
    [[ ! -e "$T/pulls.swap" ]] || mv -f "$T/pulls.swap" "$T/pulls.json" ;;
  *"/git/matching-refs/tags/oma-open-batches/map "*)
    echo x >> "$T/maprefs"; [[ ! -e "$T/mapfail" ]] || exit 1
    git -C "$T/origin.git" for-each-ref --format='%(objectname) %(refname)' 'refs/tags/oma-open-batches/map/' |
      jq -Rn '[inputs | split(" ") | {ref: .[1], object: {sha: .[0]}}]' | jq -r "\${!#}" ;;
  *) jq -r "\${!#}" "$T/updated.json" ;;
esac
SH
chmod +x "$T/bin/gh"
iso() { date -u -d "@$1" +%Y-%m-%dT%H:%M:%SZ; }
pulls_json() {  # "<number>:<epoch>"...: a pull request list, newest update first
  local x; for x in "$@"; do printf '%s %s\n' "${x#*:}" "${x%%:*}"; done | sort -rn |
    while read -r e n; do jq -nc --argjson n "$n" --arg u "$(iso "$e")" '{number: $n, updated_at: $u}'; done | jq -s .
}
noupd() { echo '{"total_count": 0, "incomplete_results": false, "items": []}' > "$T/updated.json"; echo '[]' > "$T/pulls.json"; }
upd205() { jq -n '{total_count: 1, incomplete_results: false, items: [{number: 205, title: "[batch] x", user: {login: "bob"},
  created_at: "2026-12-02T00:00:00Z", updated_at: "2026-12-07T00:00:01Z", body: ""}]}' > "$T/updated.json"; }
noupd
source "$here/tools/batch_lib.sh"
_sob_clock_ok() { [[ ! -f $T/clockbad ]]; }
now() { date +%s; }

# origin: main, and the heads of #101 (proofs/a.lean), #205 (proofs/b.lean), #300 (proofs/c.lean)
git init -q -b main "$T/src"; ( cd "$T/src"; echo a > README; git add -A; git commit -qm base
  for p in 101:a 205:b 300:c; do git checkout -q -b "p${p%%:*}" main; mkdir -p proofs; echo x > "proofs/${p#*:}.lean"
    git add -A; git commit -qm "pr ${p%%:*}"; done; git checkout -q main ) || fail "test repo"
git clone -q --bare "$T/src" "$T/origin.git"
git -C "$T/origin.git" config uploadpack.allowFilter true; git -C "$T/origin.git" config uploadpack.allowAnySHA1InWant true
for n in 101 205 300; do git -C "$T/origin.git" fetch -q "$T/src" "p$n:refs/pull/$n/head"; done
mkws() { git clone -q --filter=blob:none --no-checkout "file://$T/origin.git" "$1" 2>/dev/null; }
tags() { git -C "$T/origin.git" for-each-ref --format='%(refname)' 'refs/tags/oma-open-batches/heads/'; }
clear_tags() { for r in $(tags); do git -C "$T/origin.git" update-ref -d "$r"; done; }
put_heads() {  # $1 at, $2 meta (optional, else right): heads of #101 and #205 shared as another job would
  local ws=$T/ws1 b m tr c nh f=$T/put.heads
  printf '%s\trefs/pull/101/head\n%s\trefs/pull/205/head\n' "$(git -C "$T/origin.git" rev-parse refs/pull/101/head)" \
    "$(git -C "$T/origin.git" rev-parse refs/pull/205/head)" > "$f"
  b=$(git -C "$ws" hash-object -w "$f"); m=$(printf '%s\n' "${2:-heads at $1 count 2 nohead 0}" | git -C "$ws" hash-object -w --stdin)
  nh=$(git -C "$ws" hash-object -w /dev/null)
  tr=$(printf '100644 blob %s\theads\n100644 blob %s\tmeta\n100644 blob %s\tnohead\n' "$b" "$m" "$nh" | git -C "$ws" mktree)
  c=$(git -C "$ws" commit-tree "$tr" -m "heads $1"); git -C "$ws" push -q origin "$c:refs/tags/oma-open-batches/heads/$1"
}
printf '101 alice 2026-12-01T00:00:00Z\n205 bob 2026-12-02T00:00:00Z\n' > "$T/q"
map() {  # $1 ws, $2 out, $3 queue (default $T/q): build_open_paths there (its log in $2.log)
  WS=$1 BATCH_MAP_KEEP=$1.keep build_open_paths "${3:-$T/q}" "$2" 2> "$2.log"
}
files() { cut -f1,2 "$1" | sort | tr '\n' ' '; }
mkws "$T/ws1"; mkws "$T/ws2"; mkws "$T/ws3"

# 1. no shared heads: listed here (one full listing), the map right, the heads shared as heads/<when listed>
t0=$(now); map "$T/ws1" "$T/m1" || fail "1: map failed: $(cat "$T/m1.log")"
[[ $(full) == 1 ]] || fail "1: $(full) full listings, want 1"
[[ $(files "$T/m1") == "proofs/a.lean	101 proofs/b.lean	205 " ]] || fail "1: map: $(files "$T/m1")"
at1=$(tags | sed 's#.*/##'); [[ $(tags | wc -l) == 1 ]] && (( at1 >= t0 && at1 <= $(now) )) || fail "1: heads tag: $(tags | tr '\n' ' ')"
git -C "$T/origin.git" cat-file blob "refs/tags/oma-open-batches/heads/$at1:meta" | grep -qx "heads at $at1 count 2 nohead 0" || fail "1: meta"
grep -q "heads of 2 batches shared" "$T/m1.log" || fail "1: log: $(cat "$T/m1.log")"

# 2. another job: the shared heads taken, no full listing, the same map; the refs it reads by name left in place
map "$T/ws2" "$T/m2" || fail "2: map failed: $(cat "$T/m2.log")"
[[ $(full) == 1 ]] || fail "2: listed again ($(full))"
cmp -s <(sort "$T/m1") <(sort "$T/m2") || fail "2: map differs: $(files "$T/m2")"
grep -q "the heads shared at .*0 read again by name" "$T/m2.log" || fail "2: log: $(cat "$T/m2.log")"
[[ $(tags | wc -l) == 1 ]] || fail "2: shared again"
git -C "$T/ws2" for-each-ref 'refs/oma/' | grep -q . && fail "2: a temporary ref left behind"
[[ -e $T/m2.heads.all.shared || -e $T/m2.heads.all.again ]] && fail "2: temporary files left"

# 3. #205 pushed again (proofs/d.lean added): unseen while not known as updated (not in the pull requests' list as
# updated since: the shared head, at most BATCH_HEADS_SHARE_SECONDS old); with <queue>.updated listing it (the batches
# updated since the list), read again by name; 3b: in the REST list of pull requests updated since the shared heads (no
# <queue>.updated, the search index not caught up): read again
( cd "$T/src"; git checkout -q p205; echo y > proofs/d.lean; git add -A; git commit -qm more; git checkout -q main )
git -C "$T/origin.git" fetch -q "$T/src" "+p205:refs/pull/205/head"
map "$T/ws2" "$T/m3a" || fail "3a: map failed"
[[ $(files "$T/m3a") == "proofs/a.lean	101 proofs/b.lean	205 " ]] || fail "3a: map: $(files "$T/m3a")"
echo 205 > "$T/q.updated"
map "$T/ws2" "$T/m3" || fail "3: map failed: $(cat "$T/m3.log")"
[[ $(full) == 1 ]] || fail "3: listed ($(full))"
[[ $(files "$T/m3") == "proofs/a.lean	101 proofs/b.lean	205 proofs/d.lean	205 " ]] || fail "3: map: $(files "$T/m3")"
grep -q "1 read again by name" "$T/m3.log" || fail "3: log: $(cat "$T/m3.log")"
[[ $(awk -F'\t' '$2 == "refs/pull/205/head" { print $1 }' "$T/m3.heads") == $(git -C "$T/origin.git" rev-parse refs/pull/205/head) ]] ||
  fail "3: #205's head is not the one on origin"
rm -f "$T/q.updated"
# 3b. no <queue>.updated (a list listed here, or one whose reconcile failed), the search index behind (no answer): the
# REST list of pull requests has #205 updated since the shared heads (#101 before them: where the paging stops)
rm -f "$T/gh.args"; noupd; pulls_json "205:$(now)" "101:$(( at1 - 1000 ))" "300:$(( at1 - 2000 ))" > "$T/pulls.json"
map "$T/ws2" "$T/m3b" || fail "3b: map failed: $(cat "$T/m3b.log")"
[[ $(full) == 1 ]] || fail "3b: listed ($(full))"
[[ $(files "$T/m3b") == "proofs/a.lean	101 proofs/b.lean	205 proofs/d.lean	205 " ]] || fail "3b: map: $(files "$T/m3b")"
grep -q "1 read again by name" "$T/m3b.log" || fail "3b: log: $(cat "$T/m3b.log")"
grep -q 'search/issues' "$T/gh.args" && fail "3b: the search used"
[[ $(grep -c 'repos/o/r/pulls?state=all&sort=updated&direction=desc&per_page=100&page=1 ' "$T/gh.args") == 1 ]] ||
  fail "3b: pull request pages: $(cat "$T/gh.args")"
noupd

# 4. a batch new since (#300, not in the shared heads): its head read by name, no full listing
printf '101 alice 2026-12-01T00:00:00Z\n205 bob 2026-12-02T00:00:00Z\n300 carol 2026-12-03T00:00:00Z\n' > "$T/q4"
map "$T/ws3" "$T/m4" "$T/q4" || fail "4: map failed: $(cat "$T/m4.log")"
[[ $(full) == 1 ]] || fail "4: listed ($(full))"
grep -q $'^proofs/c.lean\t300\t' "$T/m4" || fail "4: #300's file not mapped: $(files "$T/m4")"
[[ ! -s $T/m4.nohead && ! -s $T/m4.missing ]] || fail "4: nohead/missing: $(cat "$T/m4.nohead" "$T/m4.missing")"

# 5. a batch with no head on GitHub (#999, as #160638 on 19 Dec): the fetch of its chunk fails, each ref fetched again
# alone, #999's "couldn't find remote ref": nohead (it cannot land), the shared heads still taken, no full listing (was:
# listed here, the one ls-remote that times out when GitHub is slow, every batch then unread and #160638 holding every
# receipt); #101 beside it in the same fetch still read; not shared again (young shared heads seen)
printf '101 alice 2026-12-01T00:00:00Z\n999 dave 2026-12-04T00:00:00Z\n' > "$T/q5"
echo 101 > "$T/q5.updated"
map "$T/ws3" "$T/m5" "$T/q5" || fail "5: map failed: $(cat "$T/m5.log")"
[[ $(full) == 1 ]] || fail "5: $(full) full listings, want 1 (none here)"
grep -qx 999 "$T/m5.nohead" && [[ ! -s $T/m5.missing && $(files "$T/m5") == "proofs/a.lean	101 " ]] ||
  fail "5: nohead $(cat "$T/m5.nohead"), missing $(cat "$T/m5.missing"), map $(files "$T/m5")"
grep -q "open batches map: no head on GitHub (cannot land): #999" "$T/m5.log" && grep -q "2 read again by name" "$T/m5.log" ||
  fail "5: log: $(cat "$T/m5.log")"
grep -q "listed here" "$T/m5.log" && fail "5: listed here: $(cat "$T/m5.log")"
[[ $(tags | wc -l) == 1 ]] || fail "5: shared again beside young heads: $(tags | tr '\n' ' ')"
# (5d) the fetches one by one past BATCH_HEADS_SHARE_FETCH_SECONDS (#101's alone takes 7 s here): listed here, as
# before (fail closed), not #999 fetched past it; each fetch by name negotiated from main as here (--negotiation-tip)
rg=$(sed -n 's/^exec \(.*\) "\$@"$/\1/p' "$T/bin/git")
cat > "$T/bin/git" <<SH
#!/usr/bin/env bash
case " \$* " in
  *" ls-remote "*"refs/pull/*/head"*) echo x >> "$T/full" ;;
  *" ls-remote "*"--tags"*) echo x >> "$T/tagls" ;;
  *" fetch "*"refs/pull/"*) echo x >> "$T/byname"; echo "\$*" >> "$T/byname.args"
    [[ " \$* " == *"refs/pull/101/head:"* && " \$* " != *"refs/pull/999/head:"* ]] && sleep 7 ;;
esac
exec $rg "\$@"
SH
rm -f "$T/byname.args"; f0=$(full)
BATCH_HEADS_SHARE_FETCH_SECONDS=10 map "$T/ws3" "$T/m5d" "$T/q5" || fail "5d: map failed: $(cat "$T/m5d.log")"
[[ $(full) == $(( f0 + 1 )) ]] && grep -q "ERROR BUDGET EXHAUSTED: .*not all fetched one by one within BATCH_HEADS_SHARE_FETCH_SECONDS (10 s): listed here" "$T/m5d.log" && grep -q "::warning title=open heads budget exhausted::" "$T/m5d.log" ||
  fail "5d: $(( $(full) - f0 )) listings: $(cat "$T/m5d.log")"
[[ $(grep -c . "$T/byname.args") == 2 ]] || fail "5d: $(grep -c . "$T/byname.args") fetches by name (want 2: the chunk, #101 alone)"
[[ $(grep -c -- '--negotiation-tip=' "$T/byname.args") == 2 ]] || fail "5d: fetches by name without --negotiation-tip: $(cat "$T/byname.args")"
sed -i '$d' "$T/full"   # (5d's listing not counted: the counts below as they were)
rm -f "$T/q5.updated"
# (5c) a fetch failing otherwise (the network): listed here, as before
rg=$(sed -n 's/^exec \(.*\) "\$@"$/\1/p' "$T/bin/git")   # (the real git, as the stub has it)
cat > "$T/bin/git" <<SH
#!/usr/bin/env bash
case " \$* " in
  *" ls-remote "*"refs/pull/*/head"*) echo x >> "$T/full" ;;
  *" ls-remote "*"--tags"*) echo x >> "$T/tagls" ;;
  *" fetch "*"refs/pull/"*) echo x >> "$T/byname"; echo "fatal: unable to access (test): Operation timed out" >&2; exit 128 ;;
esac
exec $rg "\$@"
SH
map "$T/ws3" "$T/m5c" "$T/q5" || fail "5c: map failed: $(cat "$T/m5c.log")"
[[ $(full) == 2 ]] && grep -q "could not be fetched: listed here" "$T/m5c.log" || fail "5c: $(full) full listings: $(cat "$T/m5c.log")"
cat > "$T/bin/git" <<SH
#!/usr/bin/env bash
case " \$* " in
  *" ls-remote "*"refs/pull/*/head"*) echo x >> "$T/full" ;;
  *" ls-remote "*"--tags"*) echo x >> "$T/tagls" ;;
  *" fetch "*"refs/pull/"*) echo x >> "$T/byname" ;;
esac
exec $rg "\$@"
SH
# 5b. #999 without a head in the shared listing too ("nohead"): taken as such, not read again, no full listing
clear_tags; map "$T/ws1" "$T/m5b1" "$T/q5" || fail "5b: map failed"; [[ $(full) == 3 ]] || fail "5b: $(full) full listings, want 3"
git -C "$T/origin.git" cat-file blob "$(tags):nohead" | grep -qx 999 || fail "5b: #999 not shared as nohead"
map "$T/ws3" "$T/m5b" "$T/q5" || fail "5b: map failed"
[[ $(full) == 3 ]] || fail "5b: listed ($(full))"; grep -qx 999 "$T/m5b.nohead" || fail "5b: #999 not in nohead"
grep -q "0 read again by name" "$T/m5b.log" || fail "5b: log: $(cat "$T/m5b.log")"

# 6. the shared heads older than BATCH_HEADS_SHARE_SECONDS: listed here, and shared anew
clear_tags; put_heads "$(( $(now) - 700 ))"
map "$T/ws2" "$T/m6" || fail "6: map failed"
[[ $(full) == 4 ]] || fail "6: $(full) full listings, want 4"
[[ $(tags | wc -l) == 2 ]] || fail "6: not shared anew: $(tags | tr '\n' ' ')"
# 6b. younger than that (BATCH_HEADS_SHARE_SECONDS=900): taken
clear_tags; put_heads "$(( $(now) - 700 ))"
BATCH_HEADS_SHARE_SECONDS=900 map "$T/ws2" "$T/m6b" || fail "6b: map failed"
[[ $(full) == 4 ]] || fail "6b: listed ($(full))"
# 6c. dated an hour ahead: ignored, listed here
clear_tags; put_heads "$(( $(now) + 3600 ))"
map "$T/ws2" "$T/m6c" || fail "6c: map failed"; [[ $(full) == 5 ]] || fail "6c: heads dated ahead taken"

# 7. the shared heads fail their checks (meta's count wrong): listed here
clear_tags; a7=$(now); put_heads "$a7" "heads at $a7 count 9 nohead 0"
map "$T/ws2" "$T/m7" || fail "7: map failed"
[[ $(full) == 6 ]] || fail "7: $(full) full listings, want 6"; grep -q "fail their checks" "$T/m7.log" || fail "7: log: $(cat "$T/m7.log")"
[[ $(files "$T/m7") == "proofs/a.lean	101 proofs/b.lean	205 proofs/d.lean	205 " ]] || fail "7: map: $(files "$T/m7")"

# 8. too many batches to read again (BATCH_HEADS_SHARE_REREAD=0, #300 new): listed here
clear_tags; put_heads "$(now)"
BATCH_HEADS_SHARE_REREAD=0 map "$T/ws3" "$T/m8" "$T/q4" || fail "8: map failed"
[[ $(full) == 7 ]] || fail "8: $(full) full listings, want 7"; grep -q "(over 0): listed here" "$T/m8.log" || fail "8: log: $(cat "$T/m8.log")"

# 9. BATCH_HEADS_SHARE=0: listed here (as before), the young shared heads neither read nor shared again
l0=$(tagls); BATCH_HEADS_SHARE=0 map "$T/ws2" "$T/m9" || fail "9: map failed"
[[ $(full) == 8 ]] || fail "9: $(full) full listings, want 8"; [[ $(tagls) == "$l0" ]] || fail "9: the tags read"
[[ $(tags | wc -l) == 1 ]] || fail "9: shared"; grep -q "heads shared" "$T/m9.log" && fail "9: log: $(cat "$T/m9.log")"

# 10. the tags shared_open_batches has just read (SOB_REFS, SOB_REFS_AT): used, no other read of the tags
l0=$(tagls); SOB_REFS=$(git ls-remote --refs --tags "$T/origin.git" 'refs/tags/oma-open-batches/*'); SOB_REFS_AT=$(now)
l0=$(tagls); map "$T/ws2" "$T/m10" || fail "10: map failed"
[[ $(tagls) == "$l0" && $(full) == 8 ]] || fail "10: tags read $(( $(tagls) - l0 )) times, full listings $(full)"
SOB_REFS_AT=$(( $(now) - 400 )); map "$T/ws2" "$T/m10b" || fail "10b: map failed"
[[ $(tagls) == $(( l0 + 1 )) ]] || fail "10b: old SOB_REFS used ($(( $(tagls) - l0 )) reads)"; SOB_REFS=""; SOB_REFS_AT=0

# 11. a clock off GitHub's: listed, not shared
clear_tags; touch "$T/clockbad"; map "$T/ws2" "$T/m11" || fail "11: map failed"
[[ $(tags | wc -l) == 0 ]] || fail "11: shared"; rm -f "$T/clockbad"

# 12. _sob_reconcile writes the batches updated since the list (<queue>.updated)
jq -n '{total_count: 1, incomplete_results: false, items: [{number: 205, title: "[batch] x", user: {login: "bob"},
  created_at: "2026-12-02T00:00:00Z", updated_at: "2026-12-07T00:00:01Z", body: ""}]}' > "$T/updated.json"
cp "$T/q" "$T/q12"; printf '101\tproofs/a.lean\n' > "$T/q12.paths"
WS=$T/ws2 _sob_reconcile "$T/q12" "$(now)" 2>/dev/null || fail "12: reconcile failed"
[[ $(cat "$T/q12.updated" 2>/dev/null) == 205 ]] || fail "12: updated: $(cat "$T/q12.updated" 2>/dev/null)"
noupd

# 13. pruning (the lister, _sob_prune): heads tags over BATCH_LIST_SHARE_KEEP old deleted, the newest kept
a13=$(( $(now) - 15000 )); clear_tags; put_heads "$(( a13 - 5000 ))"; put_heads "$a13"
WS=$T/ws1 _sob_prune 2>/dev/null
[[ $(tags) == "refs/tags/oma-open-batches/heads/$a13" ]] || fail "13: tags left: $(tags | tr '\n' ' ')"
b13=$(now); put_heads "$b13"; WS=$T/ws1 _sob_prune 2>/dev/null
[[ $(tags) == "refs/tags/oma-open-batches/heads/$b13" ]] || fail "13b: tags left: $(tags | tr '\n' ' ')"

# 14. a stale blocker (open_blocker_first): #101 also holds proofs/x.lean; one job lists and shares, another takes the
# shared heads (#101's head from the tag: <map>.tagged)
( cd "$T/src"; git checkout -q p101; echo z > proofs/x.lean; git add -A; git commit -qm x; git checkout -q main )
git -C "$T/origin.git" fetch -q "$T/src" "+p101:refs/pull/101/head"
clear_tags; rm -f "$T/q.updated"
map "$T/ws1" "$T/m14l" || fail "14: map failed: $(cat "$T/m14l.log")"
map "$T/ws2" "$T/m14" || fail "14: map failed: $(cat "$T/m14.log")"
grep -q "0 read again by name" "$T/m14.log" || fail "14: shared heads not taken: $(cat "$T/m14.log")"
grep -q $'^proofs/x.lean\t101\t' "$T/m14" || fail "14: x.lean not mapped: $(files "$T/m14")"
[[ $(cut -f1 "$T/m14.tagged" 2>/dev/null | sort | tr '\n' ' ') == "101 205 " ]] || fail "14: tagged: $(cat "$T/m14.tagged" 2>/dev/null)"
[[ -e $T/m14l.tagged ]] && fail "14: a listed map has heads from the tag"
# 14a. the blocker has the file still: turned away on it, as before (one fetch by name, no listing); again in the same
# map: no fetch (its result kept)
f0=$(full); b0=$(byname)
r=$(WS=$T/ws2 open_blocker_first "$T/m14" proofs/x.lean 101 2> "$T/m14a.log"); rc=$?
[[ $rc == 0 && $r == 101 ]] || fail "14a: rc $rc '$r': $(cat "$T/m14a.log")"
[[ $(byname) == $(( b0 + 1 )) && $(full) == "$f0" ]] || fail "14a: $(( $(byname) - b0 )) fetches by name, $(( $(full) - f0 )) listings"
r=$(WS=$T/ws2 open_blocker_first "$T/m14" proofs/x.lean 101 2>/dev/null); rc=$?
[[ $rc == 0 && $r == 101 && $(byname) == $(( b0 + 1 )) ]] || fail "14a: again: rc $rc '$r', $(( $(byname) - b0 )) fetches"
# 14b. a map that listed every head (no <map>.tagged): as the map says, nothing read
r=$(WS=$T/ws1 open_blocker_first "$T/m14l" proofs/x.lean 101 2>/dev/null); rc=$?
[[ $rc == 0 && $r == 101 && $(byname) == $(( b0 + 1 )) && $(full) == "$f0" ]] || fail "14b: rc $rc '$r'"
# 14c. the stale blocker: #101 force-pushed without x.lean, not known as updated: the next map still takes #101's shared head
# (x.lean in the map), but a batch with only x.lean is not turned away on it (nothing printed, 1); #101's own a.lean
# still holds (its new head, already fetched: no other fetch)
( cd "$T/src"; git checkout -q p101; git rm -q proofs/x.lean; echo y > proofs/a.lean; git add -A; git commit -q --amend -m "pr 101 again"; git checkout -q main )
git -C "$T/origin.git" fetch -q "$T/src" "+p101:refs/pull/101/head"
# (first with the main it was pushed on: it may be on a newer main, whose own changes its files would not show: 2)
cp "$T/m14" "$T/m14n"; cp "$T/m14.tagged" "$T/m14n.tagged"; for p in proofs/x.lean proofs/a.lean; do
  r=$(WS=$T/ws2 open_blocker_first "$T/m14n" $p 101 2>/dev/null); rc=$?; [[ $rc == 2 && $r == 101 ]] || fail "14c: on main's last commit, $p: rc $rc '$r', want 2"
done
( cd "$T/src"; git commit -q --allow-empty -m "main moves on" ); git -C "$T/origin.git" fetch -q "$T/src" main:main
map "$T/ws2" "$T/m14c" || fail "14c: map failed: $(cat "$T/m14c.log")"
grep -q $'^proofs/x.lean\t101\t' "$T/m14c" || fail "14c: the shared head not stale here: $(files "$T/m14c")"
b0=$(byname)
r=$(WS=$T/ws2 open_blocker_first "$T/m14c" proofs/x.lean 101 2> "$T/m14c.r.log"); rc=$?
[[ $rc == 1 && -z $r ]] || fail "14c: a stale blocker turns the file away: rc $rc '$r': $(cat "$T/m14c.r.log")"
[[ $(byname) == $(( b0 + 1 )) ]] || fail "14c: $(( $(byname) - b0 )) fetches by name"
r=$(WS=$T/ws2 open_blocker_first "$T/m14c" proofs/a.lean 101 2>/dev/null); rc=$?
[[ $rc == 0 && $r == 101 && $(byname) == $(( b0 + 1 )) ]] || fail "14c: a.lean: rc $rc '$r'"
# 14d. a later blocker that has the file (#205, read again by name: updated): that one
( cd "$T/src"; git checkout -q p205; echo w > proofs/x.lean; git add -A; git commit -qm x205; git checkout -q main )
git -C "$T/origin.git" fetch -q "$T/src" "+p205:refs/pull/205/head"
echo 205 > "$T/q.updated"; map "$T/ws2" "$T/m14d" || fail "14d: map failed"; rm -f "$T/q.updated"
b0=$(byname)
r=$(WS=$T/ws2 open_blocker_first "$T/m14d" proofs/x.lean 101 205 2>/dev/null); rc=$?
[[ $rc == 0 && $r == 205 && $(byname) == $(( b0 + 1 )) ]] || fail "14d: rc $rc '$r', $(( $(byname) - b0 )) fetches"
# 14e. no fetches left (BATCH_HEADS_RECHECK_MAX=0): one listing for the map instead; #101 moved, its head held here: read
f0=$(full); b0=$(byname); cp "$T/m14c" "$T/m14e"; cp "$T/m14c.tagged" "$T/m14e.tagged"
r=$(BATCH_HEADS_RECHECK_MAX=0 WS=$T/ws2 open_blocker_first "$T/m14e" proofs/x.lean 101 2>/dev/null); rc=$?
[[ $rc == 1 && -z $r && $(full) == $(( f0 + 1 )) && $(byname) == "$b0" ]] || fail "14e: rc $rc '$r', $(( $(full) - f0 )) listings"
r=$(BATCH_HEADS_RECHECK_MAX=0 WS=$T/ws2 open_blocker_first "$T/m14e" proofs/b.lean 205 2>/dev/null); rc=$?
[[ $rc == 0 && $r == 205 && $(full) == $(( f0 + 1 )) ]] || fail "14e: #205 (moved, held here, b.lean still): rc $rc '$r', $(( $(full) - f0 )) listings"
# 14f. a checkout that does not hold #101's new head (and the listing): cannot tell (2, #101), neither turned away nor let by
mkws "$T/ws4"; cp "$T/m14c" "$T/m14f"; cp "$T/m14c.tagged" "$T/m14f.tagged"
r=$(BATCH_HEADS_RECHECK_MAX=0 WS=$T/ws4 open_blocker_first "$T/m14f" proofs/x.lean 101 2>/dev/null); rc=$?
[[ $rc == 2 && $r == 101 ]] || fail "14f: rc $rc '$r'"
# 14g. the fetch fails (no origin): cannot tell
cp "$T/m14c" "$T/m14g"; cp "$T/m14c.tagged" "$T/m14g.tagged"
r=$(WS=$T/nowhere open_blocker_first "$T/m14g" proofs/x.lean 101 2>/dev/null); rc=$?
[[ $rc == 2 && $r == 101 ]] || fail "14g: rc $rc '$r'"
# 14h. a new map starts with no results kept (each map: its own fetches)
map "$T/ws2" "$T/m14c" || fail "14h: map failed"; [[ -e $T/m14c.recheck ]] && fail "14h: results kept from the last map"

# 15. off by default: BATCH_HEADS_SHARE unset (or not 1, e.g. "true"): listed here, young shared heads neither read nor
# shared again, no heads from a tag (every blocker as the map says, nothing read again)
for v in unset true; do
  f0=$(full); l0=$(tagls); n0=$(tags | wc -l)
  ( if [[ $v == unset ]]; then unset BATCH_HEADS_SHARE; else BATCH_HEADS_SHARE=$v; fi; map "$T/ws2" "$T/m15" ) || fail "15 ($v): map failed"
  [[ $(full) == $(( f0 + 1 )) && $(tagls) == "$l0" && $(tags | wc -l) == "$n0" ]] ||
    fail "15 ($v): $(( $(full) - f0 )) listings, tags read $(( $(tagls) - l0 )), shared $(( $(tags | wc -l) - n0 ))"
  [[ -e $T/m15.tagged ]] && fail "15 ($v): heads from a tag"
  grep -q "heads shared" "$T/m15.log" && fail "15 ($v): log: $(cat "$T/m15.log")"
  b0=$(byname); r=$(WS=$T/ws2 open_blocker_first "$T/m15" proofs/b.lean 205 2>/dev/null); rc=$?
  [[ $rc == 0 && $r == 205 && $(byname) == "$b0" ]] || fail "15 ($v): rc $rc '$r'"
done

# 16. the list of the pull requests updated since the shared heads fails (or cannot run: no REPO): the young shared heads are
# not taken, listed here (one full listing), the map whole; not shared again (young heads seen)
clear_tags; put_heads "$(now)"; touch "$T/ghfail"; f0=$(full)
map "$T/ws2" "$T/m16" || fail "16: map failed: $(cat "$T/m16.log")"; rm -f "$T/ghfail"
[[ $(full) == $(( f0 + 1 )) ]] || fail "16: $(( $(full) - f0 )) full listings, want 1"
grep -q "updated since the shared heads heads/[0-9]* could not be read: listed here" "$T/m16.log" || fail "16: log: $(cat "$T/m16.log")"
[[ -e $T/m16.tagged ]] && fail "16: heads from the tag"
grep -q $'^proofs/x.lean\t205\t' "$T/m16" || fail "16: map: $(files "$T/m16")"
[[ $(tags | wc -l) == 1 ]] || fail "16: shared again: $(tags | tr '\n' ' ')"
f0=$(full); REPO="" map "$T/ws2" "$T/m16b" || fail "16b: map failed"
[[ $(full) == $(( f0 + 1 )) ]] && grep -q "updated since the shared heads heads/[0-9]* could not be read" "$T/m16b.log" || fail "16b: no REPO: $(cat "$T/m16b.log")"
f0=$(full); noupd; map "$T/ws2" "$T/m16c" || fail "16c: map failed"
[[ $(full) == "$f0" ]] && grep -q "0 read again by name" "$T/m16c.log" || fail "16c: the search back: $(cat "$T/m16c.log")"

# 17. _open_heads_updated's paging (2 a page): back to the heads' time - 120 s and no further; a page that fails, too many
# pages, or the first page read again not reaching back past the newest update first seen: 1 (listed here)
ohu() { BATCH_HEADS_SHARE_PER_PAGE=${PP:-2} BATCH_LIST_GAP=0 BATCH_LIST_SHARE_SYNC_RETRY=0 _open_heads_updated "$@" 2>/dev/null | sort -n | tr '\n' ' '; }
pages() { grep -c '/pulls?' "$T/gh.args" 2>/dev/null; }
a17=$(( $(now) - 300 ))
pulls_json "1:$(now)" "2:$(( a17 + 10 ))" "3:$(( a17 - 100 ))" "4:$(( a17 - 121 ))" "5:$(( a17 - 500 ))" "6:$(( a17 - 900 ))" > "$T/pulls.json"
rm -f "$T/gh.args"; r=$(ohu "$a17"); [[ $r == "1 2 3 " ]] || fail "17: updated: '$r'"
[[ $(pages) == 3 ]] || fail "17: $(pages) pages read, want 3 (two, then the first again)"
grep -q 'page=3' "$T/gh.args" && fail "17: read past the heads' time"
rm -f "$T/gh.args"; r=$(PP=100 ohu "$a17"); [[ $r == "1 2 3 " && $(pages) == 1 ]] || fail "17: one page: '$r', $(pages) pages"
BATCH_HEADS_SHARE_PAGES=1 BATCH_HEADS_SHARE_PER_PAGE=2 BATCH_LIST_GAP=0 _open_heads_updated "$a17" > /dev/null 2>&1 &&
  fail "17: past BATCH_HEADS_SHARE_PAGES"
touch "$T/pullsfail.2"; BATCH_HEADS_SHARE_PER_PAGE=2 BATCH_LIST_GAP=0 BATCH_LIST_SHARE_SYNC_RETRY=0 _open_heads_updated "$a17" > /dev/null 2>&1 &&
  fail "17: a page that fails"; rm -f "$T/pullsfail.2"
echo '[{"number": 1, "updated_at": "soon"}]' > "$T/pulls.json"
BATCH_LIST_SHARE_SYNC_RETRY=0 _open_heads_updated "$a17" > /dev/null 2>&1 && fail "17: a malformed page"
noupd; r=$(ohu "$a17"); [[ -z $r ]] && BATCH_HEADS_SHARE_PER_PAGE=2 _open_heads_updated "$a17" > /dev/null 2>&1 || fail "17: none updated"
# 17b. #7 updated while the pages are read (to the front after page 1: page 2 then starts one later and skips it): found
# by the first page read again; three updated meanwhile (the first page no longer reaches back): 1
t=$(now); PP3() { BATCH_HEADS_SHARE_PER_PAGE=3 BATCH_LIST_GAP=0 BATCH_LIST_SHARE_SYNC_RETRY=0 _open_heads_updated "$@" 2>/dev/null; }
pulls_json "1:$t" "2:$(( t - 5 ))" "3:$(( t - 8 ))" "7:$(( t - 10 ))" "8:$(( t - 12 ))" "9:$(( a17 - 900 ))" > "$T/pulls.json"
pulls_json "7:$(( t + 1 ))" "1:$t" "2:$(( t - 5 ))" "3:$(( t - 8 ))" "8:$(( t - 12 ))" "9:$(( a17 - 900 ))" > "$T/pulls.swap"
r=$(PP3 "$a17" | sort -n | tr '\n' ' '); [[ $r == "1 2 3 7 8 " ]] || fail "17b: updated meanwhile: '$r'"
pulls_json "1:$t" "2:$(( t - 5 ))" "3:$(( t - 8 ))" "7:$(( t - 10 ))" "8:$(( t - 12 ))" "9:$(( a17 - 900 ))" > "$T/pulls.json"
pulls_json "10:$(( t + 3 ))" "11:$(( t + 2 ))" "7:$(( t + 1 ))" "1:$t" "2:$(( t - 5 ))" "3:$(( t - 8 ))" "8:$(( t - 12 ))" "9:$(( a17 - 900 ))" > "$T/pulls.swap"
PP3 "$a17" > /dev/null && fail "17b: the first page read again does not reach back"
noupd; rm -f "$T/pulls.swap"

# 18. (19 Dec) a site claim (build_open_paths with $3, the claim's paths): the heads of the batches that may hold its
# files by their description (one of its paths, or none) are fetched first, in a fetch of their own; the others after
# them (a description can be stale: review, 19 Dec, 18e), all while the whole heads read lasts (SITE_HEADS_READ_SECONDS).
# #401 lists proofs/s1.lean (the claim's), #402 proofs/s2.lean, #403 nothing, #404 proofs/s4.lean; all four new since
# the shared heads, their heads on GitHub only (not in the checkout)
mkdir -p "$T/s18"; git clone -q "$T/origin.git" "$T/s18/c" 2>/dev/null
for n in 1 2 3 4; do
  ( cd "$T/s18/c"; git checkout -q -B "b40$n" origin/main; mkdir -p proofs; echo "$n" > "proofs/s$n.lean"; git add -A
    git commit -qm "pr 40$n"; git push -q origin "HEAD:refs/pull/40$n/head" ) || fail "18: test batch #40$n"
done
printf '%s\n' "401 eve 2026-12-05T00:00:00Z" "402 fay 2026-12-05T00:00:01Z" "403 gus 2026-12-05T00:00:02Z" "404 hal 2026-12-05T00:00:03Z" > "$T/q18"
printf '401\tproofs/s1.lean\n402\tproofs/s2.lean\n404\tproofs/s4.lean\n' > "$T/q18.paths"
echo proofs/s1.lean > "$T/need18"
cat > "$T/bin/git" <<SH
#!/usr/bin/env bash
# Only the hung process can confirm that timeout sent TERM. Exiting 124 alone must fail.
hang18() {
  trap 'echo "\$1" > "$T/term18"; exit 0' TERM
  sleep 200
}
case " \$* " in
  *" ls-remote "*"refs/pull/*/head"*) echo x >> "$T/full" ;;
  *" ls-remote "*"--tags"*) echo x >> "$T/tagls" ;;
  *" fetch "*"refs/pull/"*) echo x >> "$T/byname"; echo "\$*" >> "$T/byname.args"
    [[ -e "$T/refuse18" ]] && { echo "fatal: unable to access 'x': The requested URL returned error: 429" >&2; exit 128; }
    [[ -e "$T/hang18" && " \$* " == *"refs/pull/401/head:"* ]] && hang18 401
    [[ -e "$T/hang405" && " \$* " == *"refs/pull/405/head:"* ]] && hang18 405
    [[ -e "$T/hang401one" && " \$* " == *"refs/pull/401/head:"* && " \$* " != *"refs/pull/998/"* ]] && hang18 solo401 ;;
  *" merge-base "*) [[ -e "$T/slowmb" ]] && hang18 merge-base ;;
esac
exec $rg "\$@"
SH
map18() {  # $1 ws, $2 out, $3 queue: build_open_paths for a site claim (the paths of $T/need18)
  WS=$1 BATCH_MAP_KEEP=$1.keep build_open_paths "$3" "$2" "$T/need18" 2> "$2.log"
}
# $4 is the expected operation and timeout in seconds. Simulate 20 s of setup, then charge
# the requested timeout while a real timeout stops the hung git after 1 s. Files
# carry the clock and the observed call out of command substitutions (notably merge-base).
timed_map18() (
  local clock18=$2.clock calls18=$2.calls start18
  unset BATCH_MAP_LS_SECONDS BATCH_HEADS_SHARE_FETCH_SECONDS  # exercise the default caps
  : > "$calls18"
  start18=$(date +%s)
  date() {
    if [[ ${1:-} != +%s ]]; then command date "$@"
    elif [[ -s $clock18 ]]; then cat "$clock18"
    else echo "$start18"; echo $(( start18 + 20 )) > "$clock18"; fi
  }
  timeout() {
    local seconds rc
    local -a opts=()
    case " $* " in
      *" merge-base "*) [[ -e $T/slowmb ]] ;;
      *" fetch "*"refs/pull/401/head:"*) [[ -e $T/hang18 || ( -e $T/hang401one && $* != *refs/pull/998/* ) ]] ;;
      *" fetch "*"refs/pull/405/head:"*) [[ -e $T/hang405 ]] ;;
      *) false ;;
    esac || { command timeout "$@"; return; }
    if [[ $1 == -k ]]; then opts=("$1" "$2"); shift 2; fi
    seconds=$1; shift
    : > "$T/term18"
    command timeout "${opts[@]}" 1 "$@"; rc=$?
    echo "$(<"$T/term18") $seconds $rc" >> "$calls18"
    echo $(( $(<"$clock18") + seconds )) > "$clock18"
    return "$rc"
  }
  map18 "$1" "$2" "$3" || return 1
  [[ $(<"$calls18") == "$4 124" ]] || { echo "expected one timeout ($4 124), got $(<"$calls18")" >&2; return 1; }
)
clear_tags; put_heads "$(now)"; noupd; rm -f "$T/byname.args"; f0=$(full)
mkws "$T/ws18"
map18 "$T/ws18" "$T/m18" "$T/q18" || fail "18: map failed: $(cat "$T/m18.log")"
[[ $(full) == "$f0" ]] || fail "18: listed here ($(( $(full) - f0 )))"
grep -oE 'refs/pull/[0-9]+/head:' "$T/byname.args" | sort -u | tr '\n' ' ' | grep -qx 'refs/pull/401/head: refs/pull/402/head: refs/pull/403/head: refs/pull/404/head: ' ||
  fail "18: heads fetched: $(grep -oE 'refs/pull/[0-9]+/head:' "$T/byname.args" | sort -u | tr '\n' ' ')"
[[ $(head -1 "$T/byname.args" | grep -oE 'refs/pull/[0-9]+/head:' | sort | tr '\n' ' ') == "refs/pull/401/head: refs/pull/403/head: " ]] ||
  fail "18: the first fetch: $(head -1 "$T/byname.args")"
[[ $(files "$T/m18") == "proofs/s1.lean	401 proofs/s2.lean	402 proofs/s3.lean	403 proofs/s4.lean	404 " ]] || fail "18: map: $(files "$T/m18")"
[[ ! -s $T/m18.missing && ! -e $T/m18.partial && ! -s $T/m18.nohead ]] ||
  fail "18: missing $(cat "$T/m18.missing" | tr '\n' ' '), partial $([[ -e $T/m18.partial ]] && echo yes || echo no)"
grep -q "heads read for this claim in [0-9]* s (SITE_HEADS_READ_SECONDS 300 s): 2 of 4 batches may hold its files, 4 heads fetched, 0 of them left unread (each holds only the files it may hold); 0 others left unread" "$T/m18.log" ||
  fail "18: log: $(cat "$T/m18.log")"
grep -q "::warning" "$T/m18.log" && fail "18: a warning: $(cat "$T/m18.log")"
# 18b. the same without the claim's paths (the loop's map): every head fetched, as before
rm -f "$T/byname.args"; mkws "$T/ws18b"
WS=$T/ws18b BATCH_MAP_KEEP=$T/ws18b.keep build_open_paths "$T/q18" "$T/m18b" 2> "$T/m18b.log" || fail "18b: map failed: $(cat "$T/m18b.log")"
[[ $(files "$T/m18b") == "proofs/s1.lean	401 proofs/s2.lean	402 proofs/s3.lean	403 proofs/s4.lean	404 " && ! -s $T/m18b.missing ]] ||
  fail "18b: map: $(files "$T/m18b"), missing $(cat "$T/m18b.missing" | tr '\n' ' ')"
grep -q "heads read for this claim" "$T/m18b.log" && fail "18b: logged as a claim's"
# 18c. SITE_HEADS_READ_SECONDS=0: off, every head fetched, as before
mkws "$T/ws18c"
SITE_HEADS_READ_SECONDS=0 map18 "$T/ws18c" "$T/m18c" "$T/q18" || fail "18c: map failed: $(cat "$T/m18c.log")"
[[ $(files "$T/m18c") == "proofs/s1.lean	401 proofs/s2.lean	402 proofs/s3.lean	403 proofs/s4.lean	404 " && ! -s $T/m18c.missing ]] ||
  fail "18c: map: $(files "$T/m18c"), missing $(cat "$T/m18c.missing" | tr '\n' ' ')"
# 18d. the deadline reached in the shared heads' chunk fetches (GitHub slow: the fetch of #401's chunk hangs; #403 lists
# proofs/s3.lean here, so only #401 may hold the claim's file): the claim's map is built by SITE_HEADS_READ_SECONDS (60,
# the least) and returns (the claim goes on), not listed here (no ls-remote of every head); #401 left unread (it holds
# proofs/s1.lean, the receipts of that file wait); the others, fetched after it, left unread too, each holding the files
# its description lists (tools/site_batch.sh .missing); a warning
printf '401\tproofs/s1.lean\n402\tproofs/s2.lean\n403\tproofs/s3.lean\n404\tproofs/s4.lean\n' > "$T/q18d.paths"; cp "$T/q18" "$T/q18d"
clear_tags; put_heads "$(now)"; touch "$T/hang18"; f0=$(full); mkws "$T/ws18d"; s0=$(now)
SITE_HEADS_READ_SECONDS=60 timed_map18 "$T/ws18d" "$T/m18d" "$T/q18d" "401 40" || fail "18d: map failed: $(cat "$T/m18d.log")"
rm -f "$T/hang18"; e18=$(( $(now) - s0 ))
(( e18 <= 16 )) || fail "18d: $e18 s with a 1 s hang"
[[ $(full) == "$f0" ]] || fail "18d: listed here ($(( $(full) - f0 )))"
[[ ! -s $T/m18d && $(sort -n "$T/m18d.missing" | tr '\n' ' ') == "401 402 403 404 " && -e $T/m18d.partial ]] ||
  fail "18d: map $(files "$T/m18d"), missing $(cat "$T/m18d.missing" | tr '\n' ' ')"
grep -q "ERROR BUDGET EXHAUSTED: .*not all fetched by the claim's deadline.*4 batches left unread" "$T/m18d.log" &&
  grep -q "1 of 4 batches may hold its files, 0 heads fetched, 1 of them left unread (each holds only the files it may hold); 3 others left unread" "$T/m18d.log" &&
  grep -q "::warning title=open heads deadline::.*SITE_HEADS_READ_SECONDS (60 s): 1 batches that may hold this claim's files left unread" "$T/m18d.log" ||
  fail "18d: log: $(cat "$T/m18d.log")"
# (per file, as tools/site_batch.sh reads <map>.missing: a receipt of proofs/s1.lean waits behind #401, one of any other
# file is held by none of the unread batches, each of which lists its files)
held() { awk -F'\t' -v p="$1" 'FILENAME == ARGV[1] { listed[$1] = 1; has[$1 SUBSEP $2] = 1; next }
  (!($1 in listed) || (($1, p) in has)) { print $1 }' "$T/q18d.paths" "$T/m18d.missing" | tr '\n' ' '; }
[[ $(held proofs/s1.lean) == "401 " && -z $(held proofs/other.lean) ]] || fail "18d: held: s1 '$(held proofs/s1.lean)', other '$(held proofs/other.lean)'"

# 18e. (review, 19 Dec: descriptions go stale) #405's description lists proofs/s5.lean only, but a resend (tools/oma.sh:
# an older client leaves the description as it was) pushed proofs/s1.lean, the claim's file, onto it. Never taken as
# holding none of the claim's files on its description: (1) updated since the shared heads: fetched again by name and
# mapped from its head (was: left unread, holding only s5.lean, so a later receipt of s1.lean could land first);
# (2) taken from the shared heads (its current head), no kept file list for that head: fetched and mapped from its head
# (was: not fetched, unread); (3) a right kept file list for that head: not fetched, mapped from that list (exact for it)
put_heads_list() {  # $1 at, then "<sha>\trefs/pull/<n>/head" lines: those heads shared as another job would
  local ws=$T/ws1 b m tr c nh at=$1 f=$T/put.heads; shift
  printf '%s\n' "$@" > "$f"
  b=$(git -C "$ws" hash-object -w "$f"); m=$(printf 'heads at %s count %s nohead 0\n' "$at" "$#" | git -C "$ws" hash-object -w --stdin)
  nh=$(git -C "$ws" hash-object -w /dev/null)
  tr=$(printf '100644 blob %s\theads\n100644 blob %s\tmeta\n100644 blob %s\tnohead\n' "$b" "$m" "$nh" | git -C "$ws" mktree)
  c=$(git -C "$ws" commit-tree "$tr" -m "heads $at"); git -C "$ws" push -q origin "$c:refs/tags/oma-open-batches/heads/$at"
}
( cd "$T/s18/c"; git checkout -q -B b405 origin/main; mkdir -p proofs; echo 5 > proofs/s5.lean; git add -A
  git commit -qm "pr 405"; git push -q origin "HEAD:refs/pull/405/head" ) || fail "18e: test batch #405"
v1=$(git -C "$T/origin.git" rev-parse refs/pull/405/head)
printf '%s\n' "405 ivy 2026-12-05T00:00:04Z" > "$T/q18e"; printf '405\tproofs/s5.lean\n' > "$T/q18e.paths"
clear_tags; put_heads_list "$(now)" "$v1	refs/pull/405/head"
( cd "$T/s18/c"; echo 1 > proofs/s1.lean; git add -A; git commit -qm "pr 405, sent again"
  git push -q origin "HEAD:refs/pull/405/head" ) || fail "18e: #405 sent again"
v2=$(git -C "$T/origin.git" rev-parse refs/pull/405/head)
noupd; pulls_json "405:$(now)" > "$T/pulls.json"; rm -f "$T/byname.args"; f0=$(full); mkws "$T/ws18e1"
map18 "$T/ws18e1" "$T/m18e1" "$T/q18e" || fail "18e(1): map failed: $(cat "$T/m18e1.log")"
[[ $(full) == "$f0" ]] || fail "18e(1): listed here"
grep -q 'refs/pull/405/head:' "$T/byname.args" 2>/dev/null || fail "18e(1): #405, updated since the shared heads, not fetched again"
[[ $(files "$T/m18e1") == "proofs/s1.lean	405 proofs/s5.lean	405 " && ! -s $T/m18e1.missing ]] ||
  fail "18e(1): #405 updated since the shared heads, its description stale: map '$(files "$T/m18e1")', missing '$(cat "$T/m18e1.missing" | tr '\n' ' ')'"
clear_tags; put_heads_list "$(now)" "$v2	refs/pull/405/head"; noupd; rm -f "$T/byname.args"; mkws "$T/ws18e2"
map18 "$T/ws18e2" "$T/m18e2" "$T/q18e" || fail "18e(2): map failed: $(cat "$T/m18e2.log")"
grep -q 'refs/pull/405/head:' "$T/byname.args" 2>/dev/null || fail "18e(2): #405, no kept file list for its head, not fetched"
[[ $(files "$T/m18e2") == "proofs/s1.lean	405 proofs/s5.lean	405 " && ! -s $T/m18e2.missing ]] ||
  fail "18e(2): #405 from the shared heads, no kept file list, its description stale: map '$(files "$T/m18e2")', missing '$(cat "$T/m18e2.missing" | tr '\n' ' ')'"
[[ -f $T/ws18e2.keep/$v2 ]] || fail "18e(2): no kept file list written for #405's head"
rm -f "$T/byname.args"; mkws "$T/ws18e3"
WS=$T/ws18e3 BATCH_MAP_KEEP=$T/ws18e2.keep build_open_paths "$T/q18e" "$T/m18e3" "$T/need18" 2> "$T/m18e3.log" || fail "18e(3): map failed: $(cat "$T/m18e3.log")"
[[ ! -s $T/byname.args ]] || fail "18e(3): #405 fetched although its head's kept file list is right: $(cat "$T/byname.args")"
[[ $(files "$T/m18e3") == "proofs/s1.lean	405 proofs/s5.lean	405 " && ! -s $T/m18e3.missing ]] ||
  fail "18e(3): from the kept file list: map '$(files "$T/m18e3")', missing '$(cat "$T/m18e3.missing" | tr '\n' ' ')'"


# Round 2 (review, 02:07Z). The REST list's head.sha: "<number>:<epoch>:<sha>" a pull request list, newest update first
pulls_sha() { local x; for x in "$@"; do IFS=: read -r n e h <<< "$x"; jq -nc --argjson n "$n" --arg u "$(iso "$e")" --arg h "$h" \
  '{number: $n, updated_at: $u, head: {sha: $h}}'; done | jq -s 'sort_by(.updated_at) | reverse'; }
h401=$(git -C "$T/origin.git" rev-parse refs/pull/401/head); h402=$(git -C "$T/origin.git" rev-parse refs/pull/402/head)
h403=$(git -C "$T/origin.git" rev-parse refs/pull/403/head); h404=$(git -C "$T/origin.git" rev-parse refs/pull/404/head)
# 18f. #405 only commented on since the shared heads (updated, its head.sha the shared one): not read again by name
clear_tags; put_heads_list "$(now)" "$v2	refs/pull/405/head"; noupd; pulls_sha "405:$(now):$v2" > "$T/pulls.json"
rm -f "$T/byname.args"; mkws "$T/ws18f"
map18 "$T/ws18f" "$T/m18f" "$T/q18e" || fail "18f: map failed: $(cat "$T/m18f.log")"
grep -q "0 read again by name (new or updated since)" "$T/m18f.log" || fail "18f: a comment-only update read again: $(grep 'read again' "$T/m18f.log")"
[[ $(files "$T/m18f") == "proofs/s1.lean	405 proofs/s5.lean	405 " && ! -s $T/m18f.missing && ! -s $T/m18f.moved ]] ||
  fail "18f: map '$(files "$T/m18f")', missing '$(cat "$T/m18f.missing" | tr '\n' ' ')'"
# 18g. #405 pushed since the shared heads (its head.sha not the shared one), its fetch hangs: left unread by the claim's
# deadline and in <map>.moved (it holds every later receipt, tools/site_batch.sh); #401, unread too (its shared head
# current, its fetch hanging), is not (it holds what its description lists)
printf '%s\n' "401 eve 2026-12-05T00:00:00Z" "405 ivy 2026-12-05T00:00:04Z" > "$T/q18g"; printf '401\tproofs/s1.lean\n405\tproofs/s5.lean\n' > "$T/q18g.paths"
clear_tags; put_heads_list "$(now)" "$h401	refs/pull/401/head" "$v1	refs/pull/405/head"; noupd; pulls_sha "405:$(now):$v2" > "$T/pulls.json"
touch "$T/hang18" "$T/hang405"; mkws "$T/ws18g"; s0=$(now)
SITE_HEADS_READ_SECONDS=60 timed_map18 "$T/ws18g" "$T/m18g" "$T/q18g" "405 40" || fail "18g: map failed: $(cat "$T/m18g.log")"
rm -f "$T/hang18" "$T/hang405"; e18=$(( $(now) - s0 )); (( e18 <= 21 )) || fail "18g: $e18 s with a 1 s hang"
[[ $(sort -n "$T/m18g.missing" | tr '\n' ' ') == "401 405 " && $(cat "$T/m18g.moved" 2>/dev/null | tr '\n' ' ') == "405 " ]] ||
  fail "18g: missing '$(cat "$T/m18g.missing" | tr '\n' ' ')', moved '$(cat "$T/m18g.moved" 2>/dev/null | tr '\n' ' ')'"
# 18g2. the moved batch not the last unread one: #401 pushed since the shared heads (its head.sha not the one they
# list), #405 unread with its shared head current, read after #401 (review r2 P1: the .moved line returned 1 under
# pipefail when the last unread batch was not moved, and the whole map failed)
clear_tags; put_heads_list "$(now)" "$v1	refs/pull/401/head" "$v2	refs/pull/405/head"; noupd; pulls_sha "401:$(now):$h401" > "$T/pulls.json"
touch "$T/hang18" "$T/hang405"; mkws "$T/ws18g2"
SITE_HEADS_READ_SECONDS=60 timed_map18 "$T/ws18g2" "$T/m18g2" "$T/q18g" "401 40" || fail "18g2: map failed (the moved batch not the last unread): $(cat "$T/m18g2.log")"
rm -f "$T/hang18" "$T/hang405"
[[ $(tail -1 "$T/m18g2.missing") != 401 ]] || fail "18g2: #401 the last unread batch, the case not tested: '$(cat "$T/m18g2.missing" | tr '\n' ' ')'"
[[ $(sort -n "$T/m18g2.missing" | tr '\n' ' ') == "401 405 " && $(cat "$T/m18g2.moved" 2>/dev/null | tr '\n' ' ') == "401 " ]] ||
  fail "18g2: missing '$(cat "$T/m18g2.missing" | tr '\n' ' ')', moved '$(cat "$T/m18g2.moved" 2>/dev/null | tr '\n' ' ')'"
# 18h. cold (no kept file list, no head here, none updated): the heads fetched in the map's own chunks, those that may
# hold the claim's files (#401, #403) never in one fetch with the others; and no head read past the claim's deadline:
# each merge-base hangs, the claim's map still ends by SITE_HEADS_READ_SECONDS (60), every batch unread (was: 60 s each)
clear_tags; put_heads_list "$(now)" "$h401	refs/pull/401/head" "$h402	refs/pull/402/head" "$h403	refs/pull/403/head" "$h404	refs/pull/404/head"
noupd; rm -f "$T/byname.args"; mkws "$T/ws18h"; touch "$T/slowmb"; s0=$(now)
SITE_HEADS_READ_SECONDS=60 timed_map18 "$T/ws18h" "$T/m18h" "$T/q18" "merge-base 40" || fail "18h: map failed: $(cat "$T/m18h.log")"
rm -f "$T/slowmb"; e18=$(( $(now) - s0 )); (( e18 <= 21 )) || fail "18h: $e18 s with a 1 s hang (the heads read past it)"
[[ $(sort -n "$T/m18h.missing" | tr '\n' ' ') == "401 402 403 404 " && -e $T/m18h.partial ]] || fail "18h: missing '$(cat "$T/m18h.missing" | tr '\n' ' ')'"
[[ $(head -1 "$T/byname.args" | grep -oE 'refs/pull/[0-9]+/head:' | sort | tr '\n' ' ') == "refs/pull/401/head: refs/pull/403/head: " ]] ||
  fail "18h: the first fetch mixes the claim's batches with the others: $(head -1 "$T/byname.args")"
# 18i. a site claim's fetch one at a time that times out (#401, after #998's chunk failed for want of a head): #401 and
# the rest unread, not every head listed here (was: listed here)
git -C "$T/origin.git" update-ref -d refs/pull/998/head 2>/dev/null
printf '%s\n' "998 dan 2026-12-05T00:00:00Z" "401 eve 2026-12-05T00:00:01Z" > "$T/q18i"; printf '401\tproofs/s1.lean\n' > "$T/q18i.paths"
clear_tags; put_heads_list "$(now)" "$h402	refs/pull/402/head"; noupd; touch "$T/hang401one"; f0=$(full); mkws "$T/ws18i"
SITE_HEADS_READ_SECONDS=120 timed_map18 "$T/ws18i" "$T/m18i" "$T/q18i" "solo401 60" || fail "18i: map failed: $(cat "$T/m18i.log")"
rm -f "$T/hang401one"
[[ $(full) == "$f0" ]] || fail "18i: listed here after a fetch one at a time timed out ($(( $(full) - f0 )))"
grep -qx 401 "$T/m18i.missing" && grep -qx 998 "$T/m18i.nohead" || fail "18i: missing '$(cat "$T/m18i.missing" | tr '\n' ' ')', nohead '$(cat "$T/m18i.nohead" | tr '\n' ' ')'"

# 18j. (22 Dec) GitHub refuses the fetch by name (HTTP 429) of #405, pushed since the shared heads, and of #401, new since:
# both left unread, holding any file, whatever their descriptions list, and the pause kept; not every head listed here
# (was: one more listing of ~290,000 refs, then the heads asked for again). The next map: nothing asked for by name, and
# no listing; the loop's map (no needed paths) the same. The pause over: read
printf '%s\n' "401 eve 2026-12-05T00:00:00Z" "405 ivy 2026-12-05T00:00:04Z" > "$T/q18j"; printf '401\tproofs/s1.lean\n405\tproofs/s5.lean\n' > "$T/q18j.paths"
clear_tags; put_heads_list "$(now)" "$v1	refs/pull/405/head"; noupd; pulls_sha "405:$(now):$v2" > "$T/pulls.json"
touch "$T/refuse18"; rm -f "$T/byname.args"; f0=$(full); mkws "$T/ws18j"
un18j() { [[ $(sort -n "$1.missing" | tr '\n' ' ') == "401 405 " && $(tr '\n' ' ' < "$1.moved") == "401 405 " && -e $1.partial ]]; }
map18 "$T/ws18j" "$T/m18j" "$T/q18j" || fail "18j: map failed: $(cat "$T/m18j.log")"
[[ $(full) == "$f0" && $(grep -c . "$T/byname.args") == 1 ]] || fail "18j: after the refusal: $(( $(full) - f0 )) listings, $(grep -c . "$T/byname.args") fetches (want 0 and 1)"
un18j "$T/m18j" || fail "18j: missing '$(tr '\n' ' ' < "$T/m18j.missing")', any file '$(tr '\n' ' ' < "$T/m18j.moved")'"
(( $(_map_cooldown "$T/ws18j.keep") > 0 )) || fail "18j: no pause kept"
rm -f "$T/refuse18" "$T/byname.args"
map18 "$T/ws18j" "$T/m18j2" "$T/q18j" && un18j "$T/m18j2" || fail "18j(2): missing '$(tr '\n' ' ' < "$T/m18j2.missing")'"
WS=$T/ws18j BATCH_MAP_KEEP=$T/ws18j.keep build_open_paths "$T/q18j" "$T/m18j3" 2> "$T/m18j3.log" && un18j "$T/m18j3" || fail "18j(3): missing '$(tr '\n' ' ' < "$T/m18j3.missing")'"
[[ $(full) == "$f0" && ! -e $T/byname.args ]] || fail "18j: during the pause: $(( $(full) - f0 )) listings, fetches: $(cat "$T/byname.args" 2>/dev/null)"
printf 'oma-throttled 1 %s\n' "$(( $(now) - 301 ))" > "$T/ws18j.keep/.throttled"
map18 "$T/ws18j" "$T/m18j4" "$T/q18j" && [[ ! -s $T/m18j4.missing && ! -s $T/m18j4.moved && ! -e $T/m18j4.partial ]] || fail "18j(4): the pause over: missing '$(tr '\n' ' ' < "$T/m18j4.missing")'"
# 19. the whole map shared (_open_map_publish: refs/tags/oma-open-batches/map/<at>), when the newest one (one REST read, at
# most once in BATCH_MAP_SHARE_SECONDS for a job) is over that old and few batches were not read
mtags() { git -C "$T/origin.git" for-each-ref --format='%(refname)' 'refs/tags/oma-open-batches/map/' | sed 's#.*/##'; }
mfile() { git -C "$T/origin.git" cat-file blob "refs/tags/oma-open-batches/map/$1:$2"; }
anew() { rm -f "$T/ws2.keep/.map-shared"; }   # (another job: its kept store has no mark)
asked() { [[ -f $T/maprefs ]] && wc -l < "$T/maprefs" || echo 0; }
clear_maps() { for r in $(mtags); do git -C "$T/origin.git" update-ref -d "refs/tags/oma-open-batches/map/$r"; done; }
noupd; clear_tags; clear_maps; printf '101 alice 2026-12-01T00:00:00Z\n205 bob 2026-12-02T00:00:00Z\n999 eve 2026-12-02T00:00:00Z\n' > "$T/q19"
t0=$(now); anew; l0=$(tagls); BATCH_HEADS_SHARE=0 map "$T/ws2" "$T/m19" "$T/q19" || fail "19: map failed: $(cat "$T/m19.log")"
at=$(mtags); [[ $at =~ ^[0-9]{10}$ ]] && (( at >= t0 && at <= $(now) )) || fail "19: map tags '$at': $(cat "$T/m19.log")"
[[ $(mfile "$at" files | sort) == "$(cut -f1,2 "$T/m19" | awk -F'\t' '{ print $2 "\t" $1 }' | sort)" ]] || fail "19: files: $(mfile "$at" files)"
[[ $(mfile "$at" read) == "101 $(git -C "$T/origin.git" rev-parse refs/pull/101/head)
205 $(git -C "$T/origin.git" rev-parse refs/pull/205/head)" ]] || fail "19: read: $(mfile "$at" read)"
[[ $(mfile "$at" nohead) == 999 ]] || fail "19: nohead: $(mfile "$at" nohead)"
[[ $(mfile "$at" meta) == "map at $at read 2 nohead 1 files $(wc -l < "$T/m19")" ]] || fail "19: meta: $(mfile "$at" meta)"
[[ $(tagls) == "$l0" ]] || fail "19: $(( $(tagls) - l0 )) more reads of the tags"
ls "$T"/m19.share.* 2>/dev/null | grep -q . && fail "19: temporary files left"
# 19b. a young one there: none shared; an old one: shared
anew; map "$T/ws2" "$T/m19b" "$T/q19" || fail "19b: map failed"
[[ $(mtags) == "$at" ]] || fail "19b: shared again: $(mtags | tr '\n' ' ')"
# (nor by this job's next claims, which don't ask GitHub again)
a0=$(asked); map "$T/ws2" "$T/m19b" "$T/q19"; [[ $(mtags) == "$at" && $(asked) == "$a0" ]] || fail "19b: next claim: $(mtags | tr '\n' ' '), asked $(( $(asked) - a0 ))"
c=$(git -C "$T/origin.git" rev-parse "refs/tags/oma-open-batches/map/$at"); clear_maps
git -C "$T/origin.git" update-ref "refs/tags/oma-open-batches/map/$(( $(now) - 2000 ))" "$c"
anew; map "$T/ws2" "$T/m19c" "$T/q19" || fail "19c: map failed"
[[ $(mtags | wc -l) == 2 ]] || fail "19c: not shared after an old one: $(mtags | tr '\n' ' ')"
# 19d. not shared: the map tags not read, the switch off, a clock off GitHub's, the heads not listed, too many not read
none() { [[ -z $(mtags) ]] || fail "$1: shared: $(mtags | tr '\n' ' ')"; clear_maps; }
clear_maps; anew; touch "$T/mapfail"; map "$T/ws2" "$T/m19d" "$T/q19" || fail "19d: map failed"; rm "$T/mapfail"; none "19d, tags not read"
anew; BATCH_MAP_SHARE=0 map "$T/ws2" "$T/m19d" "$T/q19"; none "19d, BATCH_MAP_SHARE=0"
# (the heads not shared, as today: the map is)
anew; BATCH_HEADS_SHARE=0 map "$T/ws2" "$T/m19d" "$T/q19"; [[ $(mtags | wc -l) == 1 ]] || fail "19d: BATCH_HEADS_SHARE=0: not shared"; clear_maps
anew; touch "$T/clockbad"; map "$T/ws2" "$T/m19d" "$T/q19"; none "19d, clock"; rm -f "$T/clockbad"
# (called on a finished map: how many not read, and none of them, nor one with no head, among those read)
anew; for f in "" .heads .nohead; do cp "$T/m19$f" "$T/m19e$f"; done; echo 205 > "$T/m19e.missing"
WS=$T/ws2 BATCH_MAP_SHARE_MISSING=0 _open_map_publish "$T/m19e" "$T/q19" "$(now)" 2>/dev/null || fail "19e: not 0"; none "19e, too many not read"
WS=$T/ws2 BATCH_MAP_KEEP=$T/ws2.keep _open_map_publish "$T/m19e" "$T/q19" "$(now)" 2>/dev/null || fail "19e: not 0"
at=$(mtags); [[ $(mfile "$at" read | cut -d' ' -f1) == 101 && $(mfile "$at" files) == "101	proofs/"* && $(mfile "$at" files | grep -c '^205') == 0 ]] ||
  fail "19e: read '$(mfile "$at" read)' files '$(mfile "$at" files)'"
# 19f. a push that fails: the map stands
clear_maps; WS=$T/nowhere _open_map_publish "$T/m19e" "$T/q19" "$(now)" 2>/dev/null || fail "19f: not 0"
# 19g. pruning: map tags over BATCH_LIST_SHARE_KEEP old deleted, the newest kept however old
clear_maps; a19=$(( $(now) - 9000 )); for x in "$a19" "$(( a19 - 100 ))"; do git -C "$T/origin.git" update-ref "refs/tags/oma-open-batches/map/$x" "$c"; done
WS=$T/ws1 _sob_prune 2>/dev/null; [[ $(mtags) == "$a19" ]] || fail "19g: map tags left: $(mtags | tr '\n' ' ')"
git -C "$T/origin.git" update-ref "refs/tags/oma-open-batches/map/$(( $(now) - 60 ))" "$c"
WS=$T/ws1 _sob_prune 2>/dev/null; [[ $(mtags | wc -l) == 1 && $(mtags) != "$a19" ]] || fail "19g: map tags left: $(mtags | tr '\n' ' ')"
clear_maps
# 19h. how long the push may last: 30 s in a site claim (build_open_paths' hdl), 120 s elsewhere
( _sob_push() { echo "$SOB_PUSH_SECONDS" >> "$T/secs"; }; hdl=0; anew; WS=$T/ws2 _open_map_publish "$T/m19e" "$T/q19" "$(now)"; hdl=5; anew
  rm -f "$T/ws2/.git/oma-open-map/.map-shared"; WS=$T/ws2 _open_map_publish "$T/m19e" "$T/q19" "$(now)" ) 2>/dev/null
[[ $(tr '\n' ' ' < "$T/secs") == "120 30 " ]] || fail "19h: push limits $(tr '\n' ' ' < "$T/secs")"

if (( FAILS )); then echo "$FAILS failures"; exit 1; fi
echo "ok: shared open-batch heads"
