#!/usr/bin/env bash
# tools/batch_lib.sh build_open_paths when main cannot be fetched (18 Dec, site-0: "open batches map: main could not be
# fetched (3 tries)", the claims' files handed back, exit 4), and tools/site_batch.sh with_files when the landing's tree
# cannot be written (its blob-less clone's fetch of main's files failing mid-landing). Against a local bare repository as
# GitHub, the job's checkout a partial clone (as batch-pr.yml's). Checks: main fetched with the negotiation from main as
# already here (--negotiation-tip), tried again with a growing pause (BATCH_MAP_MAIN_TRIES, BATCH_MAP_RETRY_SLEEP doubled);
# never fetched: the map read on main as already fetched here (refs/batch/main left as it was), a batch that contains that
# main left unread (it may be on a newer one: its files cannot be told from main's), the others conservative per-parent
# path unions; exact caches cannot certify stale reuse, and stale maps are not published; no refs/batch/main yet: the same on the
# main the clone came with, the map not shared; no main here at all: 1 (as before).
# with_files: write-tree failing, tried again (SITE_TREE_TRIES, a pause SITE_TREE_RETRY_SECONDS times the try), the same
# tree; failing every try: 1.
# Run: bash tests/test_open_map_main.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REPO=o/r GIT_TERMINAL_PROMPT=0 GIT_CONFIG_GLOBAL=/dev/null BATCH_MAP_RETRY_SLEEP=0 BATCH_LIST_SHARE_LS_BACKOFF=0
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GH_TOKEN BATCH_HEADS_SHARE BATCH_MAP_MAIN_TRIES GIT_NO_LAZY_FETCH
REALGIT=$(command -v git)
# git: each fetch of main logged ($T/mainfetch: its arguments); while $T/mainfail holds a number n > 0, the fetch of main
# fails and n goes down by one (-1: always fails); with $T/lsfail, no head of a pull request can be listed or fetched;
# sleep: its seconds logged
mkdir -p "$T/bin"; cat > "$T/bin/git" <<SH
#!/usr/bin/env bash
case " \$* " in *" fetch "*"refs/heads/main:refs/batch/main"*)
  echo "\$*" >> "$T/mainfetch"
  n=\$(cat "$T/mainfail" 2>/dev/null || echo 0)
  if [[ \$n == -1 ]]; then echo "fatal: RPC failed (test)" >&2; exit 128; fi
  if (( n > 0 )); then echo \$(( n - 1 )) > "$T/mainfail"; echo "\${MAINSAYS:-fatal: RPC failed (test)}" >&2; exit 128; fi ;;
*" ls-remote "*"refs/pull/*/head"*|*" fetch "*"refs/pull/"*) [[ ! -e "$T/lsfail" ]] || { echo "fatal: Operation timed out (test)" >&2; exit 128; } ;;
esac
exec $REALGIT "\$@"
SH
printf '#!/usr/bin/env bash\necho "$1" >> "%s"\n' "$T/slept" > "$T/bin/sleep"
chmod +x "$T/bin/git" "$T/bin/sleep"; export PATH="$T/bin:$PATH"
source "$here/tools/batch_lib.sh"
mainfetches() { [[ -f $T/mainfetch ]] && wc -l < "$T/mainfetch" || echo 0; }
slept_in() {  # <the least of each pause> <the most>: as many pauses, each within its bounds
  awk -v lo="$1" -v hi="$2" 'BEGIN { n = split(lo, a); split(hi, b) } $1 < a[NR] || $1 > b[NR] { bad = 1 } END { exit bad || NR != n }' "$T/slept" 2>/dev/null
}
reset() { rm -f "$T/mainfetch" "$T/slept" "$T/mainfail"; [[ -z ${1:-} ]] || echo "$1" > "$T/mainfail"; }
files() { cut -f1,2 "$1" | sort | tr '\n' ' '; }
map() { WS=$1 BATCH_MAP_KEEP=$1.keep build_open_paths "$T/q" "$2" 2> "$2.log"; }
export MAINSAYS=""

# origin: main (README), #101's head on main (proofs/a.lean)
$REALGIT init -q -b main "$T/src"; ( cd "$T/src"; echo a > README; $REALGIT add -A; $REALGIT commit -qm base
  $REALGIT checkout -q -b p101; mkdir -p proofs; echo x > proofs/a.lean; $REALGIT add -A; $REALGIT commit -qm "pr 101"; $REALGIT checkout -q main ) || fail "test repo"
$REALGIT clone -q --bare "$T/src" "$T/origin.git"
$REALGIT -C "$T/origin.git" config uploadpack.allowFilter true; $REALGIT -C "$T/origin.git" config uploadpack.allowAnySHA1InWant true
$REALGIT -C "$T/origin.git" fetch -q "$T/src" "p101:refs/pull/101/head"
$REALGIT clone -q --filter=blob:none --no-checkout "file://$T/origin.git" "$T/ws" 2>/dev/null
printf '101 alice 2026-12-01T00:00:00Z\n' > "$T/q"

# 1. main fetched at once: negotiated from main as here (no refs/batch/main yet: HEAD only), the map right
reset; map "$T/ws" "$T/m1" || fail "1: map failed: $(cat "$T/m1.log")"
[[ $(files "$T/m1") == "proofs/a.lean	101 " ]] || fail "1: map: $(files "$T/m1")"
[[ $(mainfetches) == 1 ]] && grep -q -- '--negotiation-tip=HEAD' "$T/mainfetch" && ! grep -q -- '--negotiation-tip=refs/batch/main' "$T/mainfetch" ||
  fail "1: the fetch of main: $(cat "$T/mainfetch")"
m1=$($REALGIT -C "$T/ws" rev-parse refs/batch/main)

# 2. failing twice, then fetched: 3 tries, pauses of 10 to 15 then 20 to 30 s (BATCH_MAP_RETRY_SLEEP doubled, git_wait), from refs/batch/main too
reset 2; BATCH_MAP_RETRY_SLEEP=10 map "$T/ws" "$T/m2" || fail "2: map failed: $(cat "$T/m2.log")"
[[ $(mainfetches) == 3 ]] || fail "2: $(mainfetches) fetches of main, want 3"
slept_in "10 20" "15 30" || fail "2: pauses: $(cat "$T/slept" 2>/dev/null)"
grep -q -- '--negotiation-tip=refs/batch/main --negotiation-tip=HEAD' "$T/mainfetch" || fail "2: negotiation tips: $(head -1 "$T/mainfetch")"
[[ $(files "$T/m2") == "proofs/a.lean	101 " ]] || fail "2: map: $(files "$T/m2")"
# (refused, HTTP 429: asked once more, a minute later at least; refused again: read on the main here)
r429="fatal: unable to access 'x': The requested URL returned error: 429"
reset 1; BATCH_MAP_RETRY_SLEEP=10 MAINSAYS=$r429 map "$T/ws" "$T/m2r" || fail "2r: map failed: $(cat "$T/m2r.log")"
[[ $(mainfetches) == 2 ]] && slept_in 60 90 || fail "2r: $(mainfetches) fetches of main, pauses: $(cat "$T/slept" 2>/dev/null)"
reset 9; BATCH_MAP_RETRY_SLEEP=10 MAINSAYS=$r429 map "$T/ws" "$T/m2s" || fail "2s: map failed: $(cat "$T/m2s.log")"
[[ $(mainfetches) == 2 ]] && slept_in 60 90 && grep -q "main could not be fetched (2 tries): read on main as already fetched here (${m1:0:12}" "$T/m2s.log" || fail "2s: $(mainfetches) fetches of main: $(cat "$T/m2s.log")"
# (BATCH_MAP_MAIN_TRIES: 5 tries, 4 pauses, 240 s and up to half more at most)
reset 4; BATCH_MAP_MAIN_TRIES=5 BATCH_MAP_RETRY_SLEEP=100 map "$T/ws" "$T/m2b" || fail "2b: map failed"
[[ $(mainfetches) == 5 ]] && slept_in "100 200 240 240" "150 300 360 360" || fail "2b: $(mainfetches) fetches, pauses $(tr '\n' ' ' < "$T/slept")"

# 3. main moves on (proofs/m.lean lands) and #101 is pushed again onto it with proofs/b.lean; main never fetched now: the
# map read on main as already here (refs/batch/main unchanged), a line saying so. #101 contains that main: whether what it
# has more is its own or a newer main's cannot be told, so it is unread (it holds), and no file list is kept for it
unread() { sort -n "$1.missing" | tr '\n' ' '; }
( cd "$T/src"; mkdir -p proofs; echo m > proofs/m.lean; $REALGIT add -A; $REALGIT commit -qm "main moves"
  $REALGIT checkout -q p101; $REALGIT merge -q --no-edit main; echo y > proofs/b.lean; $REALGIT add -A; $REALGIT commit -qm "pr 101 again"; $REALGIT checkout -q main )
$REALGIT -C "$T/origin.git" fetch -q "$T/src" "+main:main" "+p101:refs/pull/101/head"
h=$($REALGIT -C "$T/origin.git" rev-parse refs/pull/101/head)
reset -1; map "$T/ws" "$T/m3" || fail "3: map failed: $(cat "$T/m3.log")"
[[ $(mainfetches) == 3 ]] || fail "3: $(mainfetches) fetches of main, want 3"
[[ $($REALGIT -C "$T/ws" rev-parse refs/batch/main) == "$m1" ]] || fail "3: refs/batch/main moved"
[[ -z $(files "$T/m3") && $(unread "$T/m3") == "101 " && ! -e $T/ws.keep/$h ]] || fail "3: map: $(files "$T/m3"), unread: $(unread "$T/m3")"
grep -q "main could not be fetched (3 tries): read on main as already fetched here (${m1:0:12}" "$T/m3.log" || fail "3: log: $(cat "$T/m3.log")"
grep -q "open batches map: 1 batches opened on the main read here or a newer one: left unread" "$T/m3.log" || fail "3: log: $(cat "$T/m3.log")"
# 3b. main fetched again: #101's files, exactly; its entry kept, but not listed as exact on any later main (it is on main's
# last commit, and main may have moved between the two fetches)
exact() { cat "$1.keep/.exact" 2> /dev/null | tr '\n' ' '; }
reset; map "$T/ws" "$T/m3b" || fail "3b: map failed: $(cat "$T/m3b.log")"
[[ $(files "$T/m3b") == "proofs/a.lean	101 proofs/b.lean	101 " && -z $(unread "$T/m3b") && -f $T/ws.keep/$h ]] || fail "3b: map: $(files "$T/m3b")"
[[ -z $(exact "$T/ws") ]] || fail "3b: exact: $(exact "$T/ws")"
m2=$($REALGIT -C "$T/ws" rev-parse refs/batch/main)
# main not fetched: that entry (merge-base: the main read here) is not used, and not deleted
reset -1; map "$T/ws" "$T/m3c" || fail "3c: map failed"
[[ -z $(files "$T/m3c") && $(unread "$T/m3c") == "101 " && -f $T/ws.keep/$h ]] || fail "3c: map: $(files "$T/m3c"), unread: $(unread "$T/m3c")"
# 3d. Fresh OFF retains the baseline exact entry. If main later cannot be fetched,
# re-read a union (including m.lean from the merge), or hold unread when mb == main.
# A prior exact certificate cannot prove the remote main has not advanced.
( cd "$T/src"; echo n > proofs/n.lean; $REALGIT add -A; $REALGIT commit -qm "main moves again" ); $REALGIT -C "$T/origin.git" fetch -q "$T/src" "+main:main"
reset; map "$T/ws" "$T/m3d" || fail "3d: map failed"
[[ $(files "$T/m3d") == "proofs/a.lean	101 proofs/b.lean	101 " && $(exact "$T/ws") == "$h $m2 " ]] || fail "3d: map: $(files "$T/m3d"), exact: $(exact "$T/ws")"
reset -1; map "$T/ws" "$T/m3e" || fail "3e: map failed"
[[ $(files "$T/m3e") == "proofs/a.lean	101 proofs/b.lean	101 proofs/m.lean	101 " && -z $(unread "$T/m3e") && $(exact "$T/ws") == "$h $m2 " ]] || fail "3e: map: $(files "$T/m3e"), unread: $(unread "$T/m3e")"
old() {  # a checkout as a job would have it that fetched main at $m1 last, with ws's kept store
  rm -rf "$T/$1" "$T/$1.keep"; $REALGIT clone -q --filter=blob:none --no-checkout "file://$T/origin.git" "$T/$1" 2> /dev/null
  $REALGIT -C "$T/$1" update-ref refs/batch/main "$m1"; cp -r "$T/ws.keep" "$T/$1.keep"; }
old ws5; reset -1; map "$T/ws5" "$T/m3f" || fail "3f: map failed"
[[ -z $(files "$T/m3f") && $(unread "$T/m3f") == "101 " ]] || fail "3f: map: $(files "$T/m3f"), unread: $(unread "$T/m3f")"
# (the same entry, not listed as exact, or listed with another merge-base: not used, not deleted, the batch unread)
for x in "" "$h $m1"; do
  old ws5; printf '%s' "${x:+$x
}" > "$T/ws5.keep/.exact"; reset -1; map "$T/ws5" "$T/m3g" || fail "3g: map failed"
  [[ -z $(files "$T/m3g") && $(unread "$T/m3g") == "101 " && -f $T/ws5.keep/$h ]] || fail "3g [$x]: map: $(files "$T/m3g"), unread: $(unread "$T/m3g")"
done
BATCH_MAP_KEEP=$T/ws.keep prune_open_map > /dev/null; [[ -s $T/ws.keep/.exact ]] || fail "3h: prune_open_map took the list of exact entries away"
# 3i. main changed gone.lean and got a long m.lean since the main here; #101 puts gone.lean back as it was, #102 (later,
# another author) sends gone.lean and a shorter m.lean. Main not fetched: #101 is unread, so #102 waits: neither ahead of
# #101 with gone.lean (a file #101's list lacked), nor turned away for m.lean (one it had too many)
src2="$T/src2"; $REALGIT init -q -b main "$src2"; ( cd "$src2"; mkdir proofs; c() { $REALGIT add -A; $REALGIT commit -qm "$1"; }
  echo old > proofs/gone.lean; c base; $REALGIT tag old; $REALGIT rm -q proofs/gone.lean; mkdir -p proofs; printf 'm\nm\nm\n' > proofs/m.lean; c "main moves"
  $REALGIT checkout -q -b p101; echo old > proofs/gone.lean; c 101; $REALGIT checkout -q -b p102 main; echo new > proofs/gone.lean; echo m > proofs/m.lean; c 102; $REALGIT checkout -q main )
$REALGIT clone -q --bare "$src2" "$T/o2.git"; $REALGIT -C "$T/o2.git" config uploadpack.allowFilter true; $REALGIT -C "$T/o2.git" fetch -q "$src2" p101:refs/pull/101/head p102:refs/pull/102/head
$REALGIT clone -q --filter=blob:none --no-checkout "file://$T/o2.git" "$T/ws6" 2> /dev/null
cp "$T/q" "$T/q.keep"; printf '101 alice 2026-12-01T00:00:00Z\n102 bob 2026-12-02T00:00:00Z\n' > "$T/q"
reset; map "$T/ws6" "$T/m3i" || fail "3i: map failed"
[[ $(files "$T/m3i") == "proofs/gone.lean	101 proofs/gone.lean	102 proofs/m.lean	102 " ]] || fail "3i: main fetched: $(files "$T/m3i")"
rm -rf "$T/ws6.keep"; $REALGIT -C "$T/ws6" update-ref refs/batch/main "$($REALGIT -C "$src2" rev-parse old)"
reset -1; map "$T/ws6" "$T/m3j" || fail "3j: map failed"
u=$(open_unread_firsts "$T/m3j" "$T/q"); OPEN_UNREAD_BY=""
open_unread_before "$u" "$T/m3j" 102 bob "$(date +%s)" && [[ $OPEN_UNREAD_BY == 101 && -z $(files "$T/m3j") ]] || fail "3j: #102 not held by #101 ($OPEN_UNREAD_BY): $(files "$T/m3j")"
# 3k. #101 unread so holds any file, whatever its description lists (<map>.moved), and also a batch opened over 120 h ago
# (<map>.partial: what is unread is read once main is fetched)
[[ $(tr '\n' ' ' < "$T/m3j.moved") == "101 102 " && -e $T/m3j.partial ]] || fail "3k: holding any file: $(tr '\n' ' ' < "$T/m3j.moved"), partial: $(ls "$T/m3j.partial" 2>&1)"
open_unread_before "$u" "$T/m3j" 102 bob "$(( $(date +%s) - 130 * 3600 ))" || fail "3k: #102, opened 130 h ago, not held by #101"
# 3l. #101's head, taken from the shared heads (<map>.tagged), was pushed again onto a newer main: main not fetched since,
# whether it has gone.lean (it has) or m.lean (it has not: main's) cannot be told, so neither is let by nor turned away;
# with main fetched, and one commit further, both are told
printf '101\t%s\n' "$($REALGIT -C "$src2" rev-parse old)" > "$T/m3j.tagged"
for p in proofs/gone.lean proofs/m.lean; do
  r=$(WS=$T/ws6 open_blocker_first "$T/m3j" $p 101 2> /dev/null); rc=$?; [[ $rc == 2 && $r == 101 ]] || fail "3l: $p: rc $rc '$r', want 2"
done
( cd "$src2"; echo k > k; $REALGIT add -A; $REALGIT commit -qm "main moves on" ); $REALGIT -C "$T/o2.git" fetch -q "$src2" main:main; $REALGIT -C "$T/ws6" fetch -q origin main:refs/batch/main
r=$(WS=$T/ws6 open_blocker_first "$T/m3j" proofs/gone.lean 101 2> /dev/null); rc=$?; [[ $rc == 0 && $r == 101 ]] || fail "3l: main fetched, gone.lean: rc $rc '$r', want 0"
r=$(WS=$T/ws6 open_blocker_first "$T/m3j" proofs/m.lean 101 2> /dev/null); rc=$?; [[ $rc == 1 && -z $r ]] || fail "3l: main fetched, m.lean: rc $rc '$r', want 1"
mv "$T/q.keep" "$T/q"
# 3m. main fetched, the heads not listed: the lines of <kept>/.exact stay (their heads were not looked at), but one whose
# entry is gone; the next pass, main not fetched, uses the entry as before
x0=$(printf '0%.0s' {1..40}); echo "$x0 $m1" >> "$T/ws.keep/.exact"; touch "$T/lsfail"; reset; map "$T/ws" "$T/m3m" || fail "3m: map failed"
[[ $(unread "$T/m3m") == "101 " && $(exact "$T/ws") == "$h $m2 " ]] || fail "3m: unread: $(unread "$T/m3m"), exact: $(exact "$T/ws")"
rm "$T/lsfail"; reset -1; map "$T/ws" "$T/m3n" || fail "3m: map failed"
[[ $(files "$T/m3n") == "proofs/a.lean	101 proofs/b.lean	101 proofs/m.lean	101 " && -z $(unread "$T/m3n") ]] || fail "3m: map: $(files "$T/m3n"), unread: $(unread "$T/m3n")"
# (listed, and no longer right on the main fetched: main took a commit of #101's: its line goes)
cp -r "$T/ws.keep" "$T/ws8.keep"; $REALGIT clone -q --filter=blob:none --no-checkout "file://$T/origin.git" "$T/ws8" 2> /dev/null
was=$($REALGIT -C "$T/origin.git" rev-parse main); ( cd "$T/src"; $REALGIT checkout -q --detach main; $REALGIT merge -q --no-edit "$h~1"; $REALGIT push -q "$T/origin.git" HEAD:main; $REALGIT checkout -q main )
reset; map "$T/ws8" "$T/m3o" || fail "3m: map failed"
[[ -z $(exact "$T/ws8" | grep "$h $m2") ]] || fail "3m: still listed: $(exact "$T/ws8")"
$REALGIT -C "$T/origin.git" update-ref refs/heads/main "$was"

# 3p. no refs/batch/main yet, main never fetched: the map read on the main the clone came with (refs/remotes/origin/main),
# by the same rules, refs/batch/main not made, a line saying so. #100 is a conservative
# union; #101's kept union covers all commit paths, even with mb == stale main.
# Reuse it independently of the old exact certificate. Not shared.
( cd "$T/src"; $REALGIT checkout -q -b p100 "$($REALGIT rev-list --max-parents=0 main)"; mkdir -p proofs; echo z > proofs/z.lean; $REALGIT add -A; $REALGIT commit -qm "pr 100"; $REALGIT checkout -q main )
$REALGIT -C "$T/origin.git" fetch -q "$T/src" p100:refs/pull/100/head
cp "$T/q" "$T/q.keep"; printf '100 zoe 2026-11-30T00:00:00Z\n101 alice 2026-12-01T00:00:00Z\n' > "$T/q"
eval "$(declare -f _open_map_publish | sed '1s/_open_map_publish/real_publish/')"
_open_map_publish() { echo shared >> "$T/published"; }
setup() { old "$1"; $REALGIT -C "$T/$1" update-ref -d refs/batch/main; $REALGIT -C "$T/$1" update-ref refs/remotes/origin/main "$m2"; [[ -n ${2:-} ]] || rm -f "$T/$1.keep/.exact"; }
setup ws7 exact; rm -f "$T/published"; reset -1; map "$T/ws7" "$T/m3p" || fail "3p: map failed: $(cat "$T/m3p.log")"
[[ $(mainfetches) == 3 && $(files "$T/m3p") == "proofs/a.lean	101 proofs/b.lean	101 proofs/m.lean	101 proofs/z.lean	100 " && -z $(unread "$T/m3p") ]] || fail "3p: map: $(files "$T/m3p"), unread: $(unread "$T/m3p")"
grep -q '1 heads from the kept file lists' "$T/m3p.log" || fail '3p: covered union reread'
! $REALGIT -C "$T/ws7" rev-parse -q --verify refs/batch/main > /dev/null || fail "3p: refs/batch/main made"
o=$($REALGIT -C "$T/ws7" rev-parse refs/remotes/origin/main)
grep -q "main could not be fetched (3 tries): read on main as the job's setup left it (${o:0:12}, committed " "$T/m3p.log" || fail "3p: log: $(cat "$T/m3p.log")"
setup ws7; reset -1; map "$T/ws7" "$T/m3q" || fail "3q: map failed"
[[ $(files "$T/m3q") == "proofs/a.lean	101 proofs/b.lean	101 proofs/m.lean	101 proofs/z.lean	100 " && -z $(unread "$T/m3q") && -f $T/ws7.keep/$h && ! -e $T/published ]] || fail "3q: map: $(files "$T/m3q"), unread: $(unread "$T/m3q"), shared: $(cat "$T/published" 2>&1)"
# (main fetched at last: refs/batch/main is used, all exact, the map shared)
reset; map "$T/ws7" "$T/m3r" || fail "3r: map failed"
[[ $(files "$T/m3r") == "proofs/a.lean	101 proofs/b.lean	101 proofs/z.lean	100 " && -s $T/published ]] || fail "3r: map: $(files "$T/m3r")"
eval "$(declare -f real_publish | sed '1s/real_publish/_open_map_publish/')"; mv "$T/q.keep" "$T/q"

# 4. no main here at all (no refs/batch/main, none from the clone's setup), never fetched: 1, as before
$REALGIT clone -q --filter=blob:none --no-checkout "file://$T/origin.git" "$T/ws2" 2>/dev/null
$REALGIT -C "$T/ws2" update-ref -d refs/remotes/origin/main
reset -1; if map "$T/ws2" "$T/m4"; then fail "4: a map with no main"; fi
grep -qx "open batches map: main could not be fetched (3 tries)" "$T/m4.log" || fail "4: log: $(cat "$T/m4.log")"

# 5. with_files (tools/site_batch.sh): write-tree failing twice (a fetch of main's files cut), then written: the same
# tree, pauses 10 and 20 s (SITE_TREE_RETRY_SECONDS times the try); failing every try (SITE_TREE_TRIES): 1
eval "$(sed -n '/^with_files() {/,/^}/p' "$here/tools/site_batch.sh")"
declare -F with_files > /dev/null || fail "5: with_files not found"
log() { echo "$*" >&2; }
BC=$T/bc; mkdir -p "$BC"; WS=$T/ws; G=(git -C "$WS")
BLOB=("$($REALGIT -C "$WS" hash-object -w --stdin <<< "new proof")"); PATHS=(proofs/n.lean)
want=$(with_files "$m1" 0 2>/dev/null) || fail "5: with_files failed"
cat > "$T/bin/git" <<SH
#!/usr/bin/env bash
if [[ " \$* " == *" write-tree "* ]]; then
  n=\$(cat "$T/wtfail" 2>/dev/null || echo 0)
  if (( n != 0 )); then (( n < 0 )) || echo \$(( n - 1 )) > "$T/wtfail"; echo "fatal: could not fetch 0123 from promisor remote (test)" >&2; exit 128; fi
fi
exec $REALGIT "\$@"
SH
rm -f "$T/slept"; echo 2 > "$T/wtfail"
got=$(with_files "$m1" 0 2> "$T/wf.log") || fail "5: with_files failed after 2 failures: $(cat "$T/wf.log")"
[[ $got == "$want" && $(tr '\n' ' ' < "$T/slept") == "10 20 " ]] || fail "5: tree $got (want $want), pauses $(tr '\n' ' ' < "$T/slept" 2>/dev/null)"
grep -q "could not be written (main's files not fetched?): try 2 of 3 in 10 s" "$T/wf.log" || fail "5: log: $(cat "$T/wf.log")"
rm -f "$T/slept"; echo -1 > "$T/wtfail"
if SITE_TREE_TRIES=2 SITE_TREE_RETRY_SECONDS=0 with_files "$m1" 0 2>/dev/null; then fail "5: a tree when write-tree always fails"; fi
[[ $(tr '\n' ' ' < "$T/slept") == "0 " ]] || fail "5: SITE_TREE_TRIES 2: pauses $(tr '\n' ' ' < "$T/slept")"
ls "$BC"/index.* > /dev/null 2>&1 && fail "5: an index left behind"

# 5a. checkout_tip (tools/site_batch.sh): the tip's checkout refused twice, then done, pauses 10 and 20 s; refused every
# try: 1, after SITE_TREE_TRIES tries
eval "$(sed -n '/^checkout_tip() {/,/^}/p' "$here/tools/site_batch.sh")"
declare -F checkout_tip > /dev/null || fail "5a: checkout_tip not found"
rm -rf "$T/w5a"; $REALGIT clone -q "$T/origin.git" "$T/w5a"; TIP=$($REALGIT -C "$T/w5a" rev-parse HEAD)
G5=("${G[@]}"); G=(git -C "$T/w5a"); sed 's/ write-tree / checkout /' "$T/bin/git" > "$T/bin/git.new"; cp "$T/bin/git" "$T/git.5"
chmod +x "$T/bin/git.new"; mv "$T/bin/git.new" "$T/bin/git"; rm -f "$T/slept"; echo 2 > "$T/wtfail"
checkout_tip 2> "$T/ct.log" || fail "5a: not checked out after 2 refusals: $(cat "$T/ct.log")"
[[ $(tr '\n' ' ' < "$T/slept") == "10 20 " ]] || fail "5a: pauses $(tr '\n' ' ' < "$T/slept" 2>/dev/null)"
grep -q "could not be checked out: try 2 of 3 in 10 s" "$T/ct.log" || fail "5a: log: $(cat "$T/ct.log")"
rm -f "$T/slept"; echo -1 > "$T/wtfail"
if SITE_TREE_RETRY_SECONDS=0 checkout_tip 2>/dev/null; then fail "5a: 0 when every checkout is refused"; fi
[[ $(tr '\n' ' ' < "$T/slept") == "0 0 " ]] || fail "5a: every try refused: pauses $(tr '\n' ' ' < "$T/slept")"
mv "$T/git.5" "$T/bin/git"; G=("${G5[@]}")

# 5b. A blob-less clone whose main has files it never fetched: the same tree, nothing fetched from origin, always in
# tools/site_batch.sh (a check's tree too, 23 Dec), with LAND_TREE=1 (a landing's commit) in tools/batch_pr.sh; without
# it there, main's files are fetched. A file whose blob is nowhere: no tree. main_tips: refs/batch/main and HEAD, each only when here
rm -f "$T/wtfail"; export PATH=${PATH#"$T/bin:"}
o5=$T/o5.git; git init -q --bare -b main "$o5"; git -C "$o5" config uploadpack.allowFilter true; git -C "$o5" config uploadpack.allowAnySHA1InWant true
git init -q -b main "$T/s5"; mkdir "$T/s5/proofs"; for k in 1 2 3 4 5; do echo "main $k" > "$T/s5/proofs/m$k.lean"; done
git -C "$T/s5" add -A; git -C "$T/s5" -c user.name=t -c user.email=t@t commit -qm m; git -C "$T/s5" push -q "$o5" main
git clone -q --no-checkout --filter=blob:none "file://$o5" "$T/w5"; m5=$(git -C "$T/w5" rev-parse HEAD)
b5=$(git -C "$T/w5" hash-object -w --stdin <<< "landed")
for src in site_batch batch_pr; do
  rm -rf "$T/w5.$src"; cp -a "$T/w5" "$T/w5.$src"
  (
    eval "$(sed -n '/^with_files() {/,/^}/p' "$here/tools/$src.sh")"
    WS=$T/w5.$src; G=(git -C "$WS"); BLOB=("$b5" 0123456789012345678901234567890123456789); PATHS=(proofs/l.lean proofs/x.lean)
    t1=$(LAND_TREE=1 GIT_TRACE_PACKET=$T/p1.$src with_files "$m5" 0) || { echo "no tree"; exit 1; }
    ! grep -q 'fetch> want' "$T/p1.$src" 2>/dev/null || { echo "LAND_TREE=1 fetched"; exit 1; }
    ! LAND_TREE=1 SITE_TREE_TRIES=1 with_files "$m5" 1 > /dev/null 2>&1 || { echo "a tree with a blob that is nowhere"; exit 1; }
    t2=$(GIT_TRACE_PACKET=$T/p2.$src with_files "$m5" 0) || { echo "no tree without LAND_TREE"; exit 1; }
    if [[ $src == site_batch ]]; then ! grep -q 'fetch> want' "$T/p2.$src" 2>/dev/null || { echo "a check's tree fetched main's files"; exit 1; }
    else grep -q 'fetch> want' "$T/p2.$src" || { echo "without LAND_TREE: main's files not fetched"; exit 1; }; fi
    [[ $t1 == "$t2" ]] || { echo "trees differ: $t1 $t2"; exit 1; }
  ) > "$T/o5b" 2>&1 || fail "5b: $src: $(tail -3 "$T/o5b")"
done
eval "$(sed -n '/^main_tips() {/,/^}/p' "$here/tools/batch_lib.sh")"
WS=$T/w5; unset BATCH_MAIN_REF; main_tips
[[ ${MAIN_TIPS[*]} == --negotiation-tip=HEAD ]] || fail "5b: tips without refs/batch/main: ${MAIN_TIPS[*]}"
git -C "$WS" update-ref refs/batch/main "$m5"; main_tips
[[ ${MAIN_TIPS[*]} == "--negotiation-tip=refs/batch/main --negotiation-tip=HEAD" ]] || fail "5b: tips: ${MAIN_TIPS[*]}"
grep -cE 'fetch -q --no-tags (--refmap= )?"\$\{MAIN_TIPS\[@\]\}" origin' "$here/tools/site_batch.sh" "$here/tools/batch_pr.sh" | cut -d: -f2 | tr '\n' ' ' | grep -qx '3 2 ' || fail "5b: a landing's fetch of main without main_tips"

# 6. The heads not listed: the batches that may hold the caller's files read by name (tests/test_open_map_named.sh)
bash "$here/tests/test_open_map_named.sh" || fail "6: tests/test_open_map_named.sh"

(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "open map main: all checks passed"
