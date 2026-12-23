#!/usr/bin/env bash
# tools/batch_lib.sh build_open_paths when main cannot be fetched (18 Dec, site-0: "open batches map: main could not be
# fetched (3 tries)", the claims' files handed back, exit 4), and tools/site_batch.sh with_files when the landing's tree
# cannot be written (its blob-less clone's fetch of main's files failing mid-landing). Against a local bare repository as
# GitHub, the job's checkout a partial clone (as batch-pr.yml's). Checks: main fetched with the negotiation from main as
# already here (--negotiation-tip), tried again with a growing pause (BATCH_MAP_MAIN_TRIES, BATCH_MAP_RETRY_SLEEP doubled);
# never fetched: the map read on main as already fetched here (refs/batch/main left as it was), a batch's files all there
# (on an older main a head pushed onto a newer one lists main's own files too: more, never fewer), and once main is
# fetched again the entry kept from that read is not used (its files exact again); no main here at all: 1 (as before).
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
# fails and n goes down by one (-1: always fails); sleep: its seconds logged
mkdir -p "$T/bin"; cat > "$T/bin/git" <<SH
#!/usr/bin/env bash
case " \$* " in *" fetch "*"refs/heads/main:refs/batch/main"*)
  echo "\$*" >> "$T/mainfetch"
  n=\$(cat "$T/mainfail" 2>/dev/null || echo 0)
  if [[ \$n == -1 ]]; then echo "fatal: RPC failed (test)" >&2; exit 128; fi
  if (( n > 0 )); then echo \$(( n - 1 )) > "$T/mainfail"; echo "fatal: RPC failed (test)" >&2; exit 128; fi ;;
esac
exec $REALGIT "\$@"
SH
printf '#!/usr/bin/env bash\necho "$1" >> "%s"\n' "$T/slept" > "$T/bin/sleep"
chmod +x "$T/bin/git" "$T/bin/sleep"; export PATH="$T/bin:$PATH"
source "$here/tools/batch_lib.sh"
mainfetches() { [[ -f $T/mainfetch ]] && wc -l < "$T/mainfetch" || echo 0; }
reset() { rm -f "$T/mainfetch" "$T/slept" "$T/mainfail"; [[ -z ${1:-} ]] || echo "$1" > "$T/mainfail"; }
files() { cut -f1,2 "$1" | sort | tr '\n' ' '; }
map() { WS=$1 BATCH_MAP_KEEP=$1.keep build_open_paths "$T/q" "$2" 2> "$2.log"; }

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

# 2. failing twice, then fetched: 3 tries, pauses 10 then 20 s (BATCH_MAP_RETRY_SLEEP doubled), from refs/batch/main too
reset 2; BATCH_MAP_RETRY_SLEEP=10 map "$T/ws" "$T/m2" || fail "2: map failed: $(cat "$T/m2.log")"
[[ $(mainfetches) == 3 ]] || fail "2: $(mainfetches) fetches of main, want 3"
[[ $(tr '\n' ' ' < "$T/slept" 2>/dev/null) == "10 20 " ]] || fail "2: pauses: $(cat "$T/slept" 2>/dev/null)"
grep -q -- '--negotiation-tip=refs/batch/main --negotiation-tip=HEAD' "$T/mainfetch" || fail "2: negotiation tips: $(head -1 "$T/mainfetch")"
[[ $(files "$T/m2") == "proofs/a.lean	101 " ]] || fail "2: map: $(files "$T/m2")"
# (BATCH_MAP_MAIN_TRIES: 5 tries, 4 pauses, capped at 300 s)
reset 4; BATCH_MAP_MAIN_TRIES=5 BATCH_MAP_RETRY_SLEEP=100 map "$T/ws" "$T/m2b" || fail "2b: map failed"
[[ $(mainfetches) == 5 && $(tr '\n' ' ' < "$T/slept") == "100 200 300 300 " ]] || fail "2b: $(mainfetches) fetches, pauses $(tr '\n' ' ' < "$T/slept")"

# 3. main moves on (proofs/m.lean lands) and #101 is pushed again onto it with proofs/b.lean; main never fetched now:
# the map read on main as already here (refs/batch/main unchanged), #101's files all there (b.lean, and main's m.lean:
# more, never fewer), a line saying so
( cd "$T/src"; mkdir -p proofs; echo m > proofs/m.lean; $REALGIT add -A; $REALGIT commit -qm "main moves"
  $REALGIT checkout -q p101; $REALGIT merge -q --no-edit main; echo y > proofs/b.lean; $REALGIT add -A; $REALGIT commit -qm "pr 101 again"; $REALGIT checkout -q main )
$REALGIT -C "$T/origin.git" fetch -q "$T/src" "+main:main" "+p101:refs/pull/101/head"
reset -1; map "$T/ws" "$T/m3" || fail "3: map failed: $(cat "$T/m3.log")"
[[ $(mainfetches) == 3 ]] || fail "3: $(mainfetches) fetches of main, want 3"
[[ $($REALGIT -C "$T/ws" rev-parse refs/batch/main) == "$m1" ]] || fail "3: refs/batch/main moved"
[[ $(files "$T/m3") == "proofs/a.lean	101 proofs/b.lean	101 proofs/m.lean	101 " ]] || fail "3: map: $(files "$T/m3")"
grep -q "main could not be fetched (3 tries): read on main as already fetched here (${m1:0:12}" "$T/m3.log" || fail "3: log: $(cat "$T/m3.log")"
# 3b. main fetched again: the entry kept from that read not used (main has its root), the files exact again
reset; map "$T/ws" "$T/m3b" || fail "3b: map failed: $(cat "$T/m3b.log")"
[[ $(files "$T/m3b") == "proofs/a.lean	101 proofs/b.lean	101 " ]] || fail "3b: map: $(files "$T/m3b")"

# 4. no main here at all (a fresh clone, no refs/batch/main), never fetched: 1, as before
$REALGIT clone -q --filter=blob:none --no-checkout "file://$T/origin.git" "$T/ws2" 2>/dev/null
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

# 5b. LAND_TREE=1 (a landing's commit) in a blob-less clone whose main has files it never fetched: the same tree, nothing
# fetched from origin, for tools/site_batch.sh and tools/batch_pr.sh; without it, main's files are fetched. A landed file
# whose blob is nowhere: no tree. main_tips: refs/batch/main and HEAD, each only when here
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
    grep -q 'fetch> want' "$T/p2.$src" || { echo "without LAND_TREE: main's files not fetched"; exit 1; }
    [[ $t1 == "$t2" ]] || { echo "trees differ: $t1 $t2"; exit 1; }
  ) > "$T/o5b" 2>&1 || fail "5b: $src: $(tail -3 "$T/o5b")"
done
eval "$(sed -n '/^main_tips() {/,/^}/p' "$here/tools/batch_lib.sh")"
WS=$T/w5; unset BATCH_MAIN_REF; main_tips
[[ ${MAIN_TIPS[*]} == --negotiation-tip=HEAD ]] || fail "5b: tips without refs/batch/main: ${MAIN_TIPS[*]}"
git -C "$WS" update-ref refs/batch/main "$m5"; main_tips
[[ ${MAIN_TIPS[*]} == "--negotiation-tip=refs/batch/main --negotiation-tip=HEAD" ]] || fail "5b: tips: ${MAIN_TIPS[*]}"
grep -c 'fetch -q --no-tags "${MAIN_TIPS\[@\]}" origin' "$here/tools/site_batch.sh" "$here/tools/batch_pr.sh" | cut -d: -f2 | tr '\n' ' ' | grep -qx '3 2 ' || fail "5b: a landing's fetch of main without main_tips"

# 6. The heads not listed: the batches that may hold the caller's files read by name (tests/test_open_map_named.sh)
bash "$here/tests/test_open_map_named.sh" || fail "6: tests/test_open_map_named.sh"

(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "open map main: all checks passed"
