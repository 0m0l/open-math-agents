#!/usr/bin/env bash
# tools/batch_lib.sh build_open_paths when the open batches' heads cannot be listed (19 Dec: GitHub's git slow, the one
# ls-remote of ~290,000 pull refs timing out twice in every claim; every batch unread, so the oldest batch whose
# description lists no files held every receipt of every claim, "an open batch from another author opened before this
# file was received (#186771) could not be read yet (filing order)"). The batches that can hold the caller's files
# while unread (those that list no files, and those that list a needed path) are fetched by name instead
# (_open_heads_named) and mapped from their current heads; the others stay unread (<map>.missing, the map partial), as
# before; one GitHub has no head for is "nohead", as a listing finds it; a fetch that fails leaves its batches unread
# (fail closed); over BATCH_MAP_NAMED_MAX batches: none read by name (as before). With the heads listed: as before, no
# fetch by name. Against a local bare repository as GitHub, the job's checkout a partial clone (as batch-pr.yml's).
# Run: bash tests/test_open_map_named.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REPO=o/r GIT_TERMINAL_PROMPT=0 GIT_CONFIG_GLOBAL=/dev/null BATCH_MAP_RETRY_SLEEP=0 BATCH_LIST_SHARE_LS_BACKOFF=0
export BATCH_MAP_SHARE=0   # (the finished map is not published here: tests/test_open_heads.sh 19)
export BATCH_MAP_REST=0   # (what Git alone does: the second road, over REST, is tests/test_open_map_rest.sh)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GH_TOKEN BATCH_HEADS_SHARE BATCH_MAP_MAIN_TRIES GIT_NO_LAZY_FETCH BATCH_MAP_NAMED_MAX BATCH_MAP_NAMED_SECONDS
REALGIT=$(command -v git)
# git: while $T/lsfail exists, the listing of the pull heads fails; while $T/pullfail exists, any fetch of a pull head
# fails (not a missing ref: the network); each fetch of pull heads logged ($T/pullfetch: one line a fetch, its refs)
mkdir -p "$T/bin"; cat > "$T/bin/git" <<SH
#!/usr/bin/env bash
case " \$* " in
  *" ls-remote "*"refs/pull/*/head"*) [[ -e "$T/lsfail" ]] && { echo "fatal: unable to access (test): Operation timed out" >&2; exit 128; } ;;
  *" fetch "*"refs/pull/"*)
    printf '%s\n' "\$*" | grep -oE 'refs/pull/[0-9]+/head:' | sed -E 's#refs/pull/([0-9]+)/head:#\1#' | tr '\n' ' ' >> "$T/pullfetch"; echo >> "$T/pullfetch"
    [[ -e "$T/pullfail" ]] && { echo "fatal: unable to access (test): Operation timed out" >&2; exit 128; } ;;
esac
exec $REALGIT "\$@"
SH
printf '#!/usr/bin/env bash\nexit 0\n' > "$T/bin/sleep"
chmod +x "$T/bin/git" "$T/bin/sleep"; export PATH="$T/bin:$PATH"
source "$here/tools/batch_lib.sh"
files() { cut -f1,2 "$1" | sort | tr '\n' ' '; }
nums() { sort -n "$1" 2>/dev/null | tr '\n' ' '; }
reset() { rm -f "$T/lsfail" "$T/pullfail" "$T/pullfetch"; }
map() { WS=$T/ws BATCH_MAP_KEEP=$T/ws.keep build_open_paths "$T/q" "$1" "$T/need" 2> "$1.log"; }

# origin: main (README); #101 (lists no files: proofs/a.lean), #102 (lists proofs/b.lean, has it), #103 (lists
# proofs/c.lean, has it), #105 (lists proofs/b.lean too, has proofs/b.lean and proofs/e.lean); #104 (lists no files) has
# no head on GitHub
$REALGIT init -q -b main "$T/src"; ( cd "$T/src"; echo a > README; $REALGIT add -A; $REALGIT commit -qm base
  for p in 101:a 102:b 103:c 105:b; do n=${p%%:*}; f=${p#*:}
    $REALGIT checkout -q -b "p$n" main; mkdir -p proofs; echo "$n" > "proofs/$f.lean"
    [[ $n == 105 ]] && echo e > proofs/e.lean
    $REALGIT add -A; $REALGIT commit -qm "pr $n"; done; $REALGIT checkout -q main ) || fail "test repo"
$REALGIT clone -q --bare "$T/src" "$T/origin.git"
$REALGIT -C "$T/origin.git" config uploadpack.allowFilter true; $REALGIT -C "$T/origin.git" config uploadpack.allowAnySHA1InWant true
for n in 101 102 103 105; do $REALGIT -C "$T/origin.git" fetch -q "$T/src" "p$n:refs/pull/$n/head"; done
$REALGIT clone -q --filter=blob:none --no-checkout "file://$T/origin.git" "$T/ws" 2>/dev/null
printf '%s\n' "101 alice 2026-12-01T00:00:00Z" "102 bob 2026-12-02T00:00:00Z" "103 carol 2026-12-03T00:00:00Z" \
  "104 dave 2026-12-04T00:00:00Z" "105 erin 2026-12-05T00:00:00Z" > "$T/q"
printf '102\tproofs/b.lean\n103\tproofs/c.lean\n105\tproofs/b.lean\n' > "$T/q.paths"
echo proofs/b.lean > "$T/need"

# 1. The heads cannot be listed: #101, #104 (no files listed) and #102, #105 (list proofs/b.lean, needed) fetched by name,
# 50 a fetch, then one at a time (#104 has no ref: the fetch of all four fails); #101, #102, #105 mapped from their
# heads, #104 "nohead", #103 (lists only proofs/c.lean) unread; the map partial
reset; touch "$T/lsfail"
map "$T/m1" || fail "1: map failed: $(cat "$T/m1.log")"
[[ $(files "$T/m1") == "proofs/a.lean	101 proofs/b.lean	102 proofs/b.lean	105 proofs/e.lean	105 " ]] || fail "1: map: $(files "$T/m1")"
[[ $(nums "$T/m1.missing") == "103 " && $(nums "$T/m1.nohead") == "104 " && -e $T/m1.partial ]] ||
  fail "1: missing $(nums "$T/m1.missing"), nohead $(nums "$T/m1.nohead"), partial $([[ -e $T/m1.partial ]] && echo yes || echo no)"
[[ $(head -1 "$T/pullfetch") == "101 102 104 105 " ]] || fail "1: the fetch by name: $(head -1 "$T/pullfetch")"
grep -q "open batches map: 3 of 4 batches that may hold these files read by name (1 with no head), the others unread" "$T/m1.log" ||
  fail "1: log: $(cat "$T/m1.log")"
[[ -e $T/ws.keep/.nohead ]] && fail "1: the kept nohead list written from a map whose heads were not listed"
# (each head as on GitHub now)
[[ $($REALGIT -C "$T/ws" rev-parse refs/batch/open/105) == $($REALGIT -C "$T/origin.git" rev-parse refs/pull/105/head) ]] || fail "1: #105's head"

# 2. #105 pushed again since with proofs/f.lean: read by name, its new head's files (a kept entry of the old one is not
# its entry)
( cd "$T/src"; $REALGIT checkout -q p105; echo f > proofs/f.lean; $REALGIT add -A; $REALGIT commit -qm "pr 105 again"; $REALGIT checkout -q main )
$REALGIT -C "$T/origin.git" fetch -q "$T/src" "+p105:refs/pull/105/head"
reset; touch "$T/lsfail"
map "$T/m2" || fail "2: map failed: $(cat "$T/m2.log")"
[[ $(files "$T/m2") == "proofs/a.lean	101 proofs/b.lean	102 proofs/b.lean	105 proofs/e.lean	105 proofs/f.lean	105 " ]] || fail "2: map: $(files "$T/m2")"

# 3. The fetches by name failing too (the network): every batch unread, as before (fail closed)
reset; touch "$T/lsfail" "$T/pullfail"
map "$T/m3" || fail "3: map failed: $(cat "$T/m3.log")"
[[ ! -s $T/m3 && $(nums "$T/m3.missing") == "101 102 103 104 105 " && -e $T/m3.partial ]] ||
  fail "3: map $(files "$T/m3"), missing $(nums "$T/m3.missing")"
# (a 429/5xx/timeout: one fetch only, no fetch one by one while GitHub refuses)
[[ $(grep -c . "$T/pullfetch") == 1 ]] || fail "3: $(grep -c . "$T/pullfetch") fetches by name after a refused chunk (want 1): $(tr '\n' '|' < "$T/pullfetch")"

# 4. Over BATCH_MAP_NAMED_MAX batches would be read by name: none (as before); 0: never
reset; touch "$T/lsfail"
BATCH_MAP_NAMED_MAX=3 map "$T/m4" || fail "4: map failed"
[[ ! -s $T/m4 && $(nums "$T/m4.missing") == "101 102 103 104 105 " && ! -e $T/pullfetch ]] || fail "4: map $(files "$T/m4"), missing $(nums "$T/m4.missing")"
grep -q "4 batches may hold these files while unread (over 3): none read by name" "$T/m4.log" || fail "4: log: $(cat "$T/m4.log")"
reset; touch "$T/lsfail"
BATCH_MAP_NAMED_MAX=0 map "$T/m4b" || fail "4b: map failed"
[[ ! -s $T/m4b && ! -e $T/pullfetch ]] || fail "4b: BATCH_MAP_NAMED_MAX=0: map $(files "$T/m4b")"

# 5. No needed paths (the loop's map): only the batches that list no files (#101, #104)
reset; touch "$T/lsfail"
WS=$T/ws BATCH_MAP_KEEP=$T/ws.keep build_open_paths "$T/q" "$T/m5" 2> "$T/m5.log" || fail "5: map failed: $(cat "$T/m5.log")"
[[ $(files "$T/m5") == "proofs/a.lean	101 " && $(nums "$T/m5.missing") == "102 103 105 " && $(nums "$T/m5.nohead") == "104 " ]] ||
  fail "5: map $(files "$T/m5"), missing $(nums "$T/m5.missing"), nohead $(nums "$T/m5.nohead")"

# 6. The heads listed: as before (every batch mapped, no fetch by name, not partial)
reset
map "$T/m6" || fail "6: map failed: $(cat "$T/m6.log")"
[[ $(files "$T/m6") == "proofs/a.lean	101 proofs/b.lean	102 proofs/b.lean	105 proofs/c.lean	103 proofs/e.lean	105 proofs/f.lean	105 " &&
   ! -s $T/m6.missing && $(nums "$T/m6.nohead") == "104 " && ! -e $T/m6.partial ]] ||
  fail "6: map $(files "$T/m6"), missing $(nums "$T/m6.missing"), nohead $(nums "$T/m6.nohead")"
grep -q "read by name" "$T/m6.log" && fail "6: read by name with the heads listed"

(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "open map named: all checks passed"
