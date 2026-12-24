#!/usr/bin/env bash
# tools/batch_lib.sh build_open_paths when GitHub refuses the fetch of the open batches' heads (HTTP 429, 22 Dec): the
# map stops at the first refusal (it used to go on with the next 50 heads, one refused fetch per 50 missing), the heads
# not fetched are unread (<map>.missing, the map partial), and the pause is kept with the file lists
# (<kept>/.throttled), so the next claim's process, or a job that restores the saved map, does not ask again before
# BATCH_MAP_THROTTLE_SECONDS. What an unread batch holds is then unknown, whatever its description lists: <map>.moved (the
# readers wait behind it: tests/test_batch_pr.sh 12e2b, tests/test_site_batch.sh 3k2). Any other failure of a chunk (a missing ref, a 5xx): the next chunks fetched, as before.
# Against a local bare repository as GitHub. Run: bash tests/test_open_map_throttle.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REPO=o/r GIT_TERMINAL_PROMPT=0 GIT_CONFIG_GLOBAL=/dev/null BATCH_MAP_RETRY_SLEEP=0
export BATCH_MAP_SHARE=0   # (the finished map is not published here: tests/test_open_heads.sh 19)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GH_TOKEN BATCH_HEADS_SHARE GIT_NO_LAZY_FETCH BATCH_MAP_THROTTLE_SECONDS SITE_HEADS_READ_SECONDS
export BATCH_MAP_REST=0   # (what Git alone does: the second road, over REST, is tests/test_open_map_rest.sh)
REALGIT=$(command -v git)
# git: each fetch of pull heads logged ($T/fetches: how many refs it asks for); the fetches from the $T/failfrom-th on
# (absent: none) fail with the message in $T/failwith; $T/other: the first one goes through while another map, beside it,
# is refused (its pause written); $T/lsfail: the heads cannot be listed
mkdir -p "$T/bin"; cat > "$T/bin/git" <<SH
#!/usr/bin/env bash
case " \$* " in *" ls-remote "*"refs/pull/*/head"*) [[ ! -e "$T/lsfail" ]] || { echo "fatal: Operation timed out" >&2; exit 128; } ;;
*" fetch "*"refs/pull/"*)
  if [[ -e "$T/other" ]]; then printf 'oma-throttled 1 %s\n' "\$(date +%s)" > "\$(cat "$T/other")/.throttled"; rm -f "$T/other"; fi
  grep -oE 'refs/pull/[0-9]+/head:' <<< "\$*" | wc -l >> "$T/fetches"
  if [[ -e "$T/failfrom" ]] && (( \$(wc -l < "$T/fetches") >= \$(cat "$T/failfrom") )); then cat "$T/failwith" >&2; exit 128; fi ;;
esac
exec $REALGIT "\$@"
SH
chmod +x "$T/bin/git"; export PATH="$T/bin:$PATH"
source "$here/tools/batch_lib.sh"
r429="fatal: unable to access 'https://github.com/o/r/': The requested URL returned error: 429"
fetches() { [[ ! -f $T/fetches ]] || tr '\n' ' ' < "$T/fetches"; }
count() { grep -c . "$1" 2>/dev/null || true; }
# map <name> <kept> [<needed paths>]: a new clone (a new runner), then the map
map() { rm -rf "$T/fetches" "$T/ws"; $REALGIT clone -q --filter=blob:none --no-checkout "file://$T/origin.git" "$T/ws" 2>/dev/null
  (WS=$T/ws BATCH_MAP_KEEP=$2 build_open_paths "$T/q" "$T/$1" ${3:+"$3"}) 2> "$T/$1.log" || fail "$1: map failed: $(cat "$T/$1.log")"; }

# origin: main, and 120 open batches #101 to #220, each with its own file (three fetches of 50, 50 and 20 heads)
$REALGIT init -q --bare -b main "$T/origin.git"; O=("$REALGIT" -C "$T/origin.git")
"${O[@]}" config uploadpack.allowFilter true; "${O[@]}" config uploadpack.allowAnySHA1InWant true
blob=$("${O[@]}" hash-object -w --stdin <<< x)
base=$("${O[@]}" commit-tree -m base "$(printf '100644 blob %s\tREADME\n' "$blob" | "${O[@]}" mktree)")
"${O[@]}" update-ref refs/heads/main "$base"
for n in $(seq 101 220); do
  t=$(printf '100644 blob %s\tREADME\n100644 blob %s\tp%s.lean\n' "$blob" "$blob" "$n" | "${O[@]}" mktree)
  echo "create refs/pull/$n/head $("${O[@]}" commit-tree -p "$base" -m "pr $n" "$t")"
done | "${O[@]}" update-ref --stdin
for n in $(seq 101 220); do echo "$n alice 2026-12-01T00:00:00Z"; done > "$T/q"

# 1. Nothing refused: every head fetched and mapped, 50 a fetch, no pause kept
map m1 "$T/k1"
[[ $(fetches) == "50 50 20 " && $(count "$T/m1") == 120 && ! -s $T/m1.missing && ! -e $T/m1.partial && ! -e $T/k1/.throttled ]] ||
  fail "1: fetches $(fetches), $(count "$T/m1") files, missing $(count "$T/m1.missing")"

# 2. Refused from the second fetch on: that one is the last; the first 50 mapped, the 70 others unread, the map partial
echo 2 > "$T/failfrom"; echo "$r429" > "$T/failwith"
map m2 "$T/k2"
[[ $(fetches) == "50 50 " ]] || fail "2: $(wc -l < "$T/fetches") fetches, want 2 (none after the refusal)"
[[ $(count "$T/m2") == 50 && $(count "$T/m2.missing") == 70 && -e $T/m2.partial && ! -s $T/m2.nohead ]] ||
  fail "2: $(count "$T/m2") files, missing $(count "$T/m2.missing"), nohead $(count "$T/m2.nohead")"
cmp -s <(sort "$T/m2.missing") <(sort "$T/m2.moved") || fail "2: the unread batches are not all taken as holding any file: $(count "$T/m2.moved")"

# 3. The next map from the same kept store (another process, a new clone), GitHub answering again: nothing asked during
# the pause, the 50 kept file lists used, the others still unread; the same from a store that the workflow pruned and
# saved, then restored by another job
rm -f "$T/failfrom"
map m3 "$T/k2"
[[ -z $(fetches) && $(count "$T/m3") == 50 && $(count "$T/m3.missing") == 70 && -e $T/m3.partial ]] ||
  fail "3: fetches '$(fetches)', $(count "$T/m3") files, missing $(count "$T/m3.missing")"
[[ $(count "$T/m3.moved") == 70 ]] || fail "3: during the pause, $(count "$T/m3.moved") of the 70 unread batches taken as holding any file"
grep -q "refused a fetch of heads" "$T/m3.log" || fail "3: no line says why: $(cat "$T/m3.log")"
WS=$T/ws BATCH_MAP_KEEP=$T/k2 prune_open_map > /dev/null; cp -a "$T/k2" "$T/k3"
map m3b "$T/k3"
[[ -z $(fetches) && $(count "$T/m3b.missing") == 70 ]] || fail "3b: the pause lost with the saved map: fetches '$(fetches)'"

# 4. The pause over: the rest fetched, the whole map, none left
printf 'oma-throttled 1 %s\n' "$(( $(date +%s) - 301 ))" > "$T/k2/.throttled"
map m4 "$T/k2"
[[ $(fetches) == "50 20 " && $(count "$T/m4") == 120 && ! -s $T/m4.missing && ! -s $T/m4.moved && ! -e $T/m4.partial && $(_map_cooldown "$T/k2") == 0 ]] ||
  fail "4: fetches $(fetches), $(count "$T/m4") files, missing $(count "$T/m4.missing")"

# 5. A pause that is damaged, dated ahead or a link, or BATCH_MAP_THROTTLE_SECONDS=0: no pause
mkdir -p "$T/k5"
for x in "oma-throttled 1 $(( $(date +%s) + 3600 ))" "oma-throttled 1 soon" "junk" ""; do
  printf '%s\n' "$x" > "$T/k5/.throttled"; [[ $(_map_cooldown "$T/k5") == 0 ]] || fail "5: '$x' is a pause"
done
printf 'oma-throttled 1 %s\n' "$(date +%s)" > "$T/k5/.throttled"
(( $(_map_cooldown "$T/k5") > 290 )) && [[ $(BATCH_MAP_THROTTLE_SECONDS=0 _map_cooldown "$T/k5") == 0 ]] || fail "5: the pause's length"
mv "$T/k5/.throttled" "$T/k5/x"; ln -s "$T/k5/x" "$T/k5/.throttled"; [[ $(_map_cooldown "$T/k5") == 0 ]] || fail "5: a link is a pause"

# 5b. Another map refused while this one's first fetch goes through: its pause stays, and stops this map too
mkdir -p "$T/k5b"; echo "$T/k5b" > "$T/other"
map m5b "$T/k5b"
[[ $(fetches) == "50 " && $(count "$T/m5b.missing") == 70 ]] && (( $(_map_cooldown "$T/k5b") > 0 )) ||
  fail "5b: fetches $(fetches), missing $(count "$T/m5b.missing"), a pause of $(_map_cooldown "$T/k5b") s left"

# 5c. The pause is written whole: a map reading while others write it never misses it
mkdir -p "$T/k5c"; declare -F _map_note_refused > /dev/null || _map_note_refused() { rm -rf -- "$1/.throttled"; printf 'oma-throttled 1 %s\n' "$(date +%s)" > "$1/.throttled"; }
_map_note_refused "$T/k5c"; ( for i in $(seq 1 150); do _map_note_refused "$T/k5c"; done ) & w=$!
bad=0; for i in $(seq 1 60); do (( $(_map_cooldown "$T/k5c") > 0 )) || bad=$(( bad + 1 )); done; wait "$w"
(( bad == 0 )) && [[ $(ls -A "$T/k5c") == .throttled ]] || fail "5c: the pause missed $bad times of 60 while written ($(ls -A "$T/k5c" | tr '\n' ' '))"

# 6. A chunk that fails otherwise (a ref GitHub does not have, a 5xx): no pause; tried again in halves, for a bad ref
# among good ones (tests/test_open_map_hold.sh), and at most 40 failed fetches a map when none goes through
for m in "fatal: couldn't find remote ref refs/pull/101/head" "fatal: unable to access 'x': The requested URL returned error: 503"; do
  echo 1 > "$T/failfrom"; echo "$m" > "$T/failwith"; rm -rf "$T/k6"
  map m6 "$T/k6"
  [[ $(fetches) == "50 25 12 "* && $(fetches | wc -w) == 40 && -e $T/m6.partial && ! -e $T/k6/.throttled ]] || fail "6: ($m) fetches $(fetches)"
done

# 7. A site's claim: its own batches first, refused: the others are not asked for either, all unread
for n in $(seq 101 220); do printf '%s\tp%s.lean\n' "$n" "$n"; done > "$T/q.paths"; echo p200.lean > "$T/need"
echo 1 > "$T/failfrom"; echo "$r429" > "$T/failwith"
map m7 "$T/k7" "$T/need"
[[ $(fetches) == "1 " && $(count "$T/m7.missing") == 120 && -e $T/m7.partial ]] || fail "7: fetches $(fetches), missing $(count "$T/m7.missing")"

# 8. The heads not listed (the network), then read by name and refused: one fetch, the pause kept, every batch unread and
# holding any file; the next map asks for none by name
rm -f "$T/q.paths"; touch "$T/lsfail"
map m8 "$T/k8"
[[ $(fetches) == "50 " && $(count "$T/m8.missing") == 120 && $(count "$T/m8.moved") == 120 ]] && (( $(_map_cooldown "$T/k8") > 0 )) ||
  fail "8: fetches $(fetches), missing $(count "$T/m8.missing"), any file $(count "$T/m8.moved"), a pause of $(_map_cooldown "$T/k8") s"
rm -f "$T/failfrom"
map m8b "$T/k8"
[[ -z $(fetches) && $(count "$T/m8b.missing") == 120 && $(count "$T/m8b.moved") == 120 ]] || fail "8b: during the pause, fetches by name: $(fetches)"
rm -f "$T/lsfail"

(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "open map throttle: all checks passed"
