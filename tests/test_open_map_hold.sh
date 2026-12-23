#!/usr/bin/env bash
# What an open batch that could not be read holds (22 Dec, round 2 of the review): never less than it should (its files
# are unknown, a later batch or receipt of someone else's waits), and never for ever.
# 1. the time running out after a refusal: it holds any file, whatever its description lists (tools/batch_lib.sh);
# 2. the map kept after a failed build (tools/batch_pr.sh keep_last_map): a batch pushed again since is unread;
# 3. one head that no fetch gives: the 49 others of its fetch read, the map not partial for it; and how many fetches;
# 4. a map partial at every pass: the wait ends all the same, and not before its time.
# Run: bash tests/test_open_map_hold.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REPO=o/r GIT_TERMINAL_PROMPT=0 GIT_CONFIG_GLOBAL=/dev/null BATCH_MAP_RETRY_SLEEP=0 BATCH_MAP_REST=0
export BATCH_MAP_SHARE=0   # (the finished map is not published here: tests/test_open_heads.sh 19)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GH_TOKEN BATCH_HEADS_SHARE GIT_NO_LAZY_FETCH BATCH_MAP_THROTTLE_SECONDS SITE_HEADS_READ_SECONDS BATCH_PARTIAL_HOLD_MINUTES
REALGIT=$(command -v git)
# git: each fetch of pull heads logged; $T/bad: a fetch that names one of these refs fails with the message in
# $T/failwith; $T/down: every one does; $T/slow: the first merge-base takes that many seconds
mkdir -p "$T/bin"; cat > "$T/bin/git" <<SH
#!/usr/bin/env bash
case " \$* " in *" fetch "*"refs/pull/"*) echo x >> "$T/fetches"
  if [[ -e "$T/down" ]] || { [[ -s "$T/bad" ]] && grep -oE 'refs/pull/[0-9]+/head:' <<< "\$*" | grep -qxFf "$T/bad"; }; then cat "$T/failwith" >&2; exit 128; fi ;;
*" merge-base "*) if [[ -e "$T/slow" ]]; then sleep "\$(cat "$T/slow")"; rm -f "$T/slow"; fi ;;
esac
exec $REALGIT "\$@"
SH
chmod +x "$T/bin/git"; export PATH="$T/bin:$PATH"
source "$here/tools/batch_lib.sh"
nums() { sort -n "$1" 2>/dev/null | tr '\n' ' '; }
fetches() { if [[ -f $T/fetches ]]; then wc -l < "$T/fetches"; else echo 0; fi; }
newws() { rm -rf "$T/ws" "$T/fetches"; $REALGIT clone -q --filter=blob:none --no-checkout "file://$T/origin.git" "$T/ws" 2>/dev/null; }
map() { newws; (WS=$T/ws BATCH_MAP_KEEP=$2 build_open_paths "$T/q" "$T/$1" ${3:+"$3"}) 2> "$T/$1.log" || fail "$1: map failed: $(cat "$T/$1.log")"; }
# origin: main, and 60 open batches #101 to #160, each with its own file
$REALGIT init -q --bare -b main "$T/origin.git"; O=("$REALGIT" -C "$T/origin.git")
"${O[@]}" config uploadpack.allowFilter true; "${O[@]}" config uploadpack.allowAnySHA1InWant true
blob=$("${O[@]}" hash-object -w --stdin <<< x)
base=$("${O[@]}" commit-tree -m base "$(printf '100644 blob %s\tREADME\n' "$blob" | "${O[@]}" mktree)")
"${O[@]}" update-ref refs/heads/main "$base"
push() { local n=$1 t x; shift; t=$({ printf '100644 blob %s\tREADME\n' "$blob"; for x in "$@"; do printf '100644 blob %s\t%s\n' "$blob" "$x"; done; } | "${O[@]}" mktree)
  "${O[@]}" update-ref "refs/pull/$n/head" "$("${O[@]}" commit-tree -p "$base" -m "pr $n" "$t")"; }
for n in $(seq 101 160); do push "$n" "p$n.lean"; echo "$n u$n 2026-12-01T00:00:00Z"; done > "$T/q"

# 1. A site claim, GitHub refusing the second fetch, its time spent while the heads of the first are read: every batch
# left unread holds any file, those too that were fetched and not read; not refused: as their description says, as before
for n in $(seq 101 160); do printf '%s\tdescribed%s.lean\n' "$n" "$n"; done > "$T/q.paths"; echo described101.lean > "$T/need"
echo "fatal: The requested URL returned error: 429" > "$T/failwith"; echo refs/pull/155/head: > "$T/bad"
_heads_left() { [[ ${1:-} != 60 || ! -e $T/late ]] || { local k; k=$(cat "$T/late"); if (( k <= 0 )); then return 1; fi; echo $(( k - 1 )) > "$T/late"; }; echo "$1"; }
echo 6 > "$T/late"; map m1 "$T/k1" "$T/need"
[[ -s $T/m1 && $(count=$(grep -c . "$T/m1.missing"); echo "$count") -gt 40 && -e $T/m1.partial ]] || fail "1: $(wc -l < "$T/m1") files, missing $(wc -l < "$T/m1.missing"): $(cat "$T/m1.log")"
cmp -s <(sort "$T/m1.missing") <(sort "$T/m1.moved") || fail "1: $(wc -l < "$T/m1.missing") unread after a refusal, only $(wc -l < "$T/m1.moved") hold any file"
rm -f "$T/bad" "$T/late"; echo 6 > "$T/late"; map m1b "$T/k1b" "$T/need"; [[ -s $T/m1b.missing && ! -s $T/m1b.moved ]] || fail "1b: not refused: $(wc -l < "$T/m1b.moved") hold any file"
rm -f "$T/late" "$T/q.paths"; source "$here/tools/batch_lib.sh"

# 2. tools/batch_pr.sh keep_last_map, after a build that listed the heads and could not read main: #102 pushed again, with
# one more file: unread, its old files gone from the map; #103 closed; #161 new; #104 had no head and has one now; #105
# has none, as before; the others as they were. The heads not listed: nothing is kept
BC=$T/bc; sed -n '/^    keep_last_map() {/,/^    }$/p' "$here/tools/batch_pr.sh" > "$T/keep.sh"; [[ -s $T/keep.sh ]] && source "$T/keep.sh" || fail "2: no keep_last_map"
h104=$("${O[@]}" rev-parse refs/pull/104/head); for n in 104 105; do "${O[@]}" update-ref -d "refs/pull/$n/head"; done
grep -E '^(10[1-9]) ' "$T/q" > "$BC.queue"; newws; WS=$T/ws BATCH_MAP_KEEP=$T/k2 build_open_paths "$BC.queue" "$BC.open-paths" 2>/dev/null || fail "2: the first map"
[[ $(nums "$BC.open-paths.nohead") == "104 105 " ]] || fail "2: no head: $(nums "$BC.open-paths.nohead")"
for x in "" .missing .nohead .heads; do cp "$BC.open-paths$x" "$BC.open-paths.good$x"; done; cp "$BC.queue" "$BC.open-paths.good.queue"
push 102 p102.lean added.lean; push 161 p161.lean; "${O[@]}" update-ref refs/pull/104/head "$h104"; sed -i '/^103 /d' "$BC.queue"; echo "161 u161 2026-12-01T00:00:00Z" >> "$BC.queue"
rm -f "$BC.open-paths.heads" "$BC.open-paths.unheard"; newws; $REALGIT -C "$T/ws" update-ref -d refs/remotes/origin/main; $REALGIT -C "$T/ws" symbolic-ref HEAD refs/heads/none; "${O[@]}" update-ref -d refs/heads/main
! WS=$T/ws BATCH_MAP_KEEP=$T/k2 build_open_paths "$BC.queue" "$BC.open-paths" 2>/dev/null || fail "2: a map without main"
"${O[@]}" update-ref refs/heads/main "$base"; keep_last_map || fail "2: nothing kept"
[[ $(cut -f1 "$BC.open-paths" | sort | tr '\n' ' ') == "p101.lean p106.lean p107.lean p108.lean p109.lean " ]] || fail "2: kept $(cut -f1 "$BC.open-paths" | sort | tr '\n' ' ')"
[[ $(nums "$BC.open-paths.missing") == "102 104 161 " && $(nums "$BC.open-paths.nohead") == "105 " && -e $BC.open-paths.partial ]] || fail "2: unread $(nums "$BC.open-paths.missing"), no head $(nums "$BC.open-paths.nohead")"
f=$(open_unread_firsts "$BC.open-paths" "$BC.queue"); open_unread_before "$f" "$BC.open-paths" 106 u106 2026-12-01T00:00:00Z && [[ $OPEN_UNREAD_BY == 102 ]] || fail "2: #106 goes before #102 is read again ($f)"
printf '101\n' > "$BC.open-paths.unheard"; sed -i '/pull\/101\//d' "$BC.open-paths.heads"; keep_last_map; [[ $(nums "$BC.open-paths.missing") == "101 102 104 161 " ]] || fail "2b: a head not known now: unread $(nums "$BC.open-paths.missing")"
rm -f "$BC.open-paths.heads"; ! keep_last_map 2>/dev/null || fail "2c: kept without this pass's heads"
"${O[@]}" update-ref refs/pull/105/head "$h104"; "${O[@]}" update-ref -d refs/pull/161/head

# 3. #120 cannot be fetched (its objects refused, not a 429): only it unread, the map whole; few fetches; the same when
# the fetch says there is no such ref, just listed (never "no head", which holds nothing); every fetch failing: the map partial, and no more than BATCH_MAP_SPLIT_MAX fail
echo refs/pull/120/head: > "$T/bad"; echo "error: Server does not allow request for unadvertised object" > "$T/failwith"
map m3 "$T/k3"; [[ $(nums "$T/m3.missing") == "120 " && ! -e $T/m3.partial && ! -s $T/m3.moved ]] || fail "3: unread $(nums "$T/m3.missing"), partial $(ls "$T/m3.partial" 2>/dev/null), any file $(nums "$T/m3.moved")"
(( $(fetches) <= 14 )) || fail "3: $(fetches) fetches for one bad ref"
echo "fatal: couldn't find remote ref refs/pull/120/head" > "$T/failwith"; map m3b "$T/k3b"; [[ $(nums "$T/m3b.missing") == "120 " && ! -s $T/m3b.nohead && ! -e $T/m3b.partial ]] || fail "3b: unread $(nums "$T/m3b.missing"), no head $(nums "$T/m3b.nohead")"
echo "fatal: the remote end hung up unexpectedly" > "$T/failwith"; touch "$T/down"; BATCH_MAP_SPLIT_MAX=9 map m3c "$T/k3c"
[[ $(fetches) == 9 && -e $T/m3c.partial && $(wc -l < "$T/m3c.missing") == 60 ]] || fail "3c: $(fetches) fetches, $(wc -l < "$T/m3c.missing") unread"; rm -f "$T/down"

# 4. The same head unread at every map, each one partial (nothing else to fetch, GitHub down): a batch opened after it
# waits; once no map has read it for a day, one opened over 120 hours ago goes on, one opened since still waits; not on
# one old sighting only; another one unread for less than a day holds both; read once: from the start
echo refs/pull/120/head: > "$T/bad"; now=$(date +%s)
hold() { local f rc=0; f=$(open_unread_firsts "$T/$1" "$T/q"); open_unread_before "$f" "$T/$1" "$2" me "$3" || rc=$?; echo "$rc $OPEN_UNREAD_BY"; }
old=$(( now - 121 * 3600 )); young=$(( now - 119 * 3600 ))
map m4 "$T/k3"; [[ -e $T/m4.partial && $(nums "$T/m4.missing") == "120 " && $(hold m4 150 $old) == "0 120" ]] || fail "4: $(nums "$T/m4.missing"), #150: $(hold m4 150 $old)"
back() { awk -v s="$1" 'NR > 1 { $2 -= s; $3 -= 1800 } 1' "$T/k3/.unread" > "$T/u" && mv "$T/u" "$T/k3/.unread"; }
back 86000; map m4b "$T/k3"; [[ $(hold m4b 150 $old) == "0 120" ]] || fail "4b: before its day is over: $(hold m4b 150 $old)"
back 500; map m4c "$T/k3"; [[ $(hold m4c 150 $old) == "2 120" && $(hold m4c 150 $young) == "0 120" && $(hold m4c 119 $old) == "1 " ]] || fail "4c: after a day: $(hold m4c 150 $old), $(hold m4c 150 $young)"
(WS=$T/ws BATCH_MAP_KEEP=$T/k3 prune_open_map > /dev/null); map m4d "$T/k3"; [[ $(hold m4d 150 $old) == "2 120" ]] || fail "4d: the time lost with the saved map: $(hold m4d 150 $old)"
echo refs/pull/130/head: >> "$T/bad"; rm -f "$T/k3/$("${O[@]}" rev-parse refs/pull/130/head)"; map m4e "$T/k3"
[[ $(nums "$T/m4e.missing") == "120 130 " && $(hold m4e 150 $old) == "0 130" && $(hold m4e 125 $old) == "2 120" ]] || fail "4e: $(nums "$T/m4e.missing"): $(hold m4e 150 $old), $(hold m4e 125 $old)"
: > "$T/bad"; map m4f "$T/k3"; [[ ! -s $T/m4f.missing && ! -e $T/m4f.partial && ! -e $T/k3/.unread ]] || fail "4f: read: $(nums "$T/m4f.missing")"
# (4g) the dates of a former job: this job must have left it unread for 30 minutes too, so a refusal just after a restore
# lets nothing pass. (4i) last seen over 6 hours ago: from the start, whatever its first date
seen() { printf 'oma-unread 2 %s\n120 %s %s %s\n' "$1" "$(( now - 200000 ))" "$(( now - $2 - 2000 ))" "$(( now - $2 ))"; }
sooner() { awk 'NR > 1 { $3 -= 1800 } 1' "$1" > "$T/u" && mv "$T/u" "$1"; }   # this job's first sight of it, 30 minutes earlier
echo refs/pull/120/head: > "$T/bad"; h120=$("${O[@]}" rev-parse refs/pull/120/head)
kept() { rm -rf "$1"; cp -r "$T/k3" "$1"; rm -f "$1/$h120" "$1/.unread" "$1/.nohead"; }   # the others' file lists, not #120's
kept "$T/k4g"; seen old-job 600 > "$T/k4g/.unread"; map m4g "$T/k4g"
[[ -e $T/m4g.partial && $(hold m4g 150 $old) == "0 120" && ! -s $T/m4g.expired ]] || fail "4g: one map of this job: $(hold m4g 150 $old), $(cat "$T/m4g.expired")"
map m4g "$T/k4g"; [[ $(hold m4g 150 $old) == "0 120" ]] || fail "4g: two maps at once: $(hold m4g 150 $old)"
sooner "$T/k4g/.unread"; map m4g "$T/k4g"
[[ $(nums "$T/m4g.missing") == "120 " && $(hold m4g 150 $old) == "2 120" ]] || fail "4g: 30 minutes later: $(nums "$T/m4g.missing"), $(hold m4g 150 $old)"
seen here 600 > "$T/k4g/.unread"; map m4i "$T/k4g"; [[ $(hold m4i 150 $old) == "2 120" ]] || fail "4i: last seen 10 minutes ago: $(hold m4i 150 $old)"
seen here 22000 > "$T/k4g/.unread"; map m4i "$T/k4g"; [[ $(hold m4i 150 $old) == "0 120" ]] || fail "4i: last seen 6 hours ago: $(hold m4i 150 $old)"
for x in "junk" "oma-unread 1"$'\n'"120 $(( now - 200000 )) $(( now - 9000 )) $now" "oma-unread 2 here"$'\n'"120 $(( now - 200000 )) $(( now - 9000 )) $(( now + 9000 ))" "oma-unread 2 here"$'\n'"120 soon $(( now - 9000 )) $now"; do
  printf '%s\n' "$x" > "$T/k4g/.unread"; map m4h "$T/k4g"; [[ ! -s $T/m4h.expired ]] || fail "4h: a damaged file ends a wait: $x"; done

# 5. From job to job (batch-pr.yml): GitHub refuses, so the map's own save is never made; the dates still travel, and the
# wait ends in the job that is running after a day. A job that read them all clears the list; one with nothing to say
# saves nothing.
step=$(python3 - "$here/.github/workflows/batch-pr.yml" <<'PY'
import sys, yaml
for j in yaml.safe_load(open(sys.argv[1]))["jobs"].values():
    for s in j.get("steps", []):
        if s.get("id") == "open_unread": print(s["run"])
PY
) ; [[ -n $step ]] || fail "5: batch-pr.yml does not save how long batches were left unread"
job() {  # $1 its name, $2 the save it restores (its key), $3 maps it builds, the last one 30 minutes after the others: $KEY, the key it saves under ("" none)
  local i; export BATCH_UNREAD_KEEP=$T/u5 BATCH_UNREAD_JOB=$1; rm -rf "$T/u5"; kept "$T/k5.$1"; mkdir -p "$T/u5"; KEY=""
  [[ -z $2 ]] || cp "$T/save.$2" "$T/u5/.unread"
  for (( i = 0; i < $3; i++ )); do (( i == 0 || i < $3 - 1 )) || sooner "$T/u5/.unread"; map "m5$1" "$T/k5.$1"; done
  : > "$T/out5"; MATCHED=$2 GITHUB_OUTPUT=$T/out5 bash -e -o pipefail -c "$step" > /dev/null || fail "5: the step failed in job $1"
  KEY=$(sed -n 's/^key=//p' "$T/out5"); [[ -z $KEY ]] || cp "$T/u5/.unread" "$T/save.$KEY"
  unset BATCH_UNREAD_KEEP BATCH_UNREAD_JOB
}
older() { awk -v s="$1" 'NR > 1 { $2 -= s } 1' "$T/save.$KEY" > "$T/u" && mv "$T/u" "$T/save.$KEY"; }
job A "" 3; [[ $KEY == oma-open-unread-v1-A-n1 && $(hold m5A 150 $old) == "0 120" ]] || fail "5: job A: saved as '$KEY', $(hold m5A 150 $old)"
older 90000; k=$KEY; job B "$k" 1; [[ $(hold m5B 150 $old) == "0 120" && $(sed -n 2p "$T/save.$KEY") == "$(sed -n 2p "$T/save.$k" | cut -d' ' -f1,2) "* ]] || fail "5: job B's first map ends the wait"
job C "$KEY" 3; [[ $(hold m5C 150 $old) == "2 120" && $(hold m5C 150 $young) == "0 120" ]] || fail "5: job C, a day later: $(hold m5C 150 $old)"
k=$KEY; job D "$k" 0; [[ -z $KEY ]] || fail "5: a job without a map saved $KEY"
: > "$T/bad"; job E "$k" 1; [[ $KEY == oma-open-unread-v1-E-n0 ]] || fail "5: all read: saved as '$KEY'"
k=$KEY; job F "$k" 1; [[ -z $KEY ]] || fail "5: nothing unread, before or now: saved $KEY"

(( FAILS == 0 )) || { echo "$FAILS failures"; exit 1; }
echo "open map hold: all checks passed"
