#!/usr/bin/env bash
# Merge-step timings (17 Dec): tools/git_merge.sh writes gm_tick/gm_count lines to $OMA_GM_TICKS and
# tools/verdict_one.sh adds them to the run's Tphases (gm_ticks_merge, also from its EXIT trap). Measurement only.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
cd "$W"
# the two writers, as defined in git_merge.sh
eval "$(sed -n '/^gm_tick() {/,/^}/p;/^gm_count() {/,/^}/p' "$ROOT/tools/git_merge.sh")"
declare -F gm_tick >/dev/null
declare -F gm_count >/dev/null
# unset: no file, no error
unset OMA_GM_TICKS; gm_tick gmqueued; gm_count gmres OK; [[ ! -e gm_ticks ]]
# unwritable: no error, nothing on stderr
OMA_GM_TICKS="$W/no/such/dir/gm_ticks" gm_tick gmqueued 2> err.txt; [[ ! -s err.txt ]]
export OMA_GM_TICKS="$W/gm_ticks"
EPOCHSECONDS=1797460100 gm_tick gmqueued
gm_count gmres OK          # upper case and other characters are written as [a-z0-9_]
gm_count gmleadbuilt 12
gm_count gmx 'Mixed-Case;x'
# hostile or malformed lines are dropped by the reader
printf '%s\n' 'BAD 1797460100' 'gmy notanumber' '#gmz A;b' 'gmw 1797460150 extra' >> gm_ticks
# the reader, as defined in verdict_one.sh
eval "$(sed -n '/^gm_ticks_merge() {/,/^}/p' "$ROOT/tools/verdict_one.sh")"
declare -F gm_ticks_merge >/dev/null
T0=1797460000; TL=" pr=0 premerge=90"
gm_ticks_merge
want=" pr=0 premerge=90 gmqueued=100 gmres=ok gmleadbuilt=12 gmx=mixed_case_x"
[[ $TL == "$want" ]] || { echo "unexpected TL: $TL" >&2; exit 1; }
[[ ! -e gm_ticks ]]
# the whole line survives merger_loop.sh's Tphases filter (its regex, copied from the summary line)
grep -q "grep -m1 -oE '^T\[a-z_\]+=\[0-9 a-z_=\]+'" "$ROOT/tools/merger_loop.sh"
line="Tphases=${TL# } merged=101 end=105"
[[ $(grep -m1 -oE '^T[a-z_]+=[0-9 a-z_=]+' <<< "$line") == "$line" ]] || { echo "Tphases line cut" >&2; exit 1; }
# no file: TL unchanged
gm_ticks_merge; [[ $TL == "$want" ]]
# more than 128 lines: only the first 128 are read
for i in $(seq 1 150); do echo "gmq 1797460001"; done > gm_ticks
TL=""; gm_ticks_merge; n=$(grep -o 'gmq=' <<< "$TL" | wc -l); [[ $n == 128 ]]
# a run that exits inside the merge step still prints the ticks (EXIT trap; an exit, not a signal, so the result is fixed)
cat > run.sh <<EOS
set -euo pipefail
cd "$W"
T0=1797460000; TL=" pr=0"
tick() { TL="\$TL \$1=1"; }
$(sed -n '/^gm_ticks_merge() {/,/^}/p' "$ROOT/tools/verdict_one.sh")
$(grep -m1 "^trap '.*gm_ticks_merge" "$ROOT/tools/verdict_one.sh")
printf '%s\n' 'gmqueued 1797460100' '#gmres OK' > gm_ticks
printf '%s\n' 'gmheadfetch 1797460050' >> gm_ticks
exit 1
EOS
rc=0; out=$(bash run.sh) || rc=$?
[[ $rc == 1 ]] || { echo "exiting run returned $rc, expected 1" >&2; exit 1; }
[[ $out == *"Tphases=pr=0 gmqueued=100 gmheadfetch=50 end=1"* ]] || { echo "exiting run lost ticks: $out" >&2; exit 1; }
# every tick site is in place
for name in gmheadok gmheadfetch gmheadgot gmfilelock gmqueued gmlead gmleadrefs gmleadfetch gmleadpushed gmresult \
            gmrefsfetch gmrefsgot gmrefsfail gmslotfetch gmslotgot gmghfetch gmghgot gmghfail gmghmain gmslotsdone; do
  grep -q "gm_tick $name" "$ROOT/tools/git_merge.sh" || { echo "missing tick $name" >&2; exit 1; }
done
for name in gmleadreqs gmrefsheads gmleadlocal gmleadslot gmleadfile gmleadgh gmleadsmall gmleadok gmleadrule \
            gmleadalone gmleadkept gmres gmheadtries; do
  grep -q "gm_count $name" "$ROOT/tools/git_merge.sh" || { echo "missing count $name" >&2; exit 1; }
done
[[ $(grep -c '^        gm_ticks_merge$' "$ROOT/tools/verdict_one.sh") == 2 ]]
grep -q 'OMA_GM_TICKS="$PWD/gm_ticks"' "$ROOT/tools/verdict_one.sh"
# 22 Dec: the merge step's read of the pull request's head (fetch_head): a refusal is asked again, up to 5 tries with
# growing waits; a missing ref, or a call that may hold a lock (pool_allowed=0), once. A read that ends well leaves no
# refusal in the log (tools/merger_backoff.sh would count it), a failed one leaves the last answer there.
eval "$(sed -n '/^note_failfast() {/,/^}/p;/^fetch_head() {/,/^}/p' "$ROOT/tools/git_merge.sh")"
declare -F fetch_head >/dev/null
G=mockgit PR=7 pool_allowed=1
mockgit() {
  echo "$*" >> calls; local n; n=$(wc -l < calls)
  (( n > REFUSALS )) && return 0
  printf '%s\n' "$ANSWER" "attempt $n" >&2; return 128
}
sleep() { echo "$1" >> waits; }
try() { rm -f calls waits gm_ticks; rc=0; fetch_head > fetch.out 2> out.txt || rc=$?; n=$(wc -l < calls); }
R429="error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429"
want() {
  [[ "$rc $n" == "$1" ]] || { echo "fetch_head: $2: rc and tries '$rc $n', expected '$1'" >&2; exit 1; }
  # verdict_one.sh reads the merge commit ID from stdout.
  [[ ! -s fetch.out ]] || { echo "fetch_head: $2: unexpected stdout" >&2; cat fetch.out >&2; exit 1; }
  if (( rc )); then
    printf '%s\n' "$ANSWER" "attempt $n" | cmp - out.txt
  elif (( n > 1 )); then
    # A recovered fetch reports only the retry count, never the transient error.
    printf 'head fetch: refused %d times, then read\n' "$(( n - 1 ))" | cmp - out.txt
  fi
}
REFUSALS=0 ANSWER=$R429; try; want "0 1" "read at once"; [[ ! -e waits && ! -s out.txt && ! -e gm_ticks ]]
grep -qxF "fetch -q --no-tags --depth 1 origin refs/pull/7/head" calls
REFUSALS=3; try; want "0 4" "three refusals"; grep -qx '#gmheadtries 4' gm_ticks
i=0; while read -r w; do i=$(( i + 1 )); (( w >= 10 * i && w < 10 * i + 10 )); done < waits; [[ $i == 3 ]]
REFUSALS=99; try; want "1 5" "always refused"; [[ $(wc -l < waits) == 4 && ! -e gm_fetch.err ]]
for ANSWER in "fatal: unable to access 'https://github.com/x/': The requested URL returned error: 503" \
              "remote: This request was rate-limited due to too many requests." "fatal: early EOF"; do
  REFUSALS=1; try; want "0 2" "$ANSWER"
done
ANSWER="fatal: couldn't find remote ref refs/pull/7/head" REFUSALS=99; try; want "1 1" "no such ref"; [[ ! -e waits ]]
ANSWER=$R429 pool_allowed=0; try; want "1 1" "under a lock"
export OMA_FAILFAST_FILE="$W/ff"; pool_allowed=1 REFUSALS=1 ANSWER="fatal: gitmon refuses to schedule us: fail-fast:network"
try; want "0 2" "gitmon"; [[ $(wc -l < ff) == 1 ]]   # told to the dispatcher at once
unset -f sleep mockgit
echo "test_merger_gm_ticks: ok"
