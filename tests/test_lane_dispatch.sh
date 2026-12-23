#!/usr/bin/env bash
# tools/lane_dispatch.sh check: a site lane's run just dispatched, checked once ~60 s on; a run that failed to start
# (conclusion startup_failure, 18 Dec: site-1's runs 50392479953 and 50361950902) dispatched again ONCE. Against a stub
# gh: "run list" answers $T/runs.json through the script's --jq filter, "workflow run" is recorded. Checks: the new run
# queued, in progress or a success: nothing more; startup_failure, named for the lane or for no lane: dispatched again
# once with the same arguments; named for another lane, or created before the dispatch: not; a run of the lane queued or
# running meanwhile: not; this run itself never counted; the runs unreadable, the dispatch again failing, bad arguments:
# a line in the log, exit 0, nothing more; the wait until LANE_DISPATCH_CHECK_SECONDS after the dispatch.
# Run: bash tests/test_lane_dispatch.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
mkdir -p "$T/bin"
cat > "$T/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ \$1 == run && \$2 == list ]]; then echo x >> "$T/lists"; [[ -r "$T/runs.json" ]] || exit 1; jq -r "\${!#}" "$T/runs.json"; exit \$?; fi
if [[ \$1 == workflow && \$2 == run ]]; then echo "\$*" >> "$T/dispatched"; [[ -e "$T/dispatchfail" ]] && exit 1; exit 0; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
printf '#!/usr/bin/env bash\necho "$1" >> "%s"\n' "$T/slept" > "$T/bin/sleep"
chmod +x "$T/bin/gh" "$T/bin/sleep"; export PATH="$T/bin:$PATH" REPO=o/r RUN_ID=9 LANE_DISPATCH_CHECK_SECONDS=0
iso() { date -u -d "@$1" +%Y-%m-%dT%H:%M:%SZ; }
now=$(date +%s); d0=$(( now - 5 )); new=$(iso "$now"); old=$(iso $(( now - 600 )))
run() { printf '{"databaseId": %s, "status": "%s", "conclusion": "%s", "displayTitle": "%s", "createdAt": "%s"}' "$1" "$2" "$3" "$4" "${5:-$new}"; }
runs() { printf '[%s]\n' "$(IFS=,; echo "$*")" > "$T/runs.json"; }
check() { rm -f "$T/dispatched" "$T/slept" "$T/lists"; RC=0; bash "$here/tools/lane_dispatch.sh" check "$@" > "$T/out" 2>&1 || RC=$?; }
dispatched() { cat "$T/dispatched" 2>/dev/null; }
L0='batch-pr site lane site-0'

# 1. the new run queued, in progress, completed with success: nothing more (this run itself, in progress, not counted)
for c in "queued " "in_progress " "pending " "completed success"; do
  read -r st co <<< "$c"; runs "$(run 9 in_progress '' "$L0" "$new")" "$(run 10 "$st" "${co:-}" "$L0")"
  check site-0 "$d0" -f lane=site-0
  (( RC == 0 )) && [[ -z $(dispatched) ]] && grep -q "site-0: its new run is $st" "$T/out" || fail "1 $c: rc $RC, $(dispatched) ($(cat "$T/out"))"
done
# 2. startup_failure, named for the lane: dispatched again once, the same arguments
runs "$(run 9 in_progress '' "$L0" "$old")" "$(run 10 completed startup_failure "$L0")"
check site-0 "$d0" -f lane=site-0 -f empties=2
(( RC == 0 )) && [[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main -f lane=site-0 -f empties=2" ]] && grep -q "dispatched again (once)" "$T/out" ||
  fail "2: rc $RC, $(dispatched) ($(cat "$T/out"))"
# 2b. named for no lane (failed before its run-name was read): dispatched again
for ti in batch-pr .github/workflows/batch-pr.yml ""; do
  runs "$(run 10 completed startup_failure "$ti")"; check site-1 "$d0" -f lane=site-1
  [[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main -f lane=site-1" ]] || fail "2b '$ti': $(dispatched) ($(cat "$T/out"))"
done
# 3. not again: another lane's startup_failure; one created before the dispatch; a run of the lane queued or running meanwhile
runs "$(run 10 completed startup_failure 'batch-pr site lane site-1')"; check site-0 "$d0" -f lane=site-0
[[ -z $(dispatched) ]] && grep -q "no run of it seen since the dispatch" "$T/out" || fail "3a: $(dispatched) ($(cat "$T/out"))"
runs "$(run 10 completed startup_failure "$L0" "$old")"; check site-0 "$d0" -f lane=site-0
[[ -z $(dispatched) ]] || fail "3b: an old startup_failure dispatched again: $(dispatched)"
runs "$(run 10 completed startup_failure "$L0")" "$(run 11 queued '' "$L0" "$old")"; check site-0 "$d0" -f lane=site-0
[[ -z $(dispatched) ]] && grep -q "a run of the lane is queued: not dispatched again" "$T/out" || fail "3c: $(dispatched) ($(cat "$T/out"))"
# (a lane run of another kind of failure, or nothing new: left as it is)
runs "$(run 10 completed failure "$L0")"; check site-0 "$d0" -f lane=site-0; [[ -z $(dispatched) ]] || fail "3d: a failure dispatched again"
runs; check gate "$d0" -f lane=gate; (( RC == 0 )) && [[ -z $(dispatched) ]] || fail "3e: nothing seen: $(dispatched)"
# 4. the runs unreadable, the dispatch again failing, bad arguments: a line, exit 0, nothing more
rm -f "$T/runs.json"; check site-0 "$d0" -f lane=site-0
(( RC == 0 )) && [[ -z $(dispatched) ]] && grep -q "could not be read: the dispatch left as it is" "$T/out" || fail "4a: rc $RC ($(cat "$T/out"))"
runs "$(run 10 completed startup_failure "$L0")"; : > "$T/dispatchfail"; check site-0 "$d0" -f lane=site-0
(( RC == 0 )) && [[ $(dispatched | wc -l) == 1 ]] && grep -q "the dispatch again failed" "$T/out" || fail "4b: rc $RC, $(dispatched) ($(cat "$T/out"))"
rm -f "$T/dispatchfail"
for bad in "site-x $d0" "site-0 junk" "'' $d0"; do
  eval "check $bad -f lane=site-0"; (( RC == 0 )) && [[ -z $(dispatched) && ! -e $T/lists ]] || fail "4c '$bad': rc $RC, $(dispatched)"
done
REPO="a b" check site-0 "$d0"; (( RC == 0 )) && [[ ! -e $T/lists ]] || fail "4d: a bad repository read"
check; (( RC == 0 )) || fail "4e: no arguments: rc $RC"
# 5. the wait: until LANE_DISPATCH_CHECK_SECONDS after the dispatch (none once past it, never more than it)
runs "$(run 10 queued '' "$L0")"
LANE_DISPATCH_CHECK_SECONDS=60 check site-0 "$now" -f lane=site-0
s=$(cat "$T/slept" 2>/dev/null); [[ $s =~ ^[0-9]+$ ]] && (( s >= 55 && s <= 60 )) || fail "5a: slept '$s'"
LANE_DISPATCH_CHECK_SECONDS=60 check site-0 $(( now - 100 )) -f lane=site-0; [[ ! -e $T/slept ]] || fail "5b: slept $(cat "$T/slept")"
LANE_DISPATCH_CHECK_SECONDS=60 check site-0 $(( now + 9999 )) -f lane=site-0; [[ $(cat "$T/slept" 2>/dev/null) == 60 ]] || fail "5c: slept $(cat "$T/slept" 2>/dev/null)"

(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "lane dispatch: all checks passed"
