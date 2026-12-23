#!/usr/bin/env bash
# .github/workflows/lanes-restart.yml: its one step, run with gh and sleep stubbed.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
python3 - "$T/step.sh" <<'P' || fail "workflow"
import sys, yaml
w = yaml.safe_load(open(".github/workflows/lanes-restart.yml")); on = w.get("on", w.get(True))
assert on["push"] == {"branches": ["main"], "paths": [".github/lanes-restart"]} and "workflow_dispatch" in on and len(on["schedule"]) == 1, on
assert w["permissions"] == {"actions": "write"}, w["permissions"]
j = w["jobs"]["start"]; assert list(w["jobs"]) == ["start"] and len(j["steps"]) == 1 and "refs/heads/main" in j["if"], j
s = j["steps"][0]; assert "${{" not in s["run"], "expressions go through env"
open(sys.argv[1], "w").write(s["run"])
b = yaml.safe_load(open(".github/workflows/batch-pr.yml"))
assert "batch-pr site lane {0}" in b["run-name"], b["run-name"]
P
mkdir "$T/bin"
# $T/runs: "<status> <conclusion or -> <ended, minutes ago> <minutes it ran> [event=<event>] <title>" (workflow_dispatch
# when not said), newest first, 100 a page, answered through the step's own --jq. LOST=<lane>: a dispatch of it makes the run, but the answer is an error
cat > "$T/bin/gh" <<'G'
#!/usr/bin/env bash
if [[ $1 == api ]]; then
  n=$(( $(cat "$T/reads" 2>/dev/null || echo 0) + 1 )); echo "$n" > "$T/reads"
  (( n > ${READ_FAILS:-0} )) || { echo "HTTP 429" >&2; exit 1; }
  page=1; [[ $2 =~ [?\&]page=([0-9]+) ]] && page=${BASH_REMATCH[1]}; echo "$page" >> "$T/pages"
  awk -v a=$(( page * 100 - 100 )) 'NR > a && NR <= a + 100' "$T/runs" |
  jq -Rn '{workflow_runs: [inputs | capture("^(?<st>\\S+) (?<co>\\S+) (?<ago>\\d+) (?<ran>\\d+) (event=(?<ev>\\S+) )?(?<ti>.*)$")
    | {status: .st, event: (.ev // "workflow_dispatch"), conclusion: (if .co == "-" then null else .co end), display_title: .ti,
       updated_at: (now - (.ago | tonumber) * 60 | todate), run_started_at: (now - ((.ago | tonumber) + (.ran | tonumber)) * 60 | todate)}]}' |
    jq -r "${!#}"; exit
fi
[[ "$1 $2 $3" == "workflow run batch-pr.yml" && "$*" == *"--ref main -f lane="* ]] || exit 9
all="$*"; lane=${all##*lane=}; again=${lane#"${lane%% *}"}; lane=${lane%% *}; echo "$lane" >> "$T/asked"; echo "ask $lane" >> "$T/log"
[[ -z $again || $again == " -f after_failure=1" ]] || exit 9
[[ ${REFUSE:-} != "$lane" ]] || exit 1
echo "$lane${again:+!}" >> "$T/started"
if [[ ${LOST:-} == "$lane" ]]; then sed -i "1i queued - 0 0 batch-pr site lane $lane" "$T/runs"; echo "HTTP 502" >&2; exit 1; fi
G
printf '#!/bin/sh\necho "sleep $1" >> "%s/log"\n' "$T" > "$T/bin/sleep"; chmod +x "$T/bin/"*; export T
# step <event> [<lanes> <gate workers> <variable>...]: GOT, the lanes started ("!": with after_failure=1)
step() { rm -f "$T"/{reads,asked,started,log,pages}; : > "$T/started"; : > "$T/log"; cp "$T/runs" "$T/runs.was"
  env PATH="$T/bin:$PATH" REPO=o/r GH_TOKEN=x EVENT="$1" LANE_COUNT="${2-6}" GATE_WORKERS="${3-4}" "${@:4}" bash -e "$T/step.sh" > "$T/out" 2>&1; RC=$?; GOT=$(tr '\n' ' ' < "$T/started"); mv "$T/runs.was" "$T/runs"; }
cat > "$T/runs" <<'R'
completed failure 5 2 batch-pr site lane site-3
completed failure 9 4 batch-pr site lane site-0
pending - 0 0 batch-pr site lane site-1
completed failure 20 12 batch-pr site lane site-1
completed success 30 215 batch-pr site lane site-5
completed failure 40 1 batch-pr site lane gate
in_progress - 0 60 batch-pr site lane site-2
completed failure 300 20 batch-pr site lane site-5
in_progress - 0 90 batch-pr
in_progress - 0 90 batch-pr site lane site-4
R
step push; [[ $RC == 0 && $GOT == "site-0 site-3 site-5 gate " ]] || fail "push: every stopped lane, batch-pr keeping its own second try ($RC, $GOT)"
step workflow_dispatch; [[ $GOT == "site-0 site-3 site-5 gate " ]] || fail "manual run ($GOT)"
step schedule; [[ $RC == 0 && $GOT == "site-0! site-3! gate! " ]] || fail "schedule: only the failed ones, marked after_failure=1 ($RC, $GOT)"
[[ $(paste -sd, "$T/log") == "ask site-0,sleep 60,ask site-3,sleep 60,ask gate" ]] || fail "the starts are a minute apart ($(paste -sd, "$T/log"))"
step push 7 0; [[ $GOT == "site-0 site-3 site-5 site-6 " ]] || fail "seven lanes ($GOT)"
step push 99 0; [[ $GOT == "site-0 site-3 site-5 " ]] || fail "over seven is six ($GOT)"
step push 2 0; [[ $GOT == "site-0 " ]] || fail "two lanes, no gate ($GOT)"
step push x 0; [[ $GOT == "site-0 " ]] || fail "a bad count is 2 ($GOT)"
step push 6 4 READ_FAILS=2; [[ $RC == 0 && $GOT == "site-0 site-3 site-5 gate " ]] || fail "the list read at the third try ($RC, $GOT)"
step push 6 4 READ_FAILS=3; [[ $RC == 1 && -z $GOT ]] || fail "an unreadable list starts nothing ($RC, $GOT)"
step push 6 4 REFUSE=site-0; [[ $RC == 1 && $GOT == "site-3 site-5 gate " && $(grep -c site-0 "$T/asked") == 3 ]] || fail "a refused start: 3 tries, the others started ($RC, $GOT)"
step schedule 6 4 LOST=site-3; [[ $RC == 0 && $GOT == "site-0! site-3! gate! " ]] || fail "a start whose answer was lost is not made twice ($RC, $GOT)"
echo "in_progress - 0 90 batch-pr" > "$T/runs"
step push 1 0; [[ $GOT == "site-0 " ]] || fail "a lane never seen is started by a push ($GOT)"
step schedule 1 0; [[ $RC == 0 && -z $GOT ]] || fail "but not by the schedule ($GOT)"

# the pause after failures in a row: none after one or two, 30 minutes after the third, 60 after the next ones, however
# many (never given up); a push does not wait
fails() { : > "$T/runs"; local i; for (( i = 0; i < $1; i++ )); do echo "completed failure $(( $2 + i * 60 )) 10 batch-pr site lane site-0" >> "$T/runs"; done; [[ -z ${3:-} ]] || echo "$3" >> "$T/runs"; }
for c in "1 1 yes" "2 1 yes" "3 29 no" "3 31 yes" "4 31 no" "4 59 no" "4 61 yes" "40 59 no" "40 61 yes"; do
  read -r k ago want <<< "$c"; fails "$k" "$ago"; step schedule 1 0
  [[ $RC == 0 && $GOT == "$([[ $want == yes ]] && echo "site-0! ")" ]] || fail "$k failures in a row, the last $ago min ago: want $want ($RC, $GOT)"
done
fails 40 1; step push 1 0; [[ $GOT == "site-0 " ]] || fail "a push does not wait ($GOT)"
# a run that worked ends the row: a success, or a failure after hours of work
fails 2 1 "completed success 400 215 batch-pr site lane site-0"; for i in 1 2 3; do echo "completed failure $(( 800 + i * 60 )) 10 batch-pr site lane site-0"; done >> "$T/runs"
step schedule 1 0; [[ $GOT == "site-0! " ]] || fail "failures before a run that worked are not counted ($GOT)"
for i in 0 1 2 3 4; do echo "completed failure $(( 1 + i * 220 )) 215 batch-pr site lane site-0"; done > "$T/runs"
step schedule 1 0; [[ $GOT == "site-0! " ]] || fail "failures after hours of work do not add a pause ($GOT)"

# a run that failed to start before its name was read ("batch-pr"): the lanes with no newer run are started, those that
# have one are left as they are
printf '%s\n' "completed success 5 210 batch-pr site lane site-1" "completed startup_failure 20 0 batch-pr" \
  "completed success 21 215 batch-pr site lane site-0" > "$T/runs"
step schedule 2 0; [[ $RC == 0 && $GOT == "site-0! " ]] || fail "a start that failed without the lane's name ($RC, $GOT)"
# such a run may be another lane's: it never puts off a lane whose own pause is over (four failures, the last 61 minutes
# ago), and one the loop's push or schedule started is no lane's at all
fails 4 61; sed -i '1i completed startup_failure 5 0 batch-pr' "$T/runs"; step schedule 1 0
[[ $RC == 0 && $GOT == "site-0! " ]] || fail "another start that failed put this lane's off ($RC, $GOT)"
for ev in push schedule; do
  printf '%s\n' "completed startup_failure 5 0 event=$ev batch-pr" "completed success 21 215 batch-pr site lane site-0" > "$T/runs"
  step schedule 1 0; [[ $RC == 0 && -z $GOT ]] || fail "a loop's run ($ev) that failed to start, taken for a lane's ($RC, $GOT)"
done
# a lane whose last run is past the first 100: found (failed: started again; still running: left alone), however
# many runs there are since, back to 72 hours ago; every lane on the first page: one page read
busy() { for (( i = 0; i < $1; i++ )); do echo "completed success $(( 5 + i )) 3 event=schedule batch-pr"; done; }
{ busy 130; echo "completed failure 400 5 batch-pr site lane site-0"; } > "$T/runs"
step schedule 1 0; [[ $RC == 0 && $GOT == "site-0! " ]] || fail "a failed lane past the first 100 runs ($RC, $GOT)"
{ busy 130; echo "in_progress - 0 400 batch-pr site lane site-0"; } > "$T/runs"
step push 1 0; [[ $RC == 0 && -z $GOT ]] || fail "a lane still running past the first 100 runs started twice ($RC, $GOT)"
{ busy 730; echo "completed failure 1200 5 batch-pr site lane site-0"; } > "$T/runs"
step schedule 1 0; [[ $RC == 0 && $GOT == "site-0! " ]] || fail "a failed lane past the first 700 runs ($RC, $GOT)"
{ busy 250; for (( i = 0; i < 400; i++ )); do echo "completed success $(( 4400 + i )) 3 event=schedule batch-pr"; done; } > "$T/runs"
step schedule 1 0; [[ $RC == 0 && -z $GOT && $(paste -sd, "$T/pages") == 1,2,3 ]] || fail "pages read, 72 hours back: $(paste -sd, "$T/pages") ($RC, $GOT)"
{ echo "completed success 9 200 batch-pr site lane site-0"; busy 130; } > "$T/runs"
step schedule 1 0; [[ $(paste -sd, "$T/pages") == 1 ]] || fail "one page is enough: $(paste -sd, "$T/pages")"
echo "ok: lanes-restart"
