#!/usr/bin/env bash
# .github/workflows/batch-pr.yml, a site lane's length (lane_s): the lanes end 36 minutes apart on the wall clock
# (SITE_LANE_STAGGER=1; off by default), never later than 200 minutes after the job's start. The lines are taken from the workflow itself
# and run with a clock of the test's own. No network.
# Run: bash tests/test_lane_stagger.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $*" >&2; exit 1; }
python3 -I - "$here/.github/workflows/batch-pr.yml" "$T/code" <<'P' || fail "batch-pr.yml"
import sys, yaml
steps = yaml.safe_load(open(sys.argv[1]))["jobs"]["batch"]["steps"]
s, = [x for x in steps if "bash tools/site_lane.sh" in x.get("run", "")]
assert s["env"]["SITE_LANE_STAGGER"] == "${{ vars.SITE_LANE_STAGGER || '0' }}", s["env"]
r = s["run"]; a = r.index('js=$(cat "$RUNNER_TEMP/job-start"'); b = r.index("SITE_BATCH_MAX=200 SITE_LANE_MINUTES=200", a)
open(sys.argv[2], "w").write(r[a:b])
P
code=$(cat "$T/code"); RUNNER_TEMP=$T; NOW=0; date() { echo "$NOW"; }
# len <lane> <job start> <seconds of set-up>: lane_s
len() { local js lane_s lane_e lane_p lane_b SHARD=$1; echo "$2" > "$T/job-start"; NOW=$(( $2 + $3 )); eval "$code" > "$T/said"; echo "$lane_s"; }
D=$(( 12960 * 138800 ))   # (a start of the cycle, 23 Dec 2026)
is() { local g; g=$(len "$1" $(( D + $2 )) "$3"); [[ $g == "$4" ]] || fail "$5: $1 at +$2 s, set-up $3 s: $g, want $4"; }
is site-0 3000 720 11280 "off by default"; is site-3 0 720 11280 "off by default"; is site-6 0 720 11280 "off by default"
SITE_LANE_STAGGER=1
is site-0 960 720 11280 "over 200 minutes to its time: the 200"; [[ ! -s $T/said ]] || fail "said: $(cat "$T/said")"
is site-0 3000 720 9240 "its own time"; grep -q "ends in 154 min" "$T/said" || fail "said: $(cat "$T/said")"
is site-3 0 720 5760 "its own time, three places on"
is site-3 $(( 6480 - 720 - 4500 )) 720 4500 "75 minutes to its time"
is site-3 $(( 6480 - 720 - 4499 )) 720 9899 "a second less: 126 minutes before the next one"
is site-3 $(( 6480 - 720 )) 720 11280 "right at its time: the 200"; is site-3 $(( 6480 - 721 )) 720 5401 "a second before it"
is site-0 0 11900 600 "a very slow set-up: 600 s, as before"
SITE_LANE_STAGGER=0; is site-0 3000 720 11280 "off"; is site-3 0 720 11280 "off"; SITE_LANE_STAGGER=1
is 0 3000 720 11280 "not a site lane"; is site-7 3000 720 11280 "no such lane"
# the seventh lane: half way between site-5 (10800) and site-0 (12960), never at site-0's time
is site-6 3000 720 8160 "its own time, half way between site-5 and site-0"
is site-6 $(( 11880 - 720 - 4500 )) 720 4500 "75 minutes to its time"
is site-6 $(( 11880 - 720 - 4499 )) 720 10979 "a second less: 108 minutes before the next one"
# any start, any set-up: never past the 200 minutes, never under 75
for (( s = 0; s < 12960; s += 211 )); do for i in 0 1 2 3 4 5 6; do for u in 300 720 3600; do
  g=$(len "site-$i" $(( D + s )) "$u"); (( g <= 12000 - u && g >= 4500 )) || fail "site-$i at +$s, set-up $u: $g"
done; done; done
# six lanes, and seven, started within 37 minutes (23 Dec, 10:58-11:35Z), 20 minutes from a lane's end to its next start: from the
# third end on, no two within 15 minutes of each other. Seven: from the ninth on (a lane whose time is just past its 200
# minutes comes to it a few minutes a run, and may pass site-6's once)
at=(0 180 360 660 1680 2220 900); lane=(3 1 0 4 2 5 6)
for nl in 6 7; do for off in 0 2000 4000 6000 8000 10000 12000; do
  ends=()
  for (( k = 0; k < nl; k++ )); do
    s=$(( D + off + at[k] ))
    for (( n = 0; n < (nl == 6 ? 3 : 9); n++ )); do e=$(( s + 720 + $(len "site-${lane[$k]}" "$s" 720) )); s=$(( e + 1200 )); done
    ends+=($(( (e - D) % 12960 )))
  done
  sorted=($(printf '%s\n' "${ends[@]}" | sort -n)); sorted+=($(( sorted[0] + 12960 )))
  for (( k = 0; k < nl; k++ )); do (( sorted[k + 1] - sorted[k] >= 900 )) || fail "ends together, $nl lanes, offset $off: ${sorted[*]}"; done
done; done
echo "ok: the site lanes' ends"
