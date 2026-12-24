#!/usr/bin/env bash
# (21-22 Dec: GitHub's 429s killed all six shards before work.) The workflow's own bash blocks, with gh, compression
# and sleep stubbed: compressed cache accounting, no eviction without room, checkout spacing and one setup restart.
# No network, PyYAML or multi-GB fixture needed; a tiny real tar/zstd measurement is checked too when zstd is installed.
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
Y=$ROOT/.github/workflows/batch-pr.yml
T=$(mktemp -d) || exit 1
trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
block() { # job, step name (no YAML package needed)
  awk -v job="$1" -v name="$2" '
    /^  [a-z_]+:$/ { in_job = ($0 == "  " job ":") }
    /^      - / { if (on) exit; on = in_job && ($0 == "      - name: " name) }
    on { print }
  ' "$Y"
}
script() {
  block "$1" "$2" | awk '/^        run: \|$/ { on = 1; next } on && /^          / { print substr($0, 11); next } on { exit }' |
    sed 's/\${{ github.repository }}/o\/r/g; s/\${{ github.run_id }}/9/g' > "$T/$3.sh"
  [[ -s $T/$3.sh ]] || fail "missing script: $2"
  bash -n "$T/$3.sh" || fail "bash syntax: $2"
}
script batch "Stagger the checkout" checkout
script batch "The job's start" start
script batch "Stagger the loop's start" stagger
script batch "Work directory" workdir
sed "s|/mnt/oma|$T/mnt/oma|g" "$T/workdir.sh" > "$T/workdir.local"; mv "$T/workdir.local" "$T/workdir.sh"
script site_claim "Stagger the checkout" split_checkout
script batch "Room for main's cached clone" room
script batch "Drop older saves of main's clone" drop
script setup_retry "Start the loop after failed setup" retry
awk '/^  setup_retry:$/ { on = 1; next } on && /^  [a-z_]+:$/ { exit } on { print }' "$Y" > "$T/retry.block"

# The retry condition itself, including all the ways this must NOT become a six-shard or repeated-failure storm.
python3 -I - "$T/retry.block" <<'PY' || fail "retry condition"
import re, sys
text = open(sys.argv[1]).read()
expr = re.search(r"^    if: \$\{\{ (.*) \}\}$", text, re.M).group(1)
base = {"always()": True, "cancelled()": False, "needs.batch.result": "failure",
        "inputs.lane": "", "inputs.pr": "",
        "inputs.dry_run": False, "inputs.credit_only": False, "inputs.site_release": "",
        "inputs.after_failure": "", "format('{0}', github.run_attempt)": "1"}
def eligible(**change):
    e = expr
    for k, v in {**base, **change}.items():
        e = e.replace(k, repr(v))
    e = re.sub(r"!(?!=)", " not ", e.replace("&&", " and ").replace("||", " or "))
    return bool(eval(e.strip(), {"__builtins__": {}}, {}))
assert eligible()
for k, values in {
    "cancelled()": [True], "needs.batch.result": ["success", "skipped", "cancelled"],
    "inputs.lane": ["site-0", "gate"], "inputs.pr": ["123"], "inputs.dry_run": [True],
    "inputs.credit_only": [True], "inputs.site_release": ["123"], "inputs.after_failure": ["1"],
    "format('{0}', github.run_attempt)": ["2", "3"],
}.items():
    for v in values:
        assert not eligible(**{k: v}), (k, v)
assert "    needs: batch\n" in text and "    runs-on: ubuntu-latest\n" in text
assert "timeout-minutes: 19" in text and "shell: bash" in text
assert "matrix" not in expr and "steps.work" not in expr
PY
# Both initial checkout waits precede checkout; the dispatch is still first and gate has no added wait.
awk '/^  batch:$/ { on = 1 } /^  setup_retry:$/ { on = 0 } on && /name: The job.s start/ { clock = NR }
     on && /name: Start the site lanes/ { start = NR } on && /name: Stagger the checkout/ { stagger = NR }
     on && /uses: actions\/checkout/ { exit !(clock && clock < start && start < stagger && stagger < NR) }' "$Y" || fail "batch checkout order"
awk '/^  site_claim:$/ { on = 1 } on && /name: Stagger the checkout/ { stagger = NR }
     on && /uses: actions\/checkout/ { exit !(stagger && stagger < NR) }' "$Y" || fail "split checkout order"
block batch "Stagger the checkout" | grep -qF '!inputs.pr && !inputs.dry_run && !inputs.credit_only && !inputs.site_release' || fail "maintainer runs delayed"
block batch "Start the next loop" | grep -qF "steps.work.outcome != 'skipped'" || fail "normal successors can also recover skipped work"
[[ $(grep -c 'name: Start the loop after failed setup' "$Y") == 1 ]] || fail "multiple setup recovery steps"
[[ $(grep -c 'date +%s > "\$RUNNER_TEMP/job-start"' "$Y") == 1 ]] || fail "job start overwritten"
block batch "Drop older saves of main's clone" | grep -qF "steps.ws_cache_save.outcome == 'success'" || fail "old clones dropped before save"
DEFAULT_MAX_GB=$(block batch "Room for main's cached clone" | sed -n "s/.*vars.OMA_WS_CACHE_MAX_GB || '\([^']*\)'.*/\1/p")
[[ $DEFAULT_MAX_GB == 9.5 ]] || fail "default cache budget: $DEFAULT_MAX_GB"
[[ $(grep -c 'fail-on-cache-miss: true' "$Y") -ge 1 ]] || fail "Lean cache miss guard removed"

mkdir -p "$T/bin" "$T/compress" "$T/ws/.git/objects/pack" "$T/nocheckout" "$T/clock"
export FX=$T REAL_WC=$(command -v wc) REAL_DATE=$(command -v date)
cat > "$T/clock/date" <<'SH'
#!/usr/bin/env bash
if [[ $1 == +%s ]]; then cat "$FX/now"; else exec "$REAL_DATE" "$@"; fi
SH
cat > "$T/bin/sleep" <<'SH'
#!/usr/bin/env bash
echo "sleep $*" >> "$FX/calls"
if [[ -f $FX/now ]]; then echo $(( $(cat "$FX/now") + $1 )) > "$FX/now"; fi
SH
cat > "$T/bin/gh" <<'SH'
#!/usr/bin/env bash
set -eo pipefail
echo "gh $*" >> "$FX/calls"
if [[ $1 == workflow && $2 == run ]]; then
  echo "$*" >> "$FX/dispatched"
  [[ ${DISPATCH_FAIL:-0} != 1 ]]; exit
fi
[[ $1 == api ]] || exit 1
slurp=0; filtered=0
for arg in "$@"; do
  case "$arg" in
    --slurp) slurp=1 ;;
    --jq|--jq=*|-q|--template|--template=*|-t) filtered=1 ;;
  esac
done
if (( slurp && filtered )); then
  echo 'the `--slurp` option is not supported with `--jq` or `--template`' >&2
  exit 1
fi
if [[ $* == *'/actions/runs/'*'/jobs?'* ]]; then
  [[ $* == *'--paginate --slurp'* ]] || exit 1
  if [[ ${JOBS_BAD_JSON:-0} == 1 ]]; then echo '{'; exit 0; fi
  # Independent pages, combined exactly as gh --slurp does.
  jq '[range(0; length + 1; 3) as $i | {jobs: .[$i:$i+3]}]' "$FX/jobs"
  # Even a valid response must not authorize recovery if the CLI exits with an error.
  [[ ${JOBS_FAIL:-0} != 1 ]]
elif [[ $* == *'/actions/workflows/'* ]]; then
  [[ $* == *'--paginate'* && ${LIST_FAIL:-0} != 1 ]] || exit 1
  status=${3#*status=}; status=${status%%&*}
  # (separate JSON pages, just as --paginate feeds gh's --jq; the filter must work on every page)
  jq --arg status "$status" '[.[] | select(.status == $status)] | . as $runs |
    range(0; length + 1; 100) as $i | {workflow_runs: $runs[$i:$i+100]}' "$FX/runs" | jq -r "${!#}"
elif [[ $* == *'-X DELETE'* ]]; then
  id=${!#}; id=${id##*/}; echo "$id" >> "$FX/deleted"
  [[ ${DELETE_FAIL:-0} != 1 ]] || exit 1
  awk -v id="$id" '$1 != id' "$FX/caches" > "$FX/caches.new"; mv "$FX/caches.new" "$FX/caches"
elif [[ $* == *'-X GET'* ]]; then
  awk '$4 == "refs/heads/main" && $5 ~ /^oma-ws-v1-/ { print $1, $5 }' "$FX/caches"
else
  [[ ${LIST_FAIL:-0} != 1 ]] || exit 1
  if [[ -s $FX/deleted && -e $FX/caches.after ]]; then cat "$FX/caches.after"
  elif [[ -s $FX/compressed && -e $FX/caches.measured ]]; then cat "$FX/caches.measured"
  else cat "$FX/caches"; fi
fi
SH
cat > "$T/compress/tar" <<'SH'
#!/usr/bin/env bash
echo tar >> "$FX/compressed"
echo 'archive bytes'
[[ ${TAR_FAIL:-0} != 1 ]]
SH
cat > "$T/compress/zstd" <<'SH'
#!/usr/bin/env bash
cat
[[ ${ZSTD_FAIL:-0} != 1 ]]
SH
cat > "$T/compress/wc" <<'SH'
#!/usr/bin/env bash
if [[ $1 == -c ]]; then cat > /dev/null; echo "${CACHE_SIZE:-2100000000}"; else exec "$REAL_WC" "$@"; fi
SH
chmod +x "$T/bin/"* "$T/compress/"* "$T/clock/"*
run_step() { local step=$1; shift; : > "$T/calls"; : > "$T/output"; : > "$T/env"; : > "$T/deleted"; : > "$T/dispatched"; : > "$T/compressed"; RC=0
  (cd "$T/nocheckout" && env PATH="$T/bin:$PATH" RUNNER_TEMP="$T" WS="$T/ws" KEY=oma-ws-v1-20261222 MAX_GB="$DEFAULT_MAX_GB" GITHUB_OUTPUT="$T/output" GITHUB_ENV="$T/env" \
    "$@" bash -e -o pipefail "$T/$step.sh") > "$T/log" 2>&1 || RC=$?
}
room() { run_step room PATH="$T/bin:$T/compress:$PATH" "$@"; }
saved() { (( RC == 0 )) && grep -qx 'save=1' "$T/output"; }
row() { printf '%s %s 2026-12-18T00:00:00Z refs/heads/main %s\n' "$@"; }
for i in 0 1 2 3 4 5; do
  run_step checkout SHARD="$i"
  want="sleep $(( i * 25 ))"; (( i != 0 )) || want=""
  (( RC == 0 )) && [[ $(cat "$T/calls") == "$want" ]] || fail "checkout shard $i"
  source "$T/env"; delay=$LOOP_START_DELAY
  run_step stagger SHARD="$i" STEP=60 LOOP_START_DELAY="$delay"
  source "$T/env"
  (( LOOP_START_DELAY == i * 85 )) || fail "checkout wait missing from shard $i's loop delay"
  # Evaluate the workflow's actual duration expression; after both waits the loop must end by 200 minutes.
  budget=$(block batch "Check and land the batch" | sed -n 's/.*BATCH_LOOP_MINUTES=\(\$((.*))\) BATCH_SHARDS=.*/\1/p')
  eval "minutes=$budget"
  (( LOOP_START_DELAY + minutes * 60 <= 200 * 60 )) || fail "shard $i's loop extended by its staggers"
  for step in checkout split_checkout; do
    run_step "$step" SHARD="site-$i"
    (( RC == 0 )) && [[ $(cat "$T/calls") == "sleep $(( (6 + i) * 25 ))" ]] || fail "$step lane $i"
  done
done
run_step checkout SHARD=gate
[[ ! -s $T/calls ]] || fail "gate delayed"
# Site-5: 275 s checkout wait plus a 3-minute checkout must not shift the lane end or restart cutoff past 300 min.
echo 1800000000 > "$T/now"
run_step start PATH="$T/clock:$T/bin:$PATH"
run_step checkout PATH="$T/clock:$T/bin:$PATH" SHARD=site-5
echo $(( $(cat "$T/now") + 180 )) > "$T/now"
run_step workdir PATH="$T/clock:$T/bin:$PATH" NOLOCAL=1 BC="$T/bc"
(( RC == 0 )) || fail "work directory: $(cat "$T/log")"
js=$(cat "$T/job-start"); now=$(cat "$T/now")
(( js == 1800000000 && now == js + 455 && js + 293 * 60 < 1800000000 + 300 * 60 )) || fail "site-5 restart cutoff shifted"
lane_s=$(( js + 12000 - now ))
(( now + lane_s + 70 * 60 == js + 270 * 60 )) || fail "site claim deadline shifted"
rm "$T/now"

# Real baseline: 3,571,957,830 bytes of OTHER caches, plus a 2.1 GB clone. Successive daily replacements must
# remain possible at the default 9.5 GB, retaining yesterday's usable save until today's upload has succeeded.
row 2 3571957830 lean-mnt-v1-pinned > "$T/caches"
previous=""
for day in 19 20 21 22 23 24; do
  key=oma-ws-v1-202612$day
  room KEY="$key"
  saved && [[ ! -s $T/deleted ]] || fail "daily save $day: $(cat "$T/log")"
  grep -q '2101048576 compressed bytes' "$T/log" || fail "compressed bytes and header allowance not counted"
  cp "$T/caches" "$T/before-upload"
  run_step drop KEY="$key"   # no replacement visible, as during a pending or failed upload
  [[ ! -s $T/deleted ]] && cmp -s "$T/caches" "$T/before-upload" || fail "daily save $day: failed upload lost the previous save"
  row "$day" 2101048576 "$key" >> "$T/caches"   # the cache/save upload succeeded
  (( $(awk '{ s += $2 } END { printf "%.0f\n", s }' "$T/caches") <= 9500000000 )) || fail "daily overlap exceeded cache budget"
  run_step drop KEY="$key"
  (( RC == 0 )) && [[ $(cat "$T/deleted") == "$previous" ]] || fail "daily save $day: after-save cleanup: $(cat "$T/log")"
  previous=$day
  grep -qx '2 3571957830 2026-12-18T00:00:00Z refs/heads/main lean-mnt-v1-pinned' "$T/caches" || fail "Lean cache deleted"
done
room KEY="$key"; ! saved && [[ ! -s $T/deleted && ! -s $T/compressed ]] || fail "today already saved: compressed or evicted"
# Failure cases must actually reach measurement (no exact key), and refuse to delete anything.
for error in TAR_FAIL=1 ZSTD_FAIL=1 LIST_FAIL=1 CACHE_SIZE=0; do
  room KEY=oma-ws-v1-20261225 "$error"; ! saved && [[ ! -s $T/deleted ]] || fail "unknown size or usage: $error"
done
# A competing saver during compression is also detected before deletion.
cp "$T/caches" "$T/caches.measured"
row 25 2100000000 oma-ws-v1-20261225 >> "$T/caches.measured"
room KEY=oma-ws-v1-20261225; ! saved && [[ ! -s $T/deleted && -s $T/compressed ]] || fail "concurrent daily save missed"
rm "$T/caches.measured"
# Even reclaiming every CodeQL AND old clone entry cannot fit: zero deletions, including expired clones.
{ row 1 2100000000 oma-ws-v1-20261219; row 2 8000000000 lean-mnt-v1-pinned; row 3 1000000000 codeql-x; } > "$T/caches"
room; ! saved && [[ ! -s $T/deleted ]] || fail "impossible save evicted caches"
# Expired clones are eligible even when restore-keys refreshed their last access; newer or other-ref saves are not.
{ row 1 2100000000 oma-ws-v1-20261218; row 2 3571957830 lean-mnt-v1-pinned; } > "$T/caches"
room MAX_GB=7; saved && [[ $(cat "$T/deleted") == 1 ]] || fail "expired clone pinned forever"
# Yesterday's save and the inclusive two-day boundary stay protected, even when deleting them would allow a save.
# If CodeQL and expired saves cannot make enough room, leave every cache intact.
for cache_key in oma-ws-v1-20261221 oma-ws-v1-20261220 oma-ws-v1-20261223 oma-ws-v1-invalid; do
  { row 1 2100000000 "$cache_key"; row 2 3571957830 lean-mnt-v1-pinned
    row 3 1000000000 codeql-x; row 5 2100000000 oma-ws-v1-20261219; } > "$T/caches"
  cp "$T/caches" "$T/protected"
  room MAX_GB=7; ! saved && [[ ! -s $T/deleted ]] && cmp -s "$T/caches" "$T/protected" || fail "ineligible clone reclaimed: $cache_key"
done
# The age cutoff crosses month/year boundaries, just as the restore helper's two-day rule does.
for day in 29 30 31; do
  { row 1 2100000000 "oma-ws-v1-202612$day"; row 2 3571957830 lean-mnt-v1-pinned; } > "$T/caches"
  room MAX_GB=7 KEY=oma-ws-v1-20270101
  if (( day == 29 )); then
    saved && [[ $(cat "$T/deleted") == 1 ]] || fail "previous year's expired save not reclaimed"
  else
    ! saved && [[ ! -s $T/deleted ]] || fail "previous year's usable save reclaimed: $day"
  fi
done
# Decimal overrides use integer byte comparisons; invalid values fall back to the default overlap budget.
{ row 1 2100000000 oma-ws-v1-20261221; row 2 3571957830 lean-mnt-v1-pinned; } > "$T/caches"
room MAX_GB=7.7; ! saved && [[ ! -s $T/deleted ]] || fail "fractional budget rounded up"
for budget in 7.8 9.5 09.5 8 invalid ''; do
  room MAX_GB="$budget"; saved && [[ ! -s $T/deleted ]] || fail "overlap budget $budget: $(cat "$T/log")"
done
{ row 1 2100000000 oma-ws-v1-20261219 | sed 's|refs/heads/main|refs/heads/other|'; row 2 3571957830 lean-mnt-v1-pinned; } > "$T/caches"
room MAX_GB=7; ! saved && [[ ! -s $T/deleted ]] || fail "another ref's clone reclaimed"
# CodeQL makes enough room: it alone goes, even though the old clone was listed first; retain the hard-miss Lean cache.
{ row 1 2100000000 oma-ws-v1-20261219; row 2 2000000000 lean-mnt-v1-pinned; row 3 1000000000 CodeQL-x; } > "$T/caches"
cp "$T/caches" "$T/original"
room MAX_GB=7; saved && [[ $(cat "$T/deleted") == 3 ]] || fail "CodeQL did not make room first: $(cat "$T/log")"
cp "$T/original" "$T/caches"
room MAX_GB=7 DELETE_FAIL=1; ! saved && [[ $(cat "$T/deleted") == 3 ]] || fail "failed eviction allowed save or deleted clone"
cp "$T/original" "$T/caches"; row 8 6000000000 lean-mnt-v1-new > "$T/caches.after"
room MAX_GB=7; ! saved && [[ $(cat "$T/deleted") == 3 ]] || fail "usage not rechecked after eviction"
rm "$T/caches.after"
# Tier order: CodeQL LRU, then expired saves by day even if recently accessed; never the previous usable save.
{ row 1 2100000000 oma-ws-v1-20261221; row 2 3571957830 lean-mnt-v1-pinned
  row 3 100000000 CodeQL-new | sed 's/2026-12-18/2026-12-20/'
  row 4 100000000 codeql-old
  row 6 1000000000 oma-ws-v1-20261219
  row 5 1000000000 oma-ws-v1-20261218 | sed 's/2026-12-18T/2026-12-22T/'
} > "$T/caches"
room MAX_GB=8; saved && [[ $(paste -sd, "$T/deleted") == 4,3,5,6 ]] || fail "eviction tiers: $(cat "$T/log")"
# If reclaiming the older clone suffices, preserve the previous save even when its LRU timestamp is older.
{ row 1 2100000000 oma-ws-v1-20261221; row 2 2000000000 lean-mnt-v1-pinned
  row 5 2100000000 oma-ws-v1-20261218 | sed 's/2026-12-18T/2026-12-22T/'
} > "$T/caches"
room MAX_GB=7; saved && [[ $(cat "$T/deleted") == 5 ]] || fail "previous save deleted before older clone"
# Concurrent growth after CodeQL eviction can cancel the save, but must leave yesterday's usable clone available.
{ row 1 2100000000 oma-ws-v1-20261221; row 2 3571957830 lean-mnt-v1-pinned; row 3 2000000000 codeql-x; } > "$T/caches"
{ row 1 2100000000 oma-ws-v1-20261221; row 2 8000000000 lean-mnt-v1-pinned; } > "$T/caches.after"
room; ! saved && [[ $(cat "$T/deleted") == 3 ]] && grep -q ' oma-ws-v1-20261221$' "$T/caches" || fail "usage recheck lost the usable clone"
rm "$T/caches.after"
# No replacement visible (including a failed upload): no clone deletion. Once visible, only old clones are dropped.
cp "$T/original" "$T/caches"; run_step drop
[[ ! -s $T/deleted ]] || fail "old clone dropped without a visible replacement"
row 4 2100000000 oma-ws-v1-20261222 >> "$T/caches"; run_step drop
[[ $(cat "$T/deleted") == 1 ]] || fail "replacement cleanup deleted Lean, CodeQL or today's clone"
if command -v zstd > /dev/null; then
  : > "$T/caches"; printf 'ref: refs/heads/main\n' > "$T/ws/.git/HEAD"
  run_step room; saved || fail "real tar/zstd measurement: $(cat "$T/log")"
fi

# Checkout-independent recovery: inspect ALL completed shards before the cooldown, never inside shard 0.
for flag in --jq --template; do
  if "$T/bin/gh" api --paginate --slurp 'repos/o/r/actions/runs/9/jobs?per_page=100' "$flag" . > "$T/log" 2>&1; then
    fail "gh stub accepted --slurp with $flag"
  fi
  grep -q 'not supported' "$T/log" || fail "gh stub did not reject incompatible arguments"
done
jq -n '[range(0;6) | {name:("batch (" + tostring + ")"),status:"completed",conclusion:"failure",
  steps:[{name:"Check and land the batch",status:"completed",conclusion:"skipped"}]}]' > "$T/jobs"
cp "$T/jobs" "$T/base.jobs"
cat > "$T/runs" <<'JSON'
[{"id":9,"status":"in_progress","display_title":"batch-pr"},
 {"id":10,"status":"queued","display_title":"batch-pr site lane site-0"},
 {"id":11,"status":"in_progress","display_title":"batch-pr site lane gate"},
 {"id":12,"status":"completed","display_title":"batch-pr"}]
JSON
cp "$T/runs" "$T/base.runs"
run_step retry
(( RC == 0 )) && [[ $(cat "$T/dispatched") == 'workflow run batch-pr.yml -R o/r --ref main -f after_failure=1' ]] || fail "one marked retry: $(cat "$T/log")"
awk '/^gh api.*\/actions\/runs\/9\/jobs/ { jobs = NR } /^sleep 600$/ { wait = NR }
     /^gh api.*\/actions\/workflows/ { if (!runs) runs = NR }
     END { exit !(jobs && jobs < wait && wait < runs) }' "$T/calls" &&
  (( $(grep -c -- '--paginate' "$T/calls") == 6 )) || fail "jobs, then cooldown, then active-run checks"
# The incident: shard 0 failed checkout but shard 5 reached work. No marked run may replace its normal successor.
for conclusion in success failure cancelled timed_out; do
  jq --arg c "$conclusion" '.[5].steps[0].conclusion = $c' "$T/base.jobs" > "$T/jobs"
  run_step retry
  [[ ! -s $T/dispatched ]] && ! grep -q '^sleep ' "$T/calls" || fail "a sibling reached work: $conclusion"
done
# Pending/running/missing siblings, absent work evidence or duplicate jobs cannot authorize recovery.
for filter in '.[5].status = "in_progress"' '.[5].status = "queued"' '.[5].steps = []' '.[0].steps[0].conclusion = null' \
              '.[0].steps[0].status = "in_progress"' '.[0:5]' '. + [.[0]]' '[]'; do
  jq "$filter" "$T/base.jobs" > "$T/jobs"
  run_step retry
  [[ ! -s $T/dispatched ]] && ! grep -q '^sleep ' "$T/calls" || fail "incomplete job evidence: $filter"
done
cp "$T/base.jobs" "$T/jobs"
for error in JOBS_FAIL=1 JOBS_BAD_JSON=1; do
  run_step retry "$error"
  (( RC == 0 )) && [[ ! -s $T/dispatched ]] && ! grep -q '^sleep ' "$T/calls" || fail "unreadable jobs dispatched: $error"
done
# A late last setup failure still receives the full cooldown before dispatch; no job-start clock is reused.
echo 1800002700 > "$T/now"
run_step retry PATH="$T/clock:$T/bin:$PATH"
(( $(cat "$T/now") == 1800003300 )) && [[ -s $T/dispatched ]] || fail "cooldown did not follow the final shard"
rm "$T/now"
# The current run and site/gate lanes do not block it; every other active loop does, except stranded queued runs.
recent=$(date -u +%FT%TZ)
for status in queued pending in_progress waiting requested; do
  jq --arg status "$status" --arg recent "$recent" '. + [{id:77,status:$status,display_title:"batch-pr",created_at:$recent}]' "$T/base.runs" > "$T/runs"
  run_step retry; [[ ! -s $T/dispatched ]] || fail "$status loop did not block recovery"
  jq --arg status "$status" '. + [{id:77,status:$status,display_title:"batch-pr",created_at:"2020-01-01T00:00:00Z"}]' "$T/base.runs" > "$T/runs"
  run_step retry
  if [[ $status == queued ]]; then
    [[ -s $T/dispatched ]] || fail "zombie queued run blocked recovery"
  else
    [[ ! -s $T/dispatched ]] || fail "old $status run ignored"
  fi
done
# A loop on page two, behind 100 site runs, must also block recovery; a failed API read is never an empty list.
jq -n --arg recent "$recent" '[range(100;200) | {id:.,status:"queued",display_title:"batch-pr site lane site-0"}] + [{id:200,status:"queued",display_title:"batch-pr",created_at:$recent}]' > "$T/runs"
run_step retry; [[ ! -s $T/dispatched ]] || fail "page two loop missed"
cp "$T/base.runs" "$T/runs"
run_step retry LIST_FAIL=1; [[ ! -s $T/dispatched ]] || fail "unreadable runs dispatched"
run_step retry DISPATCH_FAIL=1
(( $(wc -l < "$T/dispatched") == 1 )) || fail "ambiguous dispatch retried"

(( FAILS == 0 )) && echo "batch setup: all checks passed" || { echo "batch setup: $FAILS FAILED"; exit 1; }
