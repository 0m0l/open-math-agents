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
cat > "$T/bin/gh" <<'G'
#!/usr/bin/env bash
if [[ $1 == api ]]; then
  n=$(( $(cat "$T/reads" 2>/dev/null || echo 0) + 1 )); echo "$n" > "$T/reads"
  (( n > ${READ_FAILS:-0} )) || { echo "HTTP 429" >&2; exit 1; }
  cat "$T/runs"; exit 0
fi
[[ "$1 $2 $3" == "workflow run batch-pr.yml" && "$*" == *"--ref main -f lane="* ]] || exit 9
all="$*"; lane=${all##*lane=}; echo "$lane" >> "$T/asked"
[[ ${REFUSE:-} != "$lane" ]] || exit 1
echo "$lane" >> "$T/started"
G
printf '#!/bin/sh\nexit 0\n' > "$T/bin/sleep"; chmod +x "$T/bin/"*; export T
step() { rm -f "$T"/{reads,asked,started}; : > "$T/started"
  env PATH="$T/bin:$PATH" REPO=o/r GH_TOKEN=x EVENT="$1" LANE_COUNT="${2-6}" GATE_WORKERS="${3-4}" "${@:4}" bash -e "$T/step.sh" > "$T/out" 2>&1; RC=$?; GOT=$(tr '\n' ' ' < "$T/started"); }
cat > "$T/runs" <<'R'
completed failure batch-pr site lane site-3
completed failure batch-pr site lane site-0
pending - batch-pr site lane site-1
completed failure batch-pr site lane site-1
completed success batch-pr site lane site-5
completed failure batch-pr site lane gate
in_progress - batch-pr site lane site-2
completed failure batch-pr site lane site-5
in_progress - batch-pr
in_progress - batch-pr site lane site-4
R
step push; [[ $RC == 0 && $GOT == "site-0 site-3 site-5 gate " ]] || fail "push: every stopped lane ($RC, $GOT)"
step workflow_dispatch; [[ $GOT == "site-0 site-3 site-5 gate " ]] || fail "manual run ($GOT)"
step schedule; [[ $RC == 0 && $GOT == "site-0 site-3 gate " ]] || fail "schedule: only the failed ones ($RC, $GOT)"
step push 2 0; [[ $GOT == "site-0 " ]] || fail "two lanes, no gate ($GOT)"
step push x 0; [[ $GOT == "site-0 " ]] || fail "a bad count is 2 ($GOT)"
step push 6 4 READ_FAILS=2; [[ $RC == 0 && $GOT == "site-0 site-3 site-5 gate " ]] || fail "the list read at the third try ($RC, $GOT)"
step push 6 4 READ_FAILS=3; [[ $RC == 1 && -z $GOT ]] || fail "an unreadable list starts nothing ($RC, $GOT)"
step push 6 4 REFUSE=site-0; [[ $RC == 1 && $GOT == "site-3 site-5 gate " && $(grep -c site-0 "$T/asked") == 3 ]] || fail "a refused start: 3 tries, the others started ($RC, $GOT)"
echo "in_progress - batch-pr" > "$T/runs"
step push 1 0; [[ $GOT == "site-0 " ]] || fail "a lane never seen is started by a push ($GOT)"
step schedule 1 0; [[ $RC == 0 && -z $GOT ]] || fail "but not by the schedule ($GOT)"
echo "ok: lanes-restart"
