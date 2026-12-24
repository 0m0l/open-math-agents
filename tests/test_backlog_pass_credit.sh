#!/usr/bin/env bash
# C1e: the graceful stop of the backlog pass. A kill between the pass's API merge and its credit.sh (whose retry trap is
# set only once it starts) leaves the proof on main with no credit and no retry record. So the merger asks the pass to
# stop (BACKLOG_STOP_FILE) and waits for it before any kill (tools/merger_loop.sh backlog_pass_stop). Here, with the
# REAL backlog_pass.sh and credit.sh (GitHub and the site stubbed):
#   1. a stop asked for while a pull request is being commented on lets it finish (merged, credited once) and the pass
#      ends before the next one, which is never read; a stop asked for before a merge ends the pass without merging;
#   2. (round 6) the merger's own backlog_pass_stop, asked while the pass's credit.sh is waiting on the site, does not
#      kill: it waits until that credit.sh has sent the credit and the pass has ended, then reports "ended".
# (Round 6: the credit records of rounds 3-5 are gone; the retry inbox and credit_retries.py are the base's.)
set -euo pipefail
# Supervise the test without leaving a background sleep holding the runner's output pipes.
[[ ${1:-} == --timed ]] || exec timeout -k 5 120 bash "$0" --timed
repo=$(cd "$(dirname "$0")/.." && pwd)
scratch=$(mktemp -d)
cleanup() {
  [[ -n ${PASS_PID:-} ]] && kill -KILL -- "-$PASS_PID" 2>/dev/null || :
  rm -rf "$scratch"
}
trap cleanup EXIT
trap 'echo "backlog pass credit test: hung" >&2; exit 124' TERM
export REPO=test/backlog GH_TOKEN=offline OMA_SITE=http://site.invalid FIX="$scratch/state"
unset GITHUB_WORKSPACE OMA_WRITER_SPACING ACTIONS_ID_TOKEN_REQUEST_URL LEDGER_FILE OMA_CREDIT_BATCH MERGER_V2 MERGER_V3 || :
mkdir -p "$scratch/bin" "$FIX"
export PATH="$scratch/bin:$PATH"

# GitHub: pull requests in $FIX/<n>.merged once merged; $FIX/hang-comment makes the comment wait for $FIX/release.
cat > "$scratch/bin/gh" <<'SH'
#!/usr/bin/env bash
set -eu
H=$(printf 'a%.0s' {1..40}); B=$(printf 'b%.0s' {1..40})
pr_json() {
  local n=$1 merged=false state=open sha=null
  if [[ -e $FIX/$n.merged ]]; then merged=true state=closed sha="\"$(printf '%040d' "$n")\""; fi
  printf '{"number":%s,"state":"%s","merged":%s,"merge_commit_sha":%s,"title":"proof","draft":false,"base":{"ref":"main"},"head":{"sha":"%s"},"user":{"login":"author"},"html_url":"https://github.com/test/backlog/pull/%s","created_at":"2026-12-01T00:00:00Z","merged_at":null,"body":"","labels":[{"name":"needs-human-review"}],"changed_files":1}\n' \
    "$n" "$state" "$merged" "$sha" "$H" "$n"
}
echo "$*" >> "$FIX/gh.log"
case "$*" in
  'api --paginate repos/test/backlog/issues?'*) cat "$FIX/list" ;;
  'api repos/test/backlog/pulls/'*'/files') echo "[{\"status\":\"added\",\"filename\":\"proofs/p$(cut -d/ -f5 <<< "$2").lean\"}]" ;;
  'api repos/test/backlog/pulls/'*' --jq '*) pr_json "${2##*/}" | jq -r "$4" ;;
  'api repos/test/backlog/pulls/'*) pr_json "${2##*/}" ;;
  'api repos/test/backlog/commits/'*)
    sha=${2##*/}; n=$((10#$sha))
    printf '{"sha":"%s","parents":[{"sha":"%s"}],"commit":{"message":"proof (#%s)"},"files":[]}\n' "$sha" "$B" "$n" ;;
  'api repos/test/backlog/compare/'*' --jq .status') echo diverged ;;
  'api repos/test/backlog/actions/runs?head_sha='*) echo 123 ;;
  'run download 123 --repo test/backlog -n verdict -D art') mkdir -p art; echo '{"verdict":"accepted"}' > art/verdict.json ;;
  'api -H Accept: application/vnd.github.raw+json repos/test/backlog/contents/'*'?ref=main') echo 'gh: Not Found (HTTP 404)' >&2; exit 1 ;;
  # (the pass reads the checked file with gh_checked_file, tools/gh_get.sh: the blob id, the encoding, then the bytes)
  'api repos/test/backlog/contents/'*) echo 5389ecd09caee5c664540519f308971acf38f614; echo base64
    if [[ -e $FIX/stop-on-read ]]; then touch "$BACKLOG_STOP_FILE"; fi
    printf 'theorem t : True := trivial\n' | base64 ;;
  'pr merge '*)
    touch "$FIX/$3.merged" ;;
  'pr comment '*)
    echo "$3" >> "$FIX/commenting"
    if [[ -e $FIX/hang-comment ]]; then while [[ ! -e $FIX/release ]]; do sleep 0.1; done; fi ;;
  'pr edit '*|'pr ready '*) : ;;
  *) echo "unexpected GitHub call: $*" >&2; exit 1 ;;
esac
SH
# The site: each credit sent is one line in $FIX/posts; $FIX/hang-site holds the answer until $FIX/release-site.
cat > "$scratch/bin/curl" <<'SH'
#!/usr/bin/env bash
if [[ -e $FIX/hang-site ]]; then touch "$FIX/crediting"; while [[ ! -e $FIX/release-site ]]; do sleep 0.1; done; fi
for a; do [[ $a == @* ]] && jq -r .pr "${a#@}" >> "$FIX/posts"; done
echo '{"ok":true}'
SH
chmod +x "$scratch/bin/gh" "$scratch/bin/curl"

# The merger's run directory ($ROOT in the loop): base/ (main's tools) and the retry inbox.
RUN="$scratch/run"
mkdir -p "$RUN/base/tools" "$RUN/base/data"
cp "$repo"/tools/{backlog_pass.sh,flagged_hold.sh,merger_spacing.sh,credit.sh,gh_get.sh} "$RUN/base/tools/"
echo '{}' > "$RUN/base/data/catalog.json"
printf 'print(%s)\n' "'{\"type\":\"proof\",\"kind\":\"open\"}'" > "$RUN/base/tools/lint.py"
export CREDIT_RETRY_FILE="$RUN/credit_retry.txt"; : > "$CREDIT_RETRY_FILE"
start_pass() {  # a backlog pass as the merger starts it, in $RUN/backlog (its own process group: a kill takes it all)
  rm -rf "$RUN/backlog"; mkdir -p "$RUN/backlog"; cp -a "$RUN/base" "$RUN/backlog/base"
  ( cd "$RUN/backlog" && exec setsid env LANES=1 BACKLOG_REUSE_BASE=1 BACKLOG_STOP_FILE="$RUN/backlog.stop" \
      bash base/tools/backlog_pass.sh > "$RUN/pass.log" 2>&1 ) & PASS_PID=$!
}
waitfor() { local _; for _ in $(seq 300); do [[ -e $1 ]] && return 0; sleep 0.05; done; echo "no $1" >&2; return 1; }
posts() { touch "$FIX/posts"; grep -cx "$1" "$FIX/posts" || :; }
gone() { local s; s=$(ps -o stat= -p "$1" 2>/dev/null) || return 0; [[ $s == Z* ]]; }

# 1. The graceful stop: asked for while #201 is in progress; #201 finishes (merged, credited once), #202 is not looked
#    at.
printf '201\n202\n' > "$FIX/list"; touch "$FIX/hang-comment"; rm -f "$FIX/release" "$FIX/commenting"
start_pass
waitfor "$FIX/commenting"
: > "$RUN/backlog.stop"; touch "$FIX/release"
wait "$PASS_PID"; PASS_PID=""
[[ -e $FIX/201.merged && ! -e $FIX/202.merged ]]
grep -q '#201: merged' "$RUN/pass.log"
grep -q 'stop requested: ending this pass (lane 0) before #202' "$RUN/pass.log"
! grep -q 'pulls/202' "$FIX/gh.log" || exit 1   # (a bare '! cmd' never stops a set -e script)
[[ $(posts 201) == 1 && ! -s $CREDIT_RETRY_FILE ]]
# A stop asked for before a merge starts: the pass ends without merging.
rm -f "$FIX/hang-comment" "$FIX/commenting"; echo 301 > "$FIX/list"
start_pass; wait "$PASS_PID"; PASS_PID=""
grep -q 'before #301' "$RUN/pass.log"
! grep -q 'pulls/301' "$FIX/gh.log" || exit 1
[[ ! -e $FIX/301.merged && $(posts 301) == 0 ]]
rm -f "$RUN/backlog.stop"

# A stop arriving during the checked-file read must still prevent the impending merge.
echo 302 > "$FIX/list"; touch "$FIX/stop-on-read"
start_pass; wait "$PASS_PID"; PASS_PID=""
rm "$FIX/stop-on-read"
grep -q 'before merging #302' "$RUN/pass.log"
[[ -e $RUN/backlog.stop && ! -e $FIX/302.merged && $(posts 302) == 0 ]]
[[ ! -s $CREDIT_RETRY_FILE ]]
rm -f "$RUN/backlog.stop"

# 2. The merger's backlog_pass_stop (the loop's own code) while the pass's credit.sh for #401 waits on the site: no
#    kill; the stop returns only once that credit.sh has sent the credit and the pass has ended; #402 is never read.
ROOT=$RUN
sed -n '/^restart_log() {/,/^iso() {/{ /^iso() {/!p; }' "$repo/tools/merger_loop.sh" > "$scratch/restart.sh"
source "$scratch/restart.sh"
rm -f "$FIX/hang-comment" "$FIX/release" "$FIX/commenting" "$FIX/crediting" "$FIX/release-site"
printf '401\n402\n' > "$FIX/list"; : > "$FIX/gh.log"; touch "$FIX/hang-site"
start_pass
backlog_pass_record "$PASS_PID"
waitfor "$FIX/crediting"                        # credit.sh is sending the credit of #401 (after the merge)
[[ -e $FIX/401.merged && $(posts 401) == 0 ]]
backlog_pass_stop restart > "$scratch/stop.out" & STOPPER=$!
waitfor "$RUN/backlog.stop"
sleep 1.5
! gone "$PASS_PID" && ! gone "$STOPPER" || { echo "the stop did not wait for credit.sh" >&2; exit 1; }
[[ $(posts 401) == 0 ]]
touch "$FIX/release-site"
wait "$STOPPER"
grep -q 'restart: asking the backlog pass' "$scratch/stop.out"
grep -q 'restart: the backlog pass ended' "$scratch/stop.out"
! grep -q 'restart: stopping the backlog pass' "$scratch/stop.out" || { echo "the pass was killed" >&2; exit 1; }
gone "$PASS_PID"; wait "$PASS_PID" 2>/dev/null || :; PASS_PID=""
[[ $(posts 401) == 1 ]] || { echo "#401 credited $(posts 401) times" >&2; exit 1; }
grep -q '#401: merged' "$RUN/pass.log"
grep -q 'stop requested: ending this pass (lane 0) before #402' "$RUN/pass.log"
! grep -q 'pulls/402' "$FIX/gh.log" || exit 1
[[ ! -e $RUN/backlog.stop && ! -e $RUN/backlog.pid && ! -s $CREDIT_RETRY_FILE ]]
echo "backlog pass graceful stop: the current pull request is merged and credited before the pass ends, the merger's stop waits for its credit.sh, no kill: passed."
