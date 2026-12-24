#!/usr/bin/env bash
# Verdict for one finished check-proof run (trusted: never runs pull request code). Extracted unchanged from
# verdict.yml so the merger loop (backlog.yml) and verdict.yml share it.
# Needs: GH_TOKEN REPO RUN_URL RUN_ID RUN_ATTEMPT HEAD_SHA [OMA_SITE]; the current directory holds artifact/ (the run's
# verdict artifact) and base/ (main, with tools/ and data/).
set -euo pipefail
# The pre-path watchdog (below) must find every process a read starts, also one whose parent dies: run as a child
# subreaper (Linux), so such an orphan becomes this worker's child, not init's, and stays among its descendants.
# The setting survives exec; the pid stays the same. Without python3 or prctl it runs as before.
if [[ -z ${PREPATH_SUBREAPER:-} && ${OMA_ORDER_MODE:-} =~ ^(use|settle)$ && ${MERGER_PREPATH_DEADLINE:-240} != 0 ]] &&
    command -v python3 >/dev/null; then
  export PREPATH_SUBREAPER=1
  exec python3 -I -c '
import ctypes, os, signal, sys
try:
    if ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0) != 0:  # PR_SET_CHILD_SUBREAPER
        print("pre-path watchdog: prctl subreaper refused (errno %d)" % ctypes.get_errno(), file=sys.stderr)
except Exception as e:
    print("pre-path watchdog: no subreaper (%s)" % e, file=sys.stderr)
for s in ("SIGPIPE", "SIGXFSZ"):  # Python ignores these; bash and its children must not inherit that
    if hasattr(signal, s):
        signal.signal(getattr(signal, s), signal.SIG_DFL)
os.execv(sys.argv[1], ["bash", sys.argv[2]])' "${BASH:-/bin/bash}" "${BASH_SOURCE[0]}"
fi
source "$(dirname "${BASH_SOURCE[0]}")/gh_get.sh"
if [[ -r base/tools/merger_spacing.sh ]]; then
  source base/tools/merger_spacing.sh
elif [[ ${OMA_WRITER_SPACING:-} == 1 ]]; then
  exit 1
else
  writer_api_merge() { gh "$@"; }
fi
T0=$(date +%s); TL=""
tick() { TL="$TL $1=$(( ${EPOCHSECONDS:-$(date +%s)} - T0 ))"; }
# 17 Dec: the merge step's own timings (tools/git_merge.sh gm_tick/gm_count) into this run's Tphases, read in this
# shell (gitmerge runs in a command substitution): right after git_merge.sh returns, and from the EXIT trap, so a run
# stopped by its time limit inside the merge step keeps them. Bounded and checked (names and values [a-z0-9_] only:
# merger_loop.sh keeps a Tphases line up to its first other character; at most 128 lines). Never fails.
gm_ticks_merge() {
  local n v
  if [[ -s gm_ticks ]]; then
    while read -r n v; do
      if [[ $n == '#'* ]]; then
        if [[ ${n#\#} =~ ^[a-z]{1,24}$ && $v =~ ^[a-z0-9_]{1,16}$ ]]; then TL="$TL ${n#\#}=$v"; fi
      elif [[ $n =~ ^[a-z]{1,24}$ && $v =~ ^[0-9]{10}$ ]]; then
        TL="$TL $n=$(( 10#$v - T0 ))"
      fi
    done < <(head -n 128 gm_ticks 2>/dev/null)
  fi
  rm -f gm_ticks 2>/dev/null || :
  return 0
}
# (one line: tests/test_merger_gm_ticks.sh runs this trap line on its own)
trap 'VERDICT_RC=$?; if (( VERDICT_RC || ${EPOCHSECONDS:-0} - ${T0:-0} >= 1190 )) && declare -F intake_keep_turn >/dev/null; then intake_keep_turn || :; fi; if declare -F prepath_disarm >/dev/null; then prepath_disarm --exit; fi; gm_ticks_merge || :; tick end; echo "Tphases=${TL# }"' EXIT
rm -f gm_ticks 2>/dev/null || :   # (left by a run stopped before its EXIT trap read it)
# Comments and labels go through REST: the GraphQL budget of GITHUB_TOKEN (about 1,000 points an hour for the whole
# repository) is kept for the merge itself.
comment() { gh api "repos/$REPO/issues/$PR/comments" -f body="$1" >/dev/null; }
# Opt-in on the pull request body (tools/oma.sh with OMA_CLOSE_IF_REJECTED=1 writes the line). Case-insensitive.
# A missing prerequisite is not closed: the same pull request is updated once the statement or reduction is on main.
# FAULT is never closed (our side; the check is re-run). A rejection comment that was not posted (the comment gate)
# is not closed either: the verdict is not on the pull request yet.
close_if_rejected_wanted() {
  jq -e '(.body // "") | test("(?i)(^|[^A-Za-z0-9_])close_if_rejected[[:space:]]*=[[:space:]]*true([^A-Za-z0-9_]|$)")' pr.json >/dev/null 2>&1
}
rejection_kept_open() {
  case "$REASON" in
    *"has no Lean statement yet"*|*"a step needs its reduction merged first"*|*"wait for reductions/"*|*"wait for statements/"*|*"filed before its prerequisite"*) return 0 ;;
  esac
  return 1
}
# Post one verdict before attempting closure. The PATCH can fail, so don't announce success here.
comment_rejection() {
  local verdict=$1 advice=$2 suffix=${3:-}
  if ! close_if_rejected_wanted || rejection_kept_open; then
    comment "$verdict $advice$suffix"
    return
  fi
  comment "$verdict This PR requests automatic closure after rejection (\`close_if_rejected=true\`). If it closes, send any fix in a new pull request.${suffix:- [Run]($RUN_URL)}"
  gh api -X PATCH "repos/$REPO/pulls/$PR" -f state=closed >/dev/null
  echo "closed (close_if_rejected=true)"
}
comment_gate() {  # one rejection comment per 8 seconds for all the merger's slots
  local G=/tmp/oma-comment-gate L N; exec 6> "$G.lock"; flock -w 5 6 || return 1
  L=$(cat "$G" 2>/dev/null || echo 0); N=$(date -u +%s)
  if [ $(( N - L )) -ge "${OMA_COMMENT_EVERY:-8}" ]; then echo "$N" > "$G"; flock -u 6; return 0; fi
  flock -u 6; return 1
}
# request_rerun: the same check once more, after a fault. It needs "actions: write": the job's own token has it
# (backlog.yml); the App token gh() prefers seems not to (22 Dec: none of a day's 1,779 fault comments says a rerun was
# requested), so the job's token is asked first. A rerun replays the workflow file of the first run. So only faults that
# say why ("checker produced no verdict: ...") are asked again: only a check that reads through the REST API writes
# that; an older run ("checker produced no verdict" alone) would make the same refused Git reads. One request per
# OMA_RERUN_EVERY seconds (45) for all the slots: faults come in waves, while GitHub limits the repository's downloads.
request_rerun() {
  local G=${OMA_RERUN_GATE:-/tmp/oma-rerun-gate} L N
  [[ $RUN_ID =~ ^[0-9]+$ ]] || return 1   # a batch row: the batch checker takes its faults again itself
  [[ ${REASON:-} == "checker produced no verdict: "* ]] || return 1
  exec 6> "$G.lock"; flock -w 5 6 || return 1
  L=$(cat "$G" 2>/dev/null || echo 0); N=$(date -u +%s); [[ $L =~ ^[0-9]+$ ]] || L=0
  if (( N - L < ${OMA_RERUN_EVERY:-45} )); then flock -u 6; return 1; fi
  echo "$N" > "$G"; flock -u 6
  if [[ -n ${GH_TOKEN_BASE:-} && -n ${GH_BIN:-} ]] &&
     GH_TOKEN="$GH_TOKEN_BASE" timeout 90 "$GH_BIN" api -X POST "repos/$REPO/actions/runs/$RUN_ID/rerun" >/dev/null; then return 0; fi
  gh api -X POST "repos/$REPO/actions/runs/$RUN_ID/rerun" >/dev/null
}
# The merger (backlog.yml, tools/merger_loop.sh v2) is the only caller now; an older merger still running from before
# tools/merger.v2 existed must not report twice, so it does nothing here.
if [ -e base/tools/merger.v2 ] && [ -z "${MERGER_V2:-}" ]; then exit 0; fi
if [ -e base/tools/merger.v3 ] && [ -z "${MERGER_V3:-}" ]; then exit 0; fi   # the v3 merger has taken over
credit_intent=""
if [[ -n ${OMA_ORDER_ROW:-} && -n ${CREDIT_RETRY_FILE:-} ]]; then
  credit_intent="${OMA_ORDER_ROW%/*}/.credit/${OMA_ORDER_ROW##*/}"
fi
if [[ ${OMA_LATE_CREDIT_ONLY:-0} == 1 ]]; then
  # The dispatcher may lack the verdict artifact on a new runner. A saved
  # writer intent permits verification of the closed PR, never a new merge.
  [[ -n $credit_intent && -f $credit_intent ]] || exit 77
  IFS=$'\t' read -r PR recorded_head _ < "$credit_intent" || exit 1
  [[ $PR =~ ^[1-9][0-9]{0,8}$ && $recorded_head == "$HEAD_SHA" && $HEAD_SHA =~ ^[a-f0-9]{40}$ ]] || exit 1
else
  PR=$(head -c 12 artifact/pr.txt | tr -cd '0-9')
  [ -n "$PR" ] || exit 0
fi
# A trusted rejection cannot reach the writer. Earlier publication lets
# unrelated reviews proceed while this worker still verifies and reports it.
release_rejected_turn() {
  local slot=${PWD##*/work_} mode limit expiry extra
  local control="${GITHUB_WORKSPACE:-}/base/.github/merger-early-rejections"
  [[ ${OMA_ORDER_MODE:-} == use && -n ${OMA_ORDER_TICKET:-} && -n ${GITHUB_WORKSPACE:-} &&
     $slot =~ ^[1-9][0-9]*$ && -r $control ]] || return 1
  read -r mode limit expiry extra < "$control" || return 1
  [[ $mode == use && -z $extra && $limit =~ ^[1-9][0-9]?$ && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
    (( slot <= limit && ${EPOCHSECONDS:-$(date -u +%s)} < expiry )) || return 1
  jq -se 'length == 1 and .[0].verdict == "rejected"' artifact/verdict.json >/dev/null 2>&1 || return 1
  printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"
}
if release_rejected_turn; then tick nonwriter; fi
# Pre-path deadline. Every later review waits for this one until it publishes its filing-order path
# (tools/merger_turn.py). On 11 Dec (10:15-10:35Z) one review hung in its reads after prquery for the whole 1200 s worker
# timeout while 78 later reviews gave up after 300 s each; merges stopped for 20 minutes. A watchdog now gives the turn
# up once MERGER_PREPATH_DEADLINE seconds (default 240; 0 = off) pass with no path: it stops this worker's reads and the
# worker exits 75, retried later like any worker that failed before a decision (its own backoff counts it).
# Armed only where later reviews really wait (order mode use or settle).
# Who wins is decided once, by mkdir of $PREPATH_TOKEN: the watchdog takes it before it stops anything, the worker takes
# it (prepath_disarm) before it publishes any path. So a path is never published by a worker the watchdog is stopping,
# and nothing after a publish (a comment, lint, a merge) is ever stopped by the watchdog. A worker that loses the race
# waits for the watchdog to finish, then exits 75 without publishing.
PREPATH_WATCH="" PREPATH_TOKEN="" PREPATH_ERR=""
prepath_procs() {  # $1 the watchdog, $2 the worker, more roots: "pid pgid" of every live descendant of the roots (and
  # each recorded root itself, the worker excepted) outside the watchdog's subtree. Recorded roots keep a read reachable
  # after the worker is gone.
  local spare=$1; shift
  ps -e -o pid=,ppid=,pgid= 2>/dev/null | awk -v roots="$*" -v spare="$spare" '
    BEGIN { n = split(roots, r, " "); worker = r[1]; for (i = 1; i <= n; i++) keep[r[i]] = 1; skip[spare] = 1 }
    { pid[NR] = $1; parent[NR] = $2; group[NR] = $3 }
    END {
      do { added = 0
        for (i = 1; i <= NR; i++) if (!(pid[i] in keep) && !(pid[i] in skip)) {
          if (parent[i] in skip) { skip[pid[i]] = 1; added = 1 }
          else if (parent[i] in keep) { keep[pid[i]] = 1; added = 1 }
        }
      } while (added)
      for (i = 1; i <= NR; i++) if ((pid[i] in keep) && !(pid[i] in skip) && pid[i] != worker) print pid[i], group[i]
    }'
}
prepath_freeze() {  # in prepath_stop: STOP every descendant of $worker and its process group until a scan finds nobody new
  local p g t new
  # what is recorded already (CONT since, after a TERM it ignored) is stopped again first
  (( ${#procs[@]} == 0 )) || kill -STOP "${!procs[@]}" 2>/dev/null || :
  for g in "${!groups[@]}"; do kill -STOP -- "-$g" 2>/dev/null || :; done
  for (( t = 0; t < 40; t++ )); do
    new=0
    while read -r p g; do
      [[ -n ${procs[$p]:-} ]] && continue
      procs[$p]=1; new=1; kill -STOP "$p" 2>/dev/null || :
      if [[ -n $own && $g =~ ^[1-9][0-9]*$ && $g != 1 && $g != "$own" && -z ${groups[$g]:-} ]]; then
        groups[$g]=1; kill -STOP -- "-$g" 2>/dev/null || :
      fi
    done < <(prepath_procs "$me" "$worker" "${!procs[@]}")
    (( new )) || break
    sleep 0.05
  done
}
prepath_kill_all() {  # KILL every recorded process and group still alive (KILL also ends a stopped process)
  local p g
  for p in "${!procs[@]}"; do kill -0 "$p" 2>/dev/null && { kill -KILL "$p" 2>/dev/null || :; }; done
  for g in "${!groups[@]}"; do kill -0 -- "-$g" 2>/dev/null && { kill -KILL -- "-$g" 2>/dev/null || :; }; done
  return 0
}
prepath_stop() {  # in the watchdog: $1 worker. Freeze every read, TERM it and its process group, then KILL what is left
  local worker=$1 me=$BASHPID own="" p g t alive
  local -A procs=() groups=()
  set +e   # a failed signal or a reaped sleep must not end the stop half way
  # Whatever ends the watchdog during the stop (the merger's own timeout sends TERM to the worker's group) must not
  # leave a read stopped: KILL everything recorded first.
  trap 'trap "" TERM INT HUP; prepath_freeze; prepath_kill_all; exit 0' TERM INT HUP
  own=$(ps -o pgid= -p "$worker" 2>/dev/null | tr -d ' ') || own=""
  [[ $own =~ ^[1-9][0-9]*$ ]] || own=""
  # Freeze first: a stopped process cannot start another, so a read a launcher starts during the stop is seen (its
  # parent is still alive and stopped, or it was reparented to the worker, a subreaper). Process groups (timeout makes
  # its own) are frozen whole.
  prepath_freeze
  # TERM while frozen, then let them run to act on it (git removes its lock files on TERM)
  (( ${#procs[@]} == 0 )) || kill -TERM "${!procs[@]}" 2>/dev/null || :
  for g in "${!groups[@]}"; do kill -TERM -- "-$g" 2>/dev/null || :; done
  (( ${#procs[@]} == 0 )) || kill -CONT "${!procs[@]}" 2>/dev/null || :
  for g in "${!groups[@]}"; do kill -CONT -- "-$g" 2>/dev/null || :; done
  for (( t = 0; t < 15; t++ )); do  # 3 s grace
    alive=0
    for p in "${!procs[@]}"; do kill -0 "$p" 2>/dev/null && { alive=1; break; }; done
    (( alive )) || for g in "${!groups[@]}"; do kill -0 -- "-$g" 2>/dev/null && { alive=1; break; }; done
    (( alive )) || break
    sleep 0.2
  done
  # What is left ignored TERM and may have started more since: freeze again (orphans came back to the subreaper
  # worker), then KILL all of it while nothing can run.
  prepath_freeze
  prepath_kill_all
  trap - TERM INT HUP
}
prepath_gave_up() {  # in the worker, once the watchdog has the token: wait for its cleanup, then leave without a path
  trap '' USR1
  if [[ -n $PREPATH_WATCH ]]; then wait "$PREPATH_WATCH" 2>/dev/null || :; fi
  PREPATH_WATCH=""
  echo "filing order: no path published within ${PREPATH_LIMIT}s, gave up the turn; retried later" >&"${PREPATH_ERR:-2}"
  tick prepathstop
  exit 75
}
prepath_disarm() {  # before any path is published, and at exit: take the token, or learn the watchdog has it
  [[ -n $PREPATH_TOKEN ]] || return 0
  trap '' USR1
  if mkdir -- "$PREPATH_TOKEN" 2>/dev/null; then
    if [[ -n $PREPATH_WATCH ]]; then kill "$PREPATH_WATCH" 2>/dev/null || :; wait "$PREPATH_WATCH" 2>/dev/null || :; fi
    PREPATH_WATCH=""
  elif [[ ! -d $PREPATH_TOKEN ]]; then  # mkdir failed for another reason (a full disk): stop the watchdog all the same
    if [[ -n $PREPATH_WATCH ]]; then kill "$PREPATH_WATCH" 2>/dev/null || :; wait "$PREPATH_WATCH" 2>/dev/null || :; fi
    PREPATH_WATCH=""
  elif [[ ${1:-} != --exit ]]; then
    prepath_gave_up
  else
    if [[ -n $PREPATH_WATCH ]]; then wait "$PREPATH_WATCH" 2>/dev/null || :; fi
    PREPATH_WATCH=""
  fi
  rmdir -- "$PREPATH_TOKEN" 2>/dev/null || :
  PREPATH_TOKEN=""
  if [[ -n $PREPATH_ERR ]]; then exec {PREPATH_ERR}>&- || :; fi
  PREPATH_ERR=""
  trap - USR1   # the watchdog is gone: later children must not inherit an ignored USR1
}
prepath_watchdog() {
  local limit=${MERGER_PREPATH_DEADLINE:-240} worker=$$
  [[ $limit =~ ^[0-9]{1,4}$ ]] && limit=$(( 10#$limit )) || limit=240
  (( limit <= 900 )) || limit=900   # well inside the merger's 1200 s worker timeout, so the stop ends before it
  (( limit > 0 )) && [[ ${OMA_ORDER_MODE:-} =~ ^(use|settle)$ && -n ${OMA_ORDER_TICKET:-} ]] || return 0
  [[ -e $OMA_ORDER_TICKET.path ]] && return 0
  PREPATH_LIMIT=$limit PREPATH_TOKEN="$PWD/.prepath-token.$$"
  rmdir -- "$PREPATH_TOKEN" 2>/dev/null || :
  # The give-up line goes to the worker's own stderr (the log), not to a read's redirection (read_pr 2> pr.err).
  exec {PREPATH_ERR}>&2 || { PREPATH_TOKEN=""; return 0; }
  # USR1, not TERM: the merger's own `timeout 1200` (no -k) must still end this worker with TERM's default action.
  # bash runs the trap once the read it is blocked in ends, which the watchdog makes happen.
  trap prepath_gave_up USR1
  (
    trap - EXIT USR1
    exec {PREPATH_ERR}>&-
    end=$(( SECONDS + limit ))
    while (( SECONDS < end )); do
      [[ -e $OMA_ORDER_TICKET.path ]] && exit 0
      kill -0 "$worker" 2>/dev/null || exit 0
      sleep 1
    done
    mkdir -- "$PREPATH_TOKEN" 2>/dev/null || exit 0   # the worker is publishing (or leaving): nothing to stop
    kill -USR1 "$worker" 2>/dev/null || exit 0
    prepath_stop "$worker"
  ) </dev/null >/dev/null 2>&1 &
  PREPATH_WATCH=$!
}
prepath_watchdog
tick pr
read_pr_rest() {
  gh_get "repos/$REPO/pulls/$PR" pr.json '
    type == "object" and
    (.state == "closed" or
     (.state == "open" and (.base.ref | type == "string" and length > 0) and
      (.head.sha | type == "string" and test("^[0-9a-f]{40}$"))))'
}
read_pr() {
  if [[ ${OMA_LATE_CREDIT_ONLY:-0} == 1 ]]; then
    read_pr_rest
  elif [[ -n ${GITHUB_WORKSPACE:-} && -r "$GITHUB_WORKSPACE/base/.github/merger-pr-reads" ]]; then
    source base/tools/merger_step_read.sh
    source base/tools/merger_pr_read.sh
    read_current_review_pr read_pr_rest
  else
    read_pr_rest
  fi
}
# A deleted pull request (its author's account removed or flagged: #81694 and #104222-#106105 on 30 Nov) answers
# 404 for good, on pulls/<n> and issues/<n> alike, while its refs/pull/<n>/* stay, so the batch checker keeps its
# verdict and the row came back every 3 minutes, about 500 failed workers an hour. A gone pull request is dropped like a
# closed one: its head is marked done and gets no verdict, so a live one taken for gone would lose its verdict. While
# GitHub is degraded a 404 can be transient for minutes on end (the same read, repeated seconds later, answers 404 again),
# so one burst of 404s is not enough. Gone only on two sightings at least OMA_GONE_AFTER seconds apart (default 10
# minutes; the first is noted in $OMA_GONE_DIR/<n> and the merger does not start a worker for that number until then,
# so the wait costs no pull request reads), and at the second the repository answers and issues/<n> answers 404 too. A sighting
# older than 6 hours starts over. Any other failure (a 502, a timeout, a 404 that does not repeat) still exits 1 and the
# row is retried; a successful read forgets the sighting.
GONE_DIR=${OMA_GONE_DIR:-${GITHUB_WORKSPACE:-$PWD}/gone-prs}
pull_request_gone() {
  local name seen now after=${OMA_GONE_AFTER:-600}
  grep -q 'HTTP 404' pr.err 2>/dev/null || return 1
  [[ $after =~ ^[0-9]{1,6}$ ]] || after=600
  now=${EPOCHSECONDS:-$(date -u +%s)}
  seen=$(head -c 12 "$GONE_DIR/$PR" 2>/dev/null | tr -cd '0-9') || seen=""
  if ! [[ $seen =~ ^[1-9][0-9]{9}$ ]] || (( seen > now || now - seen > 21600 )); then
    mkdir -p "$GONE_DIR" && printf '%s\n' "$now" > "$GONE_DIR/.$PR.tmp" && mv -f -- "$GONE_DIR/.$PR.tmp" "$GONE_DIR/$PR" || true
    echo "pull request #$PR answered 404: first sighting, confirmed again in ${after}s at the earliest" >&2
    return 1
  fi
  if (( now - seen < after )); then
    echo "pull request #$PR answered 404 again $(( now - seen ))s after the first sighting: too soon to confirm" >&2
    return 1
  fi
  name=$(gh api "repos/$REPO" --jq .full_name 2>/dev/null) && [[ ${name,,} == "${REPO,,}" ]] || return 1
  gh api "repos/$REPO/issues/$PR" > /dev/null 2> gone.err && return 1
  grep -q 'HTTP 404' gone.err || return 1
  rm -f -- "$GONE_DIR/$PR"
}
REVIEW_TREE="" REVIEW_PENDING=""
# Intake batch (tools/merger_intake.sh, .github/merger-intake "use"): a fresh record of this pull request at this head,
# read by the dispatcher in one GraphQL query for 32 queued pull requests, stands for pulls/<n>, its files and the
# checked file. Any doubt: today's reads.
INTAKE=0 INTAKE_LIVE=0
rm -f -- intake-head.flag intake-evidence 2>/dev/null || :
if [[ ${OMA_LATE_CREDIT_ONLY:-0} != 1 ]] &&
    source "$(dirname "${BASH_SOURCE[0]}")/merger_intake.sh" 2>/dev/null && intake_take; then
  tick intake; : > pr.err
elif ! read_pr 2> pr.err; then
  cat pr.err >&2
  if pull_request_gone; then echo "skip: pull request #$PR not found (deleted), nothing to report"; exit 0; fi
  exit 1
fi
rm -f -- "$GONE_DIR/$PR" 2>/dev/null || true
cat pr.err >&2 2>/dev/null || true
recover_late_credit() {
  local pr head path blob extra merge
  [[ -n $credit_intent && -f $credit_intent ]] || return 0
  IFS=$'\t' read -r pr head path blob extra < "$credit_intent" || return 1
  [[ -z $extra && $pr == "$PR" && $pr =~ ^[1-9][0-9]{0,8}$ && $head == "$HEAD_SHA" &&
     $head =~ ^[a-f0-9]{40}$ && $blob =~ ^[a-f0-9]{40}$ &&
     $path =~ ^(proofs|reductions|statements)/[A-Za-z0-9_.\'-]+[.]lean$ ]] || return 0
  jq -e '(.number | type == "number") and (.merged | type == "boolean") and
    (.base.ref | type == "string") and (.head.sha | type == "string") and
    (.changed_files | type == "number")' pr.json >/dev/null || return 1
  jq -e --argjson pr "$PR" --arg head "$head" '.number == $pr and .merged == true and
    .base.ref == "main" and .head.sha == $head and .changed_files == 1' pr.json >/dev/null || return 0
  merge=$(jq -er '.merge_commit_sha | select(type == "string" and test("^[0-9a-f]{40}$"))' pr.json) || return 1
  timeout -k 1 15 bash -c 'gh "$@"' _ api "repos/$REPO/commits/$merge" > late-merge.json || return 1
  jq -e 'def oid: type == "string" and test("^[0-9a-f]{40}$");
    type == "object" and (.sha | oid) and (.committer.login | type == "string" and length > 0) and
    (.parents | type == "array" and all(.[]; .sha | oid)) and
    (.files | type == "array" and all(.[]; (.sha | oid) and (.filename | type == "string") and
      (.status | type == "string"))) and
    (.commit.message | type == "string")' late-merge.json >/dev/null || return 1
  # GitHub can mark a second PR with the same head merged. Credit only this PR's own checked one-file push.
  jq -e --arg head "$head" --arg merge "$merge" --arg suffix " (#$PR)" --arg path "$path" --arg blob "$blob" '
    .sha == $merge and .committer.login == "github-actions[bot]" and
    (.parents | length == 2) and .parents[1].sha == $head and
    (.commit.message | split("\n")[0] | endswith($suffix) and (test("^\\[batch\\]"; "i") | not)) and (.files | length == 1) and
    (.files[0] | .filename == $path and .sha == $blob and
      (.status == "added" or (.status == "modified" and (.filename | startswith("proofs/")))))' \
    late-merge.json >/dev/null || return 0
  printf '%s %s %s\n' "$PR" "$head" "$merge" >> "$CREDIT_RETRY_FILE" || return 1
  echo "recovered exact late merge credit for #$PR ($merge)"
}
pr_current() {  # pr.json is open, into main and at this run's head; otherwise this run ends here
  if [[ $(jq -r .state pr.json) != open ]]; then
    recover_late_credit && exit 0
    exit 1
  fi
  # Only pull requests into main are ever merged or credited: a pull request into another branch runs whatever copy of
  # check-proof that branch holds, which proves nothing.
  [ "$(jq -r .base.ref pr.json)" = main ] || { echo "not into main: ignored"; exit 0; }
  # A moved head has no decision. Its ordinary run can retire, but a later
  # force-push back to this head must remain eligible for trusted review.
  current_head=$(jq -er '.head.sha | select(type == "string" and test("^[0-9a-f]{40}$"))' pr.json)
  if [[ $current_head != "$HEAD_SHA" ]]; then
    touch stale.flag
    echo "skip: stale (head moved)"
    exit 0
  fi
  [[ ${OMA_LATE_CREDIT_ONLY:-0} != 1 ]] || exit 77
}
pr_current
# Intake: the record is up to MERGER_INTAKE_MAX_AGE old, so before anything that cannot be taken back (a comment, a
# label, a close, a re-run) the pull request is read live (today's read, once) and its state and head checked again.
# A read that fails is a retry with today's path, never a verdict. (A merge needs no read here: it is pinned to the
# head, which git_merge.sh's group leader confirms live before its push.)
# Intake: a review that took a record and then leaves without a decision (any exit other than 0, from anywhere below:
# a live read or relint that failed, git_merge.sh's deferral of a head it could not confirm, a merge API or writer
# exit, an error) keeps its filing-order claim, from the EXIT trap above: an accepted file (its path published for the
# order) keeps its file turn (pull request and path, as save_writer_turn below writes it) while the row waits for its
# retry (tools/merger_order.sh finish_ordered_review drops the lease at once, and the turn only once the row
# settles), so a younger review of the same path waits for it (merger_turn.py writer) instead of merging first.
# 23 Dec: every review does so, not only one that took a record: in 23 cases an older review ended on a refused GitHub read
# or an unconfirmed push, left no turn, and a younger pull request merged its file. One that failed before its file was
# known takes it from the batch checker's accepted verdict (its problem is the file's name); one stopped by the worker's
# time limit (the EXIT trap then sees the exit status 0) counts as failed; a pull request that is closed or merged holds
# nothing. tools/merger_turn.py holding_turns ends the hold 45 minutes after the first save. Off: "off" in
# .github/merger-keep-turn on main (read from the runner's base): as before, only with an intake record.
keep_turn_on() {
  local ctl=""
  read -r ctl 2>/dev/null < "${GITHUB_WORKSPACE:-.}/base/.github/merger-keep-turn" || :
  [[ ${ctl,,} != off* ]]
}
intake_keep_turn() {
  local file=${FPATH:-} said=${VERDICT:-}
  [[ ${TURN_KEPT:-0} == 0 && ${OMA_LATE_CREDIT_ONLY:-0} != 1 ]] || return 0
  if keep_turn_on; then
    if jq -e '.state | type == "string" and . != "open"' pr.json > /dev/null 2>&1; then
      file=""
      [[ -z ${OMA_WRITER_TURN:-} || ${OMA_DEDICATED_WRITER_STORE:-} == 1 ]] || rm -f -- "$OMA_WRITER_TURN"
    elif [[ -z $file && ${VERDICT_MODE:-} == batch ]]; then
      file=$(jq -rse 'select(length == 1) | .[0] | select(.verdict == "accepted") | .kind as $k | .problem | strings |
        select(test("^[A-Za-z0-9_.\u0027-]{1,200}$")) |
        (if $k == "statement" then "statements" elif test("[.]R[0-9]+$") then "reductions" else "proofs" end) + "/" + . + ".lean"' \
        artifact/verdict.json 2>/dev/null) && said=accepted || file=""
    fi
  elif (( ! ${INTAKE:-0} )); then return 0
  fi
  if [[ -n $file && -n ${OMA_WRITER_TURN:-} && $PR =~ ^[1-9][0-9]{0,8}$ ]] && [[ $said == accepted ||
       $(cat -- "${OMA_ORDER_TICKET:-/nonexistent}.path" 2>/dev/null) == "$file" ]]; then
    mkdir -p -- "${OMA_WRITER_TURN%/*}" && printf '%s\t%s\n' "$PR" "$file" > "$OMA_WRITER_TURN.tmp" &&
      mv -- "$OMA_WRITER_TURN.tmp" "$OMA_WRITER_TURN" || true
  fi
  (( ${INTAKE:-0} )) || return 0
  # A lint on the dispatcher's main whose live re-check (lint_live_retry, below) could not read or check out live main
  # decided nothing: the record is dropped too, and the retry takes today's path.
  if (( ${INTAKE_LINT:-0} && ! ${lint_main_live:-0} )) && [[ " $TL" == *" lintlive="* ]]; then intake_drop || :; fi
}
# ... and a doubt about the record itself: the retry takes today's path (intake_drop).
intake_retry() { intake_drop; exit 1; }
intake_live() {
  (( ${INTAKE_LIVE:-0} )) || return 0
  INTAKE_LIVE=0
  if ! read_pr 2> pr.err; then
    cat pr.err >&2
    echo "intake: the live pull request could not be read: retried"
    intake_retry
  fi
  tick intakelive
  pr_current
}
# An infrastructure proposal (title "[infra] ...", any case) is never a submission, whatever files it touches: no
# verdict, comment, label, close or merge from here, ever. Maintainers review and merge those by hand.
# A batch ("[batch] ...", many files) is taken by its own job (tools/batch_pr.sh), never from here either.
# "[site] ..." is the subject of the site batch job's own landings on main (tools/site_batch.sh): a pull request titled
# so is never merged from here, so no commit of this merger can be taken for one of them. Its author is told so, once
# (the marker sitetitle.<pr>, as the waiting comment's), with what to do: rename it and push again; while the comment
# gate is closed the pull request is held (not given a verdict), so the comment is tried again at a later pass.
# 22 Dec: a "[batch]" title may hold one file: 14:36-16:07Z 92 of the batch checker's 147 accepts were such pull requests
# and all ended at this rule, which no title can undo (the batch job lands 3 an hour). While .github/merger-one-file-batch on
# main names folders ("proofs", or "proofs reductions"; anything else, or no file: off), an accept of the batch checker for
# exactly this head goes on, and the title alone decides nothing: the file list of this head (one_file_batch_gate, below)
# must be one new or replaced file in those folders and the live pull request must hold one file and come from a fork.
# Then it is an ordinary pull request to the end (order, holds, lint, duplicates, credit); anything else is left as before.
ONE_FILE_BATCH=""
# An accept given again from .github/merger-batch-again.tsv is given once. When what stops it can pass (the filing order,
# the switch off or not naming its folder), done/later.<pr>.<head>.<time> says so, and tools/batch_handover.py (Again)
# gives it again three hours later while the switch is on. Any other pull request stays with the batch job, as before.
one_file_batch_later() {
  local done_dir=${GITHUB_WORKSPACE:-}/done
  [[ -n ${GITHUB_WORKSPACE:-} && ${VERDICT_MODE:-} == batch && $PR =~ ^[1-9][0-9]{0,8}$ && $HEAD_SHA =~ ^[0-9a-f]{40}$ ]] || return 0
  compgen -G "$done_dir/again.$PR.$HEAD_SHA.*" >/dev/null || return 0
  if touch "$done_dir/later.$PR.$HEAD_SHA.$(date -u +%s)"; then echo "kept for later: given again in three hours at the earliest"; return 0; fi
  echo "one-file batch: could not be kept for later: retried in ten minutes (file list read through the REST API)"
  exit 1
}
one_file_batch_folders() {
  local dir=${GITHUB_WORKSPACE:-.}/base/.github line="" word out=""
  # (the one publisher writes its commits itself: not through it)
  [[ ${VERDICT_MODE:-} == batch && -f $dir/merger-one-file-batch && ! -e $dir/merger-publisher ]] || return 1
  read -r line < "$dir/merger-one-file-batch" || [[ -n $line ]] || return 1
  for word in $line; do
    [[ $word == proofs || $word == reductions ]] || return 1
    out+="${out:+|}$word"
  done
  [[ -n $out ]] || return 1
  jq -e '(.title // "") | test("^[\\s\\p{Cc}]*\\[batch\\]"; "i")' pr.json >/dev/null &&
    jq -e '(.changed_files // 1) == 1' pr.json >/dev/null &&
    jq -se 'length == 1 and .[0].verdict == "accepted"' artifact/verdict.json >/dev/null 2>&1 || return 1
  ONE_FILE_BATCH=$out
}
if one_file_batch_folders; then
  echo "one-file batch: its accept goes on if this head holds exactly one file ($ONE_FILE_BATCH)"
elif jq -e '(.title // "") | test("^[\\s\\p{Cc}]*\\[(infra|batch|site)\\]"; "i")' pr.json >/dev/null; then
  prepath_disarm
  if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
    { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
  fi
  if jq -e '(.title // "") | test("^[\\s\\p{Cc}]*\\[site\\]"; "i")' pr.json >/dev/null; then
    intake_live
    if source "$(dirname "${BASH_SOURCE[0]}")/site_receipt.sh"; then
      site_receipt_comment_once "$PR" "Not checked: a title starting with \`[site]\` is kept for the site's batch job (its own commits on main), so the merger never merges this pull request. Rename it (for instance after the problem it is for) and push a new commit to have it checked. This is said once." sitetitle
      if MARKS=$(site_yield_marks) && [[ ! -e $MARKS/sitetitle.$PR ]]; then
        # (the comment gate was closed: held, no verdict, so a later pass tries the comment again)
        touch order_hold.flag
        echo "held: title starts with [site], its comment deferred (gate): tried again at a later pass"
        exit 0
      fi
    fi
    echo "skip: title starts with [site] (kept for the site batch job's landings): never merged from here; its author is told once"
    exit 0
  fi
  if jq -e '((.title // "") | test("^[\\s\\p{Cc}]*\\[batch\\]"; "i")) and (.changed_files // 1) == 1' pr.json >/dev/null; then one_file_batch_later; fi
  echo "skip: infrastructure proposal or batch, left for a maintainer or the batch job"
  exit 0
fi
# The changed files and the checked file come from git, which does not use the API budget. The head comes first:
# while .github/batch-head-routes is on main, the one-file rule is read from refs/pull/<n>/head (tools/batch_heads.py:
# one parent that main contains, then exactly one added file not on main, or exactly one modified proofs/<id>.lean
# that main holds as that parent does: the diff GitHub's merge into main would show). Reading refs/pull/<n>/merge
# makes GitHub build and write a test merge (a full tree and a ref, under the repository's write lock), so the merge
# ref is read only when the head cannot prove the answer (two parents, more commits, a parent older than the graph,
# the file already on main or changed there since, more than one path), or when the switch is off; the API is the
# fallback after that, as before. The graph of main's commits (no trees) is shared by the slots.
# Under the switches of the check that a file is on main (tools/landed_tip.sh): off, REST is not asked, and without an
# answer from Git the row waits.
own_landing_on() {
  local ctl=""
  [[ ${MERGER_EARLY_ON_MAIN:-1} == 1 && ${MERGER_LANDED_TIP:-1} == 1 && ${MERGER_LANDED_ASK:-1} == 1 ]] || return 1
  read -r ctl 2>/dev/null < "${GITHUB_WORKSPACE:-.}/base/.github/merger-landed-tip" || :
  [[ ${ctl,,} != off* && ${ctl,,} != local* ]]
}
# Did this pull request itself land $FPATH? For when Git cannot say; two REST reads. The merge commit GitHub names for it
# must carry its number and change exactly that file. 0: yes (LANDED set); 1: no, another pull request did; 3: a batch
# job landed it; 2: unknown (no answer, or its head is on main and GitHub has not marked it merged yet).
own_landing_rest() {
  local got="" merged="" sha="" parents="" files="" subject=""
  got=$(timeout -k 1 20 bash -c 'gh "$@"' _ api "repos/$REPO/pulls/$PR" --jq '[.merged, (.merge_commit_sha // "-")] | @tsv' 2>/dev/null) || return 2
  IFS=$'\t' read -r merged sha <<< "$got"
  if [[ $merged == false ]]; then
    got=$(timeout -k 1 30 bash -c 'gh "$@"' _ api "repos/$REPO/compare/$HEAD_SHA...main?per_page=1&page=2" --jq .merge_base_commit.sha 2>/dev/null) &&
      [[ $got =~ ^[0-9a-f]{40}$ && $got != "$HEAD_SHA" ]] && return 1
    return 2
  fi
  [[ $merged == true && $sha =~ ^[0-9a-f]{40}$ ]] || return 2
  got=$(timeout -k 1 20 bash -c 'gh "$@"' _ api "repos/$REPO/commits/$sha" \
    --jq '[([.parents[].sha] | join(" ")), ([.files[].filename] | join("|")), (.commit.message | split("\n")[0])] | @tsv' 2>/dev/null) || return 2
  IFS=$'\t' read -r parents files subject <<< "$got"
  [[ $subject =~ \ \(#([0-9]+)\)$ ]] || return 2
  [[ ${BASH_REMATCH[1]} == "$PR" ]] || return 1   # (another pull request with the same head)
  [[ ${parents#* } == "$HEAD_SHA" && $parents == *" "* ]] || return 2
  [[ ${subject,,} != '[batch]'* ]] || return 3
  [[ $files == "$FPATH" ]] || return 2
  LANDED=$sha
}
main_graph() {  # $1: a commit of main. Afterwards the shared commits-only graph of main ($HEAD_GRAPH) holds it.
  local config
  HEAD_GRAPH="${GITHUB_WORKSPACE:-$PWD}/head-graph.git"
  config=$(git -C base rev-parse --path-format=absolute --git-path config) || return 1
  # Every review comes here while the switch is on: when the graph already holds this main (main moves a few times a
  # minute, reviews come several times as often), answer without the lock, so the slots queue only for a real fetch.
  [[ -d $HEAD_GRAPH ]] && git --no-lazy-fetch -C "$HEAD_GRAPH" cat-file -e "$1^{commit}" 2>/dev/null && return 0
  ( flock -w 60 9 || exit 1
    if [[ ! -d $HEAD_GRAPH ]]; then
      git init -q --bare "$HEAD_GRAPH" && git -C "$HEAD_GRAPH" config remote.origin.promisor true &&
        git -C "$HEAD_GRAPH" config remote.origin.partialclonefilter tree:0 || exit 1
    fi
    # --no-lazy-fetch: the graph is a promisor (tree:0) clone, so a plain cat-file -e of a commit it lacks fetches it
    # from GitHub with no time limit, under the lock every slot waits on (11 Dec: one review hung 1200 s here while
    # GitHub throttled). Only the bounded fetch below may go to GitHub.
    git --no-lazy-fetch -C "$HEAD_GRAPH" cat-file -e "$1^{commit}" 2>/dev/null ||
      timeout -k 5 60 git --git-dir="$HEAD_GRAPH" -c include.path="$config" fetch -q --no-tags --filter=tree:0 \
        --depth "${HEAD_GRAPH_DEPTH:-20000}" origin "+$1:refs/graph/main"
  ) 9> "$HEAD_GRAPH.lock"
}
# Per-review fetches (head_files, the merge ref, the lint and landed reads of main below) and the group leader's
# refs (git_merge.sh) write their objects into this slot's repository, and nothing collects them before the slot's
# next refresh: 12 Dec 03:38Z, 48 slots held 11.2 GB of such private packs and 2.6 GB of loose objects (disk_diag),
# the review disk fell ~260 MB/min. So, before this review's first fetch, put the slot back as it was copied: the
# first review after a slot copy records its refs, packs, loose objects and shallow file; each later one resets the
# lint-checkout index paths to HEAD, puts every ref back (deletes new ones, restores moved ones, one transaction),
# drops the reflogs and FETCH_HEAD, restores the shallow file and only then deletes every pack and loose object
# that is not on the record. No reachability walk; every step that fails stops before any object is deleted.
# A refresh (rsync --delete) removes the record, so it is taken again. MERGER_SLOT_CLEAN=0 turns it off.
slot_clean() {
  [[ ${MERGER_SLOT_CLEAN:-1} != 0 ]] || return 0
  local gd rec n=0 kb=0 f name oid ref sym
  gd=$(git -C base rev-parse --absolute-git-dir 2>/dev/null) && [[ -d $gd/objects/pack ]] || return 0
  rec=$gd/oma-slot-objects
  [[ ! -e $gd/gc.pid ]] || return 0   # a repack in progress here may be moving recorded objects into a new pack
  if [[ ! -s $rec/list ]]; then
    # never let git repack this slot behind the record's back (actions/checkout sets 0; the slot copies that config),
    # and keep no reflog that could point at an object this cleanup deletes
    [[ $(git -C base config --get gc.auto 2>/dev/null) == 0 ]] || git -C base config gc.auto 0 || return 0
    [[ $(git -C base config --get maintenance.auto 2>/dev/null) == false ]] || git -C base config maintenance.auto false || return 0
    [[ $(git -C base config --get core.logAllRefUpdates 2>/dev/null) == false ]] || git -C base config core.logAllRefUpdates false || return 0
    rm -rf -- "$rec" && mkdir -p "$rec" || return 0
    if [[ -f $gd/shallow ]]; then cp -p -- "$gd/shallow" "$rec/shallow" || { rm -rf -- "$rec"; return 0; }; fi
    git -C base for-each-ref --format='%(objectname) %(refname) %(symref)' > "$rec/refs" || { rm -rf -- "$rec"; return 0; }
    ( cd "$gd/objects" && { find pack -maxdepth 1 -type f -name 'pack-*'; find . -mindepth 2 -maxdepth 2 -type f -path './[0-9a-f][0-9a-f]/*'; } ) |
      LC_ALL=C sort > "$rec/list.new" && echo end >> "$rec/list.new" && mv -- "$rec/list.new" "$rec/list" || rm -rf -- "$rec"
    return 0
  fi
  [[ $(tail -n 1 "$rec/list") == end && -f $rec/refs ]] || { rm -rf -- "$rec"; return 0; }   # a cut record: take it again
  # A git that outlived the previous review here (an inner timeout's fetch or push survives the worker's outer
  # timeout: each GNU timeout is its own process group) may still be writing refs or reading objects: leave the
  # slot alone this time. Busy = a live process, other than this review's own
  # (its launcher above, its watchdog and children below), that works in the slot, names its .git or this slot's
  # work_N/base, or has its .git in GIT_DIR/alternates. One scan of /proc; no /proc or a failed scan skips.
  local busy
  busy=$(python3 -I - "${gd%/.git}" "$gd" "$$" 2>/dev/null <<'PY'
import os, re, sys
top, gd, me = sys.argv[1], sys.argv[2], int(sys.argv[3])
m = re.search(r"/base_([0-9]+)$", top)
work = os.path.join(os.path.dirname(top), "work_" + m.group(1), "base") if m else None
ppid = {}
for d in os.listdir("/proc"):
    if d.isdigit():
        try:
            st = open("/proc/%s/stat" % d).read()
            ppid[int(d)] = int(st[st.rindex(")") + 2:].split()[1])
        except (OSError, ValueError):
            pass
if not ppid:
    print("no /proc"); sys.exit(0)
own, p = set(), me
while p > 1 and p not in own:          # this review's launcher chain
    own.add(p); p = ppid.get(p, 0)
def mine(p):                           # this review's watchdog, its children, this scan
    seen = set()
    while p > 1 and p not in seen:
        if p == me: return True
        seen.add(p); p = ppid.get(p, 0)
    return False
needles = [gd + "/", gd + "\0", top + "\0"] + ([work] if work else [])
for p in ppid:
    if p in own or p == os.getpid() or mine(p):
        continue
    try:
        cwd = os.readlink("/proc/%d/cwd" % p)
    except OSError:
        continue                       # not ours to read: another user's process
    if cwd == top or cwd.startswith(top + "/"):
        print("pid %d works in the slot" % p); sys.exit(0)
    for f in ("cmdline", "environ"):
        try:
            b = open("/proc/%d/%s" % (p, f), "rb").read().decode("utf-8", "replace") + "\0"
        except OSError:
            continue
        if any(n in b for n in needles):
            print("pid %d names the slot" % p); sys.exit(0)
PY
  ) || busy="scan failed"
  if [[ -n $busy ]]; then echo "slot clean: skipped ($busy)"; return 0; fi
  # Nobody else is in the slot, so every lock and temporary object file left in it is a leftover of a killed git
  # (head_files' 30 s fetch timeout kills about half of them: 12 Dec 07:30-07:50Z, 47 of 48 cleanups skipped on
  # such files when they still counted as "busy"). Remove them first: a ref lock would fail the ref transaction.
  local stale=0 stale_names="" age
  while IFS= read -r -d '' f; do
    if (( stale < 3 )); then   # name the first few (path in .git, age), so the vlog shows what killed gits leave
      age=$(( $(date +%s) - $(stat -c %Y "$f" 2>/dev/null || date +%s) ))
      stale_names+=" ${f#"$gd"/}:${age}s"
    fi
    kb=$(( kb + $(stat -c %b "$f" 2>/dev/null || echo 0) / 2 )); rm -f -- "$f" && stale=$((stale + 1))
  done < <(
    find "$gd" -maxdepth 4 -type f \( -name '*.lock' -o -name 'tmp_pack_*' -o -name 'tmp_idx_*' -o -name 'tmp_rev_*' \
      -o -name 'tmp_obj_*' -o -name 'tmp_bitmap_*' -o -name 'tmp_mtimes_*' \) ! -path "$rec/*" -print0 2>/dev/null)
  git -C base reset -q -- statements reductions data content/proposals content/physics/problems 2>/dev/null || return 0
  # refs: every ref that is not on the record goes, every recorded one gets its recorded value (symbolic refs are left)
  awk 'NF == 2 {print $2}' "$rec/refs" > "$rec/refnames" &&
    git -C base for-each-ref --format='%(objectname) %(refname) %(symref)' > "$rec/refs.now" || return 0
  {
    while read -r oid ref sym; do
      [[ -z $sym ]] || continue
      grep -qxF -- "$ref" "$rec/refnames" || printf 'delete %s\n' "$ref"
    done < "$rec/refs.now"
    while read -r oid ref sym; do
      [[ -z $sym ]] || continue
      [[ $(git -C base rev-parse -q --verify "$ref" 2>/dev/null) == "$oid" ]] || printf 'update %s %s\n' "$ref" "$oid"
    done < "$rec/refs"
  } > "$rec/refs.todo" || return 0
  if [[ -s $rec/refs.todo ]]; then git -C base update-ref --stdin < "$rec/refs.todo" || return 0; fi
  rm -f -- "$gd/FETCH_HEAD" && rm -rf -- "$gd/logs/refs/oma" "$gd/logs/refs/remotes" || return 0
  # shallow: replaced whole (a truncated shallow file reads as "not shallow": walks from HEAD then fail)
  if [[ -f $rec/shallow ]]; then
    cp -p -- "$rec/shallow" "$gd/shallow.oma-tmp" && mv -f -- "$gd/shallow.oma-tmp" "$gd/shallow" ||
      { rm -f -- "$gd/shallow.oma-tmp"; return 0; }
  else
    rm -f -- "$gd/shallow" || return 0
  fi
  while IFS= read -r f; do
    name=${f##*/}
    # packs: whole pack-<hash>.* sets only (never a tmp_pack_* or tmp_idx_* that some other git may be writing)
    [[ $f == pack/pack-* || $f =~ ^\./[0-9a-f]{2}/[0-9a-f]{38,62}$ ]] || continue
    [[ $f == pack/* && ! $name =~ ^pack-[0-9a-f]{40,64}\.(pack|idx|rev|bitmap|keep|promisor|mtimes)$ ]] && continue
    kb=$(( kb + $(stat -c %b "$gd/objects/$f" 2>/dev/null || echo 0) / 2 ))
    rm -f -- "$gd/objects/$f" && n=$((n + 1))
  done < <( cd "$gd/objects" && { find pack -maxdepth 1 -type f -name 'pack-*'; find . -mindepth 2 -maxdepth 2 -type f -path './[0-9a-f][0-9a-f]/*'; } |
            LC_ALL=C sort | LC_ALL=C comm -23 - <(sed '$d' "$rec/list") )
  (( n == 0 && stale == 0 )) || echo "slot clean: $n files, $(( kb / 1024 )) MB, $stale leftover lock/tmp${stale_names:+ (}${stale_names# }${stale_names:+)}"
}
# 16 Dec: a read GitHub refused with gitmon fail-fast is noted for the dispatcher at once (tools/merger_backoff.sh
# github_failfast_update pauses new admissions). The read's stderr goes to its own file, not the worker log, so the
# end-of-worker log scan does not note it again.
note_failfast() {  # $1 the read's stderr file
  [[ -n ${OMA_FAILFAST_FILE:-} && -s $1 ]] && grep -qE 'gitmon refuses to schedule us|fail-fast:network' "$1" 2>/dev/null || return 0
  date -u +%s >> "$OMA_FAILFAST_FILE" 2>/dev/null || :
}
# 16 Dec: while GitHub refuses the merger's Git reads, a review skips the PR head and merge ref fetches (15:11-15:43Z
# the head fetch failed in 90 of 90 reviews, ~30 s each, the merge ref fetch hit its 60 s bound in 88 of 89; together 29%
# of worker time) and reads the change through the API (projected files or the REST file list). Each such read appends
# "<epoch> F|S" to $OMA_GITREAD_FILE. Paused: 3 or more failures in 300 s and none succeeded since the last one; one
# review per 90 s still tries Git (the probe), and pull requests whose number ends in 0 always do (comparison group).
# Switch: .github/merger-git-reads 'auto' (absent or anything else: always read through Git, as before).
# 22 Dec: 'api': no review tries Git first. 05:17-10:42Z that first read failed in 570 of 597 reviews that tried it
# (263 cut at our 30 s limit), and each one asked GitHub for an old head's whole tree (up to 84 MB) that nobody used.
git_read_note() {  # $1 F or S, $2 the read's stderr (a missing ref is GitHub's answer, not a refused read)
  [[ -n ${OMA_GITREAD_FILE:-} && ${GIT_READ_ROLE:-} != control ]] || return 0   # only probes speak for a pause
  [[ $1 != F || -z ${2:-} ]] || ! grep -qiE "couldn't find remote ref|not our ref" "$2" 2>/dev/null || return 0
  printf '%s %s\n' "$(date -u +%s)" "$1" >> "$OMA_GITREAD_FILE" 2>/dev/null || :
}
git_reads_paused() {
  local f=${OMA_GITREAD_FILE:-} ctl="" now t k fails=0 probe
  { read -r ctl < "${GITHUB_WORKSPACE:-}/base/.github/merger-git-reads"; } 2>/dev/null || :
  [[ ${ctl,,} != api ]] || return 0
  [[ -n $f && -r $f && ${PR:-} =~ ^[1-9][0-9]*$ ]] || return 1
  [[ ${ctl,,} == auto ]] || return 1
  now=$(date -u +%s)
  local -a rows=()
  mapfile -t rows < <(tail -n 400 "$f" 2>/dev/null)
  for t in "${rows[@]}"; do   # in file order: a success clears the failures before it
    k=${t#* }; t=${t%% *}
    [[ $t =~ ^[1-9][0-9]{9}$ ]] || continue
    if [[ $k == S ]]; then fails=0
    elif [[ $k == F ]] && (( t > now - 300 && t <= now + 5 )); then fails=$(( fails + 1 )); fi
  done
  (( fails >= 3 )) || return 1
  if [[ $PR == *0 ]]; then   # comparison group: always Git; while paused its outcomes are not logged
    GIT_READ_ROLE=control
    if declare -F tick >/dev/null; then tick gitreadcontrol; fi
    return 1
  fi
  # A failed head read may have crossed the threshold. Only a new
  # review may reserve the next probe, never the second fetch.
  [[ ${1:-} == recheck ]] && return 0
  probe=$f.probe
  if (
    exec 8>> "$probe.lock" && flock -n 8 || exit 1
    [[ -n $(find "$probe" -maxdepth 0 -newermt "@$(( now - 90 ))" 2>/dev/null) ]] && exit 1
    touch "$probe"
  ); then   # this review is the probe: it reads through Git
    GIT_READ_ROLE=probe
    if declare -F tick >/dev/null; then tick gitreadprobe; fi
    return 1
  fi
  return 0
}
merge_ref_allowed() {
  # A missing ref is not a transport refusal. Preserve the conflict
  # check, and let the original control and probe reviews finish.
  if (( HEAD_FETCH_FAILED )) && [[ ${GIT_READ_ROLE:-} != probe && ${GIT_READ_ROLE:-} != control ]] &&
     ! grep -qiE "couldn't find remote ref|not our ref" head_fetch.err 2>/dev/null &&
     git_reads_paused recheck; then
    GIT_READS_PAUSED=1
    if declare -F tick >/dev/null; then tick gitreadreskip; fi
    return 1
  fi
  return 0
}
head_files() {
  local main
  [[ -r ${GITHUB_WORKSPACE:-}/base/.github/batch-head-routes ]] || return 1
  if (( ${GIT_READS_PAUSED:-0} )); then
    HEAD_FETCH_FAILED=1   # the API routes below take it as a failed transfer
    if declare -F tick >/dev/null; then tick gitreadskip; fi
    return 1
  fi
  # Bounded, so a slow GitHub sends the review on to the merge ref instead of holding the slot.
  if ! timeout -k 5 30 git -C base fetch -q --atomic --no-tags --no-write-fetch-head --refmap= --depth 2 origin \
      "+refs/pull/$PR/head:refs/oma/review/head" "+refs/heads/main:refs/oma/review/main" 2> head_fetch.err; then
    if declare -F note_failfast >/dev/null; then note_failfast head_fetch.err; fi
    if declare -F git_read_note >/dev/null; then git_read_note F head_fetch.err; fi
    HEAD_FETCH_FAILED=1
    if declare -F tick >/dev/null; then tick headfetchfail; fi
    return 1
  fi
  if declare -F git_read_note >/dev/null; then git_read_note S; fi
  if declare -F tick >/dev/null; then tick headfetched; fi
  [[ $(git -C base rev-parse --verify refs/oma/review/head) == "$HEAD_SHA" ]] &&
    main=$(git -C base rev-parse --verify refs/oma/review/main) || return 1
  if ! main_graph "$main"; then
    if declare -F tick >/dev/null; then tick graphfail; fi
    return 1
  fi
  if declare -F tick >/dev/null; then tick graphready; fi
  GIT_NO_LAZY_FETCH=1 python3 -I base/tools/batch_heads.py files base "$HEAD_GRAPH" "$main" "$PR" "$HEAD_SHA" > head-files.json || return 1
  mv head-files.json files.json && echo "$main" > mergebase.txt
}
slot_clean || :
# Only after transport failure. A successful fetch with a moved head, a
# conflicting diff or an incomplete ancestry keeps the normal merge route.
projected_addition() {
  local ROOT=${GITHUB_WORKSPACE:-} tree=${REVIEW_TREE:-} staged=0
  [[ $HEAD_FETCH_FAILED == 1 && -n $ROOT && ${PWD##*/work_} =~ ^([1-9]|1[0-6])$ &&
     ( -n $tree || -n ${REVIEW_PENDING:-} ) ]] &&
    [[ $(step_read_mode "${PWD##*/work_}" merger-pr-reads) == use ]] || return 1
  if [[ -z $tree ]]; then
    tree=$(read_unhinted_addition) || return 1
    staged=1
  fi
  python3 -I base/tools/review_patch.py --projection "$REPO" "$PR" "$HEAD_SHA" \
    <<< "$tree" > projected-files.json || return 1
  mv -- projected-files.json files.json || return 1
  REVIEW_TREE=$tree
  if (( staged )); then tick pathverified; fi
  return 0
}
GITREF=0 REST_FILES=0 HEAD_FETCH_FAILED=0 PROJECTED_FILES=0 GIT_READS_PAUSED=0
# (intake: this review reads neither the head nor the merge ref through Git, so it is never the paused reads' probe)
if (( ! INTAKE )); then git_reads_paused && GIT_READS_PAUSED=1; fi
rm -f merge_ref.err
if (( INTAKE )); then
  # (written after slot_clean: the blob's object, hashed again here, stays until the next review's cleanup)
  if [[ -n $INTAKE_BLOB ]]; then
    [[ $(git -C base hash-object -w --stdin < intake-blob) == "$INTAKE_BLOB" ]] || { echo "intake: blob lost: retried"; exit 1; }
  fi
  cp intake-files.json files.json
  tick intakefiles
elif head_files; then
  tick headref; GITREF=1
elif projected_addition; then
  tick projectedfiles; PROJECTED_FILES=1
elif [[ -n ${GITHUB_WORKSPACE:-} && -r "$GITHUB_WORKSPACE/base/.github/merger-rejected-diff" ]] &&
    PR="$PR" bash base/tools/rejected_diff.sh > files.json; then
  tick filteredrefs
# Bounded like every other read before the filing-order path is published: while this fetch hangs (GitHub read
# failures, 9 Dec), every later review waits for this one (tools/merger_turn.py).
elif (( ! GIT_READS_PAUSED )) && merge_ref_allowed &&
   { timeout -k 5 "${MERGE_REF_FETCH_TIMEOUT:-60}" git -C base fetch -q --no-tags --depth 2 origin "refs/pull/$PR/merge" 2> merge_ref.err ||
     { note_failfast merge_ref.err; git_read_note F merge_ref.err; false; }; } &&
   { git_read_note S; [ "$(git -C base rev-parse FETCH_HEAD^2 2>/dev/null)" = "$HEAD_SHA" ]; }; then
  git -C base diff --name-status FETCH_HEAD^1 FETCH_HEAD > names.txt
  python3 -I -c '
import json
st = {"A": "added", "M": "modified", "D": "removed"}
rows = [l.rstrip("\n").split("\t") for l in open("names.txt") if l.strip()]
json.dump([{"filename": r[-1], "status": st.get(r[0][0], r[0])} for r in rows], open("files.json", "w"))'
  git -C base rev-parse FETCH_HEAD^1 > mergebase.txt   # main as GitHub merged it (parent shas kept: later fetches move FETCH_HEAD)
  GITREF=1
else
  REST_FILES=1
  gh_get "repos/$REPO/pulls/$PR/files" files.json '
    type == "array" and all(.[]; type == "object" and
    (.filename | type == "string") and (.status | type == "string"))'
fi
if declare -F intake_compare >/dev/null; then intake_compare; fi
MERGE_REF_MISSING=0
grep -qiE "couldn't find remote ref" merge_ref.err 2>/dev/null && MERGE_REF_MISSING=1
one_file_batch_left() {  # $1 why: left for the batch job, exactly as the title rule above leaves it
  prepath_disarm
  if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
    { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
  fi
  echo "skip: infrastructure proposal or batch, left for a maintainer or the batch job ($1)"
  exit 0
}
one_file_batch_order() {  # 0: no older open pull request of another author holds this file; else the reason is printed
  # The owner's rule: the oldest pull request goes first. The batch job keeps it (tools/batch_pr.sh "filing order"), so
  # this road does too, with its lists, its rules and no Git read: the open batches (refs/tags/oma-open-batches/list/<at>,
  # shared by the batch jobs, read over REST at most every ten minutes for all slots), the site's list of single pull
  # requests and the site's own queue (a receipt already accepted there stops the file whoever sent it: it is credited
  # once). A list that cannot be read, is over three hours old or may have begun before this pull request was opened
  # decides nothing: the pull request is left for the batch job. The files of a batch come from the batch jobs' own map of
  # every head (map/<at>, tools/batch_lib.sh _open_map_publish), not only from its description. An older batch the map did
  # not read is read over REST; one of over 300 files: left. 2: not known now (a read failed, no recent list or map, over
  # ten batches not read): the review comes back.
  OPEN_LISTS="${GITHUB_WORKSPACE:-}/open-batches" python3 -I - "$PR" <<'PY'
import calendar, fcntl, glob, hashlib, json, os, re, subprocess, sys, time, urllib.parse

def left(why, code=1):
    print(why)
    raise SystemExit(code)

def run(*args, limit=30):
    return subprocess.run(args, capture_output=True, timeout=limit, check=True).stdout

def blob(sha):
    data = run("gh", "api", f"{repo}/git/blobs/{sha}", "-H", "Accept: application/vnd.github.raw", limit=60)
    if hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() != sha:   # (whole, or not used)
        raise ValueError("cut")
    return data.decode()

def when(text):
    return calendar.timegm(time.strptime(re.sub(r"\.\d+Z$", "Z", text), "%Y-%m-%dT%H:%M:%SZ"))

repo, d = "repos/" + os.environ["REPO"], os.environ["OPEN_LISTS"]

def newest(kind=""):
    names = [int(m[1]) for m in (re.fullmatch(r".*/" + kind + r"([1-9][0-9]{8,10})\.json", f) for f in glob.glob(d + "/*.json")) if m]
    return max(names, default=0)

def keep(kind, at, data):
    with open(f"{d}/{kind}{at}.tmp", "w") as out:
        json.dump(data, out)
    os.replace(f"{d}/{kind}{at}.tmp", f"{d}/{kind}{at}.json")
    for f in glob.glob(d + "/*.json"):
        if re.fullmatch(re.escape(d + "/" + kind) + r"[1-9][0-9]{8,10}\.json", f) and f != f"{d}/{kind}{at}.json":
            os.unlink(f)

def tree(sha):
    top = json.loads(run("gh", "api", f"{repo}/git/commits/{sha}"))["tree"]["sha"]
    return {e["path"]: e["sha"] for e in json.loads(run("gh", "api", f"{repo}/git/trees/{top}"))["tree"] if e["type"] == "blob"}

def files_of(n):
    """A pull request's files now, by REST, all of them (None: over 300; a short answer: an error)."""
    count = json.loads(run("gh", "api", f"{repo}/pulls/{n}"))["changed_files"]
    if count > 300:
        return None
    names = []
    for page in (1, 2, 3):
        got = json.loads(run("gh", "api", f"{repo}/pulls/{n}/files?per_page=100&page={page}"))
        names += [f["filename"] for f in got]
        if len(got) < 100:
            break
    if len(set(names)) != count:
        raise ValueError("cut")
    return names

def refresh_map(found):
    at = max(found, default=0)
    if at <= newest("map-"):
        return
    blobs = tree(found[at])
    text = {k: blob(blobs[k]) for k in ("meta", "read", "nohead", "files")}
    lines = {k: v.splitlines() for k, v in text.items()}
    if text["meta"].strip() != f"map at {at} read {len(lines['read'])} nohead {len(lines['nohead'])} files {len(lines['files'])}" or not lines["read"]:
        raise ValueError("the shared map fails its checks")
    known, dead, held = {int(l.split(" ")[0]) for l in lines["read"]}, {int(l) for l in lines["nohead"]}, {}
    for line in lines["files"]:
        n, path = line.split("\t")
        if path.startswith(("proofs/", "reductions/")):
            held.setdefault(path, []).append(int(n))
    # the few heads the batch jobs could not read, once for all slots (oldest first, 40 at most, 40 seconds)
    with open(f"{d}/{newest()}.json") as file:
        rest = sorted(int(n) for n in json.load(file)["by"] if int(n) not in known and int(n) not in dead)
    stop = time.monotonic() + 40
    for n in rest[:40]:
        if time.monotonic() > stop:
            break
        try:
            names = files_of(n)
        except Exception:
            continue
        if names is not None:
            known.add(n)
            for path in names:
                held.setdefault(path, []).append(n)
    keep("map-", at, {"known": sorted(known), "dead": sorted(dead), "held": held})

def refresh():
    found, maps = {}, {}
    for r in json.loads(run("gh", "api", repo + "/git/matching-refs/tags/oma-open-batches")):
        m = re.fullmatch(r"refs/tags/oma-open-batches/list/([1-9][0-9]{8,10})", r["ref"])
        if m and int(m[1]) <= time.time() + 60 and r["object"]["type"] == "commit":
            found[int(m[1])] = r["object"]["sha"]
        m = re.fullmatch(r"refs/tags/oma-open-batches/map/([1-9][0-9]{8,10})", r["ref"])
        if m and int(m[1]) <= time.time() + 60 and r["object"]["type"] == "commit":
            maps[int(m[1])] = r["object"]["sha"]
    if max(found, default=0) > newest():
        refresh_list(found)
    refresh_map(maps)

def refresh_list(found):
    at = max(found)
    blobs = tree(found[at])
    text = {k: blob(blobs[k]) for k in ("meta", "queue", "paths")}
    by, held = {}, {}
    for line in text["queue"].splitlines():
        n, author, _ = line.split(" ")
        by[str(int(n))] = author.lower()
    if text["meta"].strip() != f"at {at} count {len(text['queue'].splitlines())}" or not by:
        raise ValueError("the shared list fails its checks")
    for line in text["paths"].splitlines():
        n, path = line.split("\t")
        held.setdefault(path, []).append(int(n))
    keep("", at, {"by": by, "held": held})

try:
    pr, live = int(sys.argv[1]), json.load(open("pr.json"))
    me, opened, path = live["user"]["login"].lower(), when(live["created_at"]), json.load(open("files.json"))[0]["filename"]
    os.makedirs(d, exist_ok=True)
    with open(d + "/lock", "a") as lock:
        busy = 0
        for _ in range(150):
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except OSError:
                busy += 1
                if busy > 3 and newest() and newest("map-"):   # (another slot is reading new ones: these will do)
                    break
                time.sleep(1)
        else:
            raise TimeoutError("lock")
        read = os.path.getmtime(d + "/read") if os.path.exists(d + "/read") else 0
        if time.time() - read >= 600 and busy <= 3:
            open(d + "/read", "w").close()   # (a failed read is not repeated by every slot either)
            try:
                refresh()
            except Exception:
                if not newest() or not newest("map-"):
                    os.utime(d + "/read", (time.time() - 540,) * 2)   # (nothing to go on: read again in a minute)
                    raise
        at = newest()
        if at < time.time() - 10800:
            left("the list of open batches is too old for it", 2)
        if not opened < at:
            left("no list of open batches begun after it yet", 2)
        with open(f"{d}/{at}.json") as file:
            listed = json.load(file)
        at = newest("map-")
        if at < time.time() - 10800:
            left("the batch jobs' file map is too old for it", 2)
        if not opened < at - 600:   # (its heads can come from a tag up to 10 minutes older: BATCH_HEADS_SHARE_SECONDS)
            left("no file map begun after it yet", 2)
        with open(f"{d}/map-{at}.json") as file:
            whole = json.load(file)
except Exception as error:
    left(f"the list of open batches could not be read: {type(error).__name__}", 2)
known, dead = set(whole["known"]), set(whole["dead"])
others = {int(n) for n, who in listed["by"].items() if int(n) < pr and who != me} - dead   # (dead: it cannot land)
older = sorted(others.intersection(listed["held"].get(path, []) + whole["held"].get(path, [])))
if older:
    left(f"filing order: the older batch #{older[0]} of another author has this file")
unread = sorted(others - known)
if len(unread) > 10:
    left(f"filing order: the files of {len(unread)} older batches are not known", 2)
for n in unread:
    try:
        names = files_of(n)
    except Exception:
        left(f"the older batch #{n} could not be read", 2)
    if names is None:
        left(f"filing order: the files of the older batch #{n} are not known")
    if path in names:
        left(f"filing order: the older batch #{n} of another author has this file")
site = os.environ.get("OMA_SITE") or "https://lefttosolve.com"
query = urllib.parse.urlencode({"view": "earliest", "paths": path, "by": me})
try:
    answer = json.loads(run("curl", "-sS", "-m", "25", "--fail", f"{site}/api/pending?{query}"))
    as_of, began = when(answer["asOf"]), when(answer["listedFrom"]) if answer.get("listedFrom") else None
    # (asOf is when the listing ended; without its beginning it must be 30 minutes newer than this pull request)
    fresh = began > opened if began is not None and began <= as_of else as_of >= opened + 1800
    fresh = fresh and as_of > time.time() - 10800
    first = answer["earliest"].get(path)
    older = first is not None and int(first["pr"]) < pr
except Exception as error:
    left(f"the site's list of open pull requests could not be read: {type(error).__name__}", 2)
if not fresh:
    left("the site's list of open pull requests is too old for it", 2)
if older:
    left(f"filing order: the older pull request #{first['pr']} of another author has this file")
try:
    body, code = run("curl", "-sS", "-m", "25", "-w", "\\n%{http_code}", f"{site}/api/queue?{query}").decode().rsplit("\n", 1)
    if code not in ("200", "404"):
        raise ValueError(code)
    answer = json.loads(body) if code == "200" else {}   # (404: a site without the queue has no receipt)
    first = None if answer.get("live") is False else (answer.get("earliest") or {}).get(path)
    accepted = first is not None and first.get("accepted") is True
    older = first is not None and first["handle"].lower() != me and when(first["receivedAt"]) < opened
except Exception as error:
    left(f"the site's queue could not be read: {type(error).__name__}", 2)
if accepted:
    left(f"already accepted by the site (receipt {first['seq']})")
if older:
    left(f"filing order: the older site submission {first['seq']} of another author has this file")
PY
}
one_file_batch_gate() {
  # (a REST list of another head decides nothing: the decision below says so and the review comes back)
  if (( REST_FILES )) && ! jq -e --arg h "?ref=$HEAD_SHA" 'all(.[]; (.contents_url // "") | endswith($h))' files.json >/dev/null; then return 0; fi
  jq -e --arg d "$ONE_FILE_BATCH" 'length == 1 and (.[0] | (.status == "added" or (.status == "modified" and (.filename | startswith("proofs/")))) and
    (.filename | test("^(" + $d + ")/[A-Za-z0-9_.\u0027-]+\\.lean$")))' files.json >/dev/null || {
    if jq -e 'length == 1 and (.[0].filename | test("^(proofs|reductions)/"))' files.json >/dev/null; then one_file_batch_later; fi
    one_file_batch_left "not one new file in $ONE_FILE_BATCH"
  }
  # The list leaves out files main has by now; GitHub's count does not. Read now, with where the branch lives: a branch
  # of this repository is ours, never a submission.
  if ! gh_get "repos/$REPO/pulls/$PR" pr-one.json 'type == "object" and (.state | type == "string") and (.base.ref | type == "string") and
      (.head.sha | type == "string") and (.changed_files | type == "number") and (.head | has("repo")) and (.base.repo.full_name | type == "string")'; then
    echo "one-file batch: the live pull request could not be read: retried"
    exit 1
  fi
  mv -- pr-one.json pr.json
  INTAKE_LIVE=0
  pr_current
  jq -e '.changed_files == 1' pr.json >/dev/null || one_file_batch_left "it holds $(jq -r .changed_files pr.json) files"
  jq -e '.head.repo == null or ((.head.repo.full_name | ascii_downcase) != (.base.repo.full_name | ascii_downcase))' pr.json >/dev/null ||
    one_file_batch_left "a branch of this repository"
  if jq -e '(.title // "") | test("^[\\s\\p{Cc}]*\\[(infra|site)\\]"; "i")' pr.json >/dev/null; then one_file_batch_left "renamed"; fi
  local older orc=0
  older=$(one_file_batch_order 2>/dev/null) || orc=$?
  if (( orc == 1 )); then one_file_batch_later; one_file_batch_left "${older:-filing order unknown}"; fi
  # (merger_loop.sh note_review_failure knows the words "file list read through the REST API": the row waits ten minutes,
  # .restwait, where a batch row that fails comes back within two)
  if (( orc != 0 )); then echo "one-file batch: ${older:-the filing order could not be read}: retried in ten minutes (file list read through the REST API)"; exit 1; fi
  tick onefilebatch
}
if [[ -n $ONE_FILE_BATCH ]]; then one_file_batch_gate; fi
tick refs; REST_FILES=$REST_FILES HEAD_SHA=$HEAD_SHA GIT_READS_PAUSED=$GIT_READS_PAUSED MERGE_REF_MISSING=$MERGE_REF_MISSING python3 -I - <<'PY' > decision.txt
import json, re
files = json.load(open("files.json")); v = json.load(open("artifact/verdict.json"))
import os as _os
if _os.environ.get("REST_FILES") == "1" and not all(str(f.get("contents_url", "")).endswith("?ref=" + _os.environ.get("HEAD_SHA", "-"))
                                                    for f in files):
    # a REST list of another head than the one checked decides nothing
    print("noverdict"); print(""); print(""); print("proof"); print("file list read through the REST API for another head"); print("new")
    raise SystemExit(0)
cat = {p["id"]: p for p in json.load(open("base/data/catalog.json"))["problems"]}
verdict, reason = v.get("verdict", "fault"), v.get("reason", "")
st = files[0]["status"] if len(files) == 1 else ""
m = re.fullmatch(r"(proofs|reductions|statements)/([A-Za-z0-9_.'\-]+)\.lean", files[0]["filename"]) if st == "added" or (st == "modified" and files[0]["filename"].startswith("proofs/")) else None
path = files[0]["filename"] if m else ""
pid = m.group(2) if m else None
if not m or v.get("problem") not in (None, pid):
    verdict, reason = "rejected", "a pull request must add exactly one file proofs/<id>.lean, reductions/<id>.R<n>.lean or statements/<id>.lean"
    # 16 Dec: the REST list compares with the pull request's merge base, not live main (a file already landed from it
    # still shows), so more than one file there is no verdict now, read again later (the row waits, tools/merger_turn.py
    # .restwait). Rejected as before when Git reads are not paused and GitHub said the PR has no merge ref (conflict).
    import os
    if (os.environ.get("REST_FILES") == "1" and len(files) > 1 and
            not (os.environ.get("GIT_READS_PAUSED") != "1" and os.environ.get("MERGE_REF_MISSING") == "1")):
        verdict, reason = "noverdict", "file list read through the REST API (merge base, not main)"
print(verdict); print(path); print(v.get("kind", "")); print(v.get("polarity", "proof")); print(reason.replace("\n", " ")[:900]); print("replace" if st == "modified" else "new")
PY
mapfile -t D < decision.txt
VERDICT="${D[0]}"; FPATH="${D[1]}"; KIND="${D[2]}"; POL="${D[3]}"; REASON="${D[4]}"; MODE="${D[5]:-new}"
PID="$(basename "$FPATH" .lean)"
if [[ $VERDICT == noverdict ]]; then
  tick restnoverdict
  echo "$REASON: no verdict, retried later" >&2
  exit 1
fi
publish_order_path() {
  prepath_disarm
  [[ -n ${OMA_ORDER_TICKET:-} && ${OMA_ORDER_MODE:-off} != off ]] || return 0
  if ! { printf '%s\n' "$1" > "$OMA_ORDER_TICKET.path.tmp" && mv "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; }; then
    [[ "$OMA_ORDER_MODE" = observe ]] || return 1
    tick orderunavailable
  fi
}
# The land audit (tools/land_audit.py): an accept of the checking server (a batch verdict with "checker": "remote",
# tools/batch_verdicts.sh) is named in its landing's message (LAND_AUDIT_REMOTE: tools/git_merge.sh). Believed only in
# a batch verdict (VERDICT_MODE batch: a trusted batch-check run's, whose "checker" only tools/batch_check.sh
# remote_check writes), never in a check-proof run's artifact. While the stop (.github/land-audit-stop on main) is there
# it does not land on the server's word: land_audit_hold keeps the review (no merge, comment, rejection or receipt),
# its queue row (exit 1, land-hold.flag: tools/merger_loop.sh keeps it, and marks done/landhold.<pr>.<head>) and its
# file turn (writer-turns, as a review that leaves without a decision: no younger review of the file passes it); the
# census then lists the head for the batch checker at once (recheck.tsv), which checks it with the stock check while
# the stop holds (a new verdict, a new row). The same hold when the stop is on the main it is about to be pushed on
# (tools/git_merge.sh exit 4) or, for the merge API, on main just before the call.
unset LAND_AUDIT_REMOTE
land_audit_hold() {  # $1 where the stop was seen
  prepath_disarm
  if [[ -n ${OMA_WRITER_TURN:-} && $PR =~ ^[1-9][0-9]{0,8}$ && -n $FPATH ]]; then
    { mkdir -p -- "${OMA_WRITER_TURN%/*}" && printf '%s\t%s\n' "$PR" "$FPATH" > "$OMA_WRITER_TURN.tmp" &&
        mv -- "$OMA_WRITER_TURN.tmp" "$OMA_WRITER_TURN"; } || exit 1   # (no turn saved: an ordinary retry, no hold mark)
  fi
  if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
    { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
  fi
  touch land-hold.flag
  echo "held: land audit stop (.github/land-audit-stop, $1): the checking server's accept waits for the stock check (batch checker), keeping its place"
  exit 1
}
land_api_stopped() {  # 0: the stop is on main now; a read that fails counts as the stop (the switch is on)
  local live out w
  # (the switch (.github/land-audit on the dispatcher's main) off, absent or unreadable: as main, no read of its own;
  # the stop in that checkout was honoured above)
  w=$(awk 'NF {print $1; exit}' "${GITHUB_WORKSPACE:-.}/base/.github/land-audit" 2>/dev/null) || w=""
  [[ $w == on || $w == shadow ]] || return 1
  live=$(timeout 30 git -C base ls-remote --refs --heads origin refs/heads/main 2>/dev/null | cut -f1) || live=""
  if [[ $live =~ ^[0-9a-f]{40}$ ]]; then
    out=$(timeout 30 gh api "repos/$REPO/contents/.github/land-audit-stop?ref=$live" --jq .type 2>&1) && return 0
    [[ $out != *"HTTP 404"* ]] || return 1
  fi
  return 0
}
land_api_recheck() {  # before each merge API attempt of a checking server's accept: the stop read again on the live main
  [[ -n ${LAND_AUDIT_REMOTE:-} ]] || return 0
  if (( ${LAND_API_READ:-0} )); then LAND_API_READ=0; return 0; fi   # (the read just made, before the first attempt)
  ! land_api_stopped || land_audit_hold "on main, read before a merge API attempt"
}
if [[ $VERDICT == accepted && ${VERDICT_MODE:-} == batch ]] && jq -e '.checker == "remote"' artifact/verdict.json > /dev/null 2>&1; then
  if [[ -e ${GITHUB_WORKSPACE:-.}/base/.github/land-audit-stop || -e base/.github/land-audit-stop ]]; then
    land_audit_hold "on main"
  fi
  LAND_AUDIT_REMOTE=$(jq -r '.env_commit // "" | strings | select(test("^[0-9a-f]{40}$"))' artifact/verdict.json 2>/dev/null) || LAND_AUDIT_REMOTE=""
  export LAND_AUDIT_REMOTE="${LAND_AUDIT_REMOTE:--}"
fi
# One more read before check-proof's own accept counts (never a batch verdict's). Switch: .github/merger-accept-read on
# main, its first word: on; shadow (read and logged, nothing held); anything else, or no file: off, nothing is read. One
# read a head, its answer kept in accept-read/<head>. Left to the checking server: a fault for the census, as when a
# check gave no verdict. Not answered: the row is kept and asked again, the fifth time left to the checking server.
accept_read() {
  local root=${GITHUB_WORKSPACE:-} mode="" said="" n="" rc=2
  { read -r mode _ < "$root/base/.github/merger-accept-read"; } 2>/dev/null || :
  [[ -n $root && ( $mode == on || $mode == shadow ) && $PR =~ ^[1-9][0-9]*$ && $HEAD_SHA =~ ^[0-9a-f]{40}$ ]] || return 0
  said=$(cat "$root/accept-read/$HEAD_SHA" 2>/dev/null) || said=""
  if [[ $said == [01] ]]; then rc=$said
  else
    n=$(timeout -k 5 30 bash -c 'gh "$@"' _ api "repos/$REPO/actions/caches?ref=refs%2Fpull%2F$PR%2Fmerge&per_page=100" \
      --jq 'if .total_count > 100 then 101 else [.actions_caches[] | select(.key | test("^(lean-|check-)"; "i"))] | length end' \
      2>/dev/null) || n=""
    if [[ $n =~ ^[0-9]{1,3}$ ]]; then rc=$(( n > 0 )); fi
    if [[ $rc != 2 ]]; then said=$rc; elif [[ $said == 2222 ]]; then rc=1; else said=${said}2; fi
    if [[ $rc != 2 || $mode == on ]]; then
      { mkdir -p "$root/accept-read" && printf '%s\n' "$said" > "$root/accept-read/$HEAD_SHA"; } || :
    fi
  fi
  if declare -F tick >/dev/null; then tick "acceptread$mode$rc"; fi
  [[ $mode == on && $rc != 0 ]] || return 0
  prepath_disarm
  if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
    { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
  fi
  if [[ $rc == 2 ]]; then echo "accept read not answered: no verdict, retried later" >&2; exit 1; fi
  touch proof-fault.flag
  echo "accept left to the checking server, no verdict"
  exit 0
}
if [[ $VERDICT == accepted && ${VERDICT_MODE:-} != batch ]]; then accept_read; fi
# The trusted head and one-file diff already fixed the only possible write.
# An older review can still be held or rejected by the checks below.
if [[ $VERDICT == accepted ]]; then publish_order_path "$FPATH"; fi
# One file under review at a time (tools/merger_turn.py step_back; 23 Dec: 130 reviews an hour waited about 2 minutes in
# their slot for an older review of the same file). An older pull request's review of this file is running, or keeps its
# file turn: this one leaves now, before main and the lint are read. Its row and its file turn stay, and the dispatcher
# queues it again as soon as the file is free (15 minutes at most). Nothing is decided. Off: "off" in
# .github/merger-same-file on main (read from the runner's base), or MERGER_SAME_FILE=0.
# With "on" in .github/merger-oldest-first the same holds for an older open pull request of another author whose check has
# not ended (merger_turn.py waits_for_older: the published list of open pull requests, on this disk; bounded).
same_file_hold() {
  local ctl=""
  [[ $VERDICT == accepted && ${OMA_ORDER_MODE:-} == use && ${MERGER_SAME_FILE:-1} == 1 && $PR =~ ^[1-9][0-9]{0,8}$ &&
     -n ${OMA_ORDER_TICKET:-} && -n ${OMA_ORDER_ROW:-} && -n ${OMA_WRITER_TURN:-} && -n $FPATH ]] || return 1
  # (a decision store that holds a decision or stops main: as before, in the slot)
  ! [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 && -n ${GITHUB_WORKSPACE:-} &&
       ( -e $GITHUB_WORKSPACE/writer-has-claims || -e $GITHUB_WORKSPACE/writer-block-main ) ]] || return 1
  read -r ctl 2>/dev/null < "${GITHUB_WORKSPACE:-.}/base/.github/merger-same-file" || :
  [[ ${ctl,,} != off* ]] || return 1
  python3 -I base/tools/merger_turn.py same "$OMA_ORDER_TICKET" "$FPATH" "$OMA_WRITER_TURN" "$OMA_ORDER_ROW" "$PR" \
    "$(jq -r '.user.login // empty' pr.json 2>/dev/null)"
}
if same_file_hold; then
  tick samefile; tick orderstop   # (orderstop: merger_loop.sh note_review_failure counts no failure)
  INTAKE=0 TURN_KEPT=1   # (its file turn is saved: intake_keep_turn has nothing to add)
  echo "same file: an older review of $FPATH goes first, this row waits without a slot"
  exit 1
fi
# A flagged statement (content/open_review.json "flagged" on main: mis-stated, vacuous or trivial) is not proved for
# points: a proof of its id while main has none yet gets no verdict, comment, label, close or merge, exactly like a
# number in tools/merger_hold.txt. The run is not marked done (order_hold.flag), so it gets its verdict, in its place,
# once the flag is resolved. The id is the checked file's (git diff of the head or the merge ref, above), never the
# artifact's; the review files are read from main (tools/flagged_hold.sh), never from the pull request. Statements,
# reductions and shorter replacements of a proof on main are not affected.
if [[ $FPATH =~ ^proofs/ && $MODE == new ]] && source "$(dirname "${BASH_SOURCE[0]}")/flagged_hold.sh" &&
   FLAG_HELD=$(flagged_hold "$PID" ${GITHUB_WORKSPACE:+"$GITHUB_WORKSPACE/base"} base); then
  prepath_disarm
  if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
    { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
  fi
  # Said once on the pull request (16 Dec: #285936 waited four days with no word): which flag, and why.
  FLAG_WHY=$(flagged_reason "$PID" ${GITHUB_WORKSPACE:+"$GITHUB_WORKSPACE/base"} base)
  if source "$(dirname "${BASH_SOURCE[0]}")/site_receipt.sh"; then
    # (intake: the record may be old, so before the comment, which cannot be taken back, the pull request is read
    # live (intake_live: closed, not into main or moved on: this run ends there, no comment); only when the comment is
    # still owed (no flagged.<pr> mark yet), so a hold that has said it already reads nothing)
    if MARKS=$(site_yield_marks) && [[ ! -e $MARKS/flagged.$PR ]]; then intake_live; fi
    site_receipt_comment_once "$PR" "Waiting: the statement \`$PID\` is flagged in \`content/open_review.json\` on main${FLAG_WHY:+ ($FLAG_WHY)}. A proof of a flagged statement gets no verdict while the flag stands: this pull request is neither merged nor rejected, and it gets its verdict in its place once the flag is resolved (the statement restated or the flag lifted). If you think the flag is wrong, say so in an issue or on Discord. This is said once." flagged
  fi
  touch order_hold.flag
  echo "$FLAG_HELD"
  exit 0
fi
# Filed early (owner's rule, 30 Nov, #146024): a proof opened before its statement or reduction was on main is
# rejected for good and closed, keyed on the pull request (label filed-early), so a later push or a reopening cannot
# revive it and win the race against those who waited for the prerequisite as join.txt asks. A proof whose
# prerequisite was on main when it was filed is not affected.
PREFILED_LABEL=filed-early PREFILED=0 PREREQ=""
# Reopened by the owner after a wrongful filed-early close (tools/reopen_filed_early.py, 12 Dec): a pull request with
# this label is judged as if it had been opened at FILED_EARLY_REOPEN_AT (its reopening), and never as grandfathered:
# its leftover filed-early label is not final, and its own proof (whose prerequisite was on main by then) passes. The
# exemption is not a free pass for its head: the author can push any other file to it, and a proof of a problem whose
# statement or reduction reaches main after FILED_EARLY_REOPEN_AT is filed early as usual (else a reopened pull
# request, oldest first in the merger's queue, could be pre-filed for every future statement). Only a maintainer (or
# the reopen workflow's token) can set a label, so a contributor cannot exempt their own pull request.
PREFILED_EXEMPT_LABEL=filed-early-reopened
FILED_EARLY_REOPEN_AT=${OMA_FILED_EARLY_REOPEN_AT:-2026-12-12T13:30:00Z}
[[ $FILED_EARLY_REOPEN_AT =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z$ ]] || FILED_EARLY_REOPEN_AT=2026-12-12T13:30:00Z
filed_early_exempt() {
  jq -e --arg l "$PREFILED_EXEMPT_LABEL" '(.labels // []) | map(.name) | index($l) != null' pr.json >/dev/null 2>&1
}
# Grace (seconds): a proof opened less than this long before its prerequisite reached main is not filed early. The
# moment a file reaches main is the merger's push, which GitHub's merged_at trails by seconds to minutes; the
# grace also absorbs the clock of the runner that made the merge commit.
FILED_EARLY_GRACE=${OMA_FILED_EARLY_GRACE:-300}
[[ $FILED_EARLY_GRACE =~ ^[0-9]{1,6}$ ]] || FILED_EARLY_GRACE=300
# The merge commit's committer time may move the arrival at most this many seconds before merged_at (12 Dec audit:
# the lag was 20 s to 16 min). A committer date is whatever the commit says: a commit not made by the merger (a
# fast-forward, a commit built long before its push) cannot backdate a prerequisite by more than this.
FILED_EARLY_MAX_LAG=${OMA_FILED_EARLY_MAX_LAG:-1800}
[[ $FILED_EARLY_MAX_LAG =~ ^[0-9]{1,6}$ ]] || FILED_EARLY_MAX_LAG=1800
# Grandfathering (owner, 1 Dec, #164493): a pull request opened before the rule existed (commit 9f67fe6b5, 30 Nov
# 09:35:32 UTC) is judged under the old rule: once its prerequisite is on main it is checked and merged normally.
# Pull requests already labelled filed-early stay closed.
FILED_EARLY_RULE_AT=${OMA_FILED_EARLY_RULE_AT:-2026-11-30T09:35:32Z}  # tests move the cutoff
grandfathered() {
  local created
  ! filed_early_exempt || return 1   # reopened: judged as opened at its reopening (FILED_EARLY_REOPEN_AT)
  created=$(jq -r '.created_at // empty' pr.json)
  [[ $created =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z$ && $created < $FILED_EARLY_RULE_AT ]]
}
# Only the trusted merger writes these observations. A late confirmation never
# proves a filing was early. Failure to record one must not interrupt credit.
record_publication() (
  [[ -n ${GITHUB_WORKSPACE:-} && ${MERGE_SHA:-} =~ ^[0-9a-f]{40}$ &&
     $FPATH =~ ^(statements|reductions)/[A-Za-z0-9_.\'-]+\.lean$ ]] || return 0
  local now
  now=$(date -u +%s) || return 1
  {
    flock -x -w 5 9 || return 1
    # Invalidate a torn tail before appending the next complete observation.
    if [[ -n $(tail -c 1 "$GITHUB_WORKSPACE/publications.tsv") ]]; then printf '\t\n' >&9 || return 1; fi
    printf '%s\t%s\t%s\n' "$now" "$MERGE_SHA" "$FPATH" >&9
  } 9>> "$GITHUB_WORKSPACE/publications.tsv"
)

prerequisite_of() {  # the file a proof of $PID waits for: its step's reduction, or its statement
  if [[ $PID =~ ^(.+\.R[0-9]{1,2})\.H[1-4]$ ]]; then echo "reductions/${BASH_REMATCH[1]}.lean"; else echo "statements/$PID.lean"; fi
}
# When the prerequisite reached main: the earlier of the merged_at of the pull request that brought its first commit
# (REST commits/<sha>/pulls) and the committer time of that pull request's merge commit on main (its
# merge_commit_sha: the merger's own two-parent commit, dated by the merger's runner when it made it, before it pushed
# it). The merger lands pull requests by git push (tools/git_merge.sh); GitHub sets merged_at only when it has
# processed that push, 20 s to 16 min later (12 Dec audit: 430 proofs opened in that window, with the statement
# already on main, were closed for good as filed early; e.g. statements/mo-224887.lean on main 02:58:11, proof
# #262496 opened 02:58:43, merged_at 02:58:49). The committer time is the one main_sync.py and the site's filed-early
# check use. The contributor's commit date is still never used: it is the contributor's clock, hours before the merge
# (statements/mo-156106.lean: 29 Nov 21:25, merged 30 Nov 08:58). No API here reads base: the slots share it, and its
# FETCH_HEAD can be another slot's fetch (two good PRs were closed that way on 30 Nov).
# Prints "absent", or "at <ISO time> [merge SHA]"; fails on any doubt (an error, an odd answer, no merged pull request).
# Resolve the oldest commit from live main on each call. The merged time tied
# to that exact commit can be reused across worker slots on the same runner.
prerequisite_reached() {
  local first n at history cache_dir cache_key="" cache_file="" c_repo c_prereq c_first cached tmp
  history=$(timeout 20 gh api "repos/$REPO/commits?sha=main&path=$PREREQ&per_page=100" \
    --jq 'if type == "array" then "\(length) \(if length > 0 then last.sha else "-" end)" else empty end' 2>/dev/null) || return 1
  [[ $history != *$'\n'* ]] || return 1
  read -r n first <<< "$history"
  [[ $n =~ ^(0|[1-9][0-9]?)$ ]] || return 1  # a full page cannot establish the oldest commit
  if (( n == 0 )); then [[ $first == - ]] || return 1; echo absent; return 0; fi
  [[ $first =~ ^[0-9a-f]{40}$ ]] || return 1

  cache_dir="${OMA_PREREQ_CACHE:-${GITHUB_WORKSPACE:+${RUNNER_TEMP:+$RUNNER_TEMP/oma-prereq-merged}}}"
  if [[ -n "$cache_dir" ]]; then
    if command -v sha256sum >/dev/null 2>&1; then
      read -r cache_key _ < <(printf '%s\0%s' "$REPO" "$PREREQ" | sha256sum) || cache_key=""
    elif command -v shasum >/dev/null 2>&1; then
      read -r cache_key _ < <(printf '%s\0%s' "$REPO" "$PREREQ" | shasum -a 256) || cache_key=""
    fi
    if [[ $cache_key =~ ^[0-9a-f]{64}$ ]]; then
      cache_file="$cache_dir/$cache_key"
      if [[ -r "$cache_file" ]] && IFS=$'\t' read -r c_repo c_prereq c_first cached < "$cache_file" 2>/dev/null; then
        if [[ "$c_repo" == "$REPO" && "$c_prereq" == "$PREREQ" && "$c_first" == "$first" ]]; then
          if [[ $cached =~ ^at3\ [0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z\ [0-9a-f]{40}$ ]]; then
            echo "at ${cached#at3 }"
            return 0
          fi
          if [[ $cached =~ ^at2\ [0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]]; then
            echo "at ${cached#at2 }"  # legacy cache: keep the capped decision without another lookup
            return 0
          fi
        fi
      fi
    fi
  fi
  # Preserve exact-title priority. When GitHub reports competing merge associations, a descriptive
  # title alone cannot establish which opened the prerequisite: leave the proof open.
  local brought merge_sha committed exact
  brought=$(timeout 20 gh api "repos/$REPO/commits/$first/pulls?per_page=100" 2>/dev/null |
    jq -r --arg id "$(basename "$PREREQ" .lean)" '
      length as $page_size |
      [.[] | select(.merged_at != null and .base.ref == "main") |
        .title = ((.title // "") | gsub("^\\s+|\\s+$"; ""))] as $merged |
      ([$merged[] | select(.title == $id)] | sort_by(.merged_at) | first) as $exact |
      ($exact // (if $page_size < 100 and ($merged | length) == 1
        then $merged[0] | select(any(.title | splits("[^A-Za-z0-9._\u0027-]+"); . == $id))
        else empty end)) // empty |
      "\(.merged_at) \(.merge_commit_sha // "-") \(.title == $id)"' 2>/dev/null) || return 1
  read -r at merge_sha exact <<< "$brought"
  [[ $at =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]] || return 1
  # merged_at trails the push: the merge commit's committer time is when the file was put on main. No merge commit,
  # or an unreadable one, is a doubt (never merged_at alone: that is the lag that closed good pull requests).
  [[ $merge_sha =~ ^[0-9a-f]{40}$ ]] || return 1
  if [[ $exact == true ]]; then
    committed=$(timeout 20 gh api "repos/$REPO/commits/$merge_sha" --jq '.commit.committer.date // empty' 2>/dev/null) || return 1
  else
    # Three or more path changes could include an add, removal and restoration.
    # A lone indexed restore must not reset the filing clock for an intervening proof.
    (( n <= 2 )) || return 1
    committed=$(timeout 20 gh api "repos/$REPO/commits/$merge_sha" 2>/dev/null |
      jq -r --arg path "$PREREQ" 'select(any(.files[]?; .filename == $path and .status == "added")) |
        .commit.committer.date // empty' 2>/dev/null) || return 1
  fi
  [[ $committed =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}(Z|[+-][0-9]{2}:[0-9]{2})$ ]] || return 1
  committed=$(date -u -d "$committed" +%Y-%m-%dT%H:%M:%SZ 2>/dev/null) || return 1
  [[ $committed =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]] || return 1
  if [[ $committed < $at ]]; then
    local at_s c_s
    at_s=$(date -u -d "$at" +%s 2>/dev/null) && c_s=$(date -u -d "$committed" +%s 2>/dev/null) || return 1
    (( c_s >= at_s - FILED_EARLY_MAX_LAG )) || c_s=$(( at_s - FILED_EARLY_MAX_LAG ))
    at=$(date -u -d "@$c_s" +%Y-%m-%dT%H:%M:%SZ 2>/dev/null) || return 1
  fi
  if [[ -n "$cache_file" ]] && mkdir -p "$cache_dir" 2>/dev/null &&
     tmp=$(mktemp "$cache_file.tmp.XXXXXX" 2>/dev/null); then
    if ! printf '%s\t%s\t%s\tat3 %s %s\n' "$REPO" "$PREREQ" "$first" "$at" "$merge_sha" 2>/dev/null > "$tmp" ||
       ! mv -f "$tmp" "$cache_file" 2>/dev/null; then
      rm -f "$tmp" 2>/dev/null || true
    fi
  fi
  echo "at $at $merge_sha"
}
filed_before_prerequisite() {  # $1 = rejected (a missing prerequisite counts) or accepted (it must have been merged)
  local created r
  [[ $FPATH =~ ^proofs/ ]] || return 1
  PREREQ=$(prerequisite_of)
  created=$(jq -r '.created_at // empty' pr.json)
  [[ $created =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z$ ]] || return 1
  if filed_early_exempt && [[ $created < $FILED_EARLY_REOPEN_AT ]]; then created=$FILED_EARLY_REOPEN_AT; fi
  r=$(prerequisite_reached) || return 1
  # absent: a proof of a catalogue problem has no statements/ file at all; only a missing-prerequisite rejection means it
  if [[ $r == absent ]]; then [[ $1 == rejected ]]; return; fi
  # filed early only when opened more than the grace before the prerequisite reached main (any unreadable time: no)
  local opened reached at sha now
  read -r at sha <<< "${r#at }"
  opened=$(date -u -d "$created" +%s 2>/dev/null) && reached=$(date -u -d "$at" +%s 2>/dev/null) || return 1
  [[ $opened =~ ^[0-9]+$ && $reached =~ ^[0-9]+$ ]] || return 1
  (( opened + FILED_EARLY_GRACE < reached )) || return 1
  # Only overturn a proposed rejection for this exact path and merge. Do
  # not apply the grace period again to a post-publication observation.
  if [[ -n ${GITHUB_WORKSPACE:-} && -r $GITHUB_WORKSPACE/publications.tsv && -n $sha ]] &&
     now=$(date -u +%s) &&
     python3 -IS -c '
import sys
now, opened = map(int, sys.argv[1:3])
suffix = ("\t" + sys.argv[3] + "\t" + sys.argv[4] + "\n").encode()
for line in sys.stdin.buffer:
    stamp = line[:10]
    if (line[10:] == suffix and stamp.isdigit() and stamp[:1] != b"0"
            and now - 604800 < int(stamp) <= min(now, opened)):
        sys.exit(0)
sys.exit(1)' "$now" "$opened" "$sha" "$PREREQ" < "$GITHUB_WORKSPACE/publications.tsv"; then
    return 1
  fi
  return 0
}
if filed_early_exempt; then
  echo "labelled $PREFILED_EXEMPT_LABEL (reopened): judged as opened at $FILED_EARLY_REOPEN_AT"
fi
if ! filed_early_exempt &&
   jq -e --arg l "$PREFILED_LABEL" '(.labels // []) | map(.name) | index($l) != null' pr.json >/dev/null 2>&1; then
  PREFILED=1; [[ $FPATH =~ ^proofs/ ]] && PREREQ=$(prerequisite_of)
elif [[ $VERDICT == rejected ]] &&
     [[ $REASON == *"has no Lean statement yet: send statements/"* || $REASON == *"a step needs its reduction merged first: wait for reductions/"* ]] &&
     ! grandfathered && filed_before_prerequisite rejected; then
  PREFILED=1
fi
if [[ $PREFILED == 1 ]]; then
  VERDICT=rejected
  REASON="filed before its ${PREREQ:+prerequisite \`$PREREQ\` }statement/reduction was merged; open a new pull request once it is on main"
fi
if [[ $VERDICT != accepted ]]; then publish_order_path none; fi
prepath_disarm   # every path is published by now (or the order is off): nothing later can hold the turn
# The merger runs this script from work_<slot>. Its shared base is refreshed from main;
# changing the rollout limit there takes effect without restarting the dispatcher.
trusted_lint() {
  local output="${RELINT:-/tmp/relint.json}" mode="" limit="" slot="${PWD##*/work_}"
  local control="${GITHUB_WORKSPACE:-}/base/.github/merger-lint-catalog"
  local rc=0 trial_rc=0
  if [[ -n "${GITHUB_WORKSPACE:-}" && -n "${RUNNER_TEMP:-}" && "$slot" =~ ^[1-9][0-9]*$ && -r "$control" ]]; then
    read -r mode limit < "$control" || mode=""
  fi
  if ! [[ "$limit" =~ ^[1-9][0-9]*$ ]] || (( slot > limit )); then mode=""; fi
  # The commit lint is checked against, so it can see the proofs on it (tools/lint.py OMA_LINT_BASE: a new twin, reduction
  # or step proof of a target already proved is refused). Read with git (no proofs/ in this slot), through the
  # intake's alternates when the commit came from there; no commit: those rules are skipped.
  local -a lint_env=(env "OMA_LINT_BASE=${lint_main:-}")
  if (( ${INTAKE_LINT:-0} )) && [[ -n ${INTAKE_ALT:-} ]]; then lint_env+=("GIT_ALTERNATE_OBJECT_DIRECTORIES=$INTAKE_ALT"); fi
  if [ "$mode" = use ]; then
    (cd base && "${lint_env[@]}" python3 -I tools/lint.py "$FPATH" data/catalog.json --id-cache "$RUNNER_TEMP/oma-lint-ids") > "$output" || rc=$?
    if jq -e --argjson rc "$rc" '(.ok == true and $rc == 0) or (.ok == false and $rc == 1)' "$output" >/dev/null; then
      tick indexed; return "$rc"
    fi
    tick indexfallback; rc=0
  fi
  (cd base && "${lint_env[@]}" python3 -I tools/lint.py "$FPATH" data/catalog.json) > "$output" || rc=$?
  if [ "$mode" = shadow ]; then
    (cd base && "${lint_env[@]}" python3 -I tools/lint.py "$FPATH" data/catalog.json --id-cache "$RUNNER_TEMP/oma-lint-ids") > trial-lint.json || trial_rc=$?
    if [ "$rc" = "$trial_rc" ] && [ -s "$output" ] && cmp -s "$output" trial-lint.json; then
      tick indexmatch
    else
      tick indexmismatch
    fi
  fi
  return "$rc"
}
# Defence in depth: re-run the linter from main (trusted code) on the exact file at the checked commit.
# Its verdict on kind and polarity replaces whatever the untrusted artifact claimed.
tick decide
writer_admission_mode() {
  local control="${GITHUB_WORKSPACE:-}/base/.github/merger-dedicated-writer" mode slots expiry width extra grant now
  local slot=${PWD##*/work_}
  [[ -n ${OMA_ORDER_TICKET:-} && -n ${OMA_ORDER_ROW:-} && -n ${GITHUB_WORKSPACE:-} &&
     ${OMA_ORDER_MODE:-off} == use && $slot =~ ^[1-9][0-9]*$ && -r $control ]] || return 1
  read -r mode slots expiry width extra < "$control" || return 1
  if [[ $mode == use && $expiry =~ ^pr-[1-9][0-9]*$ ]]; then
    local cache="$GITHUB_WORKSPACE/writer-$expiry.until"
    [[ -r $cache ]] && read -r expiry < "$cache" || return 1
  fi
  now=${EPOCHSECONDS:-$(date -u +%s)}
  [[ $slots =~ ^[1-9][0-9]?$ && $expiry =~ ^[1-9][0-9]{9}$ && -z $extra ]] &&
    (( slot <= slots && now < expiry )) || return 1
  case "$mode" in
    shadow) [[ -z $width ]] || return 1 ;;
    use)
      [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 && ${width:-32} =~ ^(32|48|64)$ ]] &&
        read -r grant < "$GITHUB_WORKSPACE/writer-publisher-ready" &&
        [[ $grant =~ ^[1-9][0-9]{9}$ ]] && (( now < grant )) || return 1 ;;
    *) return 1 ;;
  esac
  printf "%s\n" "$mode"
}
# GitHub has already advertised this exact main. If the dispatcher's checkout
# has it, transfer the delta locally. Do not follow a moved HEAD, share refs
# or leave a dependency on objects a future base gc could drop. A busy
# refresh, a stale dispatcher or a failed local transfer keeps the origin path.
# catalogue_pin: the root problem of $FPATH's catalogue files as the lint read them (the slot's tree, checked out at
# the lint's main after catalogue_reset), "path=blob" ("-": absent), for tools/git_merge.sh (OMA_CATALOGUE_PIN)
catalogue_pin() {
  local id f o out=""
  id=$(basename "$FPATH" .lean)
  while [[ $id =~ ^(.+)\.R[0-9]+(\.H[0-9]+)?$ ]]; do id=${BASH_REMATCH[1]}; done
  for f in "content/proposals/$id.json" "content/physics/problems/$id.json"; do
    if [[ -e base/$f ]]; then o=$(git hash-object -- "base/$f" 2>/dev/null) && [[ $o =~ ^[0-9a-f]{40}$ ]] || return 1
    else o=-; fi
    out+="$f=$o "
  done
  printf '%s' "${out% }"
}
# catalogue_reset <git command...>: the slot's catalogue folders (content/proposals, content/physics/problems) emptied,
# from its index and its disk, before they are checked out at the lint's main: `git checkout <c> -- <dir>` only adds
# and updates (overlay), so a catalogue file main deleted would stay in a reused slot and keep its problem a Lean extra
catalogue_reset() {
  "$@" -C base rm -r -q --cached --ignore-unmatch -- content/proposals content/physics/problems > /dev/null 2>&1
  rm -rf base/content/proposals base/content/physics/problems
}
# Seconds the slot's copy of main from the dispatcher's checkout (same disk, no network) may take: 6, or N (6-40) with
# .github/merger-local-copy "use N <expiry-unix-second>". 22 Dec 16:38-16:59Z: 84 copies were cut at 6 s while 71 others
# passed in 1-9 s; main was then asked of GitHub, which refused (429), and 37 of those reviews ended without a verdict.
local_copy_seconds() {
  local mode="" n="" until="" rest=""
  read -r mode n until rest 2>/dev/null < "${GITHUB_WORKSPACE:-}/base/.github/merger-local-copy" || :
  [[ $mode == use && -z $rest && $n =~ ^[1-9][0-9]?$ && $until =~ ^[1-9][0-9]{9}$ ]] &&
    (( n >= 6 && n <= 40 && $(date -u +%s) < until )) || n=6
  printf '%s' "$n"
}
local_lint_main() (
  local sha=$1 root=${GITHUB_WORKSPACE:-}
  [[ $root == /* && $sha =~ ^[0-9a-f]{40}$ && -d $root/base/.git &&
     -f $root/base.lock && ! base -ef $root/base && ${MERGER_LOCAL_LINT:-1} == 1 ]] || return 1
  exec 7>> "$root/base.lock" || return 1
  # 2: a refresh has held base.lock for MERGER_LOCAL_LOCK_WAIT (10) seconds (lintmiss_lockbusy). 22 Dec 16:38-17:15Z: 19
  # reviews that did not wait at all asked GitHub for main, were refused (429) and ended without a verdict.
  flock -s -w "${MERGER_LOCAL_LOCK_WAIT:-10}" 7 || exit 2
  # 6: the dispatcher's checkout is no longer this commit (a refresh moved it): not a failed copy (lintmiss_basemoved)
  [[ $(git -C "$root/base" rev-parse --verify HEAD) == "$sha" ]] || exit 6
  # 4: the dispatcher no longer has this slot's main (it keeps recent mains as refs/oma/recent-main/*), so the copy
  # would send all of main and time out (lintmiss_oldhead): skip it at once. The commit found is the only one offered
  # (--negotiation-tip): offering every inherited ref cost 1.4 s instead of 0.35 s, and a detached HEAD timed out.
  local have found=0
  for have in $(git --no-lazy-fetch -C base rev-list --first-parent -n 20 HEAD 2>/dev/null) \
      $(git --no-lazy-fetch -C base rev-parse --verify -q 'refs/oma/review/main^{commit}' 2>/dev/null); do
    git --no-lazy-fetch -C "$root/base" cat-file -e "$have^{commit}" 2>/dev/null && { found=1; break; }
  done
  (( found )) || exit 4
  timeout -k 1 "$(local_copy_seconds)" git -C base fetch -q --no-tags --no-recurse-submodules --no-write-fetch-head \
      --no-auto-maintenance --depth=1 --negotiation-tip="$have" "file://$root/base" "$sha" &&
    git --no-lazy-fetch -C base cat-file -e "$sha^{commit}"
)
# The runner's main as the dispatcher read it less than MERGER_LOCAL_MAIN_AGE (300, 900 for a new file) seconds ago (merger_loop.sh stamps
# base_refreshed_at "<epoch> <sha>" after a good refresh, drops it on a failed reset): printed when the stamp is still
# the checkout's HEAD. 13 Dec: GitHub's ls-refs for the live advertisement above times out under gitmon throttling (129
# of 159 reviews 20:00-22:00Z then fetched main over the network). Not live-confirmed: a lint failure on it is checked
# again on live main (lint_live_retry). Off: env MERGER_LOCAL_MAIN=0 or .github/merger-local-main 'off'.
local_lint_try() {  # local_lint_main, and no second wait for base.lock in the same review
  local began=$SECONDS rc=0
  local_lint_main "$1" 2>/dev/null || rc=$?
  (( SECONDS - began < 2 )) || MERGER_LOCAL_LOCK_WAIT=0
  return "$rc"
}
recent_runner_main() {  # sets RECENT_MAIN, or RECENT_MISS to why it was not usable (logged as a tick)
  local root=${GITHUB_WORKSPACE:-} ctl="" at sha max=300
  RECENT_MAIN="" RECENT_MISS=""
  [[ ${MERGER_LOCAL_MAIN:-1} == 1 && -z ${WRITER_ADMISSION:-} && $root == /* ]] || { RECENT_MISS=off; return 1; }
  [[ -r $root/base_refreshed_at ]] || { RECENT_MISS=nostamp; return 1; }
  read -r ctl 2>/dev/null < "$root/base/.github/merger-local-main" || :
  [[ ${ctl,,} != off* ]] || { RECENT_MISS=off; return 1; }
  read -r at sha < "$root/base_refreshed_at" && [[ $at =~ ^[1-9][0-9]*$ && $sha =~ ^[0-9a-f]{40}$ ]] ||
    { RECENT_MISS=badstamp; return 1; }
  # 21 Dec: a failed refresh is retried after 300 s, so with 300 here every failure made this main stale for all reviews:
  # each then fetched main itself (60 s, then 120 s), failed and gave no verdict (30 of 95 reviews, 206 s each). A new
  # file takes a main up to 900 s old; a replacement, compared with the proof on it, still 300.
  [[ ${MODE:-} != new ]] || max=900
  (( $(date -u +%s) - at < ${MERGER_LOCAL_MAIN_AGE:-$max} )) || { RECENT_MISS=stale; return 1; }
  [[ $(git -C "$root/base" rev-parse --verify -q HEAD) == "$sha" ]] || { RECENT_MISS=headmoved; return 1; }
  RECENT_MAIN=$sha
}
# 0: RECENT_MAIN is in this slot. 9: no recent main (RECENT_MISS), else local_lint_main's code. The lock is held by a
# refresh, which moves main, frees the lock and writes the new stamp just after: main is then read once more (1 s later).
recent_main_copy() {
  local again rc
  recent_runner_main || { [[ $RECENT_MISS == headmoved ]] && sleep 1 && recent_runner_main; } || return 9
  for again in 1 0; do
    rc=0
    if ! git --no-lazy-fetch -C base cat-file -e "$RECENT_MAIN^{commit}" 2>/dev/null; then
      [[ $RECENT_MAIN != "${local_lint_failed:-}" ]] || return "$local_lint_rc"   # same commit: same reason, no 2nd try
      local_lint_try "$RECENT_MAIN" || rc=$?
    fi
    (( rc == 6 && again )) || return "$rc"
    sleep 1; recent_runner_main || return 6
  done
}
# main ($1) provably has no content/proposals: its root and content trees are read here without a lazy fetch (an
# unreadable tree is "unknown", never "absent")
main_lacks_proposals() {
  local top sub
  top=$(GIT_NO_LAZY_FETCH=1 git -C base ls-tree --name-only "$1" 2>/dev/null) || return 1
  grep -qx content <<< "$top" || return 0
  sub=$(GIT_NO_LAZY_FETCH=1 git -C base ls-tree --name-only "$1:content" 2>/dev/null) || return 1
  ! grep -qx proposals <<< "$sub"
}
# main ($1) provably has no content/physics/problems (same rule)
main_lacks_physics() {
  local top sub
  top=$(GIT_NO_LAZY_FETCH=1 git -C base ls-tree --name-only "$1" 2>/dev/null) || return 1
  grep -qx content <<< "$top" || return 0
  sub=$(GIT_NO_LAZY_FETCH=1 git -C base ls-tree --name-only "$1:content" 2>/dev/null) || return 1
  grep -qx physics <<< "$sub" || return 0
  sub=$(GIT_NO_LAZY_FETCH=1 git -C base ls-tree --name-only "$1:content/physics" 2>/dev/null) || return 1
  ! grep -qx problems <<< "$sub"
}
# The live main's commit from GitHub's API (one GraphQL query, no Git request): the read the dispatcher's refresh trusts.
# Prints it, or fails (.github/merger-api-refs not on, a low budget, any doubt).
live_main_api() {
  local root=${GITHUB_WORKSPACE:-} ctl="" row
  [[ -n $root && ! -e $root/budget_low ]] && { read -r ctl < "$root/base/.github/merger-api-refs"; } 2>/dev/null &&
    [[ ${ctl,,} == on ]] && row=$(python3 -I base/tools/verify_writer_head.py --api-refs refs/heads/main 2>/dev/null) &&
    [[ $row =~ ^([0-9a-f]{40})$'\t'refs/heads/main$ ]] || return 1
  printf '%s\n' "${BASH_REMATCH[1]}"
}
lint_keep_turn() {  # like save_writer_turn below: a retried review keeps its place in the file's filing order
  [[ -n ${OMA_WRITER_TURN:-} && $PR =~ ^[1-9][0-9]{0,8}$ && -n $FPATH ]] || return 0
  mkdir -p -- "${OMA_WRITER_TURN%/*}" && printf '%s\t%s\n' "$PR" "$FPATH" > "$OMA_WRITER_TURN.tmp" &&
    mv -- "$OMA_WRITER_TURN.tmp" "$OMA_WRITER_TURN" || true
}
# A proof filed before main's copy of its file: GitHub's list compares with the pull request's old base and says "added"
# for good, so a shorter one ended as "already on main" too (23 Dec: 250 characters against 2,746 in
# lefttosolve2/open-math-agents#227516). When it is shorter by the shortest-proof rule, it goes on as any replacement
# does (MODE=replace: same headers, lint, order, landing and credit). An equal or a longer one ends as before.
# Off: "off" in .github/merger-added-replace on main (the runner's base), or MERGER_ADDED_REPLACE=0.
AS_REPLACE=0 ADDED_COMPARED=0
added_replace_on() {
  local w=""
  [[ ${MERGER_ADDED_REPLACE:-1} == 1 && ${MODE:-} == new && $FPATH == proofs/* && -n ${GITHUB_WORKSPACE:-} &&
     -z ${WRITER_ADMISSION:-} && ${PUBLISHER_MODE:-} != use ]] || return 1
  read -r w 2>/dev/null < "$GITHUB_WORKSPACE/base/.github/merger-added-replace" || :
  [[ ${w,,} != off* ]]
}
main_copy() {  # $1 a commit of main: its $FPATH in old.lean. 1: that commit does not list it here, 2: not read
  local oid
  oid=$(GIT_NO_LAZY_FETCH=1 "${LINT_GIT[@]}" -C base ls-tree "$1" -- "$FPATH" 2>/dev/null) &&
    [[ $oid =~ ^100(644|755)\ blob\ ([0-9a-f]{40})$'\t' && ${oid#*$'\t'} == "$FPATH" ]] || return 1
  oid=${BASH_REMATCH[2]}
  # (this slot, then the dispatcher's checkout, on this disk; GitHub last)
  if GIT_NO_LAZY_FETCH=1 "${LINT_GIT[@]}" -C base cat-file blob "$oid" > old.lean.part 2>/dev/null ||
     GIT_NO_LAZY_FETCH=1 git -C "$GITHUB_WORKSPACE/base" cat-file blob "$oid" > old.lean.part 2>/dev/null; then
    mv -f -- old.lean.part old.lean || return 2
  else
    rm -f -- old.lean.part
    gh_checked_file "$FPATH" "$1" old.lean || return 2
  fi
}
# (the words "file list read through the REST API" are those of tools/merger_loop.sh note_review_failure: ten minutes)
added_wait() { echo "$FPATH is on main by now, and $1: retried in ten minutes (file list read through the REST API)"; }
added_as_replacement() {  # $1 the main this review reads
  local rc=0 said=""
  [[ -n $1 ]] && added_replace_on || return 0
  main_copy "$1" || rc=$?
  (( rc != 1 )) || return 0
  if (( ! rc )); then   # (the very same file, often its own landing: as before)
    if cmp -s old.lean checked.lean; then ADDED_COMPARED=1; return 0; fi
    said=$(python3 -I base/tools/prooflen.py old.lean checked.lean 2>/dev/null) || said=""
  fi
  case $said in
    "shorter "*)
      # (kept over a hand-over by its name, for every later try of the credit: tools/credit.sh)
      touch -- "$GITHUB_WORKSPACE/done/asreplace.$PR.$HEAD_SHA" || exit 1
      MODE=replace AS_REPLACE=1; tick addedshorter ;;
    "not_shorter "*) ADDED_COMPARED=1 ;;
    *) lint_keep_turn; added_wait "the two could not be compared"; exit 1 ;;
  esac
}
# The rule of the landing said "already on main", and the main this review read did not list the file: compared now, before
# anything is said to the author. 0: shorter, or not known; the next review, on a newer main, lands it as a replacement.
added_later() {
  local said=""
  added_replace_on && (( ! ADDED_COMPARED )) || return 1
  if gh_checked_file "$FPATH" main old.lean; then said=$(python3 -I base/tools/prooflen.py old.lean checked.lean 2>/dev/null) || said=""; fi
  case $said in
    "not_shorter "*) return 1 ;;
    "shorter "*) added_wait "this proof is shorter" ;;
    *) added_wait "the two could not be compared" ;;
  esac
}
# The mark says "replacement" to every try of the credit: it goes when the landing added the file after all (main's copy was
# removed before it). The landing's own parent says so when this slot has it, else the mode of the review that landed it.
added_mark_check() {
  local mark="${GITHUB_WORKSPACE:-}/done/asreplace.$PR.$HEAD_SHA" listed
  [[ -n ${GITHUB_WORKSPACE:-} && -e $mark ]] || return 0
  if [[ ${MERGE_SHA:-} =~ ^[0-9a-f]{40}$ ]] && listed=$(GIT_NO_LAZY_FETCH=1 git -C base ls-tree --name-only "$MERGE_SHA^1" -- "$FPATH" 2>/dev/null); then
    [[ -n $listed ]] || rm -f -- "$mark"
  elif [[ $MODE == new && ! -e merged-earlier.flag ]]; then rm -f -- "$mark"; fi
}
missing_header_lines() {  # the header lines of $1 that $2 lacks, for the author: as code, so that no @name in them is notified
  local line out="" n=0
  while IFS= read -r line; do
    [[ ${line,,} =~ ^--\ *(credit|source): ]] || continue
    if (( ++n > 5 )); then out+=", ..."; break; fi
    line=${line//[\`[:cntrl:]]/}
    out+="${out:+, }\`${line:0:160}\`"
  done < <(python3 -I base/tools/prooflen.py --check-headers "$1" "$2" 2>&1 >/dev/null)
  printf '%s' "$out"
}
# Lint failed on a tree that is not live main's (the runner's recent main, or a fetch or checkout that failed): once
# more on live main before any rejection. Live main unreadable: no verdict now (exit 1, the run is retried later), its
# file turn kept, and the failed read counted by the dispatcher's back-off ("GitHub read failed or timed out").
lint_live_retry() {
  (( ! (lint_main_live && lint_base_ready) )) || return 1
  tick lintlive
  local keep="" ok=0 fetched=0 t here="" end=$(( SECONDS + ${LINT_LIVE_FETCH_TIMEOUT:-120} ))
  if [[ -f base/$FPATH ]]; then
    cp -- "base/$FPATH" lint-file.tmp || { lint_keep_turn; echo "lint: could not keep a copy of $FPATH: no verdict, retried later" >&2; exit 1; }
    keep=1
  fi
  # (a refusal by GitHub comes back within a second: asked up to four times inside the same limit. 22 Dec 13:18-13:21Z:
  # one refusal each ended 21 of 31 lost reviews)
  for (( t = 1; ; t++ )); do
    # Allow one API read (8 s timeout) and one local copy if they fit in the remaining time.
    if (( t == 1 && end - SECONDS > 8 )) && here=$(live_main_api); then
      if git --no-lazy-fetch -C base cat-file -e "$here^{commit}" 2>/dev/null ||
         { (( end - SECONDS > ${MERGER_LOCAL_LOCK_WAIT:-10} + $(local_copy_seconds) )) && local_lint_try "$here"; }; then
        tick lintlivelocal; t=0; break
      fi
    fi
    here=""
    if timeout -k 5 "$(( end - SECONDS > 1 ? end - SECONDS : 1 ))" git -C base fetch -q --no-tags --depth 1 origin main 2>/dev/null; then t=0; break; fi
    (( t < 4 && end - SECONDS > t * ${LINT_LIVE_PAUSE:-4} + 10 )) || break
    sleep "$(( t * ${LINT_LIVE_PAUSE:-4} ))"
  done
  if (( t == 0 )) && lint_main=$(git -C base rev-parse --verify "${here:-FETCH_HEAD}^{commit}"); then
    fetched=1; review_live_main=$lint_main
    if git -C base checkout -q "$lint_main" -- statements reductions data 2>/dev/null; then
      ok=1
      catalogue_reset git
      if ! git -C base checkout -q "$lint_main" -- content/proposals 2>/dev/null && ! main_lacks_proposals "$lint_main"; then ok=0; fi
      # physics problems with the Lean contract are extra problems too (tools/lint.py)
      if ! git -C base checkout -q "$lint_main" -- content/physics/problems 2>/dev/null && ! main_lacks_physics "$lint_main"; then ok=0; fi
    fi
    [[ -z $keep ]] || cp -- lint-file.tmp "base/$FPATH" || ok=0
  fi
  if (( ok )); then
    lint_main_live=1; lint_base_ready=1; lint_props=1
    trusted_lint; return
  fi
  lint_keep_turn
  if (( fetched )); then
    echo "lint: live main $lint_main fetched but its checkout or the file restore failed in this slot: no verdict, retried later" >&2
  else
    echo "lint ran on a tree that is not live main's, and GitHub read failed or timed out for live main: no verdict, retried later" >&2
  fi
  exit 1
}
# Phase B shadow (PB1): .github/merger-publisher "shadow <expiry-unix-second>" on main (absent, malformed, expired or any
# other mode: off). Every slot then also offers its accepted decision to the durable store as a 'shadow' row (never
# staged or published), after its decision and before today's merge, which is unchanged. Any failure only logs.
publisher_shadow_mode() {
  local control="${GITHUB_WORKSPACE:-}/base/.github/merger-publisher" mode="" expiry="" extra=""
  [[ -n ${GITHUB_WORKSPACE:-} && -r $control ]] || return 1
  read -r mode expiry extra < "$control" || return 1
  [[ $mode == shadow && $expiry =~ ^[1-9][0-9]{9}$ && -z $extra ]] && (( ${EPOCHSECONDS:-$(date -u +%s)} < expiry ))
}
publisher_shadow_offer() {
  local down="$GITHUB_WORKSPACE/publisher-shadow.down" status="" rc=0 filed="" started ms=0
  if [[ -z ${OMA_ORDER_ROW:-} || ! -r $OMA_ORDER_ROW ]]; then
    status="skipped (no review row)"
  elif (( ${INTAKE:-0} )) && [[ -z $WRITER_ADMISSION ]]; then
    # (an intake read without the dedicated writer: the head and the lint base are not in this checkout)
    status="skipped (intake read)"
  elif [[ ! -s writer-lint-base ]]; then
    status="skipped (no trusted lint base)"
  elif [[ -e $down ]] && (( $(date -u +%s) - $(stat -c %Y "$down" 2>/dev/null || echo 0) < 60 )); then
    status="skipped (store slow or down in the last minute)"
  else
    filed=$(jq -r '.created_at // empty' pr.json 2>/dev/null) || filed=""
    [[ $filed =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z$ ]] || filed=""
    started=$(date +%s%N)
    local cap=${OMA_PUBLISHER_SHADOW_TIMEOUT:-3}
    [[ $cap =~ ^[1-3]$ ]] || cap=3   # (a shadow offer never costs a slot more than 3 s)
    status=$(timeout -k 1 "$cap" python3 -I base/tools/writer_admission.py offer "$PWD" \
               "$OMA_ORDER_ROW" "$PR" "$HEAD_SHA" "$FPATH" "$MODE" "${RELINT:-/tmp/relint.json}" --shadow \
               ${filed:+"--filing-at=$filed"} 2>/dev/null) || rc=$?
    ms=$(( ($(date +%s%N) - started) / 1000000 ))
    (( rc == 0 )) || status="error $rc"
    # A timeout, an error, or a slow store (even when the offer succeeded): the next minute of offers is skipped, so no
    # slot pays for it twice (round 3: a store that answered every offer in 2-3 s never tripped this).
    if (( rc >= 124 || ms >= 2000 )); then touch "$down" 2>/dev/null || :; fi
    status="${status:0:40} ${ms}ms"
  fi
  printf '%s #%s %s shadow offer: %s\n' "$(date -u +%H:%M:%S)" "$PR" "${HEAD_SHA:0:12}" "$status" \
    >> "$GITHUB_WORKSPACE/vlog.txt" 2>/dev/null || :
  tick publishershadow
}
WRITER_ADMISSION=""
PUBLISHER_SHADOW=""
PUBLISHER_MODE=""
if [ "$VERDICT" = "accepted" ]; then
  # Intake: the checked file is the record's blob (its bytes hash to the head's blob id, intake_take).
  # The files API can supply the diff even when we already fetched the head.
  # Read only this immutable blob, never a worktree copy. On a failed read
  # retry the review without first fetching a moving main or installing bytes.
  # (the intake read stands alone and skips today's chain below, which still exits on a failed read)
  intake_checked=0
  if (( ${INTAKE:-0} )) && [[ -n ${INTAKE_BLOB:-} && $(jq -r '.[0].filename' files.json) == "$FPATH" ]] &&
      cp -- intake-blob checked.lean.part; then
    blob_phase=blobintake; intake_checked=1
  fi
  (( intake_checked )) ||
  if git --no-lazy-fetch -C base cat-file blob "$HEAD_SHA:$FPATH" > checked.lean.part 2>/dev/null; then
    blob_phase=bloblocal
  elif [[ ${PROJECTED_FILES:-0} == 1 && $MODE == new ]] &&
      python3 -I base/tools/review_patch.py --projection "$REPO" "$PR" "$HEAD_SHA" "$FPATH" \
        <<< "$REVIEW_TREE" > checked.lean.part; then
    blob_phase=blobprojected
  # A complete addition in the REST diff can be reused only when the
  # existing metadata read independently pins this exact regular blob.
  # A miss, including a partial write, goes through the pinned Contents read.
  elif [[ $REST_FILES == 1 && $MODE == new && -n $REVIEW_TREE ]] &&
      python3 -I base/tools/review_patch.py "$REPO" "$PR" "$HEAD_SHA" "$FPATH" \
        <<< "$REVIEW_TREE" > checked.lean.part; then
    blob_phase=blobpatch
  else
    rm -f checked.lean.part
    tick blobapi
    gh_checked_file "$FPATH" "$HEAD_SHA" checked.lean
    blob_phase=blobready
  fi
  if [[ $blob_phase != blobready ]]; then
    [[ ! -d checked.lean ]] && mv -f checked.lean.part checked.lean || { rm -f checked.lean.part; exit 1; }
  fi
  tick "$blob_phase"
  WRITER_ADMISSION=$(writer_admission_mode) || WRITER_ADMISSION=""
  # The same evidence as an intake record's blob, for the merge step (tools/thin_heads.sh leader_heads_on): the checked
  # bytes hash to the blob id GitHub gives for this file at this head (gh_checked_file, tools/review_patch.py), or were
  # read from the head's own tree here. The object is written here, where the group's leader takes it.
  API_BLOB=""
  if (( ! intake_checked )); then
    API_BLOB=$(git -C base hash-object -w --no-filters --stdin < checked.lean 2>/dev/null) && [[ $API_BLOB =~ ^[0-9a-f]{40}$ ]] || API_BLOB=""
  fi
  # PB3 (.github/merger-publisher use): the slot offers its decision to the sole publisher (tools/publisher_offer.sh)
  # instead of the dedicated writer's admission or git_merge.sh. Absent, off or shadow: today's path (PB1: shadow
  # additionally writes a 'shadow' row).
  if declare -F merger_publisher_use >/dev/null && merger_publisher_use; then
    PUBLISHER_MODE=use WRITER_ADMISSION=""
  elif publisher_shadow_mode 2>/dev/null; then
    PUBLISHER_SHADOW=1
  fi
  # Under the sole publisher, a review that read its pull request through GitHub's API has no head commit here (git
  # reads paused under .github/merger-git-reads auto: no head fetch at all; or the head fetch failed). The file it
  # checked was read pinned to this head, and its bytes hash to the blob id GitHub named at (head, path)
  # (gh_checked_file, tools/review_patch.py). That (head, path, blob) is the offer's evidence (api-evidence, accepted by
  # tools/writer_admission.py inspect in place of the head's tree, again only when the linted file hashes to it and the
  # object is here), as C1f's intake evidence: no head fetch here, so an accepted review is offered while the reads are
  # paused instead of being reviewed again every 120 s until they recover. The publisher fetches the heads it lands in
  # one batched fetch per turn (tools/writer_publish.py checkout_inputs) and keeps its live head guards.
  rm -f -- api-evidence
  if [[ $PUBLISHER_MODE == use ]] && (( ! ${INTAKE:-0} )) &&
     [[ $blob_phase == blobready || $blob_phase == blobpatch || $blob_phase == blobprojected ]] &&
     ! git --no-lazy-fetch -C base cat-file -e "$HEAD_SHA^{commit}" 2>/dev/null &&
     api_blob=$(git -C base hash-object -w --no-filters --stdin < checked.lean 2>/dev/null) && [[ $api_blob =~ ^[0-9a-f]{40}$ ]]; then
    printf '%s\t%s\t%s\n' "$HEAD_SHA" "$FPATH" "$api_blob" > api-evidence
    tick apievidence
  fi
  # A gitmon fail-fast refusal of either intake head fetch below is noted for the dispatcher at once (note_failfast, as
  # head_files does); its stderr goes to intake_head.err, out of the worker log.
  # Intake: the dedicated writer's admission names the blob at the head from this checkout (writer_admission.py), so
  # those slots fetch the head as today and it must hold the checked blob. A head that cannot be fetched here (a pull
  # ref missing, as git_merge.sh's deferral) or that lacks the checked blob is a doubt about the record: the record is
  # dropped and the retry takes today's path (its head check and recovery), never this record again.
  if (( INTAKE )) && [[ -n $WRITER_ADMISSION ]]; then
    { timeout 30 git -C base fetch -q --no-tags --depth 1 origin "refs/pull/$PR/head" 2> intake_head.err ||
        { note_failfast intake_head.err; false; }; } &&
      [[ $(git -C base rev-parse --verify -q "$HEAD_SHA:$FPATH" 2>/dev/null) == "$INTAKE_BLOB" ]] ||
      { echo "intake: the head for the dedicated writer could not be read: retried"; intake_retry; }
    tick intakehead
  fi
  # Intake with the sole publisher (PB3) or its shadow: the offer names the blob at the head and the lint base from
  # this checkout, as the dedicated writer's admission does (tools/writer_admission.py inspect). Under use: the head is
  # fetched here and the lint reads the live main, never the dispatcher's (INTAKE_MAIN cleared, as merger_intake.sh does
  # for today's path); a head that cannot be read is retried on today's path. A shadow offer is skipped instead
  # (publisher_shadow_offer). Nothing here while either switch is off.
  # C1f (.github/merger-intake-head skip, tools/merger_intake.sh intake_head_evidence): no head fetch here when the
  # intake's own (head, path, blob) is verified in this checkout; the publisher fetches the heads it lands, batched.
  if (( INTAKE )) && [[ $PUBLISHER_MODE == use ]]; then
    INTAKE_MAIN=""
    if declare -F intake_head_evidence >/dev/null && intake_head_evidence; then
      tick intakeevidence
    else
    { timeout 30 git -C base fetch -q --no-tags --depth 1 origin "refs/pull/$PR/head" 2> intake_head.err ||
        { note_failfast intake_head.err; false; }; } &&
      [[ $(git -C base rev-parse --verify -q "$HEAD_SHA:$FPATH" 2>/dev/null) == "$INTAKE_BLOB" ]] ||
      { echo "intake: the head for the publisher could not be read: retried"; intake_retry; }
    tick intakehead
    fi
  fi
  # main moves every few seconds (merges): lint against its latest statements, reductions and catalogue, so a proof of a
  # problem whose statement was merged minutes ago is not refused for a missing statement
  # lint_main_live: the lint tree is live main's (set once its checkout is complete); only then may lint reject
  # review_live_main: live main as this review read it, whether or not its tree could be used for the lint
  review_live_main=""
  lint_base_ready=0; lint_props=0; lint_main=""; lint_main_live=0; lint_live_main=1; local_lint_failed="" local_lint_rc=0
  # Intake: the main the dispatcher fetched last (at most a few minutes old), read through alternates, never fetched
  # here. Not live main (lint_live_main 0), as the runner's recent main below: a lint failure on it, or a pass on a
  # tree that is not complete, is checked again on live main (lint_live_retry) before it counts.
  LINT_GIT=(git) INTAKE_LINT=0
  if (( INTAKE )) && [[ -z $WRITER_ADMISSION && -n $INTAKE_MAIN ]]; then
    lint_main=$INTAKE_MAIN INTAKE_LINT=1 lint_live_main=0
    LINT_GIT=(env GIT_ALTERNATE_OBJECT_DIRECTORIES="$INTAKE_ALT" git)
    tick intakemain
  # Otherwise: the files API fallback can also have the current main on disk.
  # Use only an exact, successful live advertisement and a local commit.
  # A previous merge ref's first parent alone cannot authorize reuse.
  elif { advertised=$(python3 -I base/tools/verify_writer_head.py --group refs/heads/main 2>/dev/null) ||
       { declare -F verified_lint_main >/dev/null && advertised=$(verified_lint_main 2>/dev/null) && tick lintrefapi; }; } &&
      candidate=${advertised%%$'\t'*} && [[ $candidate =~ ^[0-9a-f]{40}$ && $advertised == "$candidate"$'\t'refs/heads/main ]]; then
    review_live_main=$candidate
    if git --no-lazy-fetch -C base cat-file -e "$candidate^{commit}" 2>/dev/null; then
      lint_main=$candidate; tick lintreuse
    else
      llrc=0; local_lint_try "$candidate" || llrc=$?
      if (( llrc == 0 )); then lint_main=$candidate; tick lintlocal
      elif (( llrc != 2 && llrc != 6 )); then local_lint_failed=$candidate local_lint_rc=$llrc   # not tried again below
      fi
    fi
  fi
  if [[ -z $lint_main ]]; then
    # Why the runner's recent main was not used is logged as a tick (lintmiss_<reason>), on good runs too
    lrc=0; recent_main_copy || lrc=$?
    if (( lrc != 9 )); then
      if (( lrc == 0 )); then
        lint_main=$RECENT_MAIN; lint_live_main=0; tick lintrecent
      elif (( lrc == 2 )); then tick lintmiss_lockbusy
      elif (( lrc == 4 )); then tick lintmiss_oldhead
      elif (( lrc == 6 )); then tick lintmiss_basemoved
      else tick lintmiss_localfail
      fi
    else
      tick "lintmiss_${RECENT_MISS:-unknown}"
    fi
  fi
  if [[ -z $lint_main ]] && timeout -k 5 "${LINT_MAIN_FETCH_TIMEOUT:-60}" git -C base fetch -q --no-tags --depth 1 origin main 2>/dev/null; then
    lint_main=$(git -C base rev-parse --verify 'FETCH_HEAD^{commit}') || lint_main=""
    review_live_main=$lint_main
    tick lintremote
  fi
  if [[ -n $lint_main ]]; then
    "${LINT_GIT[@]}" -C base checkout -q "$lint_main" -- statements reductions data 2>/dev/null && lint_base_ready=1
    lint_props=0   # 1: content/proposals checked out, 2: main has none
    catalogue_reset "${LINT_GIT[@]}"
    if "${LINT_GIT[@]}" -C base checkout -q "$lint_main" -- content/proposals 2>/dev/null; then lint_props=1
    elif main_lacks_proposals "$lint_main"; then lint_props=2; fi
    # physics problems with the Lean contract are extra problems too (tools/lint.py): without them the tree is not
    # complete, and an incomplete tree may not reject
    if ! "${LINT_GIT[@]}" -C base checkout -q "$lint_main" -- content/physics/problems 2>/dev/null &&
       ! main_lacks_physics "$lint_main"; then lint_props=0; fi
    (( lint_base_ready && lint_props && lint_live_main )) && lint_main_live=1   # only a complete live tree may reject
    if (( lint_props == 1 )) && [[ -n $WRITER_ADMISSION || -n $PUBLISHER_SHADOW || $PUBLISHER_MODE == use ]] &&
       (( lint_base_ready )); then
      printf '%s\n' "$lint_main" > writer-lint-base
    fi
  fi
  mkdir -p "base/$(dirname "$FPATH")"
  added_as_replacement "$lint_main"
  if [ "$MODE" = replace ] && (( ! AS_REPLACE )); then   # (AS_REPLACE: old.lean is there, from $lint_main)
    # Shortest-proof rule, re-checked here with trusted code: the proof on main right now against the checked one.
    incumbent=$lint_main
    if [ "$GITREF" = 1 ]; then incumbent=$(<mergebase.txt); fi
    [[ $incumbent =~ ^[0-9a-f]{40}$ && ! -d old.lean ]] ||
      { echo "replacement: no main was read to compare with: no verdict, retried later" >&2; exit 1; }
    if [ "$GITREF" = 1 ] && git -C base show "$incumbent:$FPATH" > old.lean.part 2>/dev/null; then
      mv -f old.lean.part old.lean
    elif (( INTAKE_LINT )) && "${LINT_GIT[@]}" -C base show "$incumbent:$FPATH" > old.lean.part 2>/dev/null; then
      mv -f old.lean.part old.lean
    else
      rm -f old.lean.part
      gh_checked_file "$FPATH" "$incumbent" old.lean
    fi
  fi
  cp checked.lean "base/$FPATH"
  if [ "$MODE" = replace ]; then
    read -r RES NEWLEN OLDLEN < <(python3 -I base/tools/prooflen.py old.lean "base/$FPATH")
    if [ "$RES" != shorter ]; then
      VERDICT=rejected; REASON="already proved: \`$FPATH\` is on main; a new proof replaces it only if it is at least 5% and 20 characters shorter, comments, spaces, unused declarations and local helper names not counted (yours: $NEWLEN, current: $OLDLEN)"
    elif ! python3 -I base/tools/prooflen.py --check-headers old.lean "base/$FPATH" >/dev/null 2>&1; then
      VERDICT=rejected; REASON="replacement proof for \`$FPATH\` must preserve existing \`-- Credit:\` and \`-- Source:\` header lines"
      MISSING=$(missing_header_lines old.lean "base/$FPATH"); REASON+="${MISSING:+; missing: $MISSING}"
    fi
  fi
tick lintprep
  if [ "$VERDICT" != accepted ]; then :
  elif ! trusted_lint && ! lint_live_retry; then
    VERDICT=rejected; REASON="lint (trusted re-check): $(python3 -I -c 'import json,os;print("; ".join(json.load(open(os.environ.get("RELINT","/tmp/relint.json")))["errors"]))')"
  elif (( ! (lint_base_ready && lint_props) )) && ! lint_live_retry; then
    # No complete main tree was checked out (every main read failed, or its checkout failed), so the pass above was on
    # the slot's own or a partial tree: it counts only after the same live re-check (a failure rejects; live main unreadable: no verdict, retried later with its file turn kept).
    VERDICT=rejected; REASON="lint (trusted re-check): $(python3 -I -c 'import json,os;print("; ".join(json.load(open(os.environ.get("RELINT","/tmp/relint.json")))["errors"]))')"
  elif { [[ $MODE == new ]] || (( AS_REPLACE )); } && ! grandfathered && filed_before_prerequisite accepted; then
    # Opened before its statement or reduction was merged, pushed again after (#143154): checked here, at its merge turn.
    PREFILED=1; VERDICT=rejected
    REASON="filed before its prerequisite \`$PREREQ\` statement/reduction was merged; open a new pull request once it is on main"
  else
    POL=$(python3 -I -c 'import json,os;print(json.load(open(os.environ.get("RELINT","/tmp/relint.json")))["polarity"])')
    KIND=$(python3 -I -c 'import json,os;d=json.load(open(os.environ.get("RELINT","/tmp/relint.json")));print(d["type"] if d["type"] in ("reduction","statement") else d["kind"])')
  fi
  # PB1/PB3: a pass that the live re-check (lint_live_retry) confirmed was checked on live main's complete tree, which is
  # then the lint base the offer names (writer_admission.py inspect), not the tree read before. Nothing while both are off.
  if [[ $VERDICT == accepted && ( -n $PUBLISHER_SHADOW || $PUBLISHER_MODE == use ) && " $TL" == *" lintlive="* ]] &&
     (( lint_main_live && lint_base_ready && lint_props == 1 )); then
    printf '%s\n' "$lint_main" > writer-lint-base
  fi
fi
tick lint
# Intake: the fault arm (*) below re-runs the check or comments: the live read first (here, so that arm stays today's)
[[ $VERDICT == accepted || $VERDICT == rejected ]] || intake_live
case "$VERDICT" in
  accepted)
    # Site submissions, step 3 (tools/site_receipt.sh; switch .github/merger-site-yield on main, off by default): an
    # earlier receipt of the site on the same path, from another author, goes first while the site's live switch is on.
    # Held, not rejected: the run is not marked done (order_hold.flag) and the merger asks again later, with a growing
    # wait (merger_loop.sh, sitehold/); one waiting comment per pull request. A failed read always holds (as "busy"
    # while the live switch is not known); only the switch off on main lets everything go.
    if source "$(dirname "${BASH_SOURCE[0]}")/site_receipt.sh" &&
       site_yield_on "${GITHUB_WORKSPACE:-.}/base/.github/merger-site-yield"; then
      tick siteyield
      SITE_HOLD="" SITE_RECEIPT="" SITE_RC=0
      SITE_RECEIPT=$(site_receipt_check "$FPATH" "$(jq -r '.user.login // empty' pr.json)" \
                     "$(jq -r '.created_at // empty' pr.json)") || SITE_RC=$?
      if (( SITE_RC == 2 )); then   # the site's rate limit (429) or busy: unknown, asked again soon (merger_loop.sh)
        SITE_HOLD="held: site receipt check busy for $FPATH (the site answered 429 or is busy, or gave no answer while its live switch is not known), asked again soon"
      elif (( SITE_RC != 0 )); then
        SITE_HOLD="held: site receipt check failed for $FPATH (live switch on), asked again later"
      elif [[ $SITE_RECEIPT == accepted\ * ]]; then
        # (a receipt credited at the checking server's acceptance: final on the site, whatever its author or time; held,
        # never merged beside it: once its bytes are on main this file is a duplicate, or a shorter proof, as usual)
        read -r _ SITE_SEQ SITE_AT <<< "$SITE_RECEIPT"
        SITE_HOLD="held: site receipt $SITE_SEQ ($SITE_AT) was credited at acceptance for $FPATH"
        intake_live
        site_receipt_comment_once "$PR" "Waiting: the site already accepted and credited \`$FPATH\` (receipt $SITE_SEQ, [/r/$SITE_SEQ](${OMA_SITE:-https://lefttosolve.com}/r/$SITE_SEQ)) when the checking server accepted it. Its file reaches main shortly; this pull request is not merged beside it. Nothing to do for now; this is said once." siteaccept
      elif [[ $SITE_RECEIPT == earlier\ * ]]; then
        read -r _ SITE_SEQ SITE_AT <<< "$SITE_RECEIPT"
        SITE_HOLD="held: site receipt $SITE_SEQ ($SITE_AT) has $FPATH before this pull request"
        intake_live
        site_receipt_comment_once "$PR" "Waiting: an earlier submission received by the site (receipt $SITE_SEQ, [/r/$SITE_SEQ](${OMA_SITE:-https://lefttosolve.com}/r/$SITE_SEQ)) has \`$FPATH\` too, received $SITE_AT, before this pull request was opened. It goes first: once it lands, this file is on main and this pull request cannot merge; if it is rejected, this pull request is merged in its turn. Nothing to do for now; this is said once."
      fi
      if [[ -n $SITE_HOLD ]]; then
        if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
          { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
        fi
        touch order_hold.flag; echo "$SITE_HOLD"; exit 0
      fi
    fi
    # A review that leaves without a decision after its path is known keeps its file turn (tools/merger_turn.py
    # writer), so no younger review of the same path passes it before its retry settles (finish_ordered_review).
    save_writer_turn() {
      [[ -n ${OMA_WRITER_TURN:-} && $PR =~ ^[1-9][0-9]{0,8}$ && -n $FPATH ]] || return 0
      mkdir -p -- "${OMA_WRITER_TURN%/*}" && printf '%s\t%s\n' "$PR" "$FPATH" > "$OMA_WRITER_TURN.tmp" &&
        mv -- "$OMA_WRITER_TURN.tmp" "$OMA_WRITER_TURN" || true
    }
    # Already on main (9 Dec): a new file that the main read for lint already lists can only end as "already on
    # main" (or as this pull request's own earlier landing, found below). Decide it now instead of after the file-order
    # wait and a group turn: such reviews took ~12% of slot time. Only an exact listing in that main's tree counts
    # (no lazy fetch); any doubt, a durable-writer offer or MERGER_EARLY_ON_MAIN=0 takes the usual path.
    EARLY_ON_MAIN=0
    # only on a live main: a file the runner's recent main lists may have been removed from main since (13 Dec)
    if [[ ${MODE:-} == new && -n ${lint_main:-} && ${lint_main_live:-0} == 1 && -z ${WRITER_ADMISSION:-} && ${MERGER_EARLY_ON_MAIN:-1} == 1 ]] &&
       ! [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 && -n ${GITHUB_WORKSPACE:-} &&
            ( -e $GITHUB_WORKSPACE/writer-has-claims || -e $GITHUB_WORKSPACE/writer-block-main ) ]] &&
       [[ $(GIT_NO_LAZY_FETCH=1 git -C base ls-tree --name-only "$lint_main" -- "$FPATH" 2>/dev/null) == "$FPATH" ]]; then
      EARLY_ON_MAIN=1; tick earlyonmain
      if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
        { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
      fi
    fi
    # The same where the lint did not run on live main (22 Dec: 15 such reviews in 16 minutes waited for a group): the
    # tree of the live main this review read, or of the group this runner landed last, both on this disk
    # (tools/landed_tip.sh says when that one counts). Asked again after the file-order wait.
    LANDED_ASKED=""
    early_on_landed() {
      [[ ${MODE:-} == new && -z ${WRITER_ADMISSION:-} && ${MERGER_EARLY_ON_MAIN:-1} == 1 ]] || return 1
      ! [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 && -n ${GITHUB_WORKSPACE:-} &&
           ( -e $GITHUB_WORKSPACE/writer-has-claims || -e $GITHUB_WORKSPACE/writer-block-main ) ]] || return 1
      if [[ -n ${review_live_main:-} && $lint_main == "$review_live_main" &&
            $(GIT_NO_LAZY_FETCH=1 git -C base ls-tree --name-only "$lint_main" -- "$FPATH" 2>/dev/null) == "$FPATH" ]]; then :
      elif [[ -r base/tools/landed_tip.sh ]] && source base/tools/landed_tip.sh &&
           landed_tip_has "$FPATH" "${review_live_main:-}" "${T0:-}"; then lint_main=$LANDED_TIP
      # (listed in a tree here that may not be live main's, the lint's own recent main for one: one read of that file at
      # live main, once per review)
      elif [[ -z ${LANDED_ASKED:-} ]] && declare -F landed_tip_ask >/dev/null &&
           landed_tip_ask "$FPATH" "${review_live_main:-}" "${LINT_GIT[@]:-git}" -C base "${lint_main:-none}"; then
        lint_main=$LANDED_TIP; tick landedasked
      else return 1; fi
      EARLY_ON_MAIN=1; tick "$1"
      [[ -z ${OMA_ORDER_TICKET:-} ]] ||
        { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
    }
    (( EARLY_ON_MAIN )) || early_on_landed earlylanded || :
    # A recent tree may list a file that has since been removed. If neither local check settled it, verify
    # the exact path at the live commit and require its history so we can recognize this PR's own landing.
    early_ctl=""; read -r early_ctl 2>/dev/null < "${GITHUB_WORKSPACE:-.}/base/.github/merger-post-order-on-main" || :
    if (( ! EARLY_ON_MAIN )) && [[ -z ${LANDED_ASKED:-} && ${MODE:-} == new && -n ${lint_main:-} && ${lint_main_live:-0} == 0 && -z ${WRITER_ADMISSION:-} &&
          ${MERGER_EARLY_ON_MAIN:-1} == 1 && ${early_ctl,,} != off* && ! -e ${GITHUB_WORKSPACE:-.}/budget_low ]] &&
       ! [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 && -n ${GITHUB_WORKSPACE:-} &&
            ( -e $GITHUB_WORKSPACE/writer-has-claims || -e $GITHUB_WORKSPACE/writer-block-main ) ]] &&
       [[ $(GIT_NO_LAZY_FETCH=1 "${LINT_GIT[@]:-git}" -C base ls-tree --name-only "$lint_main" -- "$FPATH" 2>/dev/null) == "$FPATH" ]] &&
       early_live=$(live_main_api) &&
       early_enc=$(jq -rn --arg p "$FPATH" '$p | split("/") | map(@uri) | join("/")') &&
       early_path=$(timeout -k 1 20 bash -c 'gh "$@"' _ api "repos/$REPO/contents/$early_enc?ref=$early_live" --jq '.type + " " + .path' 2>/dev/null) &&
       [[ $early_path == "file $FPATH" ]] && main_graph "$early_live" 2>/dev/null; then   # (the graph: finds its own landing, below)
      EARLY_ON_MAIN=1; lint_main=$early_live; tick earlyliveonmain
      if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
        { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
      fi
    fi
    if (( ! ${EARLY_ON_MAIN:-0} )) && [[ -n ${OMA_ORDER_TICKET:-} && ${OMA_ORDER_MODE:-off} != off ]]; then
      tick orderstart
      if ORDER_RESULT=$(python3 -I base/tools/merger_turn.py "$OMA_ORDER_MODE" "$OMA_ORDER_TICKET" "$FPATH"); then
        tick "order$ORDER_RESULT"
        if [[ "$OMA_ORDER_MODE" != observe && "$ORDER_RESULT" != clear && -n ${GITHUB_WORKSPACE:-} ]]; then
          HOLD="$GITHUB_WORKSPACE/base/tools/merger_hold.txt"
          if [[ -s "$HOLD" ]] && grep -qx "$PR" <(sed 's/#.*//; s/[^0-9]//g' "$HOLD"); then
            touch order_hold.flag; echo "held before merge"; exit 0
          fi
        fi
        # Whatever the wait was for, a group may have landed the file meanwhile: asked on this disk first.
        [[ $OMA_ORDER_MODE == observe ]] || early_on_landed orderlanded || :
        # Waited behind an earlier review of the same file (12 Dec 13:30-15:24Z: 72 of 87 such reviews then ended
        # "already on main", ~5 min later, after a group turn): read the file at the LIVE main now (one ls-remote, one
        # contents read of that exact commit, App token through the gh wrapper) and decide it here when it is listed
        # there. Any doubt (a read that fails, a 404, budget_low, a durable-writer offer, MERGER_POST_ORDER_ON_MAIN=0 or
        # the control file $GITHUB_WORKSPACE/base/.github/merger-post-order-on-main saying "off"): the usual path.
        post_ctl=""; read -r post_ctl 2>/dev/null < "${GITHUB_WORKSPACE:-.}/base/.github/merger-post-order-on-main" || :
        if (( ! ${EARLY_ON_MAIN:-0} )) && [[ $ORDER_RESULT == same && $OMA_ORDER_MODE != observe && ${MODE:-} == new && -z ${WRITER_ADMISSION:-} &&
              ${MERGER_POST_ORDER_ON_MAIN:-1} == 1 && ${post_ctl,,} != off* && ! -e ${GITHUB_WORKSPACE:-.}/budget_low ]] &&
           ! [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 && -n ${GITHUB_WORKSPACE:-} &&
                ( -e $GITHUB_WORKSPACE/writer-has-claims || -e $GITHUB_WORKSPACE/writer-block-main ) ]] &&
           post_live=$(timeout -k 1 15 git -C base ls-remote --refs --heads origin refs/heads/main 2>/dev/null | cut -f1) &&
           [[ $post_live =~ ^[0-9a-f]{40}$ ]] &&
           post_enc=$(jq -rn --arg p "$FPATH" '$p | split("/") | map(@uri) | join("/")') &&
           post_path=$(timeout -k 1 20 bash -c 'gh "$@"' _ api "repos/$REPO/contents/$post_enc?ref=$post_live" --jq '.type + " " + .path' 2>/dev/null) &&
           [[ $post_path == "file $FPATH" ]]; then
          EARLY_ON_MAIN=1; lint_main=$post_live; tick postorderonmain
          { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
        fi
      elif [[ "$OMA_ORDER_MODE" = observe ]]; then tick orderunavailable
      else
        # Gave up the turn (MERGER_ORDER_WAIT): its live lease goes, so keep its file turn until this row's retry
        # settles (tools/merger_order.sh finish_ordered_review), or a younger review of the same path could merge first.
        save_writer_turn
        tick orderstop; exit 1
      fi
    fi
    # A timed-out older writer may have released its live lease. Its saved
    # turn remains until the original trusted review makes a decision.
    # Under the sole publisher (PB3) the slot offers anyway: the publisher keeps that turn ahead of this row
    # (writer_blockers), and the store orders same-path rows by filing time. A finished review is never discarded.
    if (( ! ${EARLY_ON_MAIN:-0} )) && [[ ${PUBLISHER_MODE:-} != use && -n ${OMA_WRITER_TURN:-} && -d ${OMA_WRITER_TURN%/*} ]] &&
       ! python3 -I base/tools/merger_turn.py writer "${OMA_WRITER_TURN%/*}" "$PR" "$FPATH"; then
      echo "waiting for an older checked writer on $FPATH"
      save_writer_turn   # keep this review's place too, or a younger one could pass it while it waits for a retry
      exit 1
    fi
    # PB3: the sole publisher lands the decision. The slot offers it and ends: exit 0 once the store holds it, exit 75
    # with its row and file turn kept on full, closed or any error (tools/publisher_offer.sh). Never exit 1 here.
    if [[ ${PUBLISHER_MODE:-} == use ]] && (( ! ${EARLY_ON_MAIN:-0} )); then
      # The publisher's eligibility read requires a ready pull request, as the merge API does.
      # (every exit 75 keeps the review row AND saves its file turn: a younger review of the same file must not pass
      # it while it waits for its retry)
      # (intake: the pull request is read live before a draft is marked ready, as the merge API path does; else a no-op)
      if jq -e '.draft == true' pr.json >/dev/null; then intake_live; fi
      if jq -e '.draft == true' pr.json >/dev/null && ! gh pr ready "$PR" --repo "$REPO" >/dev/null 2>&1; then
        save_writer_turn
        echo "publisher offer deferred (draft not marked ready): review row kept for retry"; exit 75
      fi
      source "$(dirname "${BASH_SOURCE[0]}")/publisher_offer.sh" && publisher_offer
      save_writer_turn
      echo "publisher offer deferred (offer unavailable): review row kept for retry"; exit 75
    fi
    if [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 &&
          ( -e $GITHUB_WORKSPACE/writer-has-claims || -e $GITHUB_WORKSPACE/writer-block-main || $WRITER_ADMISSION == use ) ]]; then
      # An unconfirmed offer may have committed. Keep the original row and
      # its existing file turn until the publisher or ordinary retry settles it.
      writer_state=$(python3 -I base/tools/writer_admission.py state "$PR" "$HEAD_SHA" "$FPATH") || exit 1
      case "$writer_state" in
        pending) touch writer-pending.flag; tick admissionpending; exit 0 ;;
        merged) tick admissionmerged; exit 0 ;;
        blocked) tick admissionblocked; exit 1 ;;
        ordinary) ;;
        *) exit 1 ;;
      esac
    fi
    if [[ -n $WRITER_ADMISSION && $(writer_admission_mode) != "$WRITER_ADMISSION" && $WRITER_ADMISSION == use ]]; then
      exit 1
    fi
    if [[ -n $WRITER_ADMISSION && $(writer_admission_mode) == "$WRITER_ADMISSION" ]] &&
        jq -e '.draft == false' pr.json >/dev/null; then
      if [[ $WRITER_ADMISSION == shadow ]]; then
        if python3 -I base/tools/writer_admission.py inspect "$PWD" "$OMA_ORDER_ROW" "$PR" "$HEAD_SHA" \
            "$FPATH" "$MODE" "${RELINT:-/tmp/relint.json}" >/dev/null; then
          tick admissionshadow
        else
          tick admissiondeferred
        fi
      elif [[ -z ${OMA_WRITER_TURN:-} ]] || ! {
        mkdir -p -- "${OMA_WRITER_TURN%/*}" && printf '%s\t%s\n' "$PR" "$FPATH" > "$OMA_WRITER_TURN.tmp" &&
          mv -- "$OMA_WRITER_TURN.tmp" "$OMA_WRITER_TURN";
      }; then
        exit 1
      else
        status=$(python3 -I base/tools/writer_admission.py offer "$PWD" "$OMA_ORDER_ROW" "$PR" "$HEAD_SHA" \
                   "$FPATH" "$MODE" "${RELINT:-/tmp/relint.json}" 128) || exit 1
        case "$status" in
          acknowledged|conflict) touch writer-pending.flag; tick admissionpending; exit 0 ;;
          merged) tick admissionmerged; exit 0 ;;
        closed|full) exit 1 ;;  # Keep the original row retryable while admission is paused.
        retry) ;;      # This head was transferred to the ordinary review journal.
          *) exit 1 ;;
        esac
      fi
    fi
    if [[ -n ${PUBLISHER_SHADOW:-} ]] && (( ! ${EARLY_ON_MAIN:-0} )) && jq -e '.draft == false' pr.json >/dev/null 2>&1; then
      publisher_shadow_offer || :
    fi
    # Everything Lean accepts is merged and credited at once (no human gate). A proof of an open problem shows
    # on the site as "proof accepted, statement being verified" until its formal statement is checked against
    # the original problem (content/open_review.json); a statement merged here is checked the same way.
    if [ "$MODE" = replace ]; then
      MSG="**ACCEPTED: shorter proof** of \`$PID\` ($NEWLEN characters against $OLDLEN, comments and spaces not counted). Merged: it replaces the previous proof, and you are credited with the shortest proof of this problem (the first solve stays with whoever proved it first). [Run]($RUN_URL)"
    elif [ "$KIND" = "statement" ]; then
      MSG="**ACCEPTED: the statement compiles.** Merged now: \`$PID\` becomes provable by everyone, and the formalization is credited to you. Its faithfulness to the source is checked separately; a statement found unfaithful is corrected and its proofs are labelled accordingly. [Run]($RUN_URL)"
    elif [ "$KIND" = "open" ]; then
      MSG="**ACCEPTED by the Lean checker** ($POL of \`$PID\`). Merged and credited now. On the site it shows as *proof accepted, statement being verified* until the formal statement is checked against the original problem (a mistranslated statement is the usual reason an open problem falls easily); then it counts as an open problem solved. [Run]($RUN_URL)"
    else
      MSG="**ACCEPTED** ($POL of \`$PID\`): ${REASON:-the Lean kernel accepted it and its axioms passed the audit}. Merged and credited. [Run]($RUN_URL)"
    fi
    if jq -e '.labels | map(.name) | index("needs-human-review")' pr.json >/dev/null; then
      gh api -X DELETE "repos/$REPO/issues/$PR/labels/needs-human-review" >/dev/null 2>&1 || true
    fi
    # The final reservation of the path (tools/path_reserve.sh; Julian's P1, 19 Dec 13:36Z), right before the merge (by
    # git, tools/git_merge.sh, whose push comes within its 1200 s budget, or the merge API), while .github/path-reserve
    # is on in the merger's checkout of main: the site's receipts were read above, minutes ago (and a kept "none" serves
    # 10 minutes); a receipt credited at acceptance since then holds the path here. Not reserved: held (order_hold.flag,
    # asked again later), never rejected for it; no answer: held the same way. The lease (OMA_PATH_RESERVE_TTL, 2700 s
    # here) outlasts the merge step.
    # (the helper missing, a partial copy, while the switch file is there: held, as no answer)
    RESERVE_SWITCH="${GITHUB_WORKSPACE:-.}/base/.github/path-reserve"
    if (( ! ${EARLY_ON_MAIN:-0} )) && [[ -s $RESERVE_SWITCH ]] &&
       { ! source "$(dirname "${BASH_SOURCE[0]}")/path_reserve.sh" 2>/dev/null || path_reserve_on "$RESERVE_SWITCH"; }; then
      tick reserve
      RESERVE_RC=0
      OMA_PATH_RESERVE_TTL=${OMA_PATH_RESERVE_TTL:-2700} path_reserve "merger:$PR" reserve-lost.tsv "$FPATH" || RESERVE_RC=$?
      if (( RESERVE_RC )); then
        # (worded "held: site receipt ..." so merger_loop.sh site_hold_save waits before asking again: 600 s doubling
        # for a reservation lost, 60 s for no answer)
        if (( RESERVE_RC == 1 )); then
          RESERVE_BY=$(cut -f2 reserve-lost.tsv 2>/dev/null | head -1)
          [[ $RESERVE_BY =~ ^receipt\ [0-9]{1,18}$ ]] || RESERVE_BY="receipt (number not given)"
          echo "held: site $RESERVE_BY was credited at acceptance for $FPATH (its final reservation holds the path)"
        else
          echo "held: site receipt check busy for $FPATH (its final reservation got no answer), asked again soon"
        fi
        touch order_hold.flag; exit 0
      fi
    fi
    {
      MERGED=0; GMRC=1; OUT=""; MERGE_SHA=""; publication_ok=1  # only this attempt can confirm a publication
      (( ! ${EARLY_ON_MAIN:-0} )) || GMRC=2
      # (the root problem's catalogue files as the lint read them: tools/git_merge.sh lands only on a main that has them)
      OMA_CATALOGUE_PIN=$(catalogue_pin) || OMA_CATALOGUE_PIN=unknown
      gitmerge() {
        local ready=no
        jq -e '.draft == false' pr.json >/dev/null && ready=yes
        PR="$PR" HEAD_SHA="$HEAD_SHA" FPATH="$FPATH" MODE="$MODE" OMA_WRITER_READY="$ready" OMA_VERDICT_T0="$T0" \
          OMA_CATALOGUE_PIN="$OMA_CATALOGUE_PIN" \
          OMA_CREDIT_INTENT="$credit_intent" \
          OMA_INTAKE_BLOB="${INTAKE_BLOB:-}" OMA_API_BLOB="${API_BLOB:-}" OMA_INTAKE_FLAG="$PWD/intake-head.flag" \
          OMA_GM_TICKS="$PWD/gm_ticks" TITLE="$(jq -r '(.title // "") | if test("^[\\s\\p{Cc}]*\\[batch\\]"; "i") then "" else . end' pr.json)" bash base/tools/git_merge.sh 2> git_merge.log
      }
      # Its target, an ancestor or a twin was proved since the lint (tools/git_merge.sh AHEAD_SAID): the lint of a later
      # review says so to the author, once the main it reads (up to 15 minutes old) has that proof. (The words "file list
      # read through the REST API" are those of tools/merger_loop.sh note_review_failure: the row waits ten minutes.)
      ahead_wait() {
        ! grep -q '^proved meanwhile' git_merge.log 2>/dev/null ||
          echo "already-proved check before the push: $(grep -m1 '^proved meanwhile' git_merge.log): retried in ten minutes (file list read through the REST API)"
      }
      rm -f gm_ticks 2>/dev/null || :
      # Merge by git first while tools/merge_by_git is on main (delete that one file to go back to the merge API):
      # tools/git_merge.sh pushes one commit on main that adds exactly the checked file of the pinned head, with the
      # head as second parent so GitHub marks the pull request merged, after the duplicate and shortest-proof rules
      # against main at push time. No API call, where the merge API costs one or two and refuses some pull requests.
      # The merged pull request is then the verdict: no comment. Exit 2 there: a rule says no (handled below); any
      # other failure falls back to the merge API.
      # .github/merger-api-merge on (tools/merger_spacing.sh merger_api_merge_gap): the merge API alone, paced there. Unlike
      # git_merge.sh, GitHub merges a file main already has with the same bytes, and that copy would be credited too: so
      # the live main is asked right before the call. A new file must not be there, a replaced proof must still be the
      # one it was compared with. Only a definite answer counts: refused or unreadable, the review comes back later.
      API_MERGE=0
      if declare -F merger_api_merge_gap >/dev/null && merger_api_merge_gap >/dev/null; then API_MERGE=1; tick apimerge; fi
      api_merge_precheck() {
        local on="" err="" want="" try pause=${GH_GET_PAUSE:-2}
        [[ $MODE != replace ]] || want=$(git hash-object --no-filters old.lean 2>/dev/null) || return 75
        for try in 1 2 3 4 5 6; do
          if on=$(gh api "repos/$REPO/contents/$FPATH?ref=main" --jq .sha 2> api_precheck.err); then
            if [[ $MODE == replace && $on == "$want" ]]; then return 0; fi
            if [[ $MODE == replace ]]; then echo "not shorter: $FPATH changed on main since it was compared"; return 75; fi
            echo "already on main ($FPATH)"; return 76
          fi
          err=$(< api_precheck.err)
          if [[ $err == *"HTTP 404"* ]]; then [[ $MODE == new ]] && return 0; return 75; fi
          (( pause == 0 )) || sleep "$(( try * pause ))"
        done
        return 75
      }
      if [ -f base/tools/merge_by_git ] && [ -f base/tools/git_merge.sh ] && (( ! API_MERGE || ${EARLY_ON_MAIN:-0} )); then
        tick premerge
        if (( ${EARLY_ON_MAIN:-0} )); then
          GMRC=2; echo "already on main ($FPATH listed at $lint_main)" > git_merge.log; echo "git merge (2): already on main, seen before the group turn"
        elif GM="$(gitmerge)"; then MERGED=1; MERGE_SHA="$GM"; echo "merged by git: $GM"; else GMRC=$?; echo "git merge ($GMRC): $(tail -c 300 git_merge.log)"; fi
        gm_ticks_merge
      fi
      # git_merge.sh could not confirm the head it deferred (moved, or its pull ref missing: the alternate read needs
      # today's per-review check): the retry takes today's path.
      if [ "$GMRC" = 3 ] && [[ -e intake-head.flag ]]; then intake_drop; fi
      if [ "$GMRC" = 3 ]; then  # The original review row stays available after a deferred grouped push.
        # Cut-over: git_merge.sh is inert once the sole publisher owns main. Offer this finished review instead of
        # discarding it (exit 0 when stored, else 75 with the row kept).
        if declare -F merger_publisher_use >/dev/null && merger_publisher_use; then
          source "$(dirname "${BASH_SOURCE[0]}")/publisher_offer.sh" && publisher_offer
          exit 75
        fi
        ahead_wait
        exit 1
      fi
      if [ "$GMRC" = 4 ]; then land_audit_hold "on the main it was to be pushed on"; fi
      # (the merge API cannot pin the main it merges on: a physics problem's file, whose catalogue entry must be the
      # one the lint read, never goes through it; it is reviewed again)
      if [ "$MERGED" = 0 ] && [ "$GMRC" != 2 ] &&
         [[ $OMA_CATALOGUE_PIN == unknown || " $OMA_CATALOGUE_PIN " =~ \ content/physics/problems/[^=\ ]+=[0-9a-f]{40}\  ]]; then
        echo "not merged by git: a physics problem's file never goes through the merge API (it cannot pin main): reviewed again"
        exit 1
      fi
      # (nor does a one-file "[batch]" pull request: the API's commit would carry its title, the batch job's mark on main)
      if [ "$MERGED" = 0 ] && [ "$GMRC" != 2 ] && [[ -n $ONE_FILE_BATCH ]]; then
        echo "not merged by git: a one-file batch never goes through the merge API: reviewed again"
        exit 1
      fi
      if [ "$MERGED" = 0 ] && [ "$GMRC" != 2 ]; then
      # (the land audit: the merge API cannot pin the main it merges on; a checking server's accept goes through it only
      # while the stop is not on main as read just before, and its message names it, as tools/git_merge.sh's does)
      LAND_API_MSG=(); LAND_PR_MSG=()
      LAND_API_READ=0
      if [[ -n ${LAND_AUDIT_REMOTE:-} ]]; then
        land_api_stopped && land_audit_hold "on main, read before the merge API"
        LAND_API_READ=1   # (read for the first attempt: land_api_recheck reads again before every later one)
        LAND_API_LINE="Land-audit: leanfast $FPATH"; [[ ! $LAND_AUDIT_REMOTE =~ ^[0-9a-f]{40}$ ]] || LAND_API_LINE+=" $LAND_AUDIT_REMOTE"
        LAND_API_MSG=(-f "commit_message=$LAND_API_LINE"); LAND_PR_MSG=(--body "$LAND_API_LINE")
      fi
      if [[ ${OMA_WRITER_SPACING:-} != 1 && ${REMERGE:-0} == 0 ]]; then intake_live; comment "$MSG"; fi
      # Many verdicts merge at once: GitHub refuses a merge when main moved a moment before ("Base branch
      # was modified"). That is a race, not a rejection: retry once after a random pause. Every attempt makes GitHub
      # build a merge under the repository's write lock, and a refused merge comes back later anyway (remerge.flag,
      # below), so two attempts, not eight. While tools/merge_by_git is on main this is only the fallback after a
      # failed merge by git.
      # GitHub never merges a draft: an accepted draft is marked ready first.
      if [ "$(jq -r .draft pr.json)" = "true" ]; then
        intake_live
        gh pr ready "$PR" --repo "$REPO" || true
      fi
      MERGE_API_TRIES=2
      for (( TRY = 1; TRY <= MERGE_API_TRIES; TRY++ )); do
        if [[ ${OMA_WRITER_SPACING:-} == 1 && -n ${OMA_ORDER_ROW:-} &&
              -e ${OMA_ORDER_ROW%/*}/.graphql-merge/${OMA_ORDER_ROW##*/} ]]; then
          HTTP_RC=0; land_api_recheck
          OUT="$(writer_api_merge pr merge "$PR" --repo "$REPO" --squash --match-head-commit "$HEAD_SHA" "${LAND_PR_MSG[@]}" 2>&1)" || HTTP_RC=$?
          if [[ $HTTP_RC == 75 ]]; then exit 1; fi
          if [[ $HTTP_RC == 0 ]]; then MERGED=1; break; fi
          echo "merge attempt $TRY: $OUT"
          break
        fi
                # REST first (its answer carries the merge commit and it spares the small GraphQL budget); when it answers
        # "Resource not accessible by integration", as it does for many of these pull requests, gh pr merge (GraphQL).
        HTTP_RC=0; land_api_recheck
        if OUT="$(writer_api_merge api -X PUT "repos/$REPO/pulls/$PR/merge" -f merge_method=squash -f sha="$HEAD_SHA" "${LAND_API_MSG[@]}" 2>&1)"; then
          [[ $FPATH == proofs/* ]] || jq -e '.merged == true' <<< "$OUT" >/dev/null 2>&1 || publication_ok=0
          MERGED=1; MERGE_SHA="$(printf '%s' "$OUT" | jq -r '.sha // empty' 2>/dev/null || true)"; break
        else HTTP_RC=$?; fi
        if [[ $HTTP_RC == 75 ]]; then exit 1; fi
        if [[ $HTTP_RC == 76 ]]; then GMRC=2; printf '%s\n' "$OUT" > git_merge.log; echo "merge API not asked: $OUT"; break; fi
        if printf '%s' "$OUT" | grep -q "not accessible by integration"; then
          if [[ ${OMA_WRITER_SPACING:-} == 1 ]]; then
            # The REST attempt consumed this window. Use the usual GraphQL
            # fallback on the next exact review rather than repeating REST.
            if [[ -n ${OMA_ORDER_ROW:-} ]] && mkdir -p "${OMA_ORDER_ROW%/*}/.graphql-merge"; then
              touch "${OMA_ORDER_ROW%/*}/.graphql-merge/${OMA_ORDER_ROW##*/}"
            fi
            exit 1
          fi
          HTTP_RC=0; land_api_recheck
          OUT="$(writer_api_merge pr merge "$PR" --repo "$REPO" --squash --match-head-commit "$HEAD_SHA" "${LAND_PR_MSG[@]}" 2>&1)" || HTTP_RC=$?
          if [[ $HTTP_RC == 75 ]]; then exit 1; fi
          if [[ $HTTP_RC == 0 ]]; then
            publication_ok=0  # a commit subject alone cannot authenticate the GraphQL merge SHA
            # GitHub's REST answer can lag behind a GraphQL merge.
            MERGE_SHA="$(git -C base fetch -q --no-tags --depth 100 origin main 2>/dev/null && git -C base log -100 --format='%H %s' FETCH_HEAD | grep -m1 -E " \(#$PR\)\$" | cut -d' ' -f1 || true)"
            MERGED=1; break
          fi
        fi
        echo "merge attempt $TRY: $OUT"
        echo "$OUT" | grep -qiE "base branch was modified|try the merge again|is not mergeable|still a draft|timeout|502|503" || break
        (( TRY < MERGE_API_TRIES )) || break
        sleep $(( (RANDOM % 20) + 5 * TRY ))
      done
      # Both merge APIs refuse this token for some pull requests ("Resource not accessible by integration": #7514,
      # #7562, #7031 stayed open for a day): the same merge by git, if not tried above.
      if [ "$MERGED" = 0 ] && [ ! -f base/tools/merge_by_git ] && printf '%s' "$OUT" | grep -q "not accessible by integration" && [ -f base/tools/git_merge.sh ]; then
        if GM="$(gitmerge)"; then MERGED=1; MERGE_SHA="$GM"; echo "merged by git: $GM"; else GMRC=$?; echo "git merge ($GMRC): $(tail -c 300 git_merge.log)"; fi
        gm_ticks_merge
      fi
      fi
      if [ "$GMRC" = 3 ] && [[ -e intake-head.flag ]]; then intake_drop; fi
      if [ "$GMRC" = 3 ]; then ahead_wait; exit 1; fi
      if [ "$GMRC" = 4 ]; then land_audit_hold "on the main it was to be pushed on"; fi
      # A group push that GitHub answered with 503/429 or a transport error can still have landed, and the fallback then
      # finds the file on main and stops for a rule ("already on main", or "not shorter" for a replacement): 4,566 merged
      # pull requests were told "merged first" and left uncredited (25 Nov - 1 Dec). Recognise this pull request's OWN
      # landed commit by git, never by GitHub's merged flag (it lags, and it is also set on another pull request with the
      # same head): a commit on main's first-parent chain (never inside a merged head's own history) titled "... (#PR)" with exactly two parents, the second this pinned head, changing
      # exactly this file. Any doubt (fetch failed, not found) keeps the rule outcome.
      # The first-parent chain is read from the shared commits-only graph (main_graph: seconds, a few MB), and only the
      # one candidate commit is fetched for its trees (--depth 2). A --depth 1000 fetch of main into base (a full
      # checkout) also pulls the trees and blobs of every merged head 1000 levels down: it never finished in 120 s
      # (1 Dec: >300 s and >700 MB even without blobs), so no pull request was ever recognised, and each try loaded GitHub.
      if [ "$MERGED" = 0 ] && [ "$GMRC" = 2 ]; then
        LANDED="" LOOKED=0   # (LOOKED=1: main's history was read and holds no landing of this pull request)
        if LMAIN=$(timeout 30 git -C base ls-remote --heads origin refs/heads/main 2>/dev/null | cut -f1) &&
           [[ $LMAIN =~ ^[0-9a-f]{40}$ ]] && main_graph "$LMAIN" &&
           LLOG=$(git --no-lazy-fetch -C "$HEAD_GRAPH" log --first-parent -1000 --format='%H%x09%P%x09%s' "$LMAIN" 2>/dev/null) && [[ -n $LLOG ]]; then
          LOOKED=1
          while IFS=$'\t' read -r LC LP LS; do
            [[ $LS == *" (#$PR)" ]] || continue
            read -r LP1 LP2 LP3 <<< "$LP"
            if [[ ${LS,,} == '[batch]'* && ${LP2:-} == "$HEAD_SHA" ]]; then
              echo "landed by the batch job meanwhile: $LC (credited there, nothing to do here)"
              exit 0
            fi
            if [[ -n ${LP2:-} && -z ${LP3:-} && $LP2 == "$HEAD_SHA" ]] &&
               timeout 60 git -C base fetch -q --no-tags --depth 2 origin "$LC" 2>/dev/null &&
               [[ "$(git -C base diff --name-only "$LP1" "$LC" 2>/dev/null || true)" == "$FPATH" ]]; then
              LANDED=$LC
            else LOOKED=0; fi   # (a landing titled with this number, not confirmed)
            break
          done <<< "$LLOG"
        fi
        # Git refused (429) or in doubt: GitHub's REST answers instead. No answer: the row is kept and tried later. A
        # pull request whose own landing went unconfirmed is never told that someone else was first.
        # (switched off, or the API budget is low: nothing is asked, and it is not known yet)
        if [[ -z $LANDED && $LOOKED == 0 ]]; then
          OWN_RC=2
          if own_landing_on && [[ ! -e ${GITHUB_WORKSPACE:-.}/budget_low ]]; then OWN_RC=0; own_landing_rest || OWN_RC=$?; fi
          case $OWN_RC in
            0) tick ownrest ;;
            1) ;;
            3) echo "landed by the batch job meanwhile (credited there, nothing to do here)"; exit 0 ;;
            *) echo "cannot tell yet whether #$PR itself landed: trying again later"; exit 1 ;;
          esac
        fi
        if [[ -n $LANDED ]]; then
          MERGED=1; MERGE_SHA="$LANDED"; touch merged-earlier.flag
          echo "merged by git (earlier grouped push): $LANDED"
        else
          echo "no landed commit of #$PR found on main (rule outcome kept)"
        fi
      fi
      [ "$MERGED" = 1 ] || intake_live   # (every branch below but the first comments on the pull request)
      if [ "$MERGED" = 1 ]; then
        tick merged
        added_mark_check
        if (( publication_ok )) && [[ $FPATH != proofs/* ]]; then
          record_publication || echo "could not record publication of $FPATH" >&2
        fi
        # A merge made with GITHUB_TOKEN triggers no other workflow, so credit it here.
        if [[ -e writer-receipt.flag && -n ${CREDIT_RETRY_FILE:-} ]]; then
          if CREDIT_FILES=files.json CREDIT_PR=pr.json MERGE_SHA="$MERGE_SHA" CREDIT_SOURCE_BLOB="${INTAKE_BLOB:-}" bash base/tools/credit.sh "$PR" > credit-result.txt &&
             jq -e '.ok == true' credit-result.txt >/dev/null 2>&1; then
            printf 'done %s %s %s\n' "$PR" "$HEAD_SHA" "$MERGE_SHA" >> "${CREDIT_RETRY_FILE%/*}/credit_attempts.log"
          fi
        else
          CREDIT_FILES=files.json CREDIT_PR=pr.json MERGE_SHA="${MERGE_SHA:-}" CREDIT_SOURCE_BLOB="${INTAKE_BLOB:-}" bash base/tools/credit.sh "$PR" || true
        fi
      elif [ "$GMRC" = 2 ] && grep -q "not shorter" git_merge.log; then
        printf 'a shorter proof was merged first\n' > reason.txt
        comment_rejection "Not merged: a proof of \`$PID\` at least as short was merged on main meanwhile (the shortest-proof rule is checked again when merging)." \
          "This pull request can never merge: please close it. Every open pull request costs GitHub work on every merge, for everyone."
      elif [ "$GMRC" = 2 ] || { [ "$MODE" = new ] && gh api "repos/$REPO/contents/$FPATH?ref=main" >/dev/null 2>&1; }; then
        if added_later; then save_writer_turn; exit 1; fi
        printf 'already on main: another proof of this problem was merged first\n' > reason.txt
        comment_rejection "Not merged: \`$FPATH\` is already on main (someone else's proof was merged first)." \
          "This pull request can never merge: please close it. Every open pull request costs GitHub work on every merge, for everyone."
      elif [ "${REMERGE:-0}" -lt 6 ]; then
        # a refused merge is retried by the merger a few minutes later (the check itself is not re-run)
        touch remerge.flag
        if [ "${REMERGE:-0}" = 0 ]; then comment "Accepted. GitHub refused the merge for now (${OUT:0:160}); the merge is retried automatically in a few minutes, nothing for you to do."; fi
      else
        comment "Accepted, but GitHub kept refusing the merge (${OUT:0:200}). A maintainer will merge it; nothing for you to do."
      fi
    } ;;
  rejected) intake_live
    printf '%s\n' "$REASON" > reason.txt   # for the merger: the submission status on the site
    if [[ $PREFILED == 1 ]]; then
      # Final: labelled (the decision follows the pull request, not the head), explained once, closed.
      gh api "repos/$REPO/issues/$PR/labels" -f "labels[]=$PREFILED_LABEL" >/dev/null 2>&1 || true
      comment "**REJECTED for good**: this proof was $REASON. A proof may be filed only once its statement (or, for a step, its reduction) is on main; pushing to this pull request does not reopen it. [Run]($RUN_URL)" || true
      gh api -X PATCH "repos/$REPO/pulls/$PR" -f state=closed >/dev/null
      echo "REJECTED for good (filed early): labelled $PREFILED_LABEL and closed"
      exit 0
    fi
    # GitHub allows about 80 comments a minute and 500 an hour (secondary rate limit, whatever the token): rejection
    # comments share one gate on the runner, one per 8 seconds. Over it, a check-proof rejection is shown by its red
    # check, and every rejection (batch ones too) shows its reason on the site (reason.txt), without a comment.
    # (Batch rejections used to wait for a later pass; they came back every 90 s and took most of the slots.)
    if comment_gate; then
      UPDATE_GUIDANCE=""
      case "$REASON" in
        "already proved: "*|*"has no Lean statement yet: send statements/"*|*"a step needs its reduction merged first: wait for reductions/"*)
          printf -v UPDATE_GUIDANCE '\n\nIf your agent is using an older copy of `tools/oma.sh`, sync its checkout with upstream main before filing again. [Submission instructions](%s/join.txt).' "${OMA_SITE:-https://lefttosolve.com}" ;;
      esac
      comment_rejection "**REJECTED**: $REASON." \
        "Push a fixed file to this pull request, or, if you will not fix it, please close it: every open pull request costs GitHub work on every merge, for everyone." \
        " [Run]($RUN_URL)$UPDATE_GUIDANCE"
    else
      echo "REJECTED without a comment (gate): the check and the site show it"
    fi ;;
  *)
    if [[ -f "${OMA_RETRY_ROOT:-${GITHUB_WORKSPACE:-.}}/base/.github/merger-retry" ]]; then
      if [[ ${VERDICT_MODE:-} == batch ]] && ! jq -e '.retry | type == "object"' artifact/verdict.json >/dev/null 2>&1; then
        touch proof-fault.flag
        echo "FAULT from unmanaged batch left unjudged"
        exit 0
      fi
      # One budget for both the sweep and this handler. A gate wait is just
      # pending work; only GitHub run_attempt (or a batch result) counts a run.
      PR="$PR" FPATH="$FPATH" REASON="$REASON" python3 -I base/tools/merger_retry.py fault
      touch proof-fault.flag   # FAULT never creates the head's settlement marker
      echo "FAULT recorded in merger-state (retry queue)"
      exit 0
    fi
    # A fault is ours (a download that failed, a runner problem): re-run the same check, up to 3 attempts.
    if [ "${RUN_ATTEMPT:-1}" -lt 3 ] && request_rerun; then
      touch rerun.flag
      RETRY_NOTE="We requested a rerun. The request does not confirm completion."
    else
      # Reporting an infrastructure fault does not settle a new proof.
      if [[ $MODE == new && $FPATH =~ ^(proofs|reductions|statements)/ ]]; then touch proof-fault.flag; fi
      RETRY_NOTE="No automatic retry confirmed. If the result is unclear, ask a maintainer before resubmitting."
    fi
    comment "**FAULT** on our side for $HEAD_SHA. This attempt gave no verdict. Check the PR for a separate result for the same commit and file. $RETRY_NOTE [Run]($RUN_URL)" ;;
esac
