#!/usr/bin/env bash
# The merger: one long-running trusted job that gives every finished check-proof run its verdict (tools/verdict_one.sh)
# and runs the backlog pass (tools/backlog_pass.sh) when the API budget allows. One runner slot instead of one queued
# verdict job per proof. Never checks out or runs pull request code.
# GitHub's API budget for GITHUB_TOKEN is shared by every job of the repository, so polling is kept cheap: the runs
# in progress are listed every loop (1-2 calls) and a run that leaves that list is read once; a full scan of the last
# three hours runs every 10 minutes, in bounded time slices (GitHub returns at most 1,000 runs per query: a single query
# over hours silently dropped the oldest runs, whose proofs then waited for hours without a verdict).
# v3: a green check run means accepted and its title carries the PR number, so accepted runs need no artifact
# download; the loop also restarts itself on a new version of this script pushed to main (state kept in done/).
# v4: verdicts go oldest pull request first (the filing order decides who solves a problem first), slots fed without a barrier,
# loop so polling never pauses for long; runs listed in base/tools/requeue.tsv (lost by earlier versions) are given
# their verdict once; an accepted run whose merge was refused is retried even after a restart; credits that the site
# did not record are retried every 10 minutes.
# v5 (29 Nov): tools/merger_priority.txt lists PRs served first (merger_pick.sh is sourced at start: a change here restarts it).
# Needs: GH_TOKEN REPO [OMA_SITE]; base/ (a checkout of main) in the current directory.
set -uo pipefail
export MERGER_V2=1 MERGER_V3=1
# Requests above this tested ceiling cannot grant extra admissions.
MAX_TRIAL_SLOTS=56
# Every GitHub call has a time limit: one call that never answers must not stall all verdicts.
GH_BIN="$(type -P gh)"; export GH_BIN
ROOT="$PWD"; mkdir -p "$ROOT/done" "$ROOT/remerge"
WRITER_PID=""; WRITER_CREDIT_PID=""; WRITER_STOP_DEADLINE=""; LAST_WRITER_CREDIT=0
# API calls use the GitHub App's installation token when the App is set up (secrets OMA_APP_ID and
# OMA_APP_PRIVATE_KEY: its own budget, 15,000 calls an hour, apart from GITHUB_TOKEN's, which check-proof and the
# batch checker share), else GITHUB_TOKEN. Git pushes always use the checkout's GITHUB_TOKEN (a push made with an App
# token would start the push workflows on main). The token lasts an hour; app_token() mints a new one every 45 minutes.
export GH_TOKEN_BASE="$GH_TOKEN" OMA_TOKEN_FILE="$ROOT/.app_token"
gh() { local T=""; [ -s "$OMA_TOKEN_FILE" ] && T=$(cat "$OMA_TOKEN_FILE"); GH_TOKEN="${T:-$GH_TOKEN_BASE}" timeout 90 "$GH_BIN" "$@"; }
export -f gh
app_token() {  # mint an installation token for this repository from the App's key; on any failure, GITHUB_TOKEN
  [ -n "${OMA_APP_ID:-}" ] && [ -n "${OMA_APP_KEY:-}" ] || return 0
  [ -s "$OMA_TOKEN_FILE" ] && [ $(( $(date -u +%s) - $(stat -c %Y "$OMA_TOKEN_FILE") )) -lt 2700 ] && return 0
  local K NOW H P S J INST TOK; K=$(umask 077; mktemp); printf '%s\n' "$OMA_APP_KEY" > "$K"; NOW=$(date -u +%s)
  b64u() { openssl base64 -A | tr '+/' '-_' | tr -d '='; }
  H=$(printf '{"alg":"RS256","typ":"JWT"}' | b64u)
  P=$(printf '{"iat":%d,"exp":%d,"iss":"%s"}' $((NOW - 60)) $((NOW + 540)) "$OMA_APP_ID" | b64u)
  S=$(printf '%s.%s' "$H" "$P" | openssl dgst -sha256 -sign "$K" 2>/dev/null | b64u); rm -f "$K"
  J="$H.$P.$S"
  INST=$(curl -sS -m 30 -H "Authorization: Bearer $J" -H "Accept: application/vnd.github+json" "https://api.github.com/repos/$REPO/installation" | jq -r '.id // empty' 2>/dev/null)
  [ -n "$INST" ] && TOK=$(curl -sS -m 30 -X POST -H "Authorization: Bearer $J" -H "Accept: application/vnd.github+json" "https://api.github.com/app/installations/$INST/access_tokens" | jq -r '.token // empty' 2>/dev/null)
  if [ -n "${TOK:-}" ]; then
    echo "::add-mask::$TOK"; (umask 077; printf '%s' "$TOK" > "$OMA_TOKEN_FILE.tmp") && mv "$OMA_TOKEN_FILE.tmp" "$OMA_TOKEN_FILE"
    echo "merger: GitHub App token minted (installation $INST)"
  else
    echo "merger: GitHub App token not minted, using GITHUB_TOKEN"
    # an expired token must not stay in use: drop it once it is older than 55 minutes
    [ -s "$OMA_TOKEN_FILE" ] && [ $(( NOW - $(stat -c %Y "$OMA_TOKEN_FILE") )) -ge 3300 ] && rm -f "$OMA_TOKEN_FILE"
  fi
  return 0
}
app_token
# GitHub's job timeout includes standby. The shell keeps its PID across an exec
# reload, including a reload from a version that did not export the job start.
# 13 Dec: a start inherited from a version before MERGER_JOB_START_FROM may be the shell's age alone: take the
# checkout allowance off it once, as below.
if [[ -n ${MERGER_JOB_START:-} && -z ${MERGER_JOB_START_FROM:-} && $MERGER_JOB_START =~ ^[1-9][0-9]*$ ]]; then
  MERGER_JOB_START=$(( MERGER_JOB_START - ${MERGER_CHECKOUT_ALLOWANCE:-420} )); MERGER_JOB_START_FROM=inherited
  export MERGER_JOB_START MERGER_JOB_START_FROM
fi
if [ -z "${MERGER_JOB_START:-}" ]; then
  MERGER_JOB_START_FROM=shell
  MERGER_JOB_START=$(date -u +%s)
  STEP_AGE=$(ps -o etimes= -p "$$" 2>/dev/null | tr -d ' ')
  if [[ "$STEP_AGE" =~ ^[0-9]+$ ]]; then MERGER_JOB_START=$(( MERGER_JOB_START - STEP_AGE )); fi
  # The shell's age misses the job's steps before it (checkout: 164 s seen on 13 Dec): unless the lookup below reads
  # the job's own start, assume MERGER_CHECKOUT_ALLOWANCE (420 s) more, so the final drain and saves still fit.
  MERGER_JOB_START=$(( MERGER_JOB_START - ${MERGER_CHECKOUT_ALLOWANCE:-420} ))
  if [[ ${GITHUB_RUN_ID:-} =~ ^[0-9]+$ && ${GITHUB_RUN_ATTEMPT:-} =~ ^[0-9]+$ ]]; then
    # The run's creation time can precede runner assignment by hours. Use this
    # attempt's merge job, including checkout. One read for the life of the job.
    JOB_STARTED=$(gh api "repos/$REPO/actions/runs/$GITHUB_RUN_ID/attempts/$GITHUB_RUN_ATTEMPT/jobs" \
      --jq '[.jobs[] | select(.name == "merge") | .started_at] | if length == 1 then .[0] else empty end' 2>/dev/null) || JOB_STARTED=""
    if [ -n "$JOB_STARTED" ]; then
      JOB_EPOCH=$(date -u -d "$JOB_STARTED" +%s 2>/dev/null) || JOB_EPOCH=""
      # the job's real start (before the allowance above, which only covers a failed lookup)
      if [[ "$JOB_EPOCH" =~ ^[1-9][0-9]*$ ]] && (( JOB_EPOCH <= MERGER_JOB_START + ${MERGER_CHECKOUT_ALLOWANCE:-420} )); then MERGER_JOB_START=$JOB_EPOCH; MERGER_JOB_START_FROM=job; fi
    fi
  fi
  export MERGER_JOB_START MERGER_JOB_START_FROM
fi
export CREDIT_RETRY_FILE="$ROOT/credit_retry.txt"; touch "$CREDIT_RETRY_FILE"
# Credit ledger: credit.sh appends a line per merge (tools/ledger_entry.py), tools/ledger_post.sh sends them to the site.
export LEDGER_FILE="$ROOT/ledger.jsonl"; touch "$LEDGER_FILE"
SELF="$ROOT/base/tools/merger_loop.sh"
# The version this loop restarts in place on. Always its own script (the base's rule: SELF_SHA). C1e: also the code
# that reads the publisher control or publishes under it: writer_publish.py (the sole publisher, started by this loop),
# merger_spacing.sh (the control's shell reader, sourced by the slots this loop starts) and group_receipt.py (the
# receipt recovery this loop runs). A change to any of them drains the slots, stops the durable writer/publisher and
# execs the new version, so no process of this job keeps an older reader of the control (one that would read a wider
# "use" line as off). Round 2: those three are watched only while Phase B is live (merger_phaseb_live: the publisher
# control says shadow or use, or the lanes' switch says use); with it off the restart rule is exactly the base's (this
# script alone). A reader that changed while it was off restarts the loop as soon as it is on again (READERS_SHA is
# the readers this process started with).
MERGER_READER_FILES=(writer_publish.py merger_spacing.sh group_receipt.py)
if [[ ${OMA_PUBLISHER_MIRROR:-} == 1 ]]; then
  MERGER_READER_FILES+=(writer_mirror.py writer_handoff.py writer_finalize.py writer_paths.py writer_admission.py batch_lib.sh)
  # These exported settings also reach lane children. Cadence remains the
  # main control file merger-push-gap, read each turn by spacing_values().
  export OMA_PUBLISHER_MIRROR OMA_MIRROR_URL OMA_HEAD_INDEX_URL OMA_HEAD_INDEX_MAX_AGE
  export OMA_HEAD_INDEX_NON_DRAFT
  export OMA_MIRROR_TOKEN OMA_SITE_BLOB_TOKEN
  export OMA_SITE_BLOB_URL OMA_SITE_BLOB_WORKERS OMA_LANE_OBJECT_DIR OMA_LANE_OBJECT_URL
  export OMA_LANE_OBJECT_ENDPOINT OMA_LANE_OBJECT_BUCKET OMA_LANE_OBJECT_PREFIX
  export OMA_PUBLISHER_TURN_BYTES OMA_PUBLISHER_PREPARE_WORKERS OMA_PUBLISHER_FETCH_HEADS
  export OMA_MIRROR_FINAL_CREDIT
fi
merger_files_sha() {  # $@ file names under base/tools: one sha1 over them (a missing file counts as a change)
  local f
  for f in "$@"; do
    printf '%s ' "$f"; { sha1sum 2>/dev/null < "$ROOT/base/tools/$f" || echo absent; } | cut -d' ' -f1
  done | sha1sum | cut -d' ' -f1
}
merger_phaseb_live() {  # 0 while .github/merger-publisher says shadow or use, or .github/publisher-lanes says use
  # C1e round 3: each line is read by its reader's own rules (round 2 ignored the width: "use <future> 060" or
  # "use <future> junk" was live here and off to the publisher):
  #   merger-publisher use:    tools/merger_spacing.sh merger_publisher_use (= writer_publish.py publisher_line):
  #                            "use <expiry> [width]", width without a leading zero, nothing after it;
  #   merger-publisher shadow: tools/verdict_one.sh publisher_shadow_mode: "shadow <expiry>", nothing after it;
  #   publisher-lanes use:     tools/writer_publish.py lanes_switch_on (= batch_lib.sh publisher_lanes_on): the first
  #                            line's first two fields "use <1-12 digits>", later fields ignored.
  # Round 4: "use" counts only with tools/merge_by_git on main, as both of its real readers require (merger_publisher_use,
  # writer_publish.py publisher_control); "shadow" (publisher_shadow_mode) does not check it. The lanes' line is read by
  # lanes_switch_on's own Python lines (copied, not imported: writer_publish.py is a watched reader), so CRLF, NUL bytes,
  # Unicode line ends and spaces and invalid UTF-8 (off) read exactly as the publisher reads them; a shell copy cannot
  # (bash's read drops NUL bytes and splits on spaces and tabs only). Once every 120 s at most (the refresh).
  local f=$ROOT/base/.github/merger-publisher mode expiry width extra now=${EPOCHSECONDS:-$(date +%s)}
  if [[ -r $f ]]; then
    mode='' expiry='' width='' extra=''
    if [[ -f $ROOT/base/tools/merge_by_git ]] && { read -r mode expiry width extra < "$f" || [[ -n $mode ]]; } 2>/dev/null &&
       [[ $mode == use && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ && ( -z $width || $width =~ ^[1-9][0-9]*$ ) ]] &&
       (( now < expiry )); then
      return 0
    fi
    mode='' expiry='' extra=''
    if { read -r mode expiry extra < "$f"; } 2>/dev/null &&
       [[ $mode == shadow && $expiry =~ ^[1-9][0-9]{9}$ && -z $extra ]] && (( now < expiry )); then
      return 0
    fi
  fi
  f=$ROOT/base/.github/publisher-lanes
  [[ -r $f ]] && python3 -I -c '
import pathlib, re, sys, time
try:
    fields = (pathlib.Path(sys.argv[1]).read_text().splitlines() or [""])[0].split()
except (OSError, UnicodeDecodeError):
    sys.exit(1)
sys.exit(0 if (len(fields) >= 2 and fields[0] == "use" and re.fullmatch(r"[0-9]{1,12}", fields[1]) is not None
               and int(fields[1]) > time.time()) else 1)' "$f" 2>/dev/null
}
merger_version_changed() {  # 0 when this loop must restart in place on a new version
  [ "$(sha1sum "$SELF" | cut -d' ' -f1)" != "$SELF_SHA" ] && return 0
  merger_phaseb_live && [ "$(merger_files_sha "${MERGER_READER_FILES[@]}")" != "$READERS_SHA" ]
}
SELF_SHA=$(sha1sum "$SELF" | cut -d' ' -f1); READERS_SHA=$(merger_files_sha "${MERGER_READER_FILES[@]}")
# Hand-over without a gap: a job lasts at most 6 hours and a new one waits in GitHub's runner queue (behind hundreds of
# proof checks) before it starts, so the next merger is started early (every 20 minutes, no concurrency group) and
# waits on standby until the running merger ends. A job that finds a merger with more than 75 minutes left, or another
# standby, stops at once (a few seconds of a runner).
INITIAL_BACK=10800
if [ -z "${MERGER_RESUME:-}" ] && [ -n "${GITHUB_RUN_ID:-}" ]; then
  TOOK_OVER=0
  SB_FAIL=0
  while :; do
    # a standby can wait over an hour: renew the App token here too (it lasts 1 h; an expired one made every call
    # below fail and the standby loop spin silently on 28 Nov, 20:57-21:51, after its merger had ended)
    app_token
    if ! gh api "repos/$REPO/actions/workflows/backlog.yml/runs?status=in_progress&per_page=30" \
      --jq '.workflow_runs[] | [.id, (.run_started_at // .created_at)] | @tsv' > mergers.tsv 2>/dev/null; then
      SB_FAIL=$((SB_FAIL + 1)); echo "merger: standby check failed ($SB_FAIL in a row)"
      # after 5 failures in a row, drop the App token: the next try mints a new one or falls back to GITHUB_TOKEN
      [ "$SB_FAIL" -ge 5 ] && rm -f "$OMA_TOKEN_FILE"
      sleep 30; continue
    fi
    SB_FAIL=0
    MINE=$(awk -F'\t' -v me="$GITHUB_RUN_ID" '$1 == me {print $2}' mergers.tsv); MINE=${MINE:-$(date -u +%FT%TZ)}
    OLDEST=$(awk -F'\t' -v me="$GITHUB_RUN_ID" '$1 != me' mergers.tsv | sort -t$'\t' -k2 | head -n 1)
    [ -n "$OLDEST" ] || break                                   # no other merger: this one works
    TKO=$(cat base/tools/merger_takeover 2>/dev/null | tr -cd '0-9'); TKO=${TKO:-0}
    OSTART=$(printf '%s' "$OLDEST" | cut -f2)
    [[ "$OSTART" > "$MINE" ]] && break                          # the others started after this one: this one works
    LEFT=$(( $(date -u -d "$OSTART" +%s) + ${MERGER_SECONDS:-19500} + 300 - $(date -u +%s) ))
    OTHERS=$(awk -F'\t' -v me="$GITHUB_RUN_ID" -v o="$OSTART" -v m="$MINE" '$1 != me && $2 > o && $2 < m' mergers.tsv | wc -l)
    # a takeover asked on main (tools/merger_takeover, a unix time): a merger started before it stops at its next
    # pass, and a job started after it waits on standby for that instead of leaving
    [ "$(date -u -d "$OSTART" +%s)" -lt "$TKO" ] && [ "$(date -u -d "$MINE" +%s)" -ge "$TKO" ] && [ "$OTHERS" = 0 ] && LEFT=1
    if [ "$OTHERS" -gt 0 ] || [ "$LEFT" -gt 4500 ]; then
      echo "merger: another merger is running (${LEFT}s left, $OTHERS on standby): nothing to do"; exit 0
    fi
    echo "merger: standby, the running merger ends in about ${LEFT}s"; TOOK_OVER=1; sleep 60
  done
  # taking over from a merger that just ended: it handled everything but the last minutes
  [ "$TOOK_OVER" = 1 ] && INITIAL_BACK=2400
fi
if [ -n "${MERGER_RESUME:-}" ]; then
  # restarted by an older version of this loop after an update: same job, same deadline, same state
  START=$MERGER_START; END=$MERGER_END; BPID=${MERGER_BPID:-}; LAST_BACKLOG=${MERGER_LAST_BACKLOG:-0}; LAST_SCAN=0
  INITIAL_BACK=${MERGER_INITIAL_BACK:-10800}
  touch "$ROOT/watch.txt" "$ROOT/prev_inprog.tsv"
  echo "merger: resumed on version $SELF_SHA"
else
  : > "$ROOT/watch.txt"; : > "$ROOT/prev_inprog.tsv"
  # 5 h 25 min: the job limit (355 min) less 30 min (13 Dec, was 5 h 35 min): the last worker started before END (up
  # to 90 s of preparation, then timeout -k 30 1200) still ends, and the final checkpoint is still saved, before
  # GitHub stops the job (see final_drain at the end).
  START=$(date -u +%s); END=$(( START + ${MERGER_SECONDS:-19500} ))
  BPID=""; LAST_BACKLOG=0; LAST_SCAN=0
fi
# START stays the actual takeover time for the discovery window. Cap only the
# shutdown deadline, including one inherited from an older dispatcher.
JOB_END=$(( MERGER_JOB_START + ${MERGER_SECONDS:-19500} ))
if (( END > JOB_END )); then END=$JOB_END; fi
echo "merger: job deadline $(date -u -d "@$END" +%FT%TZ)"
touch "$ROOT/queue.tsv"
SLOTS=${SLOTS:-16}; declare -A SPID; LAST_REFRESH=0; LAST_OLD=0; OLDJOBS=1; LAST_CREDIT=0; REQ_SHA=""; CPID=""
# (merger_workers.sh is read here only: a running merger takes a change to it when this script changes too, 23 Dec)
source "$ROOT/base/tools/merger_workers.sh" || exit 1
source "$ROOT/base/tools/merger_handoff.sh" || exit 1
source "$ROOT/base/tools/merger_step_read.sh" || exit 1
source "$ROOT/base/tools/merger_order.sh" || exit 1
source "$ROOT/base/tools/merger_pick.sh" || exit 1
source "$ROOT/base/tools/merger_batch_dispatch.sh" || exit 1
source "$ROOT/base/tools/merger_backoff.sh" || exit 1
source "$ROOT/base/tools/merger_retry.sh" || exit 1
# The merger's own check on hz1 (repository variable MERGER_CHECK: off by default, shadow, hz1; tools/merger_hz1.sh).
# Off, or missing on an older main: nothing changes.
if [[ -r "$ROOT/base/tools/merger_hz1.sh" ]] && source "$ROOT/base/tools/merger_hz1.sh"; then merger_hz1_setup; fi
# Intake batch (switch .github/merger-intake): reviews read from one GraphQL query per 32 queued pull requests and the
# dispatcher's own main; a token bucket slows admissions on 429/gitmon. Missing on an older main: nothing changes.
if [[ -r "$ROOT/base/tools/merger_intake.sh" ]]; then source "$ROOT/base/tools/merger_intake.sh" || exit 1; fi
source "$ROOT/base/tools/flagged_hold.sh" || exit 1   # flagged statements: proofs held (verdict_one.sh)
source "$ROOT/base/tools/site_receipt.sh" || exit 1   # site submissions, step 3: yield to earlier site receipts
ORDER_DIR=""; ORDER_ROWS="$ROOT/review-rows"
ORDER_SEQ=0; ORDER_ADMIT_AFTER=0; LAST_ORDER_RETRY=0
prepare_merger_order || echo "merger: review journal unavailable, will retry before admitting work" >&2
declare -A SLOT_HEADS=() SLOT_TICKET=() SLOT_ROW=() SLOT_FAST=()
wait_slots() {
  local i
  for i in "${!SPID[@]}"; do
    [ -n "${SPID[$i]:-}" ] && wait "${SPID[$i]}" 2>/dev/null
    SPID[$i]=""
  done
  finish_slot_sync wait
}
# Restart in place: the slots drain for at most MERGER_RESTART_DRAIN seconds (20 minutes, never past the job's END).
# wait_slots has no limit: on 30 Nov a restart waited over 2 hours for its workers, with the pollers and the
# checkpoints stopped and nothing merged. The pollers (and their checkpoints) now keep running during the drain and
# stop just before the exec. A worker still running at the deadline is stopped with its process tree and the process
# groups in it (timeout makes its own): TERM, then KILL after MERGER_RESTART_KILL_GRACE seconds. The worker's own
# shell gets KILL at once: on TERM, bash runs its EXIT trap (finish_ordered_review) with status 0, which deletes the
# saved row of a review that never decided. Killed, the worker leaves its row (review-rows/<run>.<attempt>) and writes
# no verdict marker (done/pr.<n>.<head>); the new version's recovery sweep (merger_turn.py recover) drops the run's
# provisional done/ marker and queues the row again, and a checkpoint taken meanwhile saves it as queued.
writer_receipts_recent() {  # $1 now [$2 grace, 86400]: .github/merger-writer-receipts is "use <expiry>" with expiry > now - grace
  local control="$ROOT/base/.github/merger-writer-receipts" mode expiry extra
  [[ -r $control ]] && read -r mode expiry extra < "$control" && [[ $mode == use && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
    (( ${1:-$(date -u +%s)} < expiry + ${2:-86400} ))
}
review_vote_schedule() {  # "<every s> <max s>" for tools/review_vote.py from .github/merger-review-vote; every 0 = off
  local control="$ROOT/base/.github/merger-review-vote" mode every max extra
  if [[ -r $control ]] && read -r mode every max extra < <(sed 's/#.*//' "$control" | grep -m1 '[^[:space:]]'); then
    if [[ $mode == off && -z $every ]]; then echo "0 0"; return 0; fi
    if [[ $mode == every && -z $extra && $every =~ ^[1-9][0-9]{2,4}$ && $max =~ ^[1-9][0-9]{1,3}$ ]] &&
       (( 10#$every >= 600 && 10#$every <= 86400 && 10#$max >= 60 && 10#$max <= 1200 )); then
      echo "$(( 10#$every )) $(( 10#$max ))"; return 0
    fi
  fi
  echo "1800 1200"
}
restart_log() { echo "$*"; echo "$(date -u +%H:%M:%S) $*" >> "$ROOT/merger_out.txt"; }
final_drain() {  # $1 deadline (epoch): wait for every slot until then, then stop what is left, all together
  local deadline=$1 i n now pids=()
  while :; do
    n=0; now=$(date -u +%s)
    for i in "${!SPID[@]}"; do
      [[ -n ${SPID[$i]:-} ]] || continue
      if kill -0 "${SPID[$i]}" 2>/dev/null; then n=$(( n + 1 )); else wait "${SPID[$i]}" 2>/dev/null || :; SPID[$i]=""; fi
    done
    finish_slot_sync; n=$(( n + ${#SYNC_PIDS[@]} ))
    (( n > 0 && now < deadline )) || break
    sleep 2
  done
  (( n > 0 )) || return 0
  for i in "${!SPID[@]}"; do
    [[ -n ${SPID[$i]:-} ]] || continue
    restart_log "final drain: stopped slot $i at the deadline, its row stays queued for the next run"; pids+=("${SPID[$i]}")
  done
  for i in "${!SYNC_PIDS[@]}"; do pids+=("${SYNC_PIDS[$i]}"); done
  MERGER_RESTART_KILL_GRACE=${MERGER_FINAL_KILL_GRACE:-10} restart_kill "${pids[@]}"
  # reap them (a killed child stays a zombie, which kill -0 still finds, until waited for); one that even KILL cannot end
  # yet (uninterruptible I/O) is left to the job's end
  local t st
  for (( t = 0; t < 25; t++ )); do
    n=0
    for i in "${!SPID[@]}"; do
      [[ -n ${SPID[$i]:-} ]] || continue
      st=$(ps -o stat= -p "${SPID[$i]}" 2>/dev/null) || st=""
      if [[ -z $st || $st == Z* ]]; then wait "${SPID[$i]}" 2>/dev/null || :; SPID[$i]=""; else n=$(( n + 1 )); fi
    done
    (( n > 0 )) || break
    sleep 0.2
  done
  (( n == 0 )) || restart_log "final drain: $n stopped slot process(es) still present, not waited for"
  return 0
}
restart_procs() {  # $@ root pids: "pid pgid" for each live root and each of its descendants
  ps -e -o pid=,ppid=,pgid= 2>/dev/null | awk -v roots="$*" '
    BEGIN { n = split(roots, r, " "); for (i = 1; i <= n; i++) keep[r[i]] = 1 }
    { pid[NR] = $1; parent[NR] = $2; group[NR] = $3 }
    END {
      do { added = 0
        for (i = 1; i <= NR; i++) if (!(pid[i] in keep) && (parent[i] in keep)) { keep[pid[i]] = 1; added = 1 }
      } while (added)
      for (i = 1; i <= NR; i++) if (pid[i] in keep) print pid[i], group[i]
    }'
}
restart_kill() {  # Optionally give the root processes TERM before KILL too.
  local own p g t alive term_roots=0 grace=${MERGER_RESTART_KILL_GRACE:-15}
  local -A procs=() groups=()
  if [[ ${1:-} == --term-roots ]]; then term_roots=1; shift; fi
  own=$(ps -o pgid= -p "$$" 2>/dev/null | tr -d ' ')
  while read -r p g; do
    procs[$p]=1; [[ -n $own && $g =~ ^[1-9][0-9]*$ && $g != 1 && $g != "$own" ]] && groups[$g]=1
  done < <(restart_procs "$@")
  if (( term_roots )); then
    for p in "$@"; do procs[$p]=1; done
  else
    for p in "$@"; do unset "procs[$p]"; done
    kill -KILL "$@" 2>/dev/null || :
  fi
  (( ${#procs[@]} == 0 )) || kill -TERM "${!procs[@]}" 2>/dev/null || :
  for g in "${!groups[@]}"; do kill -TERM -- "-$g" 2>/dev/null || :; done
  for (( t = 0; t < grace * 5; t++ )); do
    alive=0
    for p in "${!procs[@]}"; do kill -0 "$p" 2>/dev/null && { alive=1; break; }; done
    (( alive )) || for g in "${!groups[@]}"; do kill -0 -- "-$g" 2>/dev/null && { alive=1; break; }; done
    (( alive )) || break
    sleep 0.2
  done
  # what is left, with any child started since the TERM
  if (( ${#procs[@]} )); then
    while read -r p g; do
      procs[$p]=1; [[ -n $own && $g =~ ^[1-9][0-9]*$ && $g != 1 && $g != "$own" ]] && groups[$g]=1
    done < <(restart_procs "${!procs[@]}")
    kill -KILL "${!procs[@]}" 2>/dev/null || :
  fi
  for g in "${!groups[@]}"; do kill -KILL -- "-$g" 2>/dev/null || :; done
  (( term_roots )) || return 0
  # The successor must not overlap an old transport. Reparented children
  # can still appear in a captured process group. Zombies cannot publish.
  for (( t = 0; t < 10; t++ )); do
    if ps -e -o pid=,pgid=,stat= | awk -v pids="${!procs[*]}" -v groups="${!groups[*]}" '
      BEGIN {
        n = split(pids, p, " "); for (i = 1; i <= n; i++) pid[p[i]] = 1
        n = split(groups, g, " "); for (i = 1; i <= n; i++) group[g[i]] = 1
      }
      $3 !~ /^Z/ && ($1 in pid || $2 in group) { live = 1 }
      END { exit live }
    '; then return 0; fi
    sleep 0.2
  done
  return 1
}
# C1e round 2: the backlog pass is started by slow_poll, a background subshell, so its pid ($!) never reached the main
# loop: the restart's kill never ran, and the new version's slow_poll (BPID empty) could start a second pass that
# deleted the first one's checkout ($ROOT/backlog). slow_poll now records the pass in BACKLOG_PID_FILE as
# "<pid> <start token>" (backlog_pass_record); the restart, backlog_due and the shutdown read it (backlog_pass_pid),
# believing a pid only while a live, non-zombie process with that pid has the same start token (PID reuse guard).
# backlog_due also refuses while any process runs $ROOT/backlog's backlog_pass.sh: a pass left by a version without the
# record (the first rollout of this change: the old loop's restart cannot stop its own pass) keeps its checkout.
BACKLOG_PID_FILE="$ROOT/backlog.pid"
proc_start_token() {  # $1 pid: the process's start time (clock ticks since boot, /proc/<pid>/stat field 22); fails for
  local stat state     # a dead or zombie process
  if [[ -r /proc/$1/stat ]]; then
    stat=$(cat "/proc/$1/stat" 2>/dev/null) || return 1
    stat=${stat##*) }; read -r state _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ stat _ <<< "$stat"
    [[ $state != Z && $stat =~ ^[0-9]+$ ]] || return 1
    echo "$stat"; return 0
  fi
  [[ -d /proc/self ]] && return 1    # /proc present: the pid is gone
  state=$(ps -o stat= -p "$1" 2>/dev/null) && [[ -n $state && $state != Z* ]] || return 1
  stat=$(ps -o lstart= -p "$1" 2>/dev/null | tr -s ' ' '_') && [[ -n $stat ]] && echo "$stat"
}
backlog_pass_record() {  # $1 pid of a backlog pass just started
  local token
  token=$(proc_start_token "$1") || { rm -f "$BACKLOG_PID_FILE"; return 1; }
  printf '%s %s\n' "$1" "$token" > "$BACKLOG_PID_FILE.new" && mv -f "$BACKLOG_PID_FILE.new" "$BACKLOG_PID_FILE"
}
backlog_pass_pid() {  # prints the pid of the recorded backlog pass while it runs; fails when none runs
  local pid token now
  read -r pid token _ 2>/dev/null < "$BACKLOG_PID_FILE" || return 1
  [[ $pid =~ ^[1-9][0-9]*$ && -n $token ]] || return 1
  now=$(proc_start_token "$pid") && [[ $now == "$token" ]] || return 1
  echo "$pid"
}
# C1e: the graceful stop. A kill between the pass's API merge and its credit.sh loses that credit (the pull request is
# closed, so no later pass looks at it, verdict.yml skips bot merges, and credit.sh's retry trap is not set yet).
# backlog_pass_request_stop creates BACKLOG_STOP_FILE: tools/backlog_pass.sh checks it before each pull request and
# before each merge, and ends there; a merge already started runs on through its comment, label and credit.sh.
# backlog_pass_stop waits for the pass to end, at most BACKLOG_STOP_WAIT seconds from the request, and kills it only then.
# The wait is one pull request's worst case from the check before its merge (each gh call is the loop's exported gh:
# timeout 90; OMA_WRITER_SPACING adds flock -w 2 before a merge try, and its transport kill is never longer than gh's):
#   gh pr ready                                                        90
#   5 merge tries of 2 + 90 s, sleeps 3+6+9+12+15                     505
#   gh pr comment, gh pr edit                                          180
#   credit.sh (default mode): 3 x (gh 90 + sleep 4), the merge commit
#     (gh 90), 4 git calls of timeout 20, ledger_entry.py timeout 40,
#     the OIDC curl -m 30, the site's curl -m 15                       537
#   total 1312 s; with the local jq/git/python steps, 1320 s (BACKLOG_STOP_WAIT, at most 1350 s:
#   MERGER_FINAL_DRAIN_AFTER_END, the job's drain margin past END).
# At the shutdown the request comes at END (after stop_pollers) and the wait ends at END + 1350 + 60 at the latest (the
# saves keep their time), so the whole worst case fits. A kill can then land between a merge and its credit only when
# one pull request takes longer than its own worst case above, or by the pass's own `timeout 3000` or a lost job: the
# same exposure as the base, whose pass ran under the same `timeout 3000`. Accepted (C1e round 6: the credit records of
# rounds 3-5 each opened a new way for a credit to wait indefinitely; the inbox and credit_retries.py are the base's).
# While the file exists no new pass starts (backlog_due); a new loop (start or restart in place) removes a stale one.
# A pass from a version without the file is killed at once.
BACKLOG_STOP_FILE="$ROOT/backlog.stop"
BACKLOG_STOP_ASKED=""
rm -f "$BACKLOG_STOP_FILE"
backlog_pass_request_stop() {  # ask a running pass to end after its current pull request. Round 7: the file is
  # created even when no pass runs, so none starts during the restart's drain (the pollers run on: backlog_due).
  [[ -e $BACKLOG_STOP_FILE && $BACKLOG_STOP_ASKED =~ ^[0-9]+$ ]] || BACKLOG_STOP_ASKED=$(date -u +%s)
  : > "$BACKLOG_STOP_FILE"
}
backlog_pass_stop() {  # $1 why [$2 an epoch the wait never passes (5 s at least)]: stop the recorded backlog pass (and
  local pid wait=${BACKLOG_STOP_WAIT:-1320} now limit   # every process under it); keep the record if it lives on
  [[ $wait =~ ^[0-9]{1,4}$ ]] && (( 10#$wait <= 1350 )) || wait=1320
  if ! pid=$(backlog_pass_pid); then rm -f "$BACKLOG_PID_FILE" "$BACKLOG_STOP_FILE"; BACKLOG_STOP_ASKED=""; return 0; fi
  if grep -q BACKLOG_STOP_FILE "$ROOT/backlog/base/tools/backlog_pass.sh" 2>/dev/null; then
    backlog_pass_request_stop
    now=$(date -u +%s); limit=$(( ${BACKLOG_STOP_ASKED:-$now} + 10#$wait ))
    if [[ ${2:-} =~ ^[0-9]+$ ]]; then (( $2 >= limit )) || limit=$2; (( limit >= now + 5 )) || limit=$(( now + 5 )); fi
    restart_log "$1: asking the backlog pass ($pid) to stop after its current pull request (at most $(( limit > now ? limit - now : 0 )) s more)"
    while backlog_pass_pid > /dev/null && (( $(date -u +%s) < limit )); do sleep 0.5; done
  fi
  if pid=$(backlog_pass_pid); then
    restart_log "$1: stopping the backlog pass ($pid)"
    restart_kill "$pid"
    if backlog_pass_pid > /dev/null; then restart_log "$1: the backlog pass ($pid) is still running"; return 1; fi
  else
    restart_log "$1: the backlog pass ended"
  fi
  rm -f "$BACKLOG_PID_FILE" "$BACKLOG_STOP_FILE"; BACKLOG_STOP_ASKED=""
}
restart_drain() {  # $1 (optional): an absolute deadline in place of now + MERGER_RESTART_DRAIN capped at END (the job's last drain)
  local i n=0 r=0 c=0 now deadline pr row title pids=() t
  for i in "${!SPID[@]}"; do [[ -n ${SPID[$i]:-} ]] && kill -0 "${SPID[$i]}" 2>/dev/null && r=$(( r + 1 )); done
  for i in "${!SYNC_PIDS[@]}"; do kill -0 "${SYNC_PIDS[$i]}" 2>/dev/null && c=$(( c + 1 )); done
  n=$(( r + c )); now=$(date -u +%s)
  if [[ ${1:-} =~ ^[1-9][0-9]{9}$ ]]; then deadline=$1
  else deadline=$(( now + ${MERGER_RESTART_DRAIN:-1200} )); (( deadline <= END )) || deadline=$END; fi
  restart_log "restart: draining $n slots ($r reviews, $c checkout copies), at most $(( deadline > now ? deadline - now : 0 )) s"
  while :; do
    n=0
    for i in "${!SPID[@]}"; do
      [[ -n ${SPID[$i]:-} ]] || continue
      if kill -0 "${SPID[$i]}" 2>/dev/null; then n=$(( n + 1 )); else wait "${SPID[$i]}" 2>/dev/null || :; SPID[$i]=""; fi
    done
    finish_slot_sync; n=$(( n + ${#SYNC_PIDS[@]} ))
    (( n > 0 && $(date -u +%s) < deadline )) || break
    sleep 2
  done
  (( n > 0 )) || return 0
  for i in "${!SPID[@]}"; do
    [[ -n ${SPID[$i]:-} ]] || continue
    pr=$(head -c 12 "$ROOT/work_$i/artifact/pr.txt" 2>/dev/null | tr -cd '0-9') || pr=""
    if [[ -z $pr && -n ${SLOT_ROW[$i]:-} ]] && IFS= read -r row < "$ORDER_ROWS/${SLOT_ROW[$i]}" 2>/dev/null; then
      IFS=$'\t' read -r _ _ _ _ _ _ title _ <<< "$row"; [[ $title =~ \#([0-9]+)$ ]] && pr=${BASH_REMATCH[1]}
    fi
    restart_log "restart: killed slot $i (#${pr:-?}) run ${SLOT_ROW[$i]:-?}, its row kept for the new version"
    echo "$(date -u +%H:%M:%S) #${pr:-?} run ${SLOT_ROW[$i]:-?}: worker in slot $i killed by the restart, row kept for retry" >> "$ROOT/vlog.txt"
    pids+=("${SPID[$i]}")
  done
  for i in "${!SYNC_PIDS[@]}"; do restart_log "restart: killed slot $i (checkout copy)"; pids+=("${SYNC_PIDS[$i]}"); done
  restart_kill "${pids[@]}"
  # Reap what has died. A process that even KILL cannot end yet (uninterruptible I/O) is left to the new version.
  for (( t = 0; t < 50; t++ )); do
    n=0
    for i in "${!SPID[@]}"; do
      [[ -n ${SPID[$i]:-} ]] || continue
      if kill -0 "${SPID[$i]}" 2>/dev/null; then n=$(( n + 1 )); else wait "${SPID[$i]}" 2>/dev/null || :; SPID[$i]=""; fi
    done
    finish_slot_sync; n=$(( n + ${#SYNC_PIDS[@]} ))
    (( n > 0 )) || break
    sleep 0.2
  done
  (( n == 0 )) || restart_log "restart: $n killed slot process(es) still present, not waited for"
  return 0
}
iso() { date -u -d "@$1" +%Y-%m-%dT%H:%M:%SZ; }
nap() { local S=$1 L=$(( END - $(date -u +%s) )); [ "$S" -gt "$L" ] && S=$L; [ "$S" -gt 0 ] && sleep "$S"; return 0; }
writer_requested() {
  local control="$ROOT/base/.github/merger-dedicated-writer" mode slots expiry width extra
  [[ -r $control ]] && read -r mode slots expiry width extra < "$control" && [[ $mode == use ]] || return 1
  [[ $expiry == pr-* ]] || return 0  # Existing absolute controls are validated by the publisher.
  [[ $expiry =~ ^pr-([1-9][0-9]*)$ && -z $extra ]] || return 1
  local pr=${expiry#pr-} cache="$ROOT/writer-$expiry.until" until
  if [[ ! -s $cache ]]; then
    # Every runner derives the same end from the merge into main, including after a lost checkpoint.
    until=$(GH_TOKEN="$GH_TOKEN_BASE" timeout -k 2 10 "$GH_BIN" api "repos/$REPO/pulls/$pr" --jq \
      'select(.merged == true and .base.ref == "main") | (.merged_at | fromdateiso8601) + 3600') || return 1
    [[ $until =~ ^[1-9][0-9]{9}$ ]] || return 1
    printf '%s\n' "$until" > "$cache.new" && mv "$cache.new" "$cache" || return 1
    echo "merger: one-hour writer trial for PR #$pr ends at Unix time $until"
  fi
  read -r until < "$cache" && [[ $until =~ ^[1-9][0-9]{9}$ ]] && (( $(date +%s) < until ))
}
# PB3: .github/merger-publisher "use <expiry> [width]" on the dispatcher's main (tools/merger_spacing.sh
# merger_publisher_use). The durable store is then required, and tools/writer_publish.py runs as the sole publisher.
publisher_requested() {
  [[ -r "$ROOT/base/tools/merger_spacing.sh" ]] || return 1
  GITHUB_WORKSPACE="$ROOT" bash -c 'cd "$GITHUB_WORKSPACE" && source base/tools/merger_spacing.sh && merger_publisher_use' _
}
# A worker that failed on its own account counts towards its row's retry back-off (tools/merger_turn.py recover):
# "<count> <epoch>" in review-rows/.fails/<row>. Waiting for the filing order or an older writer, and a group push
# deferred for everyone, are not the row's failures and do not count.
note_review_failure() {  # $1 row key, $2 worker log
  local rows=${ORDER_ROWS:-$ROOT/review-rows} f n=0 at
  [[ -e $rows/$1 ]] || return 0
  if grep -qE ' orderstop=|waiting for an older checked writer|durable group publication not confirmed|writer cooldown|publisher offer deferred|publisher owns main' "$2" 2>/dev/null; then
    return 0
  fi
  # a REST file list decided nothing (verdict_one.sh): the row waits MERGER_REST_WAIT, batch rows too (merger_turn.py)
  if grep -q 'file list read through the REST API' "$2" 2>/dev/null; then
    mkdir -p "$rows/.restwait" && : > "$rows/.restwait/$1" || :
  fi
  f=$rows/.fails/$1
  read -r n at 2>/dev/null < "$f" || n=0
  [[ $n =~ ^[0-9]{1,6}$ ]] || n=0
  mkdir -p "$rows/.fails" && printf '%s %s\n' "$((n + 1))" "$(date -u +%s)" > "$f.tmp" && mv -f "$f.tmp" "$f" || :
}

configure_durable_writer() {
  local owner delay=2
  # A failed lookup says nothing about prior ownership. Retry within the
  # runner deadline rather than handing main to an unreconciled writer.
  until owner=$(timeout -k 3 20 git -C "$ROOT/base" ls-remote --refs --heads origin refs/heads/merger-writer-owner); do
    if (( $(date -u +%s) + delay >= END )); then
      echo 'merger: cannot determine previous writer ownership before the deadline' >&2
      return 1
    fi
    echo "merger: writer ownership lookup failed; retrying in ${delay}s" >&2
    sleep "$delay"
    if (( delay < 16 )); then delay=$(( delay * 2 )); fi
  done
  if [[ -n $owner && -z ${OMA_WRITER_PG_URL:-} ]]; then
    echo 'merger: durable writer recovery requires the configured store' >&2
    return 1
  fi
  # An in-place restart can inherit the flag from a retired publisher.
  export OMA_DEDICATED_WRITER_STORE=0
  if [[ -n ${OMA_WRITER_PG_URL:-} && ( -n $owner || ${WRITER_REQUESTED:-0} == 1 ) ]]; then
    export OMA_DEDICATED_WRITER_STORE=1
  fi
}

# The start's restore of the dedicated writer's reviews (tools/writer_admission.py restore: three store reads, then the
# journal files). A refusal (exit 3: the store and the saved files really disagree, or a configuration or usage error
# no retry can fix) is final. Any other failure (a store, network or file error) is retried with backoff for at most
# MERGER_RESTORE_RETRY (300) s and never past 10 minutes before END: one database blip no longer ends a restart in
# place. The restore is idempotent, so a retry after a partial run is safe.
# Round 3: the budget is checked before each attempt, and each attempt runs under timeout with what is left of it, so
# a hung or slow restore cannot pass the cap and the caller still saves the state. A timeout (124, or 137 after the
# kill) is a transient failure: retried while budget remains, final when none does. No budget, no attempt.
# Round 4: the 5 s KILL grace (timeout -k 5) is inside the budget too, so a child that ignores TERM is still killed by
# stop: an attempt starts only with more than 5 s left and is given 5 s less; a retry is not slept for when no attempt
# could follow it (the same >= as configure_durable_writer's deadline check).
restore_durable_writer() {
  local rc=0 delay=5 now stop left
  now=$(date -u +%s); stop=$(( now + ${MERGER_RESTORE_RETRY:-300} ))
  (( stop <= END - 600 )) || stop=$(( END - 600 ))
  while :; do
    left=$(( stop - $(date -u +%s) ))
    if (( left <= 5 )); then
      echo 'merger: durable writer restore: no time left before the deadline, giving up' >&2
      return 1
    fi
    left=$(( left - 5 ))
    rc=0; timeout -k 5 "$left" python3 -I "$ROOT/base/tools/writer_admission.py" restore "$ROOT" ${MERGER_RESUME:+--resume} || rc=$?
    (( rc )) || return 0
    if (( rc == 3 )); then echo 'merger: durable writer restore refused' >&2; return 1; fi
    if (( rc == 124 || rc == 137 )); then echo "merger: durable writer restore timed out after ${left}s" >&2; fi
    if (( $(date -u +%s) + delay + 5 >= stop )); then
      echo "merger: durable writer restore still failing (exit $rc), giving up" >&2
      return 1
    fi
    echo "merger: durable writer restore failed (exit $rc); retrying in ${delay}s" >&2
    sleep "$delay"
    delay=$(( delay * 2 > 60 ? 60 : delay * 2 ))
  done
}

# The merger's state (the queue, what was given, refused merges to retry, credits to resend) is pushed every 5 minutes
# to the branch merger-state, as one commit that replaces the previous one, and read back by the next merger: a
# hand-over used to drop the whole queue (2,805 items on 28 November). Git, not the API: no budget. Never main.
state_save() {
  local CHECKPOINT_LOCK=(-w 30) SHARED_LOCK=(-w 15)
  if [[ -n ${OMA_RETRY_DEADLINE:-} && -f "$ROOT/base/.github/merger-retry" ]]; then
    # The retry tick cannot wait for workers. A busy lock fails this save,
    # leaving its intent uncheckpointed and preventing a POST this tick.
    CHECKPOINT_LOCK=(-n); SHARED_LOCK=(-n)
  fi
  local D="$ROOT/state_out" G="git -C $ROOT/base" T C F INTAKE_OFF; rm -rf "$D" && mkdir -p "$D" || return 1
  # An unreadable queue or receipt directory must leave the previous checkpoint in place.
  : > "$D/writer-turns.tsv" || return 1
  : > "$D/credit-intents.tsv" || return 1
  cp "$ROOT/queue.tsv" "$D/queue.tsv" || return 1
  # A finishing worker must still have its row here if the receipt listing
  # below saw only its provisional run marker. Release the lock before Git I/O.
  (
    flock -x "${CHECKPOINT_LOCK[@]}" 9 && ls "$ROOT/done" > "$D/done.list" || exit 1
    # An unresolved hold may have left the live queue before its archive arrived.
    # Carry the exact recovery target before matching saved writer turns to queued rows.
    if [[ -s "$ROOT/restored-queue.tsv" && -s "$ROOT/base/.github/merger-batch-recovery" ]]; then
      python3 -I "$ROOT/base/tools/batch_handover.py" "$D" --repo "$REPO" --carry-from "$ROOT" || exit 1
    fi
    if [[ -d "$ROOT/writer-turns" || -d "$ORDER_ROWS/.credit" ]] || compgen -G "$ORDER_ROWS/[!.]*" >/dev/null; then
      python3 -I "$ROOT/base/tools/merger_turn.py" checkpoint "$ORDER_ROWS" "$D" || exit 1
    fi
  ) 9>> "$ROOT/review-checkpoint.lock" || return 1
  # Workers record publication before marking a review done. Snapshot in
  # reverse order so a completed review cannot lose its confirmation.
  (
    flock -s "${SHARED_LOCK[@]}" 9 || exit 1
    python3 -IS -c '
import re, sys, time
now = int(time.time())
record = re.compile(rb"[1-9][0-9]{9}\t[0-9a-f]{40}\t(?:statements|reductions)/[^/\t\r\n]+\.lean\n")
for line in sys.stdin.buffer:
    if record.fullmatch(line) and now - 604800 < int(line[:10]) <= now:
        sys.stdout.buffer.write(line)' < "$ROOT/publications.tsv" > "$D/publications.tsv"
  ) 9>> "$ROOT/publications.tsv" || return 1
  (cd "$ROOT/remerge" || exit 1
   shopt -s nullglob
   for F in *; do
     [ -f "$F" ] || continue
     N=$(cat "$F") || { [[ ! -e $F ]] && continue; exit 1; }
     printf '%s\t%s\n' "$F" "$N" || exit 1
   done; exit 0) > "$D/remerge.tsv" || return 1
  if [[ -e "$ROOT/rejected.txt" ]]; then cp "$ROOT/rejected.txt" "$D/rejected.txt" || return 1
  else : > "$D/rejected.txt" || return 1; fi
  # Snapshot the receipt cursor and credits under the same lock used by
  # recovery. A torn pair can lose a credit or replay a confirmed one.
  (
    flock -s "${SHARED_LOCK[@]}" 9 || exit 1
    if [[ -s "$ROOT/writer-receipt.cursor" ]]; then
      cp "$ROOT/writer-receipt.cursor" "$D/writer-receipt.cursor" || exit 1
    else
      : > "$D/writer-receipt.cursor" || exit 1
    fi
    # credit_tries.txt: failed tries so far, so the next runner keeps rotating through the whole list
    # (tools/credit_retries.py TRIES). Best effort: it only orders retries, the list above is what must be whole.
    python3 -I "$ROOT/base/tools/credit_retries.py" snapshot "$D/credit_tries.txt" > "$D/credit_retry.txt"
  ) 9>> "$ROOT/writer-receipt.lock" || return 1
  [[ -e "$D/credit_tries.txt" ]] || : > "$D/credit_tries.txt" || return 1
  # The one-shot credit backfill (tools/credit_backfill.py replaces its state file atomically: a copy is whole).
  if [[ -e "$ROOT/credit_backfill.state" ]]; then cp "$ROOT/credit_backfill.state" "$D/credit_backfill.state" || return 1
  else : > "$D/credit_backfill.state" || return 1; fi
  # Flagged-statement holds (flaghold/<pr>.<head>: the id; .ctx: what the hold depended on, tools/flagged_hold.sh):
  # "<pr>.<head>\t<id>\t<ctx line or empty>". Optional: an unreadable directory loses only skips, never a verdict.
  (cd "$ROOT/flaghold" 2>/dev/null || exit 0
   shopt -s nullglob
   for F in [1-9]*; do
     [[ $F =~ ^[1-9][0-9]{0,8}\.[0-9a-f]{40}$ && -f $F ]] || continue
     N=$(head -c 200 "$F" 2>/dev/null | tr -cd "A-Za-z0-9_.'-") && [[ -n $N ]] || continue
     X=""; [[ -f $F.ctx ]] && { IFS= read -r X < "$F.ctx" || X=""; }
     printf '%s\t%s\t%s\n' "$F" "$N" "$X"
   done; exit 0) > "$D/flaghold.tsv" || : > "$D/flaghold.tsv" || return 1
  date -u +%s > "$D/saved" || return 1
  tail -n 400 "$ROOT/vlog.txt" > "$D/vlog.txt" 2>/dev/null || : > "$D/vlog.txt"
  { tail -n 12 "$ROOT/disk-diag.txt" 2>/dev/null || :; tail -n 40 "$ROOT/merger_out.txt" 2>/dev/null; } > "$D/status.txt"
  if [[ -f "$ROOT/writer-decisions.log" ]]; then
    tail -n 2048 "$ROOT/writer-decisions.log" > "$D/writer-decisions.log" || return 1
  else : > "$D/writer-decisions.log" || return 1; fi
  # The last scan records which earlier review held each checked PR.
  if [[ -f "$ROOT/writer-selection.json" ]]; then
    cp "$ROOT/writer-selection.json" "$D/writer-selection.json" || return 1
  else : > "$D/writer-selection.json" || return 1; fi
  # Both vote passes can resume after a runner change. Older checkpoints may have neither cache.
  local VOTE_STATE=()
  for F in review_vote_state.json proposal_vote_state.json; do
    if [[ -s "$ROOT/$F" ]] && cp "$ROOT/$F" "$D/$F"; then VOTE_STATE+=("$F"); fi
  done
  # Intake (tools/merger_intake.sh): heads whose reviews gave up their record; the file exists only when there are any
  # (so with the switch off the checkpoint is the same as without it).
  INTAKE_OFF=()
  if declare -F intake_off_save >/dev/null; then intake_off_save "$D" || :; fi
  [[ ! -s "$D/intake-off.tsv" ]] || INTAKE_OFF=(intake-off.tsv)
  local FINAL_CURSOR=()
  if [[ ${OMA_PUBLISHER_MIRROR:-0} == 1 && -s "$ROOT/publisher-finalized.cursor" ]]; then
    cp "$ROOT/publisher-finalized.cursor" "$D/publisher-finalized.cursor" || return 1
    FINAL_CURSOR=(publisher-finalized.cursor)
  fi
  local RETRY_STATE=()
  if [[ -f "$ROOT/base/.github/merger-retry" ]]; then
    OMA_RETRY_ROOT="$ROOT" python3 -I "$ROOT/base/tools/merger_retry.py" snapshot "$D" || return 1
    RETRY_STATE=(merger-retry.jsonl merger-retry-quarantine.jsonl)
  fi
  T=$(for F in queue.tsv publications.tsv done.list remerge.tsv rejected.txt credit_retry.txt credit_tries.txt credit_backfill.state writer-receipt.cursor writer-turns.tsv credit-intents.tsv flaghold.tsv saved vlog.txt status.txt writer-decisions.log writer-selection.json "${INTAKE_OFF[@]}" "${VOTE_STATE[@]}" "${FINAL_CURSOR[@]}" "${RETRY_STATE[@]}"; do
        printf '100644 blob %s\t%s\n' "$($G hash-object -w "$D/$F")" "$F"; done | $G mktree) || return 1
  C=$($G -c user.name=oma-merger -c user.email=oma-merger@users.noreply.github.com commit-tree "$T" -m "merger state") || return 1
  # Round 8: a failed push is a failed save (it returned 0, so no caller's "could not save" line ever fired). The
  # checkpoint clock still moves on, so slow_poll retries after 120 s, as before, not every 10 s.
  local PUSH=(timeout 60 $G push -q --force origin "$C:refs/heads/merger-state")
  if [[ -n ${OMA_RETRY_DEADLINE:-} && -f "$ROOT/base/.github/merger-retry" ]]; then
    PUSH=(env "OMA_RETRY_ROOT=$ROOT" python3 -I "$ROOT/base/tools/merger_retry.py" checkpoint-push "$C")
  fi
  if "${PUSH[@]}" 2>/dev/null; then
    echo "merger: state saved ($(wc -l < "$D/queue.tsv") queued)"; LAST_STATE=$(date -u +%s)
  else
    LAST_STATE=$(date -u +%s)
    restart_log "merger: could not save the state (push to merger-state failed)" >&2
    return 1
  fi
}
state_load() {  # a new merger (not a restart in place): what the previous one left, if it is less than 12 hours old
  local G="git -C $ROOT/base" S
  local rc ref files F D N delay=5
  while ! timeout 60 $G fetch -q --depth 1 origin refs/heads/merger-state; do
    # ls-remote exits 2 only when the server answered and the branch is absent.
    # A network failure must not allow a cold runner to publish an empty queue.
    rc=0; timeout 30 $G ls-remote --exit-code --refs --heads origin refs/heads/merger-state >/dev/null || rc=$?
    if (( rc == 2 )); then echo "merger: no saved state"; return 0; fi
    (( $(date -u +%s) + delay < END )) || return 1
    echo "merger: cannot fetch checkpoint, retrying in ${delay}s" >&2
    sleep "$delay"; (( delay >= 30 )) || delay=$(( delay * 2 > 30 ? 30 : delay * 2 ))
  done
  ref=$($G rev-parse --verify 'FETCH_HEAD^{commit}') && S=$($G show "$ref:saved") || return 1
  [[ $S =~ ^[1-9][0-9]{0,9}$ ]] || return 1
  # Retry budgets/uncertain requests never expire with the general 12-hour queue.
  if [[ -f "$ROOT/base/.github/merger-retry" ]]; then
    local retry_tmp retry_quarantine
    retry_tmp=$(mktemp "$ROOT/retry-load.XXXXXXXX") || return 1
    retry_quarantine=$(mktemp "$ROOT/retry-quarantine.XXXXXXXX") || return 1
    if $G cat-file -e "$ref:merger-retry-quarantine.jsonl" 2>/dev/null; then
      $G show "$ref:merger-retry-quarantine.jsonl" > "$retry_quarantine" || return 1
    fi
    if $G cat-file -e "$ref:merger-retry.jsonl" 2>/dev/null; then
      $G show "$ref:merger-retry.jsonl" > "$retry_tmp" || return 1
      OMA_RETRY_ROOT="$ROOT" python3 -I "$ROOT/base/tools/merger_retry.py" restore "$retry_tmp" "$retry_quarantine" || return 1
    fi
    rm -f "$retry_tmp" "$retry_quarantine"
  fi
  [ $(( $(date -u +%s) - S )) -lt 43200 ] || { echo "merger: saved state too old, ignored"; return 0; }
  D=$(mktemp -d "$ROOT/state-load.XXXXXXXX") || return 1
  files=$($G ls-tree --name-only "$ref") || return 1
  for F in queue.tsv publications.tsv done.list remerge.tsv rejected.txt credit_retry.txt credit_tries.txt credit_backfill.state writer-receipt.cursor writer-turns.tsv credit-intents.tsv writer-decisions.log flaghold.tsv; do
    if grep -Fqx "$F" <<< "$files"; then $G show "$ref:$F" > "$D/$F" || return 1
    elif [[ $F == queue.tsv || $F == done.list ]]; then return 1
    else : > "$D/$F" || return 1; fi   # older checkpoints predate some of the retry files
  done
  if [[ -s "$D/writer-turns.tsv" ]]; then
    python3 -I "$ROOT/base/tools/merger_turn.py" restore-writer "$D/writer-turns.tsv" "$ROOT/writer-turns" || return 1
  fi
  if [[ -s "$D/credit-intents.tsv" ]]; then
    python3 -I "$ROOT/base/tools/merger_turn.py" restore-credit "$D/credit-intents.tsv" "$ORDER_ROWS/.credit" || return 1
  fi
  mv "$D/publications.tsv" "$ROOT/publications.tsv" || return 1
  cat "$D/queue.tsv" >> "$ROOT/queue.tsv" || return 1
  (cd "$ROOT/done" && awk '/^[A-Za-z0-9._-]+$/' "$D/done.list" | xargs -r touch --) || return 1
  while IFS=$'\t' read -r F N; do
    if [[ "$F" =~ ^[0-9]+$ && "$N" =~ ^[0-9]+$ ]]; then echo "$N" > "$ROOT/remerge/$F" || return 1; fi
  done < "$D/remerge.tsv"
  cat "$D/rejected.txt" >> "$ROOT/rejected.txt" && cat "$D/credit_retry.txt" >> "$CREDIT_RETRY_FILE" || return 1
  # flagged-statement holds and their contexts (state_save); a record that does not match its key is left out
  local FK FP FHD FID X XV XP XH XI XO XC XF XT XE
  while IFS=$'\t' read -r FK FID X; do
    [[ $FK =~ ^([1-9][0-9]{0,8})\.([0-9a-f]{40})$ ]] || continue
    FP=${BASH_REMATCH[1]}; FHD=${BASH_REMATCH[2]}
    [[ $FID =~ ^[A-Za-z0-9_.\'-]+$ ]] || continue
    mkdir -p "$ROOT/flaghold" && printf '%s\n' "$FID" > "$ROOT/flaghold/$FK" || return 1
    read -r XV XP XH XI XO XC XF XT XE <<< "$X"
    if [[ $XV == v1 && $XP == "$FP" && $XH == "$FHD" && $XI == "$FID" && $XO =~ ^[0-9a-f]{40,64}$ &&
          $XC =~ ^([0-9a-f]{40,64}|-)$ && $XF =~ ^([0-9a-f]{40,64}|-)$ && $XT =~ ^[1-9][0-9]{9}$ && -z $XE ]]; then
      printf '%s\n' "$X" > "$ROOT/flaghold/$FK.ctx" || return 1
    fi
  done < "$D/flaghold.tsv"
  if [[ -s "$D/writer-decisions.log" ]]; then
    mv "$D/writer-decisions.log" "$ROOT/writer-decisions.log" || return 1
  fi
  # intake markers of heads whose reviews gave up their record (state_save; absent from most checkpoints)
  if grep -Fqx intake-off.tsv <<< "$files" && declare -F intake_off_load >/dev/null; then
    $G show "$ref:intake-off.tsv" > "$D/intake-off.tsv" && intake_off_load "$D/intake-off.tsv" ||
      echo "merger: intake markers not restored" >&2
  fi
  for F in review_vote_state.json proposal_vote_state.json; do
    grep -Fqx "$F" <<< "$files" || continue
    $G show "$ref:$F" > "$D/$F" && mv "$D/$F" "$ROOT/$F" || echo "merger: $F not restored" >&2
  done
  if [[ -s "$D/writer-receipt.cursor" ]]; then
    mv "$D/writer-receipt.cursor" "$ROOT/writer-receipt.cursor" || return 1
  fi
  if [[ ${OMA_PUBLISHER_MIRROR:-0} == 1 ]] && grep -Fqx publisher-finalized.cursor <<< "$files"; then
    $G show "$ref:publisher-finalized.cursor" > "$D/publisher-finalized.cursor" || return 1
    mv "$D/publisher-finalized.cursor" "$ROOT/publisher-finalized.cursor" || return 1
  fi
  mv "$D/credit_backfill.state" "$ROOT/credit_backfill.state" || return 1   # empty when the checkpoint has none
  # Failed tries of the previous runners (empty from a checkpoint that predates it: lowest numbers first, as before).
  mv "$D/credit_tries.txt" "$ROOT/credit_tries.txt" || return 1
  # Preserve this immutable list of targets for optional, run-scoped batch recovery.
  mv "$D/queue.tsv" "$ROOT/restored-queue.tsv" || echo "merger: historical batch lookup unavailable" >&2
  rm -rf "$D"
  echo "merger: resumed the saved state of $(iso "$S"): $(wc -l < "$ROOT/queue.tsv") queued, $(ls "$ROOT/done" | wc -l) given"
}
LAST_STATE=0
JQ_RUN='[.id, .head_sha, .run_attempt, .html_url, .updated_at, (.conclusion // ""), (.display_title // "")] | @tsv'
remaining() { gh api rate_limit --jq '"\(.resources.core.remaining) \(.resources.core.reset)"' 2>/dev/null || echo "999 0"; }
# Where the review disk goes (11-12 Dec: free space fell 200-300 MB/min for hours on a runner, then recovered at slot
# refreshes): every MERGER_DISK_DIAG_SECONDS (600; 0: off), in the background (one at a time, 240 s at most, idle IO),
# one line in disk-diag.txt (the last 12 lead status.txt on merger-state): the base repository, all slot repositories
# together (hard links once), their pack files by inode (older shared generations vs private fetched packs) and loose
# objects, the work directories, the largest other entries.
disk_diag() {
  local now last=0 every=${MERGER_DISK_DIAG_SECONDS:-600}
  [[ $every =~ ^[0-9]{1,5}$ ]] && (( 10#$every > 0 )) || return 0
  now=$(date -u +%s); { read -r last < "$ROOT/disk-diag.at"; } 2>/dev/null || last=0
  [[ $last =~ ^[0-9]+$ ]] || last=0
  (( now - last >= 10#$every )) || return 0
  echo "$now" > "$ROOT/disk-diag.at" || return 0
  # (one at a time, 240 s at most in all, idle IO priority; a part that fails says "?", a killed sample says so)
  ( flock -n 9 || exit 0
    { timeout -k 5 240 ionice -t -c 3 nice -n 19 bash -c '
      R=$1; shopt -s nullglob
      # an empty glob must not turn into "du ." or "find ." over the whole workspace (fresh runner: no slots yet)
      sm() { if (( $# )); then du -smc "$@" 2>/dev/null | awk "\$2==\"total\"{t=\$1} END{print (t==\"\"?\"?\":t)}"; else echo 0; fi; }
      b=$(du -sm "$R/base/.git" 2>/dev/null | cut -f1); b=${b:-?}
      sd=("$R"/base_*/.git); wd=("$R"/work_*)
      s=$(sm "${sd[@]}"); w=$(sm "${wd[@]}")
      # slot pack files by device:inode, allocated bytes: shared with the base now, older generations (links > 1), private (1 link)
      bp=("$R"/base/.git/objects/pack/*.pack); sp=("$R"/base_*/.git/objects/pack/*.pack)
      pk=$( { if (( ${#bp[@]} )); then stat -c "b %d:%i" "${bp[@]}"; fi
              if (( ${#sp[@]} )); then stat -c "s %d:%i %h %b %B" "${sp[@]}"; fi; } 2>/dev/null |
           awk "\$1==\"b\"{base[\$2]=1; nb++; next} !(\$2 in seen){seen[\$2]=1; if(\$2 in base) next; m=\$4*\$5; if(\$3>1){o+=m; on++} else {p+=m; pn++}}
                END{printf \"base %d, old %d=%dMB private %d=%dMB\", nb, on, o/1048576, pn, p/1048576}")
      # loose objects only (two-hex fanout dirs), allocated KiB
      lf=("$R"/base_*/.git/objects/[0-9a-f][0-9a-f])
      lo=$( if (( ${#lf[@]} )); then find "${lf[@]}" -maxdepth 1 -type f -printf "%k\n" 2>/dev/null; fi |
           awk "{n++; t+=\$1} END{printf \"%d=%dMB\", n, t/1024}")
      top=$(for d in "$R"/*; do case ${d##*/} in base_*|work_*|done) ;; *) printf "%s\0" "$d" ;; esac; done |
            xargs -0 -r du -sm 2>/dev/null | sort -n | tail -n 3 | awk "{printf \"%s=%s \", \$2, \$1}")
      echo "$(date -u +%H:%M:%S) disk use: free $(df -m --output=avail "$R" | tail -n1 | tr -d " ")MB; base/.git ${b}MB; slots .git ${s}MB (packs $pk; loose $lo); work ${w}MB; largest other: $top"
    ' _ "$ROOT" || { rc=$?; echo "$(date -u +%H:%M:%S) disk use: sample failed or timed out (rc $rc)"; }; } >> "$ROOT/disk-diag.txt" 2>/dev/null ) 9> "$ROOT/disk-diag.lock" </dev/null >/dev/null 2>&1 &
}
budget() {  # never let the repository run dry: other jobs (checks, deploys) need the API too; GraphQL is checked too
  local rem reset grem greset limit glimit gused; read -r rem reset grem greset limit glimit gused < <(gh api rate_limit --jq '"\(.resources.core.remaining) \(.resources.core.reset) \(.resources.graphql.remaining) \(.resources.graphql.reset) \(.resources.core.limit) \(.resources.graphql.limit) \(.resources.graphql.used)"' 2>/dev/null || echo "999 0 999 0 0")
  local NOWB TARGET_SLOTS CAP=$SLOTS disk_ok=0 free
  NOWB=$(date -u +%s); review_worker_target "$NOWB"
  if declare -F disk_diag >/dev/null; then disk_diag; fi
  if [[ -r "$ROOT/base/.github/merger-step-reads" ]]; then
    step_read_budget "$NOWB" "${grem:-}" "${glimit:-}" "${greset:-}" "${gused:-}"
  fi
  echo "$(date -u +%H:%M:%S) budget ($([ -s "$OMA_TOKEN_FILE" ] && echo "App token" || echo GITHUB_TOKEN), limit ${limit:-0}): core $rem, graphql $grem, queue $(wc -l < "$ROOT/queue.tsv"), busy $(cat "$ROOT/busy" 2>/dev/null || echo ?)/$TARGET_SLOTS" >> "$ROOT/merger_out.txt"
  if (( TARGET_SLOTS > SLOTS )); then
    free=$(review_disk_free) || free=""
    # Fetched objects accumulate even in already allocated slots. Leave room
    # for a checkout refresh and the 3 GiB reserve before issuing extra work.
    if [[ $free =~ ^[0-9]+$ ]] && (( free >= $(review_copy_need "$TARGET_SLOTS") + 3072 )); then disk_ok=1; fi
    echo "$(date -u +%H:%M:%S) review disk: ${free:-unknown} MB free, checkout budget $MAXS" >> "$ROOT/merger_out.txt"
  fi
  echo "budget: core $rem, graphql $grem, queue $(wc -l < "$ROOT/queue.tsv"), busy slots $(cat "$ROOT/busy" 2>/dev/null || echo ?)/$TARGET_SLOTS, verdicts in 10 min $(awk -v t=$(( $(date -u +%s) - 600 )) '$1 >= t' "$ROOT/verdicts.log" 2>/dev/null | wc -l)"
  # the wait never runs past the end of this job, and the queue is saved first (the next merger resumes it)
  if [ "${rem:-999}" -lt 300 ]; then echo "API budget low ($rem left), waiting for the reset"; touch "$ROOT/budget_low"; nap $(( reset - $(date -u +%s) + 5 )); fi
  if [ "${grem:-999}" -lt 60 ]; then echo "GraphQL budget low ($grem left), waiting for the reset"; touch "$ROOT/budget_low"; nap $(( greset - $(date -u +%s) + 5 )); fi
  rm -f "$ROOT/budget_low"
  # Spread the budget over the hour: from the burn since the last look, the slots the dispatcher may use until the
  # reset (all of them while the budget lasts at the current pace; fewer, down to 2, when it would run out first).
  local WINDOW_KEY="" policy="$ROOT/base/.github/merger-budget-windows" mode="" until="" extra="" generation="" idle_graphql=0
  if (( TARGET_SLOTS > SLOTS )) && [[ -r "$policy" ]] &&
      read -r mode until extra < "$policy" && [[ ( $mode == use || $mode == warm || $mode == idle ) && -z $extra && $until =~ ^[1-9][0-9]{9}$ ]] &&
      (( NOWB < until )); then
    # Never use an older credential's readings or keep a grant across an API error.
    if [[ -s "$OMA_TOKEN_FILE" ]]; then generation=$(stat -c %i "$OMA_TOKEN_FILE" 2>/dev/null) || generation=""; fi
    if [[ $mode == idle ]] &&
        { ! [[ $glimit =~ ^[1-9][0-9]*$ && $gused =~ ^(0|[1-9][0-9]*)$ && $grem =~ ^(0|[1-9][0-9]*)$ ]] ||
          (( grem + gused != glimit )); }; then generation=""; fi
    if [[ -n $generation && ${limit:-} =~ ^[1-9][0-9]*$ ]] &&
        (( reset > NOWB && greset > NOWB && rem <= limit )); then
      WINDOW_KEY="$generation.$limit.$reset.$greset"
      # GitHub reports roughly now + 1 hour on each read of an unused
      # GraphQL bucket. The REST reset still identifies the spending window.
      if [[ $mode == idle && $gused == 0 && $glimit == "$grem" && $glimit =~ ^[1-9][0-9]*$ ]] &&
          (( grem >= 60 && greset - NOWB >= 3585 && greset - NOWB <= 3615 )); then
        WINDOW_KEY="$generation.$limit.$reset.idle.$glimit"
        idle_graphql=1
      fi
      restore_budget_window
    else
      WINDOW_TIME=(); WINDOW_REM=(); WINDOW_BURN=(); WINDOW_CAP=()
      PREV_REM=""; unset BURN_AVG
    fi
  elif [[ -n ${LAST_WINDOW_KEY:-} ]]; then
    WINDOW_TIME=(); WINDOW_REM=(); WINDOW_BURN=(); WINDOW_CAP=()
    PREV_REM=""; unset BURN_AVG
  fi
  if [ -n "${PREV_REM:-}" ] && [ "$NOWB" -gt "${PREV_T:-0}" ] && [ "${reset:-0}" = "${PREV_RESET:-}" ] && [ "${rem:-0}" -le "$PREV_REM" ] && [ "${reset:-0}" -gt "$NOWB" ]; then
    local comparable=1 BURN=$(( (PREV_REM - rem) * 60 / (NOWB - PREV_T) )) MINS=$(( (reset - NOWB) / 60 + 1 ))
    local raw_burn=$BURN
    [ "$BURN" -gt 3000 ] && { BURN=0; comparable=0; }   # not one bucket's burn (two buckets answered in turn): ignored
    BURN_AVG=$(( (${BURN_AVG:-$BURN} * 2 + BURN) / 3 )); BURN=$BURN_AVG
    # Scale from observed capacity. On a missing or incomparable budget sample
    # the default cap above applies, even when a larger trial is requested.
    local measured=$SLOTS
    if (( comparable && disk_ok && TARGET_SLOTS > SLOTS && rem > 500 && grem >= 60 && greset > NOWB )); then
      # Pollers spend requests even while checkouts warm. Charging all that
      # traffic to the first few workers can keep the queue at two workers.
      # Use ordinary budget pacing until a sample shows baseline occupancy.
      local occupied="" warm_key="$generation.$TRIAL_END.$until"
      # Slots that stopped only to refresh their copy (a tools/ change, or their age) still count: after each
      # tools/ push the pool fell from ~46 to ~7 busy slots, the cap dropped to SLOTS, and slots above it could not
      # even start their refresh, so the pool took 10-12 minutes to recover (30 Nov). See resyncing_slots.
      if [[ -s "$ROOT/busy" ]] && read -r occupied < "$ROOT/busy" && [[ "$occupied" =~ ^[0-9]+$ ]]; then
        occupied=$(( occupied + $(resync_occupancy "$ROOT/resyncing" "$NOWB") ))
      fi
      if [[ "$occupied" =~ ^[1-9][0-9]*$ ]]; then
        if (( occupied >= SLOTS )); then
          measured=$(( occupied < TARGET_SLOTS ? occupied : TARGET_SLOTS ))
          CAP=$TARGET_SLOTS
          if [[ ( $mode == warm || $mode == idle ) && -n $WINDOW_KEY ]]; then
            WARM_POOL=$warm_key; WARM_SEEN=$NOWB
          fi
        elif [[ ( $mode == warm || $mode == idle ) && -n $WINDOW_KEY && ${WARM_POOL:-} == "$warm_key" ]] &&
            (( NOWB - WARM_SEEN <= 120 && 4 * occupied >= 3 * SLOTS && raw_burn > 0 )); then
          # A completed group frees several workers together. Only extend from
          # their lower actual occupancy if both burn rates fund the full target.
          local high_burn=$(( raw_burn > BURN ? raw_burn : BURN ))
          if (( occupied * (rem - 500) >= TARGET_SLOTS * high_burn * MINS )); then
            measured=$occupied; CAP=$TARGET_SLOTS
          fi
        fi
      fi
    fi
    # A nonadjacent pair may authorize more work only on a measured decrement.
    # Use the higher of its immediate and smoothed rates for this grant.
    if [[ -n $WINDOW_KEY && ( $WINDOW_KEY != "${LAST_WINDOW_KEY:-}" || $idle_graphql == 1 ) ]]; then
      (( raw_burn > 0 )) || CAP=$SLOTS
      (( raw_burn <= BURN )) || BURN=$raw_burn
    fi
    local ceiling=$CAP
    [ "$BURN" -gt 0 ] && CAP=$(( measured * (rem - 500) / (BURN * MINS) ))
    [ "$CAP" -gt "$ceiling" ] && CAP=$ceiling; [ "$CAP" -lt 2 ] && CAP=2
    echo "$(date -u +%H:%M:%S) budget pace: $BURN calls/min, $MINS min to reset, slots allowed $CAP" >> "$ROOT/merger_out.txt"
  fi
  if [[ -n "$WINDOW_KEY" ]]; then record_budget_window; fi
  LAST_WINDOW_KEY=$WINDOW_KEY
  if (( CAP > SLOTS )); then
    printf '%s\n' "$(( NOWB + 45 ))" > "$ROOT/extra_slots_until.new" && mv "$ROOT/extra_slots_until.new" "$ROOT/extra_slots_until"
  else
    rm -f "$ROOT/extra_slots_until"
  fi
  printf '%s\n' "$CAP" > "$ROOT/slots_cap.new" && mv "$ROOT/slots_cap.new" "$ROOT/slots_cap"; PREV_REM=$rem; PREV_T=$NOWB; PREV_RESET=$reset
}
# 16 Dec: .github/merger-api-refs 'on': exact live refs (main, a pull request's head) are read through one GraphQL query
# first (tools/verify_writer_head.py --api-refs) and through Git only when the API does not confirm them. GitHub refused
# or timed out most Git reads while the API budget was 97% unused. Absent or 'off': Git only, as before.
api_refs_on() {  # $1 the runner workspace
  local ctl=""
  { read -r ctl < "$1/base/.github/merger-api-refs"; } 2>/dev/null || return 1
  [[ ${ctl,,} == on ]]
}
# Workers append "<epoch> F|S" to $ROOT/git-reads.tsv for each PR head / merge ref Git read (verdict_one.sh); kept short
trim_git_reads() {
  local f="$ROOT/git-reads.tsv"
  [[ -f $f ]] && (( $(wc -l < "$f") > 4000 )) || return 0
  tail -n 1000 "$f" > "$f.tmp" && mv -f "$f.tmp" "$f" || rm -f "$f.tmp"
}
refresh() {  # main moved on (merges): pull it; each verdict slot's copy is synced when the slot next starts (sync_slot)
  # --try: give up at once (return 3) while base.lock is held, so the dispatcher does not wait behind a slot copy or the
  # backlog copy (11 Dec: 12 dispatcher freezes of 28-202 s in 30 min, no review admitted meanwhile).
  # Returns 0 once main is fetched and checked out, 1 when the lock wait timed out, 2 when the fetch or reset failed.
  # read_at: taken before the lock wait and the fetch, so the stamp below is never newer than the main it names
  local rc=0 wait=${MERGER_REFRESH_LOCK_WAIT:-300} read_at
  read_at=$(date -u +%s)
  [[ -z ${MAIN_PREFETCHED:-} ]] || read_at=$MAIN_PREFETCHED_AT   # (main_prefetch: that main was read then)
  [[ $wait =~ ^[0-9]{1,4}$ ]] && wait=$(( 10#$wait )) || wait=300
  ( if [[ ${1:-} == --try ]]; then flock -n 7 || exit 3; else flock -w "$wait" 7 || exit 1; fi
    # Bounded: a hung fetch held base.lock (and the dispatcher) for minutes. TERM first: git removes its own lock files
    # on TERM; KILL only if it is still there 30 s later. A lock file this fetch would need that is older than 10
    # minutes is stale (the writers that can hold these files outside this lock are bounded well under that:
    # receipt recovery's fetch <= 48 s, the state push 60 s; the rest run under this lock), so a killed fetch cannot wedge every later one ("shallow.lock exists") and every slot copy.
    frc=0
    # Even a no-op shallow fetch can hold the dispatcher for 90 s. Ask
    # GitHub for the exact ref first. Only the currently checked-out commit
    # can skip the fetch. Never read a previous fetch's FETCH_HEAD on a hit.
    target=FETCH_HEAD
    if current=$(git -C "$ROOT/base" rev-parse --verify HEAD) && [[ $current =~ ^[0-9a-f]{40}$ ]] &&
        live=$(cd "$ROOT" && { { api_refs_on "$ROOT" && python3 -I base/tools/verify_writer_head.py --api-refs refs/heads/main 2>/dev/null; } ||
                               python3 -I base/tools/verify_writer_head.py --group refs/heads/main 2>/dev/null; }) &&
        [[ $live == "$current"$'\t'refs/heads/main ]]; then
      target=$current
      echo "$(date -u +%H:%M:%S) refresh: unchanged main confirmed by GitHub" >> "$ROOT/merger_out.txt"
    elif [[ -n ${MAIN_PREFETCHED:-} ]]; then
      timeout -k 10 60 git -C "$ROOT/base" fetch -q --no-tags --depth 1 "file://$MAIN_PREFETCHED" refs/heads/main || frc=$?
    else
      timeout -k 30 "${MERGER_REFRESH_FETCH_TIMEOUT:-90}" git -C "$ROOT/base" fetch -q --no-tags --depth 1 --negotiation-tip=HEAD origin refs/heads/main || frc=$?
    fi
    if (( frc == 0 )); then
      git -C "$ROOT/base" reset -q --hard "$target" || { frc=2; rm -f "$ROOT/base_refreshed_at"; }   # half-reset tree: no lint use
      # 16 Dec: slots keep the main they were copied with. The gc below dropped it from base, so a review's local lint
      # copy (verdict_one.sh local_lint_main, file://base) had no common commit and sent all of main (16 s, ~1 GB)
      # past its 6 s bound (lintmiss_localfail, 61 of 138 reviews 08:44-09:08Z). Keep each main read in the last
      # MERGER_RECENT_MAIN_KEEP (2700) seconds as a ref <epoch>-<sha12> (also when main did not move) so the copy stays a 0.3 s delta.
      # One ref per distinct main, written in one transaction: the new stamp, and older refs to the same commit dropped.
      if (( frc == 0 )) && kept=$(git -C "$ROOT/base" rev-parse --verify HEAD 2>/dev/null); then
        kept_at=$(date -u +%s)
        { printf 'update refs/oma/recent-main/%s-%s %s\n' "$kept_at" "${kept:0:12}" "$kept"
          git -C "$ROOT/base" for-each-ref --points-at "$kept" --format='delete %(refname)' refs/oma/recent-main/ 2>/dev/null |
            { grep -vx "delete refs/oma/recent-main/$kept_at-${kept:0:12}" || :; }   # none to drop: not a failure (pipefail)
        } | git -C "$ROOT/base" update-ref --stdin 2>/dev/null ||
          echo "$(date -u +%H:%M:%S) refresh: could not keep main ${kept:0:12} as a recent-main ref (retried next refresh)" >> "$ROOT/merger_out.txt"
      fi
    else
      echo "$(date -u +%H:%M:%S) refresh: fetch of main failed (exit $frc), base kept at $(git -C "$ROOT/base" rev-parse --short HEAD 2>/dev/null)" >> "$ROOT/merger_out.txt"
    fi
    if (( frc != 0 )); then
      for stale in shallow.lock packed-refs.lock index.lock refs/remotes/origin/main.lock; do
        if [[ -n $(find "$ROOT/base/.git/$stale" -maxdepth 0 -type f -mmin +10 2>/dev/null) ]]; then
          rm -f -- "$ROOT/base/.git/$stale" &&
            echo "$(date -u +%H:%M:%S) refresh: removed a stale $stale (older than 10 min)" >> "$ROOT/merger_out.txt"
        fi
      done
    fi
    git -C "$ROOT/base" clean -fdq
    # 29 Nov: two mergers died of a full disk after 4-5 h. Shallow fetches every pass pile up packs and reflog entries,
    # and every slot rsyncs this .git, so prune it every 20 minutes (under base.lock: no slot copy runs meanwhile;
    # packs hard-linked into slots by seed_review_packs keep their own link).
    if [ $(( $(date -u +%s) - $(cat "$ROOT/base_gc_at" 2>/dev/null || echo 0) )) -ge 1200 ]; then
      cutoff=$(( $(date -u +%s) - ${MERGER_RECENT_MAIN_KEEP:-2700} ))
      # the 3 newest always stay: after a refresh outage longer than the window, slots still hold the last mains
      git -C "$ROOT/base" for-each-ref --sort=-refname --format='%(refname)' refs/oma/recent-main/ 2>/dev/null |
        tail -n +4 | while read -r ref; do
          stamp=${ref##*/}; (( ${stamp%%-*} >= cutoff )) 2>/dev/null || git -C "$ROOT/base" update-ref -d "$ref" 2>/dev/null || :
        done
      git -C "$ROOT/base" reflog expire --expire=now --all 2>/dev/null
      timeout 120 git -C "$ROOT/base" gc -q --prune=now 2>/dev/null || true
      date -u +%s > "$ROOT/base_gc_at"
      echo "$(date -u +%H:%M:%S) base gc: $(du -sm "$ROOT/base/.git" | cut -f1) MB, $(df -Pm "$ROOT" | awk 'NR==2{print $4}') MB free" >> "$ROOT/merger_out.txt"
    fi
    (( frc == 0 )) || exit 2
  ) 7> "$ROOT/base.lock" || rc=$?
  (( rc != 3 )) || return 3
  BASE_REV=$(git -C "$ROOT/base" rev-parse HEAD 2>/dev/null || date +%s%N)
  # when main was last read, for the reviews' lint (verdict_one.sh recent_runner_main); a failed read keeps the old stamp
  if (( rc == 0 )) && [[ $BASE_REV =~ ^[0-9a-f]{40}$ ]]; then
    printf '%s %s\n' "$read_at" "$BASE_REV" > "$ROOT/base_refreshed_at.tmp" && mv -f "$ROOT/base_refreshed_at.tmp" "$ROOT/base_refreshed_at"
  fi
  TOOLS_REV=$(review_tools_rev "$ROOT/base" || git -C "$ROOT/base" rev-parse HEAD:tools 2>/dev/null || echo "$BASE_REV")
  use_reviewed_checkout_revision
  load_held_batch_rows
  load_manual_pr_holds
  WRITER_REQUESTED=0
  if [[ -n ${OMA_WRITER_PG_URL:-} ]] && { writer_requested || publisher_requested; }; then WRITER_REQUESTED=1; fi
  return "$rc"
}
# The dispatcher's refresh: skipped (retried in 5 s) while base.lock is busy, and new slot copies wait meanwhile (from
# the third skip) so the lock frees soon; it waits for the lock as before only once main has not been read for
# MERGER_REFRESH_FORCE seconds (default 600). A failed refresh (lock wait or fetch) is retried with backoff
# (30 s doubling to 300 s) and does not count as a read of main. LAST_REFRESH is stamped when a refresh succeeds.
REFRESH_RETRY_AT=0 REFRESH_SKIPPED=0 REFRESH_FAILS=0 REFRESH_YIELD=0
# Main is read in the background, into a repository of its own that borrows base's objects, then copied into base under
# base.lock in under a second. 21 Dec: while GitHub throttled this repository, reads of main took 78 s to over 200 s;
# refresh() cut each one at 90 s, holding the dispatcher and base.lock meanwhile, so main stayed unread for 10 minutes and
# more, no review could use a local main, and each fetched main itself. Here a read has MERGER_MAIN_PREFETCH_SECONDS
# (600) and holds nothing. The stamp (base_refreshed_at) is when the read began. The job's first try is refresh()'s own.
# Off: env MERGER_MAIN_PREFETCH=0 or .github/merger-main-prefetch 'off'.
MAIN_PREFETCH_PID="" MAIN_PREFETCH_DIR="" MAIN_PREFETCH_AT=0 MAIN_PREFETCHED="" MAIN_PREFETCHED_AT=0
main_prefetch_on() {
  local mode=""
  [[ ${MERGER_MAIN_PREFETCH:-1} == 1 ]] || return 1
  read -r mode 2>/dev/null < "$ROOT/base/.github/merger-main-prefetch" || :
  [[ ${mode,,} != off* ]]
}
# The live main without asking GitHub for it: a group's leader has just read or pushed it, so its slot has every object.
# What changed since base's main is packed from the slots into $1 (diff-tree names it all: base has the rest). Git ids
# are the check: the commit is the one GitHub's API names as live, and base's own fetch from $1 verifies every object. Not
# in a slot, or not whole there: 1, and GitHub is asked. 22 Dec 13:27-14:00Z: every background read of main was refused,
# base stood still for over 30 minutes while a new main landed from a slot every 4.
main_from_slots() {  # $1 the new repository, $2 base's main, $3 the live main
  local dir=$1 have=$2 sha=$3 tree slots
  [[ $sha =~ ^[0-9a-f]{40}$ && $ROOT != *:* ]] || return 1
  slots=$(compgen -G "$ROOT/base_*/.git/objects" | paste -sd:) && [[ -n $slots ]] || return 1
  ( set -o pipefail
    export GIT_ALTERNATE_OBJECT_DIRECTORIES=$slots GIT_NO_LAZY_FETCH=1 GIT_DIR=$dir
    timeout 20 git cat-file -e "$sha^{commit}" && tree=$(git rev-parse --verify "$sha^{tree}") &&
      timeout 60 git diff-tree -r -t --no-renames --raw "$have^{tree}" "$tree" > "$dir/changed" &&
      { printf '%s\n' "$sha" "$tree"; awk '$2 != "160000" && $4 !~ /^0+$/ { print $4 }' "$dir/changed"; } | sort -u |
        timeout 60 git pack-objects -q "$dir/objects/pack/pack" ) > /dev/null 2>&1 || return 1
  printf '%s\n' "$sha" >> "$dir/shallow" && git --git-dir="$dir" update-ref refs/heads/main "$sha" && : > "$dir/from-slot"
}
# The live main through REST, in the same place (tools/api_objects.py), while GitHub refuses Git's read of it and the
# switch of the group leaders' own reads is on (tools/thin_heads.sh rest_on).
main_from_rest() {  # $1 the new repository, $2 base's main, $3 the live main
  local mode="" d
  local -a slots=()
  [[ $3 =~ ^[0-9a-f]{40}$ && ! -e $ROOT/budget_low ]] && { read -r mode < "$ROOT/base/.github/merger-rest-objects"; } 2>/dev/null &&
    [[ ${mode,,} == on || ${mode,,} == query ]] || return 1
  for d in "$ROOT"/base_*/.git; do [[ ! -d $d/objects || -e $d/objects/info/alternates ]] || slots+=("$d"); done
  ( cd "$1" && timeout -k 2 65 python3 -I "$ROOT/base/tools/api_objects.py" main "$1" "$2" "$3" 60 "$ROOT/base/.git" "${slots[@]}" ) &&
    printf '%s\n' "$3" >> "$1/shallow" && git --git-dir="$1" update-ref refs/heads/main "$3" && : > "$1/from-rest"
}
main_prefetch_fetch() {  # $1 an empty directory, $2 the live main when GitHub's API named it; runs in the background
  local dir=$1 head objects config url shallow limit=${MERGER_MAIN_PREFETCH_SECONDS:-600} t end
  [[ $limit =~ ^[1-9][0-9]{1,3}$ ]] || limit=600
  head=$(git -C "$ROOT/base" rev-parse --verify 'HEAD^{commit}') &&
    objects=$(git -C "$ROOT/base" rev-parse --path-format=absolute --git-path objects) &&
    config=$(git -C "$ROOT/base" rev-parse --path-format=absolute --git-path config) &&
    shallow=$(git -C "$ROOT/base" rev-parse --path-format=absolute --git-path shallow) &&
    url=$(git -C "$ROOT/base" config --get remote.origin.url) || return 1
  # base holds several cut-off mains: without all of base's cuts, or with its refs read through the alternate, git walks
  # into parents nobody has ("Failed to traverse parents") and refuses the read
  git init -q --bare "$dir" && printf '%s\n' "$objects" > "$dir/objects/info/alternates" &&
    { cat "$shallow" 2>/dev/null; printf '%s\n' "$head"; } | sort -u > "$dir/shallow" && git --git-dir="$dir" update-ref refs/heads/have "$head" || return 1
  ! main_from_slots "$dir" "$head" "${2:-}" || return 0
  # A refusal by GitHub comes back within a second: asked up to five times before the back-off (30 s, then 60, 120, 240 s),
  # during which base grows old and every review reads main itself (22 Dec 13:05-13:12Z).
  end=$(( SECONDS + limit ))
  # The included checkout config sets core.bare=false. With init.defaultBranch=main, Git would refuse to fetch into HEAD.
  for (( t = 1; ; t++ )); do
    ! timeout -k 10 "$(( end - SECONDS > 1 ? end - SECONDS : 1 ))" git --git-dir="$dir" -c include.path="$config" -c core.bare=true -c gc.auto=0 \
      -c core.alternateRefsCommand=true fetch -q --no-tags --no-write-fetch-head --depth 1 "$url" +refs/heads/main:refs/heads/main 2> "$dir/why" || return 0
    (( t > 1 )) || ! main_from_rest "$dir" "$head" "${2:-}" || return 0
    (( t < 5 && end - SECONDS > t * ${MERGER_MAIN_PREFETCH_PAUSE:-4} + 30 )) || return 1
    sleep "$(( t * ${MERGER_MAIN_PREFETCH_PAUSE:-4} ))"
  done
}
main_prefetch_drop() {
  [[ -z $MAIN_PREFETCHED ]] || rm -rf -- "${MAIN_PREFETCHED:?}"
  MAIN_PREFETCHED="" MAIN_PREFETCHED_AT=0
}
# 0: refresh() may go on (a main read here is ready, main has not moved, or this is off); 1: a read is under way or
# failed, REFRESH_RETRY_AT says when to look again.
main_prefetch() {
  local rc=0 back current live="" from=""
  [[ -z $MAIN_PREFETCHED ]] || return 0   # read already, waiting for base.lock
  if [[ -n $MAIN_PREFETCH_PID ]]; then
    if kill -0 "$MAIN_PREFETCH_PID" 2>/dev/null; then REFRESH_RETRY_AT=$(( NOW + 5 )); return 1; fi
    wait "$MAIN_PREFETCH_PID" 2>/dev/null || rc=$?
    MAIN_PREFETCH_PID=""
    if (( rc == 0 )); then
      MAIN_PREFETCHED=$MAIN_PREFETCH_DIR MAIN_PREFETCHED_AT=$MAIN_PREFETCH_AT
      [[ ! -e $MAIN_PREFETCHED/from-slot ]] || from=" from a slot"
      [[ ! -e $MAIN_PREFETCHED/from-rest ]] || from=" through REST"
      echo "$(date -u +%H:%M:%S) refresh: main read in the background in $(( NOW - MAIN_PREFETCH_AT ))s$from" >> "$ROOT/merger_out.txt"
      return 0
    fi
    # (why: known words of git's answer only, this log is public)
    from=$(tail -c 2000 "$MAIN_PREFETCH_DIR/why" 2>/dev/null | grep -oE 'gitmon|HTTP [0-9]{3}|error: [0-9]{3}|expected [a-z ]+|(unable|failed|failed to|could not) [a-z]+|shallow [a-z ]+|not our ref|timed out|early EOF|hung up' |
      sort -u | head -n 4 | paste -sd, | cut -c1-120) || :
    rm -rf -- "${MAIN_PREFETCH_DIR:?}"
    REFRESH_FAILS=$(( REFRESH_FAILS + 1 )); back=$(( REFRESH_FAILS > 1 ? 60 : 30 ))   # (soon again: a slot may have it by then)
    REFRESH_RETRY_AT=$(( NOW + back ))
    echo "$(date -u +%H:%M:%S) refresh: background read of main failed (exit $rc${from:+: $from}), retried in ${back}s" >> "$ROOT/merger_out.txt"
    return 1
  fi
  main_prefetch_on && (( LAST_REFRESH > 0 || REFRESH_FAILS > 0 )) || return 0
  if current=$(git -C "$ROOT/base" rev-parse --verify HEAD) && [[ $current =~ ^[0-9a-f]{40}$ ]] &&
      live=$(cd "$ROOT" && { { api_refs_on "$ROOT" && python3 -I base/tools/verify_writer_head.py --api-refs refs/heads/main 2>/dev/null; } ||
                             python3 -I base/tools/verify_writer_head.py --group refs/heads/main 2>/dev/null; }) &&
      [[ $live == "$current"$'\t'refs/heads/main ]]; then
    return 0
  fi
  find "$ROOT" -maxdepth 1 -name 'main-prefetch.??????' -type d -mmin +30 -exec rm -rf -- {} + 2>/dev/null || :   # (a merger restarted in place)
  MAIN_PREFETCH_DIR=$(mktemp -d "$ROOT/main-prefetch.XXXXXX") || return 0
  MAIN_PREFETCH_AT=$NOW
  main_prefetch_fetch "$MAIN_PREFETCH_DIR" "${live%%$'\t'*}" > /dev/null 2>&1 &
  MAIN_PREFETCH_PID=$!
  REFRESH_RETRY_AT=$(( NOW + 5 ))
  return 1
}
dispatcher_refresh() {
  local force=${MERGER_REFRESH_FORCE:-600} rc=0 back
  if declare -F main_prefetch >/dev/null && ! main_prefetch; then return 1; fi
  [[ $force =~ ^[0-9]{1,5}$ ]] && force=$(( 10#$force )) || force=600
  if (( NOW - LAST_REFRESH >= force )); then
    (( LAST_REFRESH == 0 )) ||
      echo "$(date -u +%H:%M:%S) refresh: main not read for $(( NOW - LAST_REFRESH ))s, waiting for base.lock" >> "$ROOT/merger_out.txt"
    refresh || rc=$?
  else
    refresh --try || rc=$?
  fi
  if (( rc == 3 )); then
    REFRESH_RETRY_AT=$(( NOW + 5 )); REFRESH_SKIPPED=$(( REFRESH_SKIPPED + 1 ))
    (( REFRESH_SKIPPED < 3 )) || REFRESH_YIELD=1   # new slot copies wait (ready_review_slot) until the lock is taken
    return 1
  fi
  if declare -F main_prefetch_drop >/dev/null; then main_prefetch_drop; fi
  REFRESH_YIELD=0   # the lock was taken (or its wait timed out): slot copies go on, whatever the fetch did
  if (( rc != 0 )); then
    REFRESH_FAILS=$(( REFRESH_FAILS + 1 )); back=$(( 30 << (REFRESH_FAILS < 5 ? REFRESH_FAILS - 1 : 4) ))
    (( back <= 300 )) || back=300
    REFRESH_RETRY_AT=$(( $(date -u +%s) + back ))
    echo "$(date -u +%H:%M:%S) refresh: failed (code $rc), retried in ${back}s" >> "$ROOT/merger_out.txt"
    return 1
  fi
  if (( REFRESH_SKIPPED )); then
    echo "$(date -u +%H:%M:%S) refresh: base.lock was busy, ${REFRESH_SKIPPED} tries skipped without waiting" >> "$ROOT/merger_out.txt"
  fi
  REFRESH_SKIPPED=0 REFRESH_FAILS=0
  LAST_REFRESH=$(date -u +%s)
  if declare -F intake_note_main >/dev/null; then intake_note_main "$ROOT" || :; fi
  return 0
}
declare -A SYNCED=() SYNCED_AT=() SYNC_RETRY=() SYNC_PIDS=() SYNC_REVS=() SYNC_NEED=()
COLD_SYNC=""
sync_slot() {  # $1 slot, $2 MiB this copy was admitted at (review_copy_need; a full copy without it)
  ( flock -s -w 300 7 || exit 1
    # A waiting copy can acquire the lock after free space or the sparse policy has changed. A copy that now costs
    # more than it was admitted at gives up (the dispatcher admits it again at the new price).
    local need admitted=${2:-$SZ}; need=$(review_copy_need "$1") && [[ $need =~ ^[0-9]+$ ]] || need=$SZ
    (( need <= admitted )) || { echo "merger: slot $1 copy now costs $need MiB (admitted at $admitted), retrying" >&2; exit 1; }
    review_disk_fits "$admitted" && copy_review_checkout "$1" "$admitted"
  ) 7> "$ROOT/base.lock" || return 1
}
# GitHub limits a filtered Actions listing to 1,000 runs even when it
# reports a larger total. Read page one once and subdivide a saturated
# interval before requesting the rest. The endpoints include both seconds.
scan_window() {
  local lo=$1 hi=$2 mid url first count rows
  [[ ! -e "$ROOT/budget_low" ]] || return 1
  url="repos/$REPO/actions/workflows/check-proof.yml/runs?status=completed&per_page=100&created=$(iso "$lo")..$(iso "$hi")"
  rows=".workflow_runs[] | select(.conclusion != \"cancelled\") | $JQ_RUN"
  first=$(gh api "$url" --jq ".total_count, ($rows)") || return 1
  count=${first%%$'\n'*}
  [[ "$count" =~ ^[0-9]+$ ]] || return 1
  if (( count >= 1000 && lo < hi )); then
    mid=$(( (lo + hi) / 2 ))
    scan_window "$lo" "$mid" && scan_window "$(( mid + 1 ))" "$hi"
    return
  fi
  if [[ "$first" == *$'\n'* ]]; then printf '%s\n' "${first#*$'\n'}"; fi
  if (( count > 100 )); then
    [[ ! -e "$ROOT/budget_low" ]] || return 1
    first=$(gh api --paginate "$url&page=2" --jq "$rows") || return 1   # no error body on the spool
    if [[ -n $first ]]; then printf '%s\n' "$first"; fi
  fi
  if (( count > 1000 )); then
    echo "merger: more than 1,000 completed checks created in second $lo; batch recovery also needed" >&2
  fi
}
scan() {
  local now lo hi floor
  now=$(date -u +%s); floor=$(( START - INITIAL_BACK )); lo=$(( now - $1 ))
  (( lo >= floor )) || lo=$floor
  while (( lo <= now )); do
    hi=$(( lo + 599 )); (( hi <= now )) || hi=$now
    scan_window "$lo" "$hi" || return 1
    lo=$(( hi + 1 ))
  done
}
list_pending_pulls() {
  if [[ -f "$ROOT/base/.github/pending-incremental" ]]; then
    local rc=0
    python3 -I "$ROOT/base/tools/pending_index.py" "$REPO" "$ROOT" open_all.jsonl || rc=$?
    case $rc in
      0) return 0 ;;
      75) return 1 ;; # A budget pause or an unfinished cold census. Keep the last published feed.
      *) echo "pending: index unavailable, using the full GitHub listing" >&2 ;;
    esac
  fi
  local started=$SECONDS cursor="" next query retry
  local -a page_args
  query='query($owner:String!, $repo:String!, $after:String) {
    repository(owner:$owner,name:$repo) {
      pullRequests(first:100,states:OPEN,orderBy:{field:CREATED_AT,direction:DESC},after:$after) {
        nodes {number title headRefOid createdAt author{login __typename} labels(first:100){nodes{name} pageInfo{hasNextPage}}}
        pageInfo {hasNextPage endCursor}
      }
    }
    rateLimit {remaining}
  }'
  : > open_all.jsonl
  while [[ ! -e "$ROOT/budget_low" ]] && (( SECONDS - started < 480 )); do
    # A creation-order cursor keeps its place as PRs open and merge. Ask only
    # for fields used by the feed. One page costs one GraphQL point.
    page_args=(-f "query=$query" -f "owner=${REPO%/*}" -f "repo=${REPO#*/}")
    [[ -z $cursor ]] || page_args+=(-f "after=$cursor")
    for retry in 0 1; do
      if gh api graphql "${page_args[@]}" > open_page.json 2> page_error; then break; fi
      [[ $retry == 0 && ! -e "$ROOT/budget_low" ]] && grep -Eiq 'HTTP 5[0-9]{2}|server error|timed out' page_error || return 1
      sleep 5
    done
    jq -e '(.errors | length) == 0 and (.data.rateLimit.remaining >= 120) and
      (.data.repository.pullRequests | (.nodes | type) == "array" and
       (.pageInfo.hasNextPage | type) == "boolean")' open_page.json >/dev/null || return 1
    jq -c '.data.repository.pullRequests.nodes[] |
      {number, title, head: .headRefOid, created_at: .createdAt, by: (if .author.__typename == "Bot" and
       (.author.login | endswith("[bot]") | not) then (.author.login + "[bot]") else .author.login end),
       review: any(.labels.nodes[]; .name == "needs-human-review"),
       moreLabels: .labels.pageInfo.hasNextPage}' open_page.json > open_page.jsonl || return 1
    # A heavily labelled PR is rare. Resolve its complete label list via REST: the issue's labels, never pulls/<n>,
    # whose read makes GitHub compute the pull request's mergeability (a test merge written under the repository's
    # write lock). One true or false per page of labels.
    local n review pages
    while read -r n; do
      [[ ! -e "$ROOT/budget_low" && $n =~ ^[0-9]+$ ]] || return 1
      pages=$(gh api "repos/$REPO/issues/$n/labels?per_page=100" --paginate \
        --jq 'if type == "array" then any(.[]; .name == "needs-human-review") else error end') || return 1
      [[ -n $pages ]] && ! grep -qvxE 'true|false' <<< "$pages" || return 1
      if grep -qx true <<< "$pages"; then review=true; else review=false; fi
      jq -c --argjson n "$n" --argjson review "$review" 'if .number == $n then .review=$review else . end' \
        open_page.jsonl > resolved.jsonl && mv resolved.jsonl open_page.jsonl || return 1
    done < <(jq -r 'select(.moreLabels and (.review|not)) | .number' open_page.jsonl)
    cat open_page.jsonl >> open_all.jsonl || return 1
    jq -e '.data.repository.pullRequests.pageInfo.hasNextPage' open_page.json >/dev/null || return 0
    next=$(jq -er '.data.repository.pullRequests.pageInfo.endCursor | select(type == "string" and length > 0)' open_page.json) || return 1
    [[ $next != "$cursor" ]] || return 1
    cursor=$next
  done
  return 1
}
publish_pending() {  # the open pull requests, by problem id (their title), to the site: the desk stops handing them out
  # only those opened in the last 36 hours (12 until 30 Nov: the merger runs about a day behind, #162632) and not rejected by this merger: an abandoned or rejected pull request must
  # not keep a problem away from everyone
  # Also (prs, queue) every open pull request with its author and what this merger knows of it (check running, checked
  # and waiting for its verdict, rejected with the reason, labelled needs-human-review) and the size of GitHub's queue:
  # the site shows each contributor where their submissions stand (/a/<handle>, /api/pending?handle=). Same single
  # listing of the open pull requests as before, plus one call for the number of queued checks.
  local CUT PID reply; CUT=$(iso $(( $(date -u +%s) - 129600 )))
  # Fold only the ASCII prefix. Slice the original title to keep the exact id.
  PID='def pid: .title | index(":") as $colon |
    (if $colon and (.[:$colon] | ascii_downcase | test("^(proof|disproof|statement|reduction|reduce|step|formalize)\\s*$"))
     then .[$colon+1:] else . end) | gsub("^\\s+|\\s+$"; "");'
  list_pending_pulls || { echo "$(date -u +%H:%M:%S) pending: incomplete GitHub listing, retaining published snapshot" >> "$ROOT/merger_out.txt"; return 1; }
  local OIDC=""
  if [ -n "${ACTIONS_ID_TOKEN_REQUEST_URL:-}" ]; then
    OIDC=$(curl -sS -m 30 -H "Authorization: bearer $ACTIONS_ID_TOKEN_REQUEST_TOKEN" "$ACTIONS_ID_TOKEN_REQUEST_URL&audience=lefttosolve.com" | jq -r '.value // ""')
  fi
  if [[ -n $OIDC && ! -e "$ROOT/reasons.recovered.jsonl" ]]; then
    # This cache belongs solely to the contributor feed. Keep it across in-place reloads.
    local lines
    if jq -n --arg oidc "$OIDC" '{oidc:$oidc,recoverReasons:true}' > recover_post.json &&
       curl -fsS --retry 1 --retry-max-time 25 -m 20 -X POST "${OMA_SITE:-https://lefttosolve.com}/api/pending" \
         -H 'Content-Type: application/json' --data-binary @recover_post.json -o recovered.jsonl &&
       lines=$(wc -l < recovered.jsonl) && (( lines > 0 )) &&
       tail -n 1 recovered.jsonl | jq -e --argjson rows "$((lines - 1))" '.complete == $rows' >/dev/null; then
      mv recovered.jsonl "$ROOT/reasons.recovered.jsonl"
    else
      echo "$(date -u +%H:%M:%S) pending: previous rejection reasons unavailable" >> "$ROOT/merger_out.txt"
      # Keep the old publication for the first retry. A prolonged feedback failure
      # must not prevent the desk from receiving fresh queue and submission states.
      if [[ ! -e "$ROOT/reason-recovery-retried" ]]; then touch "$ROOT/reason-recovery-retried"; return 1; fi
    fi
  fi
  python3 -I "$ROOT/base/tools/pending_states.py" "$ROOT" open_all.jsonl || return 1
  # The desk's list of taken problems (tools/pending_items.py, 12 Dec): open and not rejected, opened in the last 36 hours
  # OR its check passed (any age: the merge backlog is days long), "[batch]" pull requests file by file (the batch job's
  # shared list, tools/taken_batches.sh: git only, fetched into a temporary repository of its own, never into base;
  # unreadable, failing or timed out, published without them as before), "Physics result:"
  # titles by their id. Each row names its author (by), so nobody is kept from a problem by their own pull request.
  local BATCHES_AT=""
  if [[ -f "$ROOT/base/tools/taken_batches.sh" ]] &&
     timeout 300 bash "$ROOT/base/tools/taken_batches.sh" "$ROOT/base" open_batches 2>> "$ROOT/merger_out.txt"; then
    BATCHES_AT=$(cat open_batches.at 2>/dev/null)
  else
    : > open_batches; : > open_batches.paths
  fi
  python3 -I "$ROOT/base/tools/pending_items.py" open_all.jsonl "$CUT" open_batches > open_prs.json || return 1
  local QUEUED RUNNING PERHOUR
  jq -c --slurpfile rej st_rejected.json --slurpfile chk st_checking.json --slurpfile ver st_verdict.json --slurpfile why st_reasons.json "$PID"'
    def kind:
      if (.kind | type) == "string" and ((.kind == "proof") or (.kind == "disproof") or (.kind == "statement") or (.kind == "reduction") or (.kind == "step")) then .kind
      else
        (.title | ascii_downcase) as $t
        | if ($t | test("^(statement|formalize)[[:space:]]*:")) then "statement"
          elif ($t | test("^(reduction|reduce)[[:space:]]*:")) then "reduction"
          elif ($t | test("^step[[:space:]]*:")) then "step"
          elif ($t | test("^disproof[[:space:]]*:")) then "disproof"
          elif ($t | test("^proof[[:space:]]*:")) then "proof"
          else null end
      end;
    (.number|tostring) as $key | {pr: .number, id: pid, by: .by, since: .created_at} +
    (if kind == null then {} else {kind: kind} end) +
    (if $chk[0][$key] then {st: "checking"} elif $ver[0][$key] then {st: "verdict"}
     elif $rej[0][$key] then {st: "rejected"} + ($why[0][$key] // {})
     elif .review then {st: "review"} else {} end)' open_all.jsonl | jq -s '.' > open_states.json || return 1
  QUEUED=$(gh api "repos/$REPO/actions/workflows/check-proof.yml/runs?status=queued&per_page=1" --jq '.total_count' 2>/dev/null)
  [[ "$QUEUED" =~ ^[0-9]+$ ]] || QUEUED=null
  RUNNING=$(awk 'END { print NR }' "$ROOT/prev_inprog.tsv" 2>/dev/null); [[ "$RUNNING" =~ ^[0-9]+$ ]] || RUNNING=0
  # verdicts given in the last hour (one done/pr.<n>.<head> per verdict): the pace that the site's wait estimates use
  PERHOUR=$(awk -v t=$(( $(date -u +%s) - 3600 )) '$1 >= t' "$ROOT/verdicts.log" 2>/dev/null | wc -l); [[ "$PERHOUR" =~ ^[0-9]+$ ]] || PERHOUR=0
  [[ $BATCHES_AT =~ ^[1-9][0-9]{8,10}$ ]] || BATCHES_AT=""
  jq -n --slurpfile items open_prs.json --slurpfile prs open_states.json --arg oidc "$OIDC" --argjson running "$RUNNING" --argjson queued "$QUEUED" --argjson perhour "$PERHOUR" \
    --arg bat "$BATCHES_AT" \
    '{oidc: $oidc, items: $items[0], prs: ($prs[0] // []), queue: {running: $running, queued: $queued, perHour: $perhour}} +
     (if $bat == "" then {} else {batchesAt: ($bat | tonumber | todate)} end)' > pending_post.json || return 1
  reply=$(curl -fsS -m 60 -X POST "${OMA_SITE:-https://lefttosolve.com}/api/pending" \
    -H 'Content-Type: application/json' --data-binary @pending_post.json) || return 1
  jq -e '.ok == true' <<< "$reply" >/dev/null || return 1
  echo "$(date -u +%H:%M:%S) pending: published $(jq -c '{items,prs}' <<< "$reply")" >> "$ROOT/merger_out.txt"
}
# site_hold_save <pr> <head> <worker dir>: after a worker, the wait before the site is asked again about a head that
# verdict_one.sh held for an earlier site receipt (or, live switch on, for no trusted answer): OMA_SITE_YIELD_RECHECK
# seconds (600) at the first hold, doubled at each hold of the same head up to OMA_SITE_YIELD_RECHECK_MAX (3600).
# Held because the site answered 429 (its rate limit: the answer is unknown, not a receipt): asked again in
# OMA_SITE_YIELD_BUSY_RECHECK seconds (60, plus up to 30 at random), and the count of holds does not grow.
# Any other outcome forgets the head's wait.
site_hold_save() {
  local f="$ROOT/sitehold/$2" n=0 base=${OMA_SITE_YIELD_RECHECK:-600} max=${OMA_SITE_YIELD_RECHECK_MAX:-3600} wait p t
  local busy=${OMA_SITE_YIELD_BUSY_RECHECK:-60}
  if [[ -e $3/order_hold.flag ]] && grep -q '^held: site receipt check busy ' "$3/log.txt" 2>/dev/null; then
    [[ $busy =~ ^[0-9]{1,4}$ ]] || busy=60
    { [[ -r $f ]] && read -r p n t < "$f"; } 2>/dev/null && [[ $n =~ ^[0-9]{1,4}$ ]] || n=0
    wait=$(( busy + RANDOM % 31 ))
    mkdir -p "$ROOT/sitehold" && printf '%s %s %s\n' "$1" "$n" "$(( $(date -u +%s) + wait ))" > "$f.tmp" &&
      mv -f "$f.tmp" "$f" || rm -f "$f.tmp"
    echo "$(date -u +%H:%M:%S) #$1: the site answered 429 (rate limited), asked again in ${wait}s" >> "$ROOT/vlog.txt"
  elif [[ -e $3/order_hold.flag ]] && grep -q '^held: site receipt ' "$3/log.txt" 2>/dev/null; then
    [[ $base =~ ^[0-9]{1,5}$ ]] || base=600; [[ $max =~ ^[0-9]{1,6}$ ]] || max=3600
    read -r p n t < "$f" 2>/dev/null && [[ $n =~ ^[1-9][0-9]{0,3}$ ]] || n=0
    (( n < 1000 )) && n=$(( n + 1 ))
    wait=$base; for (( t = 1; t < n && wait < max; t++ )); do wait=$(( wait * 2 )); done
    (( wait > max )) && wait=$max
    mkdir -p "$ROOT/sitehold" && printf '%s %s %s\n' "$1" "$n" "$(( $(date -u +%s) + wait ))" > "$f.tmp" && mv -f "$f.tmp" "$f" ||
      rm -f "$f.tmp"
    echo "$(date -u +%H:%M:%S) #$1: held for an earlier site receipt (hold $n), asked again in ${wait}s" >> "$ROOT/vlog.txt"
  else
    rm -f "$f"
  fi
  return 0
}
pin_batch_verdict() {
  local dir=$1 id=$2 head=$3 when=$4 pr=$5
  # Both mergers can read the locked ticket. The worker below consumes this very
  # snapshot even if the poller replaces the batch artifact after admission.
  jq -ces --arg id "$id" --arg head "$head" --arg when "$when" --arg pr "$pr" --slurpfile current "$dir/verdict.json" '
    select(length == 1) | .[0] |
    select(.batch == {id:$id,pr:($pr|tonumber),head:$head,checked_at:$when} and .verdict == "accepted" and
      (.problem | type == "string" and length > 0) and
      ($current | length) == 1 and del(.batch) == $current[0])' \
    "$dir/order.json" >&"$ORDER_FD" 2>/dev/null || :
}
# Exact retry evidence can outlive the review artifact or a duplicate verdict.
# Do not add a lookup to the wider queue. A currently open PR falls back to
# normal artifact/settlement handling; failed reads retain the review row.
tracked_credit_intent() {
  [[ -n ${OMA_ORDER_ROW:-} && -f ${OMA_ORDER_ROW%/*}/.credit/${OMA_ORDER_ROW##*/} ]]
}
# The ordinary watch list can rediscover a run, but cannot restore its
# exact intent after ordered cleanup. Keep it through existing waits.
keep_tracked_credit_intent() {
  if tracked_credit_intent; then ORDER_RETRY=1; fi
}
# If an artifact limit or another verdict would retire an exact OPEN
# intent, allow one more check on this runner's saved-row retry cadence.
defer_open_credit_once() {
  tracked_credit_intent || return 1
  local once="$ROOT/noart/credit-open.$ID.$ATT"
  if [[ -e $once ]]; then
    rm -f -- "$once" || :
    return 1
  fi
  ORDER_RETRY=1
  mkdir -p "$ROOT/noart" && : > "$once" || :
  echo "$(date -u +%H:%M:%S) row $ID.$ATT: exact merge still open, checking once more before retirement" >> "$ROOT/vlog.txt"
  return 0
}
late_credit_without_artifact() {
  local rc=0
  tracked_credit_intent || return 1
  (cd "$W" && OMA_LATE_CREDIT_ONLY=1 HEAD_SHA="$SHA" OMA_GONE_DIR="$ROOT/gone-prs" \
     timeout -k 5 80 bash "$B/tools/verdict_one.sh") > "$W/late-credit.log" 2>&1 || rc=$?
  if (( rc == 77 )); then
    [[ ${1:-} == closed ]] || return 1
    # The newer issue response said CLOSED. Do not silently drop the
    # intent while the canonical pull response still disagrees.
    rc=1
  fi
  if (( rc != 0 )); then
    ORDER_RETRY=1
    note_review_failure "$ID.$ATT" "$W/late-credit.log"
    echo "$(date -u +%H:%M:%S) row $ID.$ATT: late credit check failed, retained for retry" >> "$ROOT/vlog.txt"
  else
    rm -f -- "$ROOT/noart/credit-open.$ID.$ATT" || :
    grep '^recovered exact late merge credit' "$W/late-credit.log" >> "$ROOT/vlog.txt" || :
  fi
}
verdict() {  # $1 run id, $2 head sha, $3 attempt, $4 url, $5 old (1/0), $6 slot, $7 conclusion, $8 title, $9 mode
  local ID="$1" SHA="$2" ATT="$3" URL="$4" OLD="$5" B="$ROOT/base_$6" W="$ROOT/work_$6" CONC="$7" TITLE="$8" MODE="${9:-}" PR
  rm -rf "$W" && mkdir -p "$W" && ln -s "$B" "$W/base" || return 1
  # Held for an earlier site receipt (verdict_one.sh, tools/site_receipt.sh) at this head: no worker, no API read and
  # no site read until the wait saved in sitehold/<head> has passed (site_hold_save below); then verdict_one.sh asks the
  # site again. The switch turned off on main (.github/merger-site-yield) ends every wait at once.
  local SHP SHN SHT
  if [[ -e "$ROOT/sitehold/$SHA" ]] && declare -F site_yield_on >/dev/null &&
     site_yield_on "$ROOT/base/.github/merger-site-yield" &&
     read -r SHP SHN SHT < "$ROOT/sitehold/$SHA" 2>/dev/null &&
     [[ $SHP =~ ^[1-9][0-9]{0,11}$ && $SHN =~ ^[0-9]{1,4}$ && $SHT =~ ^[1-9][0-9]{9}$ ]] &&
     (( $(date -u +%s) < SHT )); then
    echo "$(date -u +%H:%M:%S) #$SHP run $ID.$ATT: held for an earlier site receipt (hold $SHN), asked again in $(( SHT - $(date -u +%s) ))s, no verdict yet" >> "$ROOT/vlog.txt"
    keep_tracked_credit_intent
    rm -f "$ROOT/done/$ID.$ATT"; return 0
  fi
  # Startup failures have no artifact. Queue their exact revision for the batch
  # checker before the legacy download/noart path; never rerun this workflow.
  if [[ $CONC == startup_failure && -f "$ROOT/base/.github/merger-retry" ]]; then
    if ! OMA_RETRY_ROOT="$ROOT" python3 -I "$ROOT/base/tools/merger_retry.py" discover "$ID" "$SHA" "$ATT"; then
      echo "$ID" >> "$ROOT/watch.txt"; rm -f "$ROOT/done/$ID.$ATT"
    fi
    return 0
  fi
  # Read the local ledger first: ordinary runs keep their original API cost.
  local RETRY_MANAGED=0 retry_rc=0
  if [[ $MODE != batch && -f "$ROOT/base/.github/merger-retry" ]]; then
    OMA_RETRY_ROOT="$ROOT" python3 -I "$ROOT/base/tools/merger_retry.py" run-managed "$ID" "$SHA" || retry_rc=$?
    if (( retry_rc > 1 )); then
      echo "$ID" >> "$ROOT/watch.txt"; rm -f "$ROOT/done/$ID.$ATT"; return 0
    fi
    (( retry_rc != 0 )) || RETRY_MANAGED=1
  fi
  # A managed retry's artifact must match this execution attempt.
  if (( RETRY_MANAGED )); then
    local current_attempt
    current_attempt=$(gh api "repos/$REPO/actions/runs/$ID" --jq '.run_attempt' 2>/dev/null) || current_attempt=""
    if [[ $current_attempt != "$ATT" ]]; then
      echo "$ID" >> "$ROOT/watch.txt"; rm -f "$ROOT/done/$ID.$ATT"; return 0
    fi
  fi
  # green = accepted, but only for a run of the current check-proof (it ends with the step "Fail unless accepted"):
  # an old copy of the workflow on another branch is green whatever the verdict and is titled with the PR title, so
  # its title must never be trusted; those runs (and anything unusual) go through the artifact, whose pr.txt is the
  # run's own pull request number. Kind and polarity come from the trusted re-lint either way.
  local GREEN_PR="" STEP_NOTE=""
  if [ "$CONC" = success ] && [[ "$TITLE" =~ ^check-proof\ \#([0-9]+)$ ]]; then
    GREEN_PR="${BASH_REMATCH[1]}"
    local method="" positive=0 step_start=""
    if [[ $ATT == 1 && -r "$ROOT/step-read-until" ]] && method=$(step_read_mode "$6"); then
      step_start=$(date +%s%3N)
      verified_workflow_step "$ID" "$SHA" "$TITLE" && positive=1
    fi
    if [[ $method != use || $positive != 1 ]]; then
      [ "$(gh api "repos/$REPO/actions/runs/$ID/jobs" --jq '[.jobs[].steps[]? | select(.name == "Fail unless accepted" and .conclusion == "success")] | length' 2>/dev/null)" -ge 1 ] 2>/dev/null || GREEN_PR=""
    fi
    if [[ -n "$method" ]]; then
      local accepted=0; [[ -z $GREEN_PR ]] || accepted=1
      # Log method, GraphQL evidence, selected acceptance and total lookup time.
      STEP_NOTE="stepread=$method/$positive/$accepted stepms=$(( $(date +%s%3N) - step_start )) "
      if [[ $method == shadow && $positive == 1 && $accepted == 0 ]]; then
        echo "$(date -u +%H:%M:%S) workflow step: GraphQL positive without REST confirmation for $ID.$ATT" >> "$ROOT/merger_out.txt"
      fi
    fi
  fi
  if [ -n "$GREEN_PR" ]; then
    mkdir -p "$W/artifact" && printf '%s\n' "$GREEN_PR" > "$W/artifact/pr.txt" &&
      printf '%s\n' '{"verdict":"accepted","reason":""}' > "$W/artifact/verdict.json" || return 1
  elif [ "$MODE" = batch ]; then
    # a batch checker verdict, read from a trusted batch-check run by tools/batch_verdicts.sh (attempt 3: never re-run)
    if [[ -n ${OMA_ORDER_TICKET:-} && -s $OMA_ORDER_TICKET ]]; then
      # Use the same snapshot that allowed other problems past this lease.
      mkdir -p "$W/artifact" && cp -- "$OMA_ORDER_TICKET" "$W/artifact/verdict.json" &&
        jq -er '.batch.pr' "$W/artifact/verdict.json" > "$W/artifact/pr.txt" || return 1
    elif [ ! -s "$ROOT/batch/$ID/verdict.json" ]; then
      late_credit_without_artifact && return 0
      missing_batch_verdict "$ID" "$SHA" "$ATT" "$URL" "$TITLE"   # tools/merger_order.sh: retry, acknowledge or release
      return 0
    else
      cp -r "$ROOT/batch/$ID" "$W/artifact" || return 1
    fi
  elif ! { if (( RETRY_MANAGED )); then
      merger_retry_download "$ID" "$SHA" "$ATT" "$W/artifact"
    else gh run download "$ID" --repo "$REPO" -n verdict -D "$W/artifact"; fi; } >/dev/null 2>&1; then
    late_credit_without_artifact && return 0
    # not finished yet (left the in-progress list for a re-run or a queue) or no artifact: look again later, twice at
    # most (an artifact that is gone stays gone; the batch checker answers that head instead)
    local NA; NA=$(( $(cat "$ROOT/noart/$ID.$ATT" 2>/dev/null || echo 0) + 1 )); [ -e "$ROOT/budget_low" ] && NA=$(( NA - 1 )); mkdir -p "$ROOT/noart"; echo "$NA" > "$ROOT/noart/$ID.$ATT"
    if [ "$NA" -ge 3 ]; then
      defer_open_credit_once && return 0
      echo "$(date -u +%H:%M:%S) run $ID.$ATT ($TITLE): no artifact after $NA tries, left to the batch checker" >> "$ROOT/vlog.txt"; return 0
    fi
    echo "$(date -u +%H:%M:%S) run $ID.$ATT ($TITLE): no artifact yet (try $NA)" >> "$ROOT/vlog.txt"
    keep_tracked_credit_intent
    echo "$ID" >> "$ROOT/watch.txt"; rm -f "$ROOT/done/$ID.$ATT"; return 0
  fi
  if (( RETRY_MANAGED )); then
    current_attempt=$(gh api "repos/$REPO/actions/runs/$ID" --jq '.run_attempt' 2>/dev/null) || current_attempt=""
    if [[ $current_attempt != "$ATT" ]]; then
      echo "$ID" >> "$ROOT/watch.txt"; rm -f "$ROOT/done/$ID.$ATT"; return 0
    fi
  fi
  PR=$(head -c 12 "$W/artifact/pr.txt" 2>/dev/null | tr -cd '0-9'); [ -n "$PR" ] || return 0
  if [[ -e "$ROOT/done/pr.$PR.$SHA" ]]; then
    late_credit_without_artifact || defer_open_credit_once || :
    return 0   # this head already has its verdict (from check-proof or the batch checker)
  fi
  # Held by the land audit's stop (tools/verdict_one.sh land_audit_hold: done/landhold.<pr>.<head>, below): while the stop
  # is still on main as this merger reads it, kept again (row and file turn) without a worker or a read; the batch
  # checker's new verdict for this head (the census lists it at once) is a new row, whose receipt retires this one above.
  # Only the checking server's accept is held so: that new row, the stock check's accept or rejection of the same head,
  # goes to its worker as any verdict does, stop or no stop (it is what settles the hold).
  if [[ -e "$ROOT/done/landhold.$PR.$SHA" && -e "$ROOT/base/.github/land-audit-stop" && $MODE == batch ]] &&
     jq -e '.verdict == "accepted" and .checker == "remote"' "$W/artifact/verdict.json" > /dev/null 2>&1; then
    ORDER_RETRY=1
    echo "$(date -u +%H:%M:%S) #$PR run $ID.$ATT: held: land audit stop still on main, no verdict yet" >> "$ROOT/vlog.txt"
    return 0
  fi
  # On hold (tools/merger_hold.txt on main, one pull request number per line, # comments): no verdict and no merge yet,
  # nothing posted. The run is not marked done, so the scans find it again and it gets its verdict, in its place in the
  # filing order, once its number leaves the file. For a person's review of an unexpected claim (28 Nov: three PRs that
  # together would close an open variant of Erdős #142).
  if [ -s "$B/tools/merger_hold.txt" ] && grep -qx "$PR" <(sed 's/#.*//; s/[^0-9]//g' "$B/tools/merger_hold.txt"); then
    echo "$(date -u +%H:%M:%S) #$PR run $ID.$ATT: held (tools/merger_hold.txt), no verdict yet" >> "$ROOT/vlog.txt"
    keep_tracked_credit_intent
    rm -f "$ROOT/done/$ID.$ATT"; return 0
  fi
  # A proof of a flagged statement (content/open_review.json "flagged" on main, no proof on main yet) that
  # verdict_one.sh held at this head: held again from the id it saved, without reading the pull request (no API call),
  # until the flag is resolved or a proof of that id reaches main; then verdict_one.sh decides it as usual.
  local FH FHMSG; FH=$( { head -c 200 "$ROOT/flaghold/$PR.$SHA" 2>/dev/null || true; } | tr -cd "A-Za-z0-9_.'-")
  if [ -n "$FH" ]; then
    if declare -F flagged_hold >/dev/null && FHMSG=$(flagged_hold "$FH" "$ROOT/base" "$B"); then
      echo "$(date -u +%H:%M:%S) #$PR run $ID.$ATT: $FHMSG, no verdict yet" >> "$ROOT/vlog.txt"
      # the dispatcher skips this head's runs while nothing it depends on changes (tools/flagged_hold.sh)
      if declare -F flaghold_note >/dev/null; then flaghold_note "$ROOT" "$PR" "$SHA" "$FH" || true; fi
      keep_tracked_credit_intent
      rm -f "$ROOT/done/$ID.$ATT"; return 0
    fi
    rm -f "$ROOT/flaghold/$PR.$SHA" "$ROOT/flaghold/$PR.$SHA.ctx"
  fi
  # A pull request that answered 404 (tools/verdict_one.sh, pull_request_gone: first sighting saved in gone-prs/<n>) is
  # read again only once OMA_GONE_AFTER has passed: no worker and no pull request read before then (a batch row costs
  # no API read; a check-proof row still reads its run's jobs or downloads its artifact first). Kept for a retry like a
  # failed worker, so a 404 that was transient costs a short delay, never the verdict.
  local GS GA=${OMA_GONE_AFTER:-600}; [[ $GA =~ ^[0-9]{1,6}$ ]] || GA=600
  GS=$( { head -c 12 "$ROOT/gone-prs/$PR" 2>/dev/null || true; } | tr -cd '0-9')
  if [[ $GS =~ ^[1-9][0-9]{9}$ ]] && (( $(date -u +%s) - GS >= 0 && $(date -u +%s) - GS < GA )); then
    ORDER_RETRY=1
    echo "$(date -u +%H:%M:%S) #$PR run $ID.$ATT: answered 404 $(( $(date -u +%s) - GS ))s ago, read again after ${GA}s, no verdict yet" >> "$ROOT/vlog.txt"
    return 0
  fi
  local RM; RM=$(cat "$ROOT/remerge/$PR" 2>/dev/null || echo 0)
  [ "$MODE" = remerge ] && [ "$RM" = 0 ] && RM=1               # requeued: accepted and reported before, merge again
  if [ "$OLD" = 1 ] && [ "$CONC" != success ] && gh api "repos/$REPO/issues/$PR/comments?per_page=100" --jq '.[].body' 2>/dev/null | grep -qF "$URL"; then
    # already reported (by an earlier merger): a rejection stays reported; an accepted proof still open was not merged
    # (a refused merge whose retries were lost in a restart): merge it now without repeating the verdict
    [ "$CONC" = success ] || return 0
    [ "$RM" = 0 ] && RM=1
  fi
  if [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 ]]; then
    local durable pr_record="$ORDER_ROWS/.pr/$ID.$ATT"
    mkdir -p "$ORDER_ROWS/.pr" && printf '%s\n' "$PR" > "$pr_record.tmp" &&
      mv "$pr_record.tmp" "$pr_record" || return 1
    # Under the sole publisher (PB3) there are no writer files: an offered head is always looked up.
    if [[ -e "$ROOT/writer-has-claims" || -e "$ROOT/writer-block-main" ]] || publisher_requested; then
      durable=$(python3 -I "$B/tools/writer_admission.py" state "$PR" "$SHA") || return 1
    else
      durable=ordinary
    fi
    case "$durable" in
      pending) ORDER_RETRY=1; return 0 ;;
      merged) touch "$ROOT/done/pr.$PR.$SHA" || return 1; return 0 ;;
      ordinary) ;;
      *) return 1 ;;
    esac
  fi
  local VT0; VT0=$(date +%s)
  ( cd "$W" && OMA_RETRY_ROOT="$ROOT" VERDICT_MODE="$MODE" OMA_GONE_DIR="$ROOT/gone-prs" RELINT="$W/relint.json" RUN_ID="$ID" RUN_ATTEMPT="$ATT" HEAD_SHA="$SHA" RUN_URL="$URL" REMERGE="$RM" \
      OMA_SITE_YIELD_DIR="$ROOT/siteyield" OMA_FAILFAST_FILE="$ROOT/gh-failfast.tsv" OMA_GITREAD_FILE="$ROOT/git-reads.tsv" timeout -k "${MERGER_WORKER_KILL_GRACE:-30}" 1200 bash "$B/tools/verdict_one.sh" ) > "$W/log.txt" 2>&1
  local RC=$? SUM VT; VT=$(( $(date +%s) - VT0 ))
  # MERGER_CHECK shadow or hz1: check-proof's verdict for this head, for the comparison with hz1's (tools/merger_hz1.sh)
  if declare -F merger_hz1_note_checkproof >/dev/null; then merger_hz1_note_checkproof "$PR" "$SHA" "$W" "$MODE" || :; fi
  # GitHub health for the dispatcher's back-off (tools/merger_backoff.sh)
  if declare -F github_backoff_record >/dev/null; then github_backoff_record "$RC" "$W/log.txt" || true; fi
  local OUTCOME FLAGGED_ID=""
  if [ -e "$W/order_hold.flag" ] && [ ! -e "$W/writer-pending.flag" ] && [ ! -e "$W/stale.flag" ]; then
    FLAGGED_ID=$(grep -m1 -oE '^held: statement [A-Za-z0-9_.'"'"'-]+ is flagged' "$W/log.txt" 2>/dev/null | cut -d' ' -f3 || true)
  fi
  if [ -n "$FLAGGED_ID" ]; then
    OUTCOME="held: statement $FLAGGED_ID is flagged, no verdict yet"
  else
    OUTCOME=$(grep -m1 -oiE 'merged by git|comment deferred|without a comment|skip: stale|rate limit|ACCEPTED|REJECTED|FAULT|already on main|not into main|secondary' "$W/log.txt" || true)
  fi
  # Argument 10 is the dispatch epoch when supplied by the dispatcher.
  SUM="#$PR run $ID.$ATT: ${VT}s ${STEP_NOTE}head=$SHA dispatched_at=${10:-unknown} verdict_started_at=$VT0 order_mode=${OMA_ORDER_MODE:-off}"
  SUM="$SUM $(grep -m1 'group commit:' "$W/git_merge.log" 2>/dev/null | sed -E 's/ in one push \([0-9a-f]+\)//' || true) $(grep -m1 -oE '^T[a-z_]+=[0-9 a-z_=]+' "$W/log.txt" 2>/dev/null || true)exit $RC $OUTCOME"
  # a rejection whose comment GitHub refused (secondary rate limit on comments): the verdict is not given yet, retry
  # it later (three times at most), instead of marking it given with nobody told
  if [ "$RC" != 0 ] && [ -s "$W/reason.txt" ] && [ ! -e "$W/remerge.flag" ]; then
    local NC; NC=$(( $(cat "$ROOT/noart/c.$ID.$ATT" 2>/dev/null || echo 0) + 1 )); mkdir -p "$ROOT/noart"; echo "$NC" > "$ROOT/noart/c.$ID.$ATT"
    if [ "$NC" -lt 3 ]; then
      keep_tracked_credit_intent
      rm -f "$ROOT/done/$ID.$ATT"; echo "$ID" >> "$ROOT/watch.txt"; touch "$W/rerun.flag"; SUM="$SUM (comment refused, retried later)"
    fi
  fi
  echo "$SUM"
  if declare -F site_hold_save >/dev/null; then site_hold_save "$PR" "$SHA" "$W"; fi
  # readable while the job runs (the job log is not): the last lines of each verdict go to the saved state (state_save)
  { echo "$(date -u +%H:%M:%S) $SUM"; [ "$RC" = 0 ] || tail -n 4 "$W/log.txt" | cut -c1-300 | sed 's/^/    /'; } >> "$ROOT/vlog.txt"
  if [[ -e "$W/writer-pending.flag" ]]; then
    ORDER_RETRY=1
    git -C "$B" clean -fdq -- proofs reductions statements 2>/dev/null || true
    return 0
  fi
  if [[ -e "$W/land-hold.flag" ]]; then
    # (tools/verdict_one.sh land_audit_hold: the checking server's accept while the land audit's stop is on main; its row
    # and its file turn stay; the mark lets the census list the head for the batch checker's stock check at once)
    ORDER_RETRY=1
    touch "$ROOT/done/landhold.$PR.$SHA" 2>/dev/null || :
    git -C "$B" clean -fdq -- proofs reductions statements 2>/dev/null || true
    return 0
  fi
  [ -e "$W/stale.flag" ] && return 0
  [[ -e "$W/merged-earlier.flag" ]] || { grep -qE 'REJECTED|already on main' "$W/log.txt" && echo "$PR" >> "$ROOT/rejected.txt"; }
  # A rejection: verdict_one.sh writes its reason to reason.txt (the grep above only sees what it prints; the verdict
  # itself goes to a comment). The pull request leaves the pending list and its reason is published (publish_pending).
  if [ -e "$W/order_hold.flag" ]; then
    # held for a flagged statement: remember the id for this head, so the next scans hold it without the API
    if [ -n "$FLAGGED_ID" ]; then
      mkdir -p "$ROOT/flaghold" && printf '%s\n' "$FLAGGED_ID" > "$ROOT/flaghold/$PR.$SHA"
      echo "$(date -u +%H:%M:%S) #$PR run $ID.$ATT: $OUTCOME" >> "$ROOT/vlog.txt"
      if declare -F flaghold_note >/dev/null; then flaghold_note "$ROOT" "$PR" "$SHA" "$FLAGGED_ID" || true; fi
    fi
    keep_tracked_credit_intent
    rm -f "$ROOT/done/$ID.$ATT"; return 0
  fi
  if [ -s "$W/reason.txt" ]; then
    echo "$PR" >> "$ROOT/rejected.txt"
    jq -nc --argjson pr "$PR" --arg head "$SHA" --arg r "$(head -c 300 "$W/reason.txt")" '{pr: $pr, head: $head, reason: $r}' >> "$ROOT/reasons.jsonl" 2>/dev/null || true
  fi
  # a batch rejection whose comment waits for the gate: not given yet, it comes back with the next batch pass
  if [ -e "$W/defer.flag" ]; then
    keep_tracked_credit_intent
    rm -f "$ROOT/done/$ID.$ATT"; git -C "$B" clean -fdq -- proofs reductions statements 2>/dev/null
    return 0
  fi
  [ -e "$W/rerun.flag" ] && echo "$ID" >> "$ROOT/watch.txt"   # a fault re-runs the check: same run id, next attempt
  if [ -e "$W/remerge.flag" ]; then                               # merge refused: try the same verdict again later
    keep_tracked_credit_intent
    echo $((RM + 1)) > "$ROOT/remerge/$PR"; rm -f "$ROOT/done/$ID.$ATT"
    [ "$MODE" = batch ] || echo "$ID" >> "$ROOT/watch.txt"        # a batch verdict comes back with the next pass
  fi
  # An unexpected worker failure has no terminal decision. Keep its other green
  # check eligible instead of silently retiring that backup when it gets a slot.
  if [[ $RC != 0 && ! -s "$W/reason.txt" && ! -e "$W/remerge.flag" && ! -e "$W/rerun.flag" ]]; then
    ORDER_RETRY=1
    note_review_failure "$ID.$ATT" "$W/log.txt"
    echo "$(date -u +%H:%M:%S) #$PR run $ID.$ATT: worker failed before a decision, retained for retry" >> "$ROOT/vlog.txt"
  elif [[ -e "$W/proof-fault.flag" ]]; then
    # Keep the run marker but let the census recover this exact revision.
    touch "$ROOT/done/fault.$PR.$SHA" || { ORDER_RETRY=1; return 1; }
  elif [[ ! -e "$W/remerge.flag" && ! -e "$W/rerun.flag" ]]; then
    touch "$ROOT/done/pr.$PR.$SHA" || { ORDER_RETRY=1; return 1; }
    if [[ -e "$ROOT/done/fault.$PR.$SHA" ]]; then rm -f "$ROOT/done/fault.$PR.$SHA"; fi
    rm -f "$ROOT/done/landhold.$PR.$SHA"
    echo "$(date -u +%s) $PR" >> "$ROOT/verdicts.log"
  fi
  git -C "$B" clean -fdq -- proofs reductions statements 2>/dev/null || true
}
refresh   # LAST_REFRESH stays 0: the first pass refreshes again and sees a new merger_loop.sh at once
if ! configure_durable_writer; then
  # Round 7: restarted in place, the state is this job's own (saved before the exec): save it again before the exit.
  if [[ -n ${MERGER_RESUME:-} ]]; then state_save || echo "merger: state save failed" >&2; fi
  exit 1
fi
if [[ -z ${MERGER_RESUME:-} ]]; then
  state_load || { echo "merger: checkpoint restore failed, leaving saved state intact" >&2; exit 1; }
  rm -f /tmp/oma-last-group-push.ordinary || exit 1
  # A previous runner can have published after its last checkpoint. Start the
  # spacing clock after we have exclusive ownership, even if it died on push.
  if [[ -r "$ROOT/base/.github/merger-writer-handoff" || -s "$ROOT/writer-receipt.cursor" ]]; then
    date +%s > /tmp/oma-last-group-push || exit 1
  fi
fi
# Ownership must be known before dropping a barrier left by a previous runner.
if [[ ${OMA_PUBLISHER_MIRROR:-0} != 1 ]]; then
  rm -f "$ROOT/publisher-handoff-until" || exit 1
fi
if [[ ${OMA_DEDICATED_WRITER_STORE:-} != 1 && -e "$ROOT/writer-block-main" ]] && ! publisher_requested; then
  rm -f "$ROOT/writer-block-main" || exit 1
  echo 'merger: publisher control off and no durable store; cleared stale writer-block-main'
fi
if [[ -n ${OMA_WRITER_PG_URL:-} && ${OMA_DEDICATED_WRITER_STORE:-} == 1 ]]; then
  command -v psql >/dev/null || { echo 'merger: durable writer requires psql' >&2; exit 1; }
  export OMA_WRITER_SPACING=1
  # On cold takeover the old runner has ended. Cover a late transport and
  # keep fallback closed until the durable attempt has been inspected.
  if [[ -z ${MERGER_RESUME:-} ]]; then
    date +%s > /tmp/oma-last-group-push || exit 1
  fi
  # Mirror only: match writer_publish.HANDOFF_SECONDS, even if the publisher never starts.
  # Keep an existing deadline: a restart must not renew an unfinished handoff.
  if [[ ${OMA_PUBLISHER_MIRROR:-0} == 1 && ! -e "$ROOT/publisher-handoff-until" ]]; then
    printf '%s\n' "$(( $(date +%s) + 330 ))" > "$ROOT/publisher-handoff-until.tmp" &&
      mv -f "$ROOT/publisher-handoff-until.tmp" "$ROOT/publisher-handoff-until" || exit 1
  fi
  touch "$ROOT/writer-block-main" || exit 1
  rm -f "$ROOT/writer-publisher-ready" "$ROOT/writer-stop" "$ROOT/writer-next-push"
fi
if [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 ]]; then
  # Restarted in place, review-rows/ holds the files the previous version left, which the dispatcher may have rewritten
  # with a later queue form of a stored review (tools/writer_admission.py restore_request): --resume restores those.
  if ! restore_durable_writer; then
    # Restarted in place, the state is this job's own (saved before the exec): save it again before the exit (as above).
    if [[ -n ${MERGER_RESUME:-} ]]; then state_save || echo "merger: state save failed" >&2; fi
    exit 1
  fi
  load_durable_writer_hints
fi
LAST_WRITER_SNAPSHOT=0
# As many slots as the disk holds (each has a full copy of main), keeping 3 GB free.
SZ=$(du -sm "$ROOT/base" 2>/dev/null | cut -f1); SZ=$(( ${SZ:-500} + 20 ))
HAVE=$(ls -d "$ROOT"/base_* 2>/dev/null | wc -l); FREE=$(review_disk_free) || FREE=""
MAXS=$(( (${FREE:-0} + HAVE * SZ - 3072) / SZ )); [ "$MAXS" -lt 1 ] && MAXS=1
# Sparse slot copies leave proofs/ out: count them at their real size (see review_slot_budget).
# A new sparse slot copy at its real size (proofs/ left out), with review_slot_budget's 25% growth allowance.
SPARSE_SZ=$(du -sm --exclude="$ROOT/base/proofs" "$ROOT/base" 2>/dev/null | cut -f1)
if [[ $SPARSE_SZ =~ ^[1-9][0-9]*$ ]] && (( (SPARSE_SZ + 20) * 5 / 4 < SZ )); then SPARSE_SZ=$(( (SPARSE_SZ + 20) * 5 / 4 )); else SPARSE_SZ=$SZ; fi
SPARSE_MAXS=$(review_slot_budget "$ROOT/base" "${FREE:-0}" "$SZ") && (( SPARSE_MAXS > MAXS )) && {
  echo "merger: disk for $SPARSE_MAXS sparse slots (full-copy estimate $MAXS)"; MAXS=$SPARSE_MAXS; }
[ "$SLOTS" -gt "$MAXS" ] && { echo "merger: disk for $MAXS slots only (copy of main ${SZ} MB, ${FREE} MB free)"; SLOTS=$MAXS; }
echo "merger: $SLOTS slots"
prepare_writer_checkout() {
  local dir=$1 tmp
  if [[ ! -d $dir/base/.git ]]; then
    review_disk_fits "$SZ" || return 1
    tmp=$(mktemp -d "$ROOT/writer-copy.XXXXXXXX") || return 1
    if ! (
      mkdir -p "$tmp/base" || exit 1
      ( flock -s -w 20 7 && cp -a "$ROOT/base/.git" "$tmp/base/.git" ) 7>>"$ROOT/base.lock" || exit 1
      # Build a new index on this filesystem. Copying a populated index and its
      # worktree invalidates the recorded file stats for the entire proof tree.
      rm -f -- "$tmp/base/.git/index" "$tmp/base/.git/index.lock" "$tmp/base/.git/shallow.lock" || exit 1
      timeout -k 10 180 git -C "$tmp/base" sparse-checkout set --no-cone '/*' '!/proofs/' &&
        timeout -k 10 180 git -C "$tmp/base" reset --hard -q HEAD || exit 1
      mv "$tmp" "$dir"
    ); then
      rm -rf -- "$tmp"; return 1
    fi
  fi
}
start_durable_writer() {
  local dir="$ROOT/writer-sparse" replacement="$ROOT/writer-sparse-recovery"
  [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 && -n ${OMA_WRITER_PG_URL:-} ]] || return 0
  # One replacement per runner. If disk is tight or the replacement also
  # gets stuck, the marked checkout reconciles and returns unstaged reviews.
  if [[ ${OMA_PUBLISHER_MIRROR:-} == 1 ]]; then
    # Dedicated persistent clone: never replace it with a review checkout or
    # rewind it from a lagging bundle. Keep its confirmation DB on control-off
    # recovery too. Python bootstraps it atomically.
    dir="$ROOT/publisher-mirror"
    mkdir -p "$dir" || return 1
  elif [[ -e $dir/fetch-lock-seen ]] && prepare_writer_checkout "$replacement"; then
    dir=$replacement
  else
    prepare_writer_checkout "$dir" || return 1
  fi
  # The store connection belongs to the trusted merger and its verdicts only.
  # This publisher process has private refs, index, tree and scratch files.
  python3 -I "$ROOT/base/tools/writer_publish.py" "$ROOT" "$ORDER_DIR" "$dir/base" "$REPO" "$END" \
    >> "$ROOT/merger_out.txt" 2>&1 &
  WRITER_PID=$!
}
request_durable_writer_stop() {
  [[ -n $WRITER_PID || -n $WRITER_CREDIT_PID ]] || return 0
  WRITER_STOP_DEADLINE=$(( SECONDS + $(writer_stop_wait) ))
  touch "$ROOT/writer-stop" || return 1
  rm -f "$ROOT/writer-publisher-ready"
}
wait_durable_writer() {
  local pid deadline=${WRITER_STOP_DEADLINE:-$(( SECONDS + $(writer_stop_wait) ))}
  local -a running=()
  while :; do
    running=()
    for pid in "$WRITER_PID" "$WRITER_CREDIT_PID"; do
      [[ -n $pid ]] || continue
      if kill -0 "$pid" 2>/dev/null; then running+=("$pid"); else wait "$pid" 2>/dev/null || :; fi
    done
    (( ${#running[@]} > 0 )) || return 0
    (( SECONDS < deadline )) || break
    sleep 1
  done
  # A killed writer can leave a staged attempt. Leave it and the pacing
  # clock intact so the next writer reconciles the remote refs before pushing.
  restart_log "restart: durable writer shutdown timed out; terminating publisher and credit processes"
  if ! restart_kill --term-roots "${running[@]}"; then
    restart_log "restart: durable writer processes still present after KILL; stopping without restart"
    return 1
  fi
  for pid in "${running[@]}"; do wait "$pid" 2>/dev/null || :; done
}
# C1e round 2: how long a stop waits for the durable writer / sole publisher before it is killed: at least its longest
# push kill (writer_publish.turn_kill: MERGER_PUSH_KILL scaled with the turn's width, at most PUSH_KILL_MAX, 300 s; the
# dedicated writer's merger_push_kill is at most 300 too) plus 60 s to confirm and write its receipt. 120 s (the
# base) could kill a wide push mid-transport. MERGER_WRITER_STOP_WAIT may only make it longer.
# (WRITER_PUSH_KILL_MAX and WRITER_STOP_MARGIN are not knobs: tests/test_merger_restart.sh lowers them to reach the kill.)
writer_stop_wait() {
  local wait=${MERGER_WRITER_STOP_WAIT:-120} least=$(( ${WRITER_PUSH_KILL_MAX:-300} + ${WRITER_STOP_MARGIN:-60} ))
  [[ $wait =~ ^[0-9]{1,5}$ ]] || wait=120
  (( 10#$wait >= least )) && echo "$(( 10#$wait ))" || echo "$least"
}
LLID="$$-$(date +%s%N)"; echo "$LLID" > "$ROOT/ledger_loop.id"; bash "$ROOT/base/tools/ledger_post.sh" loop "$LLID" & LLOOP=$!
SPOOL="$ROOT/spool"; mkdir -p "$SPOOL"; touch watch.txt pending.txt
spool() { local F="$SPOOL/.c.$BASHPID.$(date +%s%N)"; cat > "$F"
  if [[ -f "$ROOT/base/.github/merger-retry" ]]; then
    if ! OMA_RETRY_ROOT="$ROOT" python3 -I "$ROOT/base/tools/merger_retry.py" ingest "$F"; then
      # Preserve startup discovery for a later tick; normal completed rows must
      # still reach the dispatcher when the retry ledger is unavailable.
      cp "$F" "$F.retry" && mv "$F.retry" "$ROOT/retry-ingest.${F##*/}" || rm -f "$F.retry"
      echo "merger: retry ingestion deferred; completed spool retained" >&2
    fi
  fi
  [ -s "$F" ] && mv "$F" "${F/\/.c./\/c.}" || rm -f "$F"
}
# The work is split in three processes, so that polling never leaves a slot idle:
# - fast_poll: the check-proof runs that left the in-progress list, and the watched ones (every ~15 s);
# - slow_poll: the 10-minute scan, the batch checker's verdicts, old verdict jobs, requeued runs, credits to resend,
#   the pending list for the site, the backlog pass and the saved state;
# - the dispatcher (this shell): merges what the pollers found into the queue (oldest pull request first) and keeps
#   every slot busy; it also refreshes main and restarts in place on a new version of this script.
poll_finished_runs() {
  local id row sha attempt rest page status misses before expiry extra
  local -a departed=() statuses=(success)
  local -A listed=() expected=()
  mapfile -t departed < <(comm -23 prev_ids now_ids)
  misses=${#departed[@]}
  # Look up only the exact attempts that have just left the in-progress list.
  # Success and failure have separate listings. A short-lived marker enables
  # one failure page when at least four departures still need direct reads.
  if (( misses >= 4 )); then
    if [[ ! -e "$ROOT/budget_low" && -r "$ROOT/base/.github/merger-failure-page" ]] &&
        read -r expiry extra < "$ROOT/base/.github/merger-failure-page" &&
        [[ -z $extra && $expiry =~ ^[1-9][0-9]{9}$ ]] && (( ${EPOCHSECONDS:-$(date -u +%s)} < expiry )); then
      statuses+=(failure)
    fi
    for id in "${departed[@]}"; do
      [[ $id =~ ^[0-9]+$ ]] && expected[$id]=""
    done
    while IFS=$'\t' read -r id sha attempt rest; do
      [[ $id =~ ^[0-9]+$ && ${expected[$id]+departed} ]] && expected[$id]="$sha.$attempt"
    done < prev_inprog.tsv
    for status in "${statuses[@]}"; do
      (( misses >= 4 )) || break
      before=$misses
      page=$(gh api "repos/$REPO/actions/workflows/check-proof.yml/runs?status=$status&per_page=100" \
        --jq ".workflow_runs[] | select(.status == \"completed\" and .conclusion == \"$status\") | $JQ_RUN" 2>/dev/null) || break
      while IFS= read -r row; do
        IFS=$'\t' read -r id sha attempt rest <<< "$row"
        if [[ $id =~ ^[0-9]+$ && ${expected[$id]:-} == "$sha.$attempt" && -z ${listed[$id]:-} ]]; then
          listed[$id]=$row
          misses=$(( misses - 1 ))
        fi
      done <<< "$page"
      if [[ $status == failure ]]; then
        echo "$(date -u +%H:%M:%S) finished checks: one failure page served $(( before - misses )) of $before remaining reads" >> "$ROOT/merger_out.txt"
      fi
    done
  fi
  for id in "${departed[@]}"; do
    if [[ -n ${listed[$id]:-} ]]; then
      printf '%s\n' "${listed[$id]}"
    else
      # A failed read prints GitHub's error body on stdout (--jq does not apply to it): only a good answer is passed on.
      if row=$(gh api "repos/$REPO/actions/runs/$id" --jq "select(.status == \"completed\" and .conclusion != \"cancelled\") | $JQ_RUN" 2>/dev/null); then
        [[ -z $row ]] || printf '%s\n' "$row"
      else
        echo "$id" >> watch.txt
      fi
    fi
  done
}
# The watched runs (watch.txt): only a check-proof run id names a run. A batch row id (b<n>-<head>, put there when a
# rejection comment was refused) answers 404, and the error body, printed on stdout without a newline, was glued to the
# next spooled row: on 30 Nov three such bodies took the row of run 46441276222 (#157494) with them.
poll_watched_runs() {
  local WID WROW
  for WID in $(sort -u watch.cur); do
    [[ $WID =~ ^[1-9][0-9]*$ ]] || continue
    if WROW=$(gh api "repos/$REPO/actions/runs/$WID" --jq "select(.status == \"completed\" and .conclusion != \"cancelled\") | $JQ_RUN" 2>/dev/null) &&
        [[ -n $WROW ]]; then
      printf '%s\n' "$WROW"
    fi
  done
}
fast_poll() {
  while [ "$(date -u +%s)" -lt "$END" ]; do
    local T=$(date -u +%s); app_token; budget
    { gh api --paginate "repos/$REPO/actions/workflows/check-proof.yml/runs?status=in_progress&per_page=100" --jq ".workflow_runs[] | $JQ_RUN" > inprog.tsv 2>/dev/null || cp prev_inprog.tsv inprog.tsv
      # A changing Actions listing can repeat a run across its page boundary.
      cut -f1 inprog.tsv | sort -u > now_ids; cut -f1 prev_inprog.tsv | sort -u > prev_ids
      poll_finished_runs
      mv inprog.tsv prev_inprog.tsv
      mv watch.txt watch.cur 2>/dev/null || : > watch.cur; touch watch.txt
      poll_watched_runs
    } | spool
    local L=$(( 15 - $(date -u +%s) + T )); [ "$L" -gt 0 ] && sleep "$L"
  done
}
backlog_due() {
  local every=900
  [[ ! -s queue.tsv ]] || every=3600
  (( NOW - LAST_BACKLOG >= every && NOW - LAST_BACKLOG_COPY >= 60 )) &&
    [[ ! -e "$ROOT/writer-has-claims" && ! -e "$ROOT/writer-block-main" ]] &&
    { [[ -z "$BPID" ]] || ! kill -0 "$BPID" 2>/dev/null; } && ! backlog_pass_pid > /dev/null &&
    ! pgrep -f -- "$ROOT/backlog/base/tools/backlog_pass.sh" > /dev/null 2>&1 &&
    [[ ! -e "$ROOT/backlog.stop" ]]   # (a stop was asked for: backlog_pass_stop)
}
backlog_ready() {
  local rem
  # Skip the GitHub read on ineligible ticks. Queue and writer state can change
  # during a slow request, so check both again before attempting the copy.
  backlog_due || return 1
  read -r rem _ < <(remaining) && [[ $rem =~ ^[0-9]+$ ]] && [ "$rem" -gt 1500 ] && backlog_due
}
slow_poll() {
  local LAST_WRITER_RECEIPTS=0
  local LAST_SCAN=0 LAST_BATCH=0 LAST_OLD=0 OLDJOBS=1 LAST_CREDIT=0 LAST_SUCC=0 LAST_DEPLOY=0 LAST_BCHK=0 DEP="" DCH=0 N="" P="" SUCC_N="" LAST_LAT=0 LAT="" LATS="" LATC="" REQ_SHA="" CPID="" NOW B LAST_PROP=0 LAST_REVIEW_VOTE=0 RV_EVERY=1800 RV_MAX=1200 RV_RUN=0 LAST_BACKLOG_COPY=0 LAST_REDO=0 LAST_BACKFILL=0 BFPID=""
  while [ "$(date -u +%s)" -lt "$END" ]; do
    NOW=$(date -u +%s)
    if [[ -f "$ROOT/base/.github/merger-retry" ]]; then
      merger_retry_tick || echo "merger: retry dispatcher deferred" >&2
    fi
    if [ $(( NOW - LAST_SCAN )) -ge 600 ]; then LAST_SCAN=$NOW; scan 10800 | spool; fi
    # Latency watch (28 Nov: /solved was slow again): every 30 minutes one cold render of /solved (a random _lat
    # parameter bypasses the page cache). Over 3 s: a line in the vlog and one GitHub issue "Slow page: /solved" (a new
    # one only when none is open). No paging, no retry storm: one GET per half hour.
    if [ -n "${GITHUB_RUN_ID:-}" ] && [ $(( NOW - LAST_LAT )) -ge 1800 ]; then
      LAST_LAT=$NOW
      LAT=$(curl -s -o /dev/null -m 30 -w '%{http_code} %{time_total}' "${OMA_SITE:-https://lefttosolve.com}/solved?_lat=$RANDOM$RANDOM" 2>/dev/null || echo "000 30")
      LATS=${LAT#* }; LATC=${LAT%% *}
      if [ "$LATC" != 200 ] || awk -v t="$LATS" 'BEGIN { exit !(t > 3) }'; then
        echo "$(date -u +%H:%M:%S) latency watch: /solved cold render $LATS s (HTTP $LATC)" >> "$ROOT/vlog.txt"
        SUCC_N=$(GH_TOKEN="$GH_TOKEN_BASE" timeout 60 "$GH_BIN" api "repos/$REPO/issues?state=open&creator=github-actions%5Bbot%5D&per_page=100" \
          --jq '[.[] | select(.pull_request == null and .title == "Slow page: /solved")] | length' 2>/dev/null)
        [ "$SUCC_N" = 0 ] && GH_TOKEN="$GH_TOKEN_BASE" timeout 60 "$GH_BIN" api -X POST "repos/$REPO/issues" -f title="Slow page: /solved" \
          -f body="The merger's latency watch measured a cold render of https://lefttosolve.com/solved (page cache bypassed) at ${LATS} s, HTTP ${LATC}, at $(date -u +%FT%TZ) (threshold 3 s). It checks every 30 minutes and opens no new issue while this one is open." >/dev/null 2>&1 || true
      fi
    fi
    # The successor: GitHub's schedule (*/20) can stay silent for hours under load (none from 10:35 to 15:20 on
    # 28 November, so the merger that ended at 15:08 had no successor and nothing merged until one was started by hand).
    # In its last 65 minutes this merger asks for one itself (workflow_dispatch, with the workflow's own token), every 15
    # minutes while no other merger job is queued or running; the new job waits on standby as usual.
    if [ -n "${GITHUB_RUN_ID:-}" ] && [ $(( END - NOW )) -lt 3900 ] && [ $(( NOW - LAST_SUCC )) -ge 900 ]; then
      LAST_SUCC=$NOW
      SUCC_N=$(GH_TOKEN="$GH_TOKEN_BASE" timeout 60 "$GH_BIN" api "repos/$REPO/actions/workflows/backlog.yml/runs?per_page=30" \
        --jq "[.workflow_runs[] | select(.id != $GITHUB_RUN_ID and .status != \"completed\")] | length" 2>/dev/null)
      if [ "$SUCC_N" = 0 ]; then
        GH_TOKEN="$GH_TOKEN_BASE" timeout 60 "$GH_BIN" api -X POST "repos/$REPO/actions/workflows/backlog.yml/dispatches" -f ref=main >/dev/null 2>&1 \
          && echo "merger: successor requested ($(( (END - NOW) / 60 )) min left)" || echo "merger: successor request refused"
      fi
    fi
    # The deploy: this merger pushes with GITHUB_TOKEN, and such pushes do not trigger push workflows, so merged
    # statements reach the site only with the next human push (none from 23:02 to 00:45 on 29-30 November: 107 statement
    # merges undeployed) and deploy-cloudflare's schedule fired once in its first 6 hours (00:46, 30 Nov). Every hour
    # (30 Nov: each deploy re-imports the whole D1 catalogue, and Cloudflare costs rose), when statements/, data/ or
    # content/ changed on main since the last deploy started and no deploy is queued or running, ask for one (a run queued over 2 h ago is
    # ignored: a dispatched run of 29 Nov, 18:44, stayed "queued" with no job all night without holding the group).
    if [ -n "${GITHUB_RUN_ID:-}" ] && [ $(( NOW - LAST_DEPLOY )) -ge 3600 ]; then
      LAST_DEPLOY=$NOW
      DEP=$(GH_TOKEN="$GH_TOKEN_BASE" timeout 60 "$GH_BIN" api "repos/$REPO/actions/workflows/deploy-cloudflare.yml/runs?per_page=20" \
        --jq '(if any(.workflow_runs[]; .status != "completed" and (.created_at | fromdateiso8601) > now - 7200) then "busy" else ([.workflow_runs[] | select(.conclusion == "success") | .created_at] | first // "none") end)' 2>/dev/null) || DEP=""
      if [[ "$DEP" =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T ]]; then
        DCH=0
        for P in statements data content; do
          N=$(GH_TOKEN="$GH_TOKEN_BASE" timeout 60 "$GH_BIN" api "repos/$REPO/commits?sha=main&path=$P&since=$DEP&per_page=1" --jq 'length' 2>/dev/null)
          [[ "$N" =~ ^[1-9] ]] && { DCH=1; break; }
        done
        [ "$DCH" = 1 ] && { GH_TOKEN="$GH_TOKEN_BASE" timeout 60 "$GH_BIN" api -X POST "repos/$REPO/actions/workflows/deploy-cloudflare.yml/dispatches" -f ref=main >/dev/null 2>&1 \
          && echo "merger: deploy requested (catalogue changed since $DEP)" || echo "merger: deploy request refused"; }
      fi
    fi
    # The batch checker: its schedule is dropped under load (no run 02:53-07:45 UTC on 30 Nov), and it alone answers
    # PRs whose check-proof run never happened. Every 5 minutes, one read; a dispatch only when none is queued or
    # running and the last one started over 30 minutes ago (tools/merger_batch_dispatch.sh).
    if [ -n "${GITHUB_RUN_ID:-}" ] && [ $(( NOW - LAST_BCHK )) -ge 300 ]; then
      LAST_BCHK=$NOW; request_batch_check "$NOW" | tee -a "$ROOT/vlog.txt"
    fi
    if [ -f base/tools/batch_verdicts.sh ] && [ $(( NOW - LAST_BATCH )) -ge 300 ]; then
      # three hours back even after a hand-over: a queue lost with the previous merger is found again (cheaply: verdicts
      # of pull requests merged or closed since are dropped without an API call)
      LAST_BATCH=$NOW; ROOT="$ROOT" START="$START" FLOOR=$(( START - 10800 )) timeout 240 bash base/tools/batch_verdicts.sh 2>> batchv.log | spool || true
    fi
    # verdict jobs queued by the old per-proof trigger still run: leave their commits to them (no double report)
    if [ "$OLDJOBS" = 1 ] && [ $(( NOW - LAST_OLD )) -ge 300 ]; then
      LAST_OLD=$NOW
      gh api --paginate "repos/$REPO/actions/workflows/verdict.yml/runs?status=queued&per_page=100" \
        --jq '.workflow_runs[] | select(.event == "workflow_run") | .head_sha' > pending.new 2>/dev/null || echo x >> pending.new
      mv pending.new pending.txt; [ -s pending.txt ] || OLDJOBS=0
    fi
    # runs that earlier versions lost (base/tools/requeue.tsv, same columns plus a mode): queued once per version of it
    if [ -s base/tools/requeue.tsv ] && [ "$(sha1sum base/tools/requeue.tsv | cut -d' ' -f1)" != "$REQ_SHA" ]; then
      REQ_SHA=$(sha1sum base/tools/requeue.tsv | cut -d' ' -f1); grep -v '^#' base/tools/requeue.tsv | spool
      echo "merger: requeued $(grep -vc '^#' base/tools/requeue.tsv) runs"
    fi
    # heads listed in base/.github/merger-redo.tsv: their verdict is given again, once (tools/merger_order.sh)
    if [ -s base/.github/merger-redo.tsv ] && [ $(( NOW - LAST_REDO )) -ge 60 ]; then LAST_REDO=$NOW; release_redo_heads "$NOW"; fi
    # 13 Dec: the switch expired on 28 Nov but this recovery kept polling every 2 minutes (ls-remote timeouts under
    # throttling): poll while the switch is live or expired less than a day ago (receipts written then are recovered)
    if (( NOW - LAST_WRITER_RECEIPTS >= 120 )) && writer_receipts_recent "$NOW"; then
      LAST_WRITER_RECEIPTS=$NOW
      # C1e round 1: bounded at 90 s (group_receipt.RECOVER_BOUND; 45 before), with the receipts read by one cat-file;
      # the 2048-deep read past a full 512 window only while the switch is live (in the day after it, the base's reads).
      RECEIPTS_DEEP=(); writer_receipts_recent "$NOW" 0 && RECEIPTS_DEEP=(deep)
      if ! timeout -k 3 90 flock -w 5 "$ROOT/writer-receipt.lock" python3 -I "$ROOT/base/tools/group_receipt.py" recover \
           "$ROOT/base" "$ROOT/credit_todo.txt" "$ROOT/writer-receipt.cursor" "${RECEIPTS_DEEP[@]}" >> "$ROOT/merger_out.txt"; then
        echo "$(date -u +%H:%M:%S) writer receipts: recovery delayed" >> "$ROOT/merger_out.txt"
      fi
    fi
    # credits the site did not record (it answered an error): retry every 10 minutes, at most 5 minutes per pass
    if { [ -s "$CREDIT_RETRY_FILE" ] || [ -s "$ROOT/credit_todo.txt" ]; } &&
       [ $(( NOW - LAST_CREDIT )) -ge 600 ] && { [ -z "$CPID" ] || ! kill -0 "$CPID" 2>/dev/null; }; then
      LAST_CREDIT=$NOW
      timeout 300 flock -n "$ROOT/credit-retry.lock" python3 -I "$ROOT/base/tools/credit_retries.py" retry &
      CPID=$!
    fi
    # One-shot credit backfill (base/.github/merger-credit-backfill, tools/credit_backfill.py): merged pull requests
    # missing from the ledger, at most 5 every 10 minutes, never while the budget is low. Its own state file
    # (credit_backfill.state, in the checkpoint); the retry inbox above is never touched.
    if [[ -r "$ROOT/base/.github/merger-credit-backfill" && -f "$ROOT/base/tools/credit_backfill.py" &&
          ! -e "$ROOT/budget_low" ]] && (( NOW - LAST_BACKFILL >= 600 )) &&
       { [[ -z $BFPID ]] || ! kill -0 "$BFPID" 2>/dev/null; }; then
      LAST_BACKFILL=$NOW
      timeout -k 5 300 python3 -I "$ROOT/base/tools/credit_backfill.py" "$ROOT" >> "$ROOT/merger_out.txt" 2>&1 &
      BFPID=$!
    fi
    # community problem proposals (tools/proposal_vote.py) and review reports (tools/review_vote.py): the tallies run here every 30 minutes, because the separate
    # proposals.yml schedule waits behind the proof checks in the runner queue and its scheduled runs were never started
    # (29 Nov). Same trusted rules: it reads the proposed file through the API and never runs pull request code.
    # Review reports run first, with their own time limit (30 Nov: one `timeout 900` for all three cut review_vote.py
    # every pass, and its block-buffered output was lost with it). review_vote stops by itself after MAX_SECONDS and
    # reads reports that can be decided now first. `-u` because -I ignores PYTHONUNBUFFERED; `sed -u` for live lines.
    # 1260 + 300 s stays under the 30-minute interval (review_vote is time-bound: ~60 recordings per 840 s); flock -n skips a pass while the previous one still runs.
    # 13 Dec: the review pass held GitHub's git backend for 20 minutes of every 30 (1,011 'gitmon refuses' 429s, 7,268
    # empty answers, 0 findings recorded in 18 passes) while the merger's own fetches slowed to 150-230 s. Trusted
    # switch on main: .github/merger-review-vote = "every <seconds 600-86400> <max seconds 60-1200>" or "off" (no
    # review pass; proposals still run every 30 minutes). Absent or malformed: every 1800 s, 1200 s, as before.
    # The pass is started from this 30-minute block, so "every" counts in its ticks (2400 runs every 3600 s).
    if [ -n "${GITHUB_RUN_ID:-}" ] && [ -f "$ROOT/base/tools/proposal_vote.py" ] && [ $(( NOW - LAST_PROP )) -ge 1800 ]; then
      LAST_PROP=$NOW; RV_RUN=0; read -r RV_EVERY RV_MAX < <(review_vote_schedule)
      if (( RV_EVERY > 0 && NOW - LAST_REVIEW_VOTE >= RV_EVERY )); then RV_RUN=1; LAST_REVIEW_VOTE=$NOW; fi
      ( GH_TOKEN="$GH_TOKEN_BASE" REPO="$REPO" PYTHONUNBUFFERED=1 RV_RUN=$RV_RUN RV_MAX=$RV_MAX timeout 1560 flock -n "$ROOT/proposals.lock" sh -c '
          [ "$RV_RUN" = 1 ] && [ -f "$0/base/tools/review_vote.py" ] && REVIEW_VOTE_STATE="$0/review_vote_state.json" MAX_SECONDS=$RV_MAX timeout $(( RV_MAX + 60 )) python3 -I -u "$0/base/tools/review_vote.py" 2>&1 | sed -u "s/^/reviews: /"
          timeout 300 sh -c '"'"'
            PROPOSAL_VOTE_STATE="$0/proposal_vote_state.json" MAX_SECONDS=270 MAX_WRITES=25 python3 -I -u "$0/base/tools/proposal_vote.py" 2>&1 | sed -u "s/^/proposals: /"'"'"' "$0"' "$ROOT" ) &
    fi
    # backlog: only when no pass is running and with budget to spare for the verdicts; every 15 minutes while the
    # verdict queue is empty, and at least once an hour otherwise (29 Nov: the queue never empties at ~14,000 pull
    # requests, so the pass had not run since 27 Nov and ~470 labelled pull requests waited for nobody)
    if backlog_ready; then
      LAST_BACKLOG_COPY=$NOW; B="$ROOT/backlog"
      if ( flock -w 300 7 && rm -rf "$B" && review_disk_fits "$SZ" &&
            mkdir -p "$B" && cp -a "$ROOT/base" "$B/base" ) 7> "$ROOT/base.lock"; then
        LAST_BACKLOG=$NOW
        # Round 2: the pass is recorded in BACKLOG_PID_FILE for the main loop (a restart's stop_pollers TERMs this
        # subshell: the TERM waits until the record is written, so no pass is ever started and left unrecorded).
        BL_TERM=0; trap 'BL_TERM=1' TERM
        ( trap - TERM; cd "$B" && BACKLOG_STOP_FILE="$BACKLOG_STOP_FILE" LANES=1 BACKLOG_REUSE_BASE=1 BACKLOG_MIN_BUDGET=800 timeout 3000 bash "$B/base/tools/backlog_pass.sh" 2>&1 |
          grep --line-buffered -E "merged|batch|done:|budget" | sed -u 's/^/backlog: /' | tee -a "$ROOT/merger_out.txt" ) &
        BPID=$!
        backlog_pass_record "$BPID" || echo "$(date -u +%H:%M:%S) backlog: could not record the pass ($BPID)" >> "$ROOT/merger_out.txt"
        trap - TERM; if (( BL_TERM )); then exit 0; fi
      fi
    fi
    [ $(( NOW - LAST_STATE )) -ge 120 ] && state_save
    sleep 10
  done
}
pending_poll() {
  # Keep slow listings off the checkpoint and artifact poller. On restart the
  # poller is stopped with its peers. Its temporary files belong to this run.
  umask 077
  PENDING_WORK=$(mktemp -d "$ROOT/pending-publish.XXXXXXXX") || return
  trap 'rm -rf -- "$PENDING_WORK"' EXIT
  cd "$PENDING_WORK" || return
  while (( $(date -u +%s) < END )); do
    if publish_pending; then sleep 900; else sleep 180; fi
  done
}
pending_poll & PNPID=$!
fast_poll & FPID=$!
slow_poll & SPPID=$!
if declare -F merger_hz1_start >/dev/null; then merger_hz1_start; fi   # (MERGER_CHECK shadow or hz1 with its key only)
stop_pollers() { kill "$FPID" "$SPPID" "$PNPID" 2>/dev/null; wait "$FPID" "$SPPID" "$PNPID" 2>/dev/null; if declare -F merger_hz1_stop >/dev/null; then merger_hz1_stop; fi; }
mapfile -t QL < <(awk 'NF' queue.tsv); QI=0; LAST_MERGE=0; LAST_QSAVE=0; LATE_RESTART=0
while [ "$(date -u +%s)" -lt "$END" ]; do
  NOW=$(date -u +%s)
  if [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 && -n ${OMA_WRITER_PG_URL:-} ]]; then
    if [[ -z $WRITER_PID ]] || ! kill -0 "$WRITER_PID" 2>/dev/null; then
      if (( NOW >= ${WRITER_RESTART_AFTER:-0} )); then
        WRITER_RESTART_AFTER=$(( NOW + 30 ))
        start_durable_writer || echo 'merger: durable writer checkout is unavailable' >&2
      fi
    fi
    if [[ ! -e "$ROOT/budget_low" ]] && (( NOW - LAST_WRITER_CREDIT >= 20 )) &&
       { [[ -z $WRITER_CREDIT_PID ]] || ! kill -0 "$WRITER_CREDIT_PID" 2>/dev/null; }; then
      LAST_WRITER_CREDIT=$NOW
      timeout -k 3 130 python3 -I "$ROOT/base/tools/writer_credit.py" "$ROOT" >> "$ROOT/merger_out.txt" 2>&1 &
      WRITER_CREDIT_PID=$!
    fi
  fi
  REFRESH_EVERY=120
  if declare -F intake_refresh_every >/dev/null; then
    INTAKE_REFRESH_EVERY=""; intake_refresh_every "$NOW" >/dev/null || :; REFRESH_EVERY=${INTAKE_REFRESH_EVERY:-120}
  fi
  if (( NOW - LAST_REFRESH >= REFRESH_EVERY && NOW >= REFRESH_RETRY_AT )) && dispatcher_refresh; then
    TKO=$(cat base/tools/merger_takeover 2>/dev/null | tr -cd '0-9')
    if [ -n "$TKO" ] && [ "$START" -lt "$TKO" ] && [ -n "${GITHUB_RUN_ID:-}" ]; then
      echo "merger: takeover asked on main: handing over to the newer job"; break
    fi
    if merger_version_changed ||
       [[ ${WRITER_REQUESTED:-0} == 1 && ${OMA_DEDICATED_WRITER_STORE:-} != 1 ]]; then
      echo "merger: new version on main, restarting in place"
      # Checkpoints keep running during the drain. The dispatcher admits no new rows here.
      if ! (printf '%s\n' "${QL[@]:$QI}" | awk 'NF' > queue.tmp && mv queue.tmp queue.tsv); then
        restart_log "restart: could not save the remaining queue"
        continue
      fi
      if ! request_durable_writer_stop; then
        restart_log "restart: could not request durable writer stop"
        continue
      fi
      backlog_pass_request_stop   # (the pass winds down during the drain; none starts in it)
      restart_drain; stop_pollers
      # C1e: a running backlog pass sourced the old merger_spacing.sh (it reads the publisher control before each API
      # merge with that copy): it stops with the old version; the new one starts its own pass later. Round 2: read from
      # BACKLOG_PID_FILE (slow_poll, which started it, is a subshell: its BPID never reached this loop). A pass still
      # alive after the kill keeps its record, so the new version starts no second pass over its checkout.
      # Round 7: the checkpoints stopped with the pollers: save before the wait, so a late restart that runs out of
      # time (or a new version that cannot read the writer ownership) keeps the state. The wait has the shutdown's
      # end-of-job cap (END + MERGER_FINAL_DRAIN_AFTER_END + 60, 5 s at least).
      state_save || restart_log "restart: could not save the state before the backlog pass's stop"
      backlog_pass_stop "restart" $(( END + ${MERGER_FINAL_DRAIN_AFTER_END:-1350} + 60 )) || :
      wait_durable_writer || exit 1
      # Round 8: past END the new version would not finish its start-up and the final saves within the job's 1800 s
      # after END (the waits above can take until END + 1410): shut down here instead. Pollers, writer and backlog pass
      # are already stopped (LATE_RESTART skips that part of the shutdown); the final drain and the saves still run.
      if (( $(date -u +%s) >= END )); then
        restart_log "restart: the wait ended past END; shutting down instead of the exec"
        LATE_RESTART=1; break
      fi
      export MERGER_RESUME=1 MERGER_START=$START MERGER_END=$END MERGER_BPID="" MERGER_LAST_BACKLOG=$NOW MERGER_INITIAL_BACK=$INITIAL_BACK
      restart_log "restart: exec new version"
      exec bash "$SELF"
    fi
  fi
  # what the pollers found joins the queue, oldest pull request first (every 5 s at most: the sort reads the whole queue)
  if [ $(( NOW - LAST_MERGE )) -ge 5 ] && ls "$SPOOL"/c.* >/dev/null 2>&1; then
    LAST_MERGE=$NOW; ls "$SPOOL"/c.* > spool.list || continue
    queue_input spool.list | awk -F'\t' 'NF >= 6 && !seen[$1]++' > all.tsv || continue
    # A paginated list of open PRs can omit an open head while other PRs
    # merge between pages. The verdict worker reads its PR directly.
    DROPPED=0
    # Keep distinct heads eligible, including a head restored by a force-push.
    if ! rank_merger_queue || ! load_sorted_merger_queue; then
      echo "$(date -u +%H:%M:%S) queue: ordering failed, keeping the current queue and incoming rows" >> "$ROOT/merger_out.txt"
    fi
    [ "$DROPPED" -gt 0 ] && echo "$(date -u +%H:%M:%S) queue: dropped $DROPPED duplicate check runs, ${#QL[@]} left" >> "$ROOT/merger_out.txt"
    # one line for the runs that would only have been held again for a flagged statement (tools/merger_pick.sh)
    if [[ ${FLAG_SKIPPED:-0} =~ ^[1-9][0-9]*$ ]]; then
      echo "$(date -u +%H:%M:%S) queue: $FLAG_SKIPPED runs still held for a flagged statement (nothing changed on main since their hold), not dispatched" >> "$ROOT/vlog.txt"
    fi
  fi
  # every free slot takes the next item at once
  if [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 ]] && (( NOW - LAST_WRITER_SNAPSHOT >= 10 )); then
    LAST_WRITER_SNAPSHOT=$NOW
    if python3 -I "$ROOT/base/tools/writer_admission.py" snapshot "$ROOT"; then
      load_durable_writer_hints
    fi
  fi
  review_order_mode; finish_trial_mode
  review_coalescing_mode
  if (( NOW - LAST_ORDER_RETRY >= 60 )) && [[ ! -e "$ROOT/budget_low" ]]; then
    LAST_ORDER_RETRY=$NOW
    if compgen -G "$ORDER_ROWS/[!.]*" >/dev/null; then
      python3 -I "$ROOT/base/tools/merger_turn.py" recover "$ROOT" "$NOW" "${SLOT_ROW[@]}"
    fi
  fi
  review_worker_target "$NOW"
  HANDOFF_LIMIT=0
  if [[ "$OMA_ORDER_MODE" = use && -r "$ROOT/base/.github/merger-writer-handoff" ]] && (( TARGET_SLOTS == SLOTS )); then
    HANDOFF_LIMIT=$(handoff_limit "$ROOT" "$NOW") || HANDOFF_LIMIT=0
  fi
  HANDOFF_SLOTS=$(( TARGET_SLOTS < MAXS ? MAXS - TARGET_SLOTS : 0 ))
  (( HANDOFF_SLOTS <= HANDOFF_LIMIT )) || HANDOFF_SLOTS=$HANDOFF_LIMIT
  LIVE_SLOT_LIMIT=$(( TARGET_SLOTS + HANDOFF_SLOTS ))
  HIGH_SLOT=$(( ${HIGH_SLOT:-0} > LIVE_SLOT_LIMIT ? HIGH_SLOT : LIVE_SLOT_LIMIT ))
  finish_slot_sync
  reclaim_review_disk
  running_reviews
  if declare -F github_backoff_update >/dev/null; then
    NOW=$(date -u +%s)   # read the clock here: NOW can be 20 s old, the length of a fail-fast pause
    github_backoff_update "$NOW" "$TARGET_SLOTS"
    if declare -F github_failfast_update >/dev/null; then github_failfast_update "$NOW"; fi
    trim_git_reads
  fi
  if declare -F intake_batch >/dev/null; then intake_batch "$NOW" || :; fi
  NEW_CHECKOUT=0
  for (( i=1; i<=HIGH_SLOT; i++ )); do
    if [ -n "${SPID[$i]:-}" ] && kill -0 "${SPID[$i]}" 2>/dev/null; then continue; fi
    [ -n "${SPID[$i]:-}" ] && wait "${SPID[$i]}" 2>/dev/null; SPID[$i]=""
    if [[ -n ${SLOT_TICKET[$i]:-} ]]; then
      rm -f -- "${SLOT_TICKET[$i]}" "${SLOT_TICKET[$i]}.path" "${SLOT_TICKET[$i]}.path.tmp" "${SLOT_TICKET[$i]}.row"
    fi
    unset "SLOT_HEADS[$i]" "SLOT_TICKET[$i]" "SLOT_ROW[$i]" "SLOT_FAST[$i]"
    (( QI < ${#QL[@]} && NOW >= ORDER_ADMIT_AFTER )) && can_admit_review_slot "$i" || continue
    # While GitHub fails most worker reads, admit fewer reviews and pause (tools/merger_backoff.sh)
    if declare -F github_backoff_admits >/dev/null && ! github_backoff_admits "$NOW"; then continue; fi
    # Read the live clock only for a slot that could start work.
    # 13 Dec: no new review in the last MERGER_ADMIT_STOP_BEFORE_END seconds (180: two 90 s GitHub reads of a worker's
    # preparation come before its 1200 s limit starts), so every worker ends before the final drain's deadline
    [[ -z ${END:-} ]] || (( $(date -u +%s) < END - ${MERGER_ADMIT_STOP_BEFORE_END:-180} )) || continue
    ready_review_slot "$i" || continue
    # intake reads limited lately: fewer admissions a minute (tools/merger_intake.sh, while its switch is on); the
    # token is taken only once the review starts (intake_bucket_take, below)
    if declare -F intake_bucket_admits >/dev/null && ! intake_bucket_admits "$NOW"; then continue; fi
    PICKED_HEAD=""; PICKED_SETTLED=0
    if [[ "$OMA_ORDER_MODE" = use ]] || (( COALESCE_REVIEWS || ${#HELD_BATCH_ROWS[@]} || ${#DURABLE_WRITER_HEADS[@]} )); then pick_merger_row || continue; fi
    ROW=${QL[$QI]}
    IFS=$'\t' read -r ID SHA ATT URL UPD CONC TITLE MODE <<< "$ROW"; QI=$((QI + 1))
    [ -e "done/$ID.$ATT" ] && continue
    if [[ ! "$ID.$ATT" =~ ^[A-Za-z0-9][A-Za-z0-9_.-]*$ ]]; then
      # A row whose id cannot name a turn or a done/ marker was never a real run (30 Nov: a GitHub 404 body glued
      # to a batch row id). Deferring it paused every admission for 30 s, again and again, once it reached the
      # head of the queue. It is dropped: a real head still in need of a verdict is found again by the scans.
      echo "$(date -u +%H:%M:%S) queue: dropped a malformed row: $(printf '%s' "$ROW" | tr '\t' ' ' | cut -c1-160)" >> "$ROOT/merger_out.txt"
      i=$(( i - 1 )); continue   # this slot takes the next row in the same pass
    fi
    if (( PICKED_SETTLED )) || {
      [[ $MODE == batch && $ATT == 3 && ( $CONC == success || $CONC == failure ) ]] &&
        canonical_batch_identity "$ID" "$SHA" "$URL" "$TITLE" &&
        [[ -f "$ROOT/done/pr.${TITLE#batch #}.$SHA" ]]
    }; then
      # An independent worker has delivered this exact PR and head. The old
      # run can retire even when its artifact is unavailable on a cold runner.
      # A row with a saved review row or file turn (a given-up filing-order turn) goes through a worker instead,
      # which retires both (tools/merger_order.sh), so no stale file turn blocks the path.
      if [[ ! -e "${ORDER_ROWS:-$ROOT/review-rows}/$ID.$ATT" && ! -e "$ROOT/writer-turns/$ID.$ATT" &&
            ! -f "${ORDER_ROWS:-$ROOT/review-rows}/.credit/$ID.$ATT" ]]; then
        touch "done/$ID.$ATT" || { QI=$((QI - 1)); break; }
        i=$(( i - 1 )); continue
      fi
    fi
    if ! can_admit_review_slot "$i"; then QI=$(( QI - 1 )); break; fi
    if defer_manually_held_batch "$ID" "$SHA" "$ATT" "$URL" "$TITLE" "$MODE" "$i"; then
      # Like a held worker, leave the run eligible for the next batch scan.
      i=$(( i - 1 )); continue
    fi
    if ! reserve_merger_turn "$ROW" "$ID.$ATT"; then
      # A worker without a saved row could disappear on failure or handover.
      QI=$((QI - 1)); ORDER_ADMIT_AFTER=$((NOW + 30))
      if [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 ]]; then ORDER_ADMIT_AFTER=$((NOW + 2)); fi
      echo "$(date -u +%H:%M:%S) review admission deferred: unable to save the queue row" >> "$ROOT/merger_out.txt"
      break
    fi
    if ! touch "done/$ID.$ATT"; then
      exec {ORDER_FD}>&-
      rm -f -- "$OMA_ORDER_TICKET" "$OMA_ORDER_TICKET.row"
      QI=$((QI - 1)); ORDER_ADMIT_AFTER=$((NOW + 30))
      echo "$(date -u +%H:%M:%S) review admission deferred: unable to mark the run in progress" >> "$ROOT/merger_out.txt"
      break
    fi
    if [[ $OMA_ORDER_MODE != off && $MODE == batch && $ATT == 3 && $CONC == success && -s $ROOT/batch/$ID/order.json ]] &&
        canonical_batch_identity "$ID" "$SHA" "$URL" "$TITLE"; then
      pin_batch_verdict "$ROOT/batch/$ID" "$ID" "$SHA" "$UPD" "${TITLE#batch #}"
    fi
    # Clear the previous occupant's marker before the child can be counted.
    rm -f -- "$ROOT/work_$i/writer-waiting"
    # Explicit modes (including batch and requeued runs) always use OLD=0.
    OLD=0
    if [[ -z ${MODE:-} ]] && [ "$(date -u -d "$UPD" +%s 2>/dev/null || echo 0)" -lt "$START" ]; then OLD=1; fi
    SLOT_ROW[$i]="$ID.$ATT"
    SLOT_TICKET[$i]=$OMA_ORDER_TICKET
    if [[ "$OMA_ORDER_MODE" = use ]]; then SLOT_FAST[$i]=1; fi
    if [[ -n "$PICKED_HEAD" ]]; then SLOT_HEADS[$i]=$PICKED_HEAD; fi
    REVIEW_DISPATCHED_AT=${EPOCHSECONDS:-$(date +%s)}
    ordered_verdict "$ID" "$SHA" "$ATT" "$URL" "$OLD" "$i" "$CONC" "$TITLE" "${MODE:-}" "$REVIEW_DISPATCHED_AT" & SPID[$i]=$!
    if declare -F intake_bucket_take >/dev/null; then intake_bucket_take; fi
    exec {ORDER_FD}>&-
    RUNNING_REVIEWS=$(( RUNNING_REVIEWS + 1 ))
  done
  BUSY=$RUNNING_REVIEWS
  echo "$BUSY" > "$ROOT/busy.new" && mv "$ROOT/busy.new" "$ROOT/busy"
  resyncing_slots > "$ROOT/resyncing.new" && mv "$ROOT/resyncing.new" "$ROOT/resyncing"
  if (( HANDOFF_LIMIT > 0 || WRITER_WAITING > 0 )) && (( NOW - ${LAST_HANDOFF_LOG:-0} >= 15 )); then
    LAST_HANDOFF_LOG=$NOW
    echo "$(date -u +%H:%M:%S) writer handoff: reviews $RUNNING_REVIEWS/$TARGET_SLOTS, waiting $WRITER_WAITING/$HANDOFF_LIMIT" >> "$ROOT/merger_out.txt"
  fi
  # the queue on disk, for the saved state and the pending list (written by the pollers' side)
  if [ $(( NOW - LAST_QSAVE )) -ge 30 ]; then LAST_QSAVE=$NOW; printf '%s\n' "${QL[@]:$QI}" | awk 'NF' > queue.tmp && mv queue.tmp queue.tsv; fi
  sleep 1
done
if (( ! LATE_RESTART )); then   # (a restart that ran past END did this already: see the restart block)
  stop_pollers
  backlog_pass_request_stop   # (the pass winds down during the writer's stop and the drain)
  request_durable_writer_stop || restart_log "merger: could not request durable writer stop"
  wait_durable_writer || exit 1
fi
# 13 Dec: an unbounded wait_slots here waited 20 minutes for one worker wedged since 11:28Z (its timeout had no -k)
# until Actions cancelled the job: no final state save, the standby took over 41 minutes after the last merge. The job
# has 1,800 s past END (timeout-minutes 355 vs MERGER_SECONDS 19500, was 20100: 13 Dec) and a worker at most 1,230 s
# after its timeout starts (timeout -k 30 1200, after up to 90 s of preparation): wait for every slot until END +
# MERGER_FINAL_DRAIN_AFTER_END (1,350 s; 450 s stay for the saves (<= 60 s), the ledger (<= 125 s) and the upload;
# a job start read from the shell's age assumes 420 s of checkout before it),
# as before, then stop what is left together; its rows stay queued (the next run's recovery sweep). Saves come after.
final_drain $(( END + ${MERGER_FINAL_DRAIN_AFTER_END:-1350} ))
# Round 2: the backlog pass ran on through the drain; it ends here, before the saves (the job's end used to cut it).
# Asked to stop since the pollers stopped (END): the wait gives it one pull request's worst case (BACKLOG_STOP_WAIT,
# 1320 s from the request) and ends 60 s past the drain's deadline at the latest (5 s at least), so the saves keep
# their time; a pass still running then is killed (a base-equivalent exposure, see the graceful stop above).
backlog_pass_stop "final drain" $(( END + ${MERGER_FINAL_DRAIN_AFTER_END:-1350} + 60 )) || :
printf '%s\n' "${QL[@]:$QI}" | awk 'NF' > queue.tsv; state_save || restart_log "merger: could not save the state at the shutdown"
echo stop > "$ROOT/ledger_loop.id"; kill "$LLOOP" 2>/dev/null; timeout -k 5 120 bash "$ROOT/base/tools/ledger_post.sh" once   # last lines
wait "$LLOOP" 2>/dev/null
if declare -F merger_hz1_summary >/dev/null; then merger_hz1_summary || :; fi   # (MERGER_CHECK shadow or hz1 only)
echo "merger: time is up; the next scheduled run takes over"
