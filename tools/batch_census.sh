#!/usr/bin/env bash
# Census for the batch checker: the first job of .github/workflows/batch-check.yml, before the shards start. It writes
# $OUT (uploaded as the artifact bcensus of the same run, which every shard downloads):
#   done.tsv        heads the batch checker already answered: the newest trusted artifact of every shard (bv-0 ..
#                   bv-<MAX_SHARDS - 1>, whatever the shard count was) and the previous census. Optional fourth field:
#                   held proof path, failed proof, fault or green individual check.
#   reviewed.tsv    exact PR and head pairs already disposed of by the trusted merger in this snapshot
#   green-queue.tsv  checkpoint time, then PR/head pairs with individual green checks waiting for the merger
#   rej.tsv         heads check-proof.yml already answered (runs concluded "failure" or "success":
#                   the merger gives those itself): the previous census plus the runs created
#                   since its cursor minus 6 hours (a run can finish hours after it was created); the first census
#                   reads them all, in 6-hour slices (GitHub lists at most 1,000 runs per query)
#                   Newly seen runs count only if their verdict can still reach the pull request (see REJ_FROM).
#   verdicts.jsonl  the batch verdicts of the last 3 hours, which the shards publish again (so a merger that was away
#                   finds them even though this run's artifacts replace the previous run's)
#   tried.tsv, round-at, round-next  what earlier rounds took, when, and where the next scan resumes (carried from
#                   the previous census; .github/batch_round.py runs next and adds this run's round.tsv)
#   memory.tsv      heads whose check ran out of memory: how many times, when last (carried from census to census)
#   alone.tsv       heads that a round's job had no time left to check alone, and when it handed them on, oldest first (from
#                   the shards' artifacts and the previous census, for a week): .github/batch_round.py takes them first
#   cursor          the last covered scan boundary
#   rejection-gaps.tsv  unreadable intervals (status, start, end). When present, the positive history is stored
#                   in rej-partial.tsv so workers that require a complete rej.tsv cannot use it.
# Only artifacts of runs of this workflow on main started by a schedule, a dispatch or a push are read: an artifact of
# the same name uploaded by a pull request's run is ignored. A check-proof run counts by its title and head together:
# a run can only say something about the head it ran on. Nothing here can make a head be accepted: at worst a forged
# entry makes the batch checker skip a head, which check-proof (or a new push) still answers.
# API: ~2 calls per shard artifact, 1 per trusted run, then paginated check-proof windows. Needs GH_TOKEN, REPO, OUT.
set -uo pipefail
OUT="${OUT:?}"; MAX_SHARDS="${MAX_SHARDS:-16}"; mkdir -p "$OUT" "$OUT/tmp"
T="$OUT/tmp"; : > "$T/done.tsv"; : > "$T/rej.tsv"; : > "$T/verdicts.jsonl"
MET=${RUNNER_TEMP:+$RUNNER_TEMP/met429}; MET=${MET:-/dev/null}   # what GitHub refused (batch-check.yml counts the 429 answers)
STRICT=${BATCH_CENSUS_STRICT:-0}   # opt-in round workflow only; legacy census callers retain their recovery path
ARTIFACTS_OK=1
rm -f "$T/checkpoint-ok" "$OUT/prev-ok" "$OUT/artifacts-ok" "$OUT/checkpoint-ok" "$OUT/rejections-ok"
: > "$T/runs.tsv"; : > "$T/rejection-gaps.tsv"
rm -f "$OUT/batch-defer.tsv" "$OUT/cursor" "$OUT/rej.tsv" "$OUT/rej-partial.tsv" "$OUT/rejection-gaps.tsv"
# Workers can see the same run in many shard listings. Check it once per census, even on a refusal.
TRUST_DIR=$(mktemp -d "$T/trust.XXXXXXXX") || exit 1
declare -A TRUSTED=()
trusted() {  # $1 run id: a run of batch-check.yml on main, not from a pull request
  [[ $1 =~ ^[0-9]+$ ]] || return 2
  if [[ -z ${TRUSTED[$1]:-} ]]; then
    local OK
    {
      flock -w 35 9 || return 2
      if [[ ! -s "$TRUST_DIR/$1" ]]; then
        if ! OK=$(timeout 30 gh api "repos/$REPO/actions/runs/$1" --jq 'select(.path == ".github/workflows/batch-check.yml" and .head_branch == "main" and (.event == "schedule" or .event == "workflow_dispatch" or .event == "push") and .repository.full_name == .head_repository.full_name) | .id' 2>>"$MET"); then
          echo 2  # unknown, distinct from a confirmed untrusted run
        elif [[ $OK == "$1" ]]; then echo 1; else echo 0; fi > "$TRUST_DIR/$1" || return 2
      fi
      read -r "TRUSTED[$1]" < "$TRUST_DIR/$1" || return 2
    } 9>"$TRUST_DIR/$1.lock" || return 2
  fi
  [[ ${TRUSTED[$1]} != 2 ]] || return 2
  [[ ${TRUSTED[$1]} == 1 ]]
}
# Artifact reads share one time budget (GitHub answered 502 to most calls on 30 Nov): a listing that keeps failing,
# or one asked for after the budget, is skipped with a warning instead of failing the census, which would stop every
# shard in legacy mode. Strict rounds require every artifact read to complete before publication.
ARTIFACT_DEADLINE=$(( $(date -u +%s) + ${CENSUS_ARTIFACT_BUDGET:-300} ))
newest() {  # $1 artifact name, $2 directory: 0 read, 1 failed, 2 no trusted artifact in a successful listing
  local A AID RID EXPIRED TRY status live page=1
  while true; do
    for TRY in 1 2 3; do
      if (( $(date -u +%s) >= ARTIFACT_DEADLINE )); then
        echo "census: warning: artifact budget spent, $1 not read" >&2; return 1
      fi
      A=$(timeout 30 gh api "repos/$REPO/actions/artifacts?name=$1&per_page=10&page=$page" --jq '.artifacts[] | [.id, .workflow_run.id, .expired] | @tsv') && break
      if (( TRY == 3 )); then echo "census: warning: cannot list artifacts named $1, skipped" >&2; return 1; fi
      sleep $(( ${CENSUS_RETRY_PAUSE:-10} * TRY ))
    done
    live=0
    while IFS=$'\t' read -r AID RID EXPIRED; do
      [[ $EXPIRED != true ]] || continue
      [ -n "$AID" ] || continue
      live=1
      if [[ ${EARLY_SEED:-0} == 1 && $RID == "${GITHUB_RUN_ID:-}" ]]; then continue; fi
      status=0; trusted "$RID" || status=$?
      if (( status )); then
        [[ $STRICT != 1 || $status != 2 ]] || return 1
        continue
      fi
      rm -rf "$2"; mkdir -p "$2"
      timeout 120 gh api "repos/$REPO/actions/artifacts/$AID/zip" > "$2/a.zip" && (cd "$2" && unzip -o -q a.zip) && {
        if [[ -f .github/merger-retry ]]; then echo "$RID" > "$2/retry-source-run" || return 1; fi
        echo "$1: run $RID"; return 0;
      }
      [[ $STRICT != 1 ]] || return 1   # never substitute an older artifact for an unreadable newest one
    done <<< "$A"
    # Newest-first listings of retired shards can contain hundreds of expired pages.
    (( live )) || return 2
    # Only page further if no trusted copy was found: a full first page is not proof of absence.
    [[ $STRICT == 1 && -n $A && $(printf '%s\n' "$A" | wc -l) -ge 10 ]] || return 2
    if (( page >= 3 )); then
      echo "census: warning: artifact page limit reached, $1 not read" >&2; return 1
    fi
    page=$((page + 1))
  done
}
if [[ ${1:-} == --early-seed ]]; then
  EARLY_SEED=1
  newest bcensus "$OUT/census" && newest bv-0 "$OUT/shard" &&
    [[ -f "$OUT/census/done.tsv" && -f "$OUT/shard/done.tsv" &&
       ( -f "$OUT/census/rej.tsv" || -f "$OUT/census/rej-partial.tsv" ) ]]
  exit $?
fi
CURSOR=0
valid_history() {
  python3 -I - "$1" <<'PY'
import json, pathlib, re, sys
root = pathlib.Path(sys.argv[1])
try:
    rows = (root / 'done.tsv').read_text().splitlines(keepends=True)
    assert all(re.fullmatch(r'[1-9]\d*\t[0-9a-f]{40}\t\d+(?:\t[^\t\n]*)?\n', row) for row in rows)
    for row in (root / 'verdicts.jsonl').read_text().splitlines(keepends=True):
        d = json.loads(row)
        assert row.endswith('\n') and isinstance(d, dict) and isinstance(d.get('pr'), int)
        assert re.fullmatch(r'[0-9a-f]{40}', d.get('head', ''))
    for name in ('rej.tsv', 'rej-partial.tsv'):
        if (root / name).exists():
            assert all(re.fullmatch(r'[1-9]\d*\t[0-9a-f]{40}\t[^\t\n]*(?:\tgreen)?\n', row)
                       for row in (root / name).read_text().splitlines(keepends=True))
except (OSError, ValueError, AssertionError, TypeError):
    sys.exit(1)
PY
}
declare -A PREVIOUS_GAP=()
iso() { date -u -d "@$1" +%FT%TZ; }
read_rejection_checkpoint() {
  local stamp epoch history="$T/prev/rej.tsv" status from to extra
  stamp=$(cat "$T/prev/cursor" 2>/dev/null) && [[ "$stamp" =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]] &&
    epoch=$(date -u -d "$stamp" +%s 2>/dev/null) && (( epoch > 0 && epoch <= $(date -u +%s) )) || return 1
  if [[ -f "$T/prev/rejection-gaps.tsv" ]]; then
    [[ -s "$T/prev/rejection-gaps.tsv" ]] || return 1
    history="$T/prev/rej-partial.tsv"
    while IFS=$'\t' read -r status from to extra; do
      [[ ( "$status" == failure || "$status" == success ) && "$from" =~ ^[1-9][0-9]{0,9}$ &&
         "$to" =~ ^[1-9][0-9]{0,9}$ && -z "$extra" ]] &&
        (( from < to && to <= $(date -u +%s) )) && [[ -z "${PREVIOUS_GAP[$status]:-}" ]] || return 1
      PREVIOUS_GAP[$status]=$from
    done < "$T/prev/rejection-gaps.tsv"
  fi
  cat "$history" > "$T/rej.tsv" || return 1
  CURSOR=$epoch
}
if newest bcensus "$T/prev"; then
  prev_ok=1
  valid_history "$T/prev" || prev_ok=0
  cat "$T/prev/done.tsv" >> "$T/done.tsv" 2>/dev/null || prev_ok=0
  cat "$T/prev/verdicts.jsonl" >> "$T/verdicts.jsonl" 2>/dev/null || prev_ok=0
  for F in tried.tsv round-at memory.tsv; do [[ ! -f "$T/prev/$F" ]] || cp "$T/prev/$F" "$OUT/$F" || prev_ok=0; done
  if [[ $STRICT == 1 ]]; then
    rm -f "$OUT/round-next"
    [[ ! -e "$T/prev/round-next" ]] || cp "$T/prev/round-next" "$OUT/round-next" || prev_ok=0
  fi
  if ! read_rejection_checkpoint; then
    prev_ok=0
    echo "census: unusable rejection checkpoint; scanning from the start" >&2
    PREVIOUS_GAP=()
    : > "$T/rej.tsv"
  fi
  # Both round files are mandatory after migration. A pre-round census has neither.
  if [[ -e "$T/prev/prev-ok" || -e "$T/prev/tried.tsv" || -e "$T/prev/round-at" ]]; then
    [[ -f "$T/prev/tried.tsv" && -s "$T/prev/round-at" ]] || prev_ok=0
  else
    : > "$OUT/tried.tsv"; echo 0 > "$OUT/round-at"
  fi
  # Strict rounds may replay a valid legacy gap; rejections-ok still requires full recovery below.
  [[ $STRICT == 1 && -s "$T/prev/rejection-gaps.tsv" ||
     ( ! -e "$T/prev/rejection-gaps.tsv" && ! -e "$T/prev/rej-partial.tsv" ) ]] || prev_ok=0
  if (( prev_ok )); then echo ok > "$OUT/prev-ok"; fi
fi
: > "$OUT/routes.tsv"
# CENSUS_ARTIFACT_READS shard artifacts at a time (the same requests, in less time): one after another, 96 names of 1 to
# 3 requests each could use up the budget above, always short of the same last shards, and the discovery below and
# every shard wait for them.
READS=${CENSUS_ARTIFACT_READS:-4}; [[ $READS =~ ^[1-9]$ ]] || READS=4
READ_PIDS=(); rm -f "$T"/s*.read
for (( W = 0; W < READS; W++ )); do
  ( for (( K = W; K < MAX_SHARDS; K += READS )); do
      status=0; newest "bv-$K" "$T/s$K" || status=$?
      echo "$status" > "$T/s$K.read"
    done ) &
  READ_PIDS+=($!)
done
wait "${READ_PIDS[@]}"
for K in $(seq 0 $(( MAX_SHARDS - 1 ))); do
  read -r status < "$T/s$K.read" || status=1
  if [[ $status == 0 ]]; then
    valid_history "$T/s$K" || ARTIFACTS_OK=0
    cat "$T/s$K/done.tsv" >> "$T/done.tsv" 2>/dev/null || ARTIFACTS_OK=0
    cat "$T/s$K/verdicts.jsonl" >> "$T/verdicts.jsonl" 2>/dev/null || ARTIFACTS_OK=0
    if [[ -s "$T/s$K/routes.tsv" ]]; then cat "$T/s$K/routes.tsv" >> "$OUT/routes.tsv"; fi
  else
    [[ $status == 2 ]] || ARTIFACTS_OK=0
  fi
done
if (( ARTIFACTS_OK )); then echo ok > "$OUT/artifacts-ok"; fi
cat "$T/prev/alone.tsv" "$T"/s*/alone.tsv 2>/dev/null |
  awk -F'\t' -v old=$(( $(date -u +%s) - 604800 )) 'NF == 3 && $1 ~ /^[1-9][0-9]*$/ && $2 ~ /^[0-9a-f]+$/ && length($2) == 40 && $3 ~ /^[0-9]+$/ && $3 > old' |
  sort -u | sort -s -t$'\t' -k3,3n > "$OUT/alone.tsv"
DISCOVERY_PID=""; DISCOVERY_T0=$EPOCHSECONDS   # (the clock itself: the wait below counts real seconds)
if (( ${CENSUS_DISCOVERY_BUDGET:-0} > 0 )); then
  OLD_DISCOVERY="$T/prev/discovery.tsv"
  [[ -f "$OLD_DISCOVERY" ]] || OLD_DISCOVERY=/dev/null
  : > "$T/discovery.tsv"
  # Exact routes first, then the pull requests with no merge ref, described from their heads (batch_check.sh
  # discover_heads, its own budget; the heads answered before first), each head once: heads.tsv carries the answers
  # to the next census (the previous census's kept for the heads not reached, below).
  HEAD_CACHE="$T/prev/heads.tsv"
  [[ -f "$HEAD_CACHE" ]] || HEAD_CACHE=/dev/null
  : > "$T/heads.tsv"; : > "$T/head-routes.tsv"
  # (BATCH_DEADLINE: no new chunk of merge refs is fetched after it, so the discovery ends by itself with what it
  # described, the wait below; CENSUS_DISCOVERY_WAIT from the discovery's start, 0: none, as before)
  # (at least 60 s when set, so its deadline is never already past; the outer timeout at least the wait)
  dwait=${CENSUS_DISCOVERY_WAIT:-0}; [[ $dwait =~ ^[0-9]{1,5}$ ]] && dwait=$(( 10#$dwait )) || dwait=0
  (( dwait == 0 || dwait >= 60 )) || dwait=60
  (( dwait <= 1500 )) || dwait=1500   # (the census job's 30 minutes)
  ddl=0; (( dwait > 0 )) && ddl=$(( DISCOVERY_T0 + dwait - 30 ))
  dlimit=$(( CENSUS_DISCOVERY_BUDGET + ${CENSUS_HEAD_BUDGET:-300} )); (( dlimit >= dwait )) || dlimit=$dwait
  WS="$GITHUB_WORKSPACE" BC="$T/discovery" HEAD_CACHE="$HEAD_CACHE" HEAD_CACHE_OUT="$T/heads.tsv" \
    BATCH_DEFER_OUT="$OUT/batch-defer.tsv" \
    HEAD_ROUTES_OUT="$T/head-routes.tsv" HEAD_BUDGET="${CENSUS_HEAD_BUDGET:-300}" BATCH_DEADLINE="$ddl" \
    timeout -k 5 "$dlimit" \
    bash "$GITHUB_WORKSPACE/tools/batch_check.sh" discover \
    "$OUT/routes.tsv" "$T/done.tsv" "$OLD_DISCOVERY" "$T/discovery.tsv" &
  DISCOVERY_PID=$!
fi
# check-proof rejections, from the cursor minus 6 hours (the first time: from the start, in 6-hour slices). GitHub
# lists at most 1,000 runs per query and check-proof rejects ~700 heads an hour (30 Nov), so a 6-hour slice dropped
# three rejections in four, which the shards then checked again: 15-minute slices after the first census.
NOW=$(date -u +%s)
FROM=$(( CURSOR - 21600 )); SLICE=900
if (( CURSOR == 0 )); then FROM=$(date -u -d '2026-11-24T18:00:00Z' +%s); SLICE=21600; fi
# Commit a slice only after all pages arrive. The newest windows are read first (they hold the heads the shards are
# about to pick); a window that cannot be read is skipped with a warning and the scan goes on to older ones. Each
# listing has a time budget (failure: CENSUS_LIST_BUDGET, success: CENSUS_SUCCESS_BUDGET seconds) well inside the
# 20-minute job: on 30 Nov, under 502s, the census used all 20 minutes and was cancelled, and with it every shard.
# Within CENSUS_SPLIT_BUDGET seconds a failing request is retried and its window split (15 minutes, then 5, then 1);
# after that a failing window is skipped at once, without retries. Everything not read is saved as one gap per status
# (rejection-gaps.tsv: status, oldest unread second, end of the newest unread window); the next census replays it.
COVERED_THROUGH=$NOW
read_slice() {
  local TRY TRIES=3
  (( $(date -u +%s) - LIST_T0 > ${CENSUS_SPLIT_BUDGET:-240} )) && TRIES=1
  for (( TRY = 1; TRY <= TRIES; TRY++ )); do
    (( $(date -u +%s) < LIST_DEADLINE )) || return 1
    if timeout 30 gh api --paginate "repos/$REPO/actions/workflows/check-proof.yml/runs?status=$1&per_page=100&created=$(iso "$2")..$(iso "$3")" \
        --jq '.workflow_runs[] | [.display_title, .head_sha, .created_at, .conclusion, (.updated_at // .created_at)] | @tsv' > "$T/slice.tsv"; then
      (( $(wc -l < "$T/slice.tsv") < 1000 )) || return 1
      cat "$T/slice.tsv" >> "$T/runs.tsv"
      return $?
    fi
    (( TRY < TRIES )) && sleep $(( ${CENSUS_RETRY_PAUSE:-10} * TRY ))
  done
  return 1
}
read_range() {  # on failure GAP_AT is the oldest second of $2..$3 not read (the parts before it were)
  local A SIZE=$(( $3 - $2 )) PART
  read_slice "$1" "$2" "$3" && return 0
  if (( SIZE > 900 )); then PART=900; elif (( SIZE > 300 )); then PART=300; elif (( SIZE > 60 )); then PART=60; else PART=0; fi
  if (( PART == 0 || $(date -u +%s) - LIST_T0 > ${CENSUS_SPLIT_BUDGET:-240} || $(date -u +%s) >= LIST_DEADLINE )); then
    GAP_AT=$2
    return 1
  fi
  echo "census: runs ($1) from $(iso "$2") failed, read in ${PART}-second parts" >&2
  for (( A = $2; A < $3; A += PART )); do
    read_range "$1" "$A" $(( A + PART < $3 ? A + PART : $3 )) || return 1
  done
}
list_check_runs() {  # $1 status, $2 from, $3 time budget in seconds
  local A B GAP_AT start=${PREVIOUS_GAP[$1]:-$2} gap_lo=0 gap_hi=0
  # Keep the normal overlap for late completions, even when an older gap needs replay.
  (( start < $2 )) || start=$2
  LIST_T0=$(date -u +%s); LIST_DEADLINE=$(( LIST_T0 + $3 ))
  for (( B = NOW; B > start; B = A )); do
    A=$(( B - SLICE > start ? B - SLICE : start ))
    if (( $(date -u +%s) >= LIST_DEADLINE )); then
      (( gap_hi )) || gap_hi=$B
      gap_lo=$start
      echo "census: warning: $1 listing budget spent; runs from $(iso "$start") to $(iso "$B") not read (asked for again by the next census)" >&2
      break
    fi
    if ! read_range "$1" "$A" "$B"; then
      (( gap_hi )) || gap_hi=$B
      gap_lo=$GAP_AT
      echo "census: warning: $1 runs from $(iso "$GAP_AT") to $(iso "$B") unreadable, skipped (asked for again by the next census)" >&2
    fi
  done
  (( gap_hi )) || return 0
  printf '%s\t%s\t%s\n' "$1" "$gap_lo" "$gap_hi" >> "$T/rejection-gaps.tsv"
  (( gap_lo >= COVERED_THROUGH )) || COVERED_THROUGH=$gap_lo
  echo "census: $1 history incomplete between $(iso "$gap_lo") and $(iso "$gap_hi"); will replay" >&2
  return 1
}
if ! list_check_runs failure "$FROM" "${CENSUS_LIST_BUDGET:-480}" && (( CURSOR == 0 )); then
  # No cursor is saved (below), so the next census starts from the beginning again; the shards run meanwhile on
  # what could be read, as during any other gap.
  echo "census: warning: bootstrap incomplete; the next census starts over" >&2
fi
# Heads check-proof accepted are not checked again either: their green run goes to the merger like any other
# (tools/verdict_one.sh), and the shards' capacity goes to heads with no verdict at all (a run that never started,
# was left at action_required, or failed on our side). A green run is a few minutes old when it finishes, so one
# hour back from the cursor suffices; they join rej.tsv, the census's list of heads check-proof already answered.
if (( CURSOR > 0 )); then list_check_runs success $(( CURSOR - 3600 )) "${CENSUS_SUCCESS_BUDGET:-180}" || true; fi
REJECTION_FILE=rej.tsv
if [[ -s "$T/rejection-gaps.tsv" ]]; then REJECTION_FILE=rej-partial.tsv; fi
# The repository moved to lefttosolve2 on 28 Nov 2026 at 08:22 UTC and the artifacts of earlier check-proof runs did
# not come along: the merger cannot read those verdicts, so a rejection from before the move never reached its pull
# request (956 open PRs from 02:00-03:30 alone had no comment). Rejections from runs created before REJ_FROM are not
# skipped any more: the batch checker checks those heads again and its verdict goes out like any other. Pull requests
# that already carry a comment (a verdict was reported) stay skipped. Search API: its own budget, ~1 call per 100, and
# asked only when a run from before REJ_FROM was listed (a first census or an old gap): nothing else uses the answer.
REJ_FROM="${REJ_FROM:-2026-11-28T08:30:00Z}"
: > "$T/commented.txt"
if LC_ALL=C awk -F'\t' -v from="$REJ_FROM" '$3 "" < from "" {old = 1; exit} END {exit !old}' "$T/runs.tsv"; then PAGES=10; else PAGES=0; fi
for PAGE in $(seq 1 "$PAGES"); do
  timeout 30 gh api "search/issues?q=repo:$REPO+is:pr+is:open+comments:%3E0&per_page=100&page=$PAGE" --jq '.items[].number' >> "$T/commented.txt" 2>>"$MET" || break
  [ "$(wc -l < "$T/commented.txt")" -lt $(( PAGE * 100 )) ] && break
done
# Run IDs are provisional. Only a PR + full head disposition can suppress a
# redundant batch check. A failed read leaves the ordinary census in force.
STATE_SHA=""
CHECKPOINT_SAVED=0
recent_checkpoint() {
  local age=$(( $(date -u +%s) - CHECKPOINT_SAVED ))
  (( age >= 0 && age < 1200 ))
}
read_api_checkpoint() {
  local snap stamp
  snap=$(timeout 30 gh api "repos/$REPO/branches/merger-state" --jq '[.commit.sha, .commit.commit.committer.date] | @tsv' 2>>"$MET") || return 1
  IFS=$'\t' read -r STATE_SHA stamp <<< "$snap"
  [[ "$STATE_SHA" =~ ^[0-9a-f]{40}$ ]] || { STATE_SHA=""; return 1; }
  timeout 60 gh api -H 'Accept: application/vnd.github.raw+json' "repos/$REPO/contents/done.list?ref=$STATE_SHA" > "$T/done.tmp" &&
    mv "$T/done.tmp" "$T/merger-done" || return 1
  if [[ -f .github/merger-retry ]]; then
    local listing retry_file
    listing=$(timeout 30 gh api "repos/$REPO/git/trees/$STATE_SHA" --jq '.tree[].path') || return 1
    for retry_file in merger-retry.jsonl merger-retry-quarantine.jsonl; do
      : > "$OUT/$retry_file"
      if grep -qx "$retry_file" <<< "$listing"; then
        timeout 60 gh api -H 'Accept: application/vnd.github.raw+json' "repos/$REPO/contents/$retry_file?ref=$STATE_SHA" > "$OUT/$retry_file" || return 1
      fi
    done
  fi
  CHECKPOINT_SAVED=$(date -u -d "$stamp" +%s 2>/dev/null) || CHECKPOINT_SAVED=0
  if recent_checkpoint; then
    timeout 60 gh api -H 'Accept: application/vnd.github.raw+json' "repos/$REPO/contents/queue.tsv?ref=$STATE_SHA" > "$T/queue.tmp" &&
      mv "$T/queue.tmp" "$T/merger-queue" || return 1
    timeout 3 gh api -H 'Accept: application/vnd.github.raw+json' "repos/$REPO/contents/flaghold.tsv?ref=$STATE_SHA" > "$T/holds.tmp" 2>>"$MET" &&
      mv "$T/holds.tmp" "$T/merger-holds" || { [[ $STRICT != 1 ]] || return 1; }
  fi
}
read_git_checkpoint() {
  # Read the same commit if the branch API supplied it. If the branch lookup
  # failed, the named ref in this single fetch pins both files and their age.
  local store="$T/checkpoint.git" revision retry_file
  git init -q --bare "$store" &&
    GIT_TERMINAL_PROMPT=0 timeout 30 git -C "$store" fetch -q --no-tags --depth=1 \
      "${GITHUB_SERVER_URL:-https://github.com}/$REPO.git" "${STATE_SHA:-refs/heads/merger-state}" || return 1
  revision=$(git -C "$store" rev-parse --verify 'FETCH_HEAD^{commit}') || return 1
  [[ -z "$STATE_SHA" || "$STATE_SHA" == "$revision" ]] || return 1
  git -C "$store" cat-file blob "$revision:done.list" > "$T/done.tmp" &&
    mv "$T/done.tmp" "$T/merger-done" || return 1
  if [[ -f .github/merger-retry ]]; then
    for retry_file in merger-retry.jsonl merger-retry-quarantine.jsonl; do
      : > "$OUT/$retry_file"
      if git -C "$store" cat-file -e "$revision:$retry_file" 2>/dev/null; then
        git -C "$store" cat-file blob "$revision:$retry_file" > "$OUT/$retry_file" || return 1
      fi
    done
  fi
  CHECKPOINT_SAVED=$(git -C "$store" show -s --format=%ct "$revision") || CHECKPOINT_SAVED=0
  if recent_checkpoint; then
    git -C "$store" cat-file blob "$revision:queue.tsv" > "$T/queue.tmp" &&
      mv "$T/queue.tmp" "$T/merger-queue" || return 1
    git -C "$store" cat-file blob "$revision:flaghold.tsv" > "$T/holds.tmp" 2>/dev/null &&
      mv "$T/holds.tmp" "$T/merger-holds" || { [[ $STRICT != 1 ]] || return 1; }
  fi
  echo "census: read merger checkpoint $revision through git"
}
rm -f "$T/merger-done" "$T/merger-queue" "$T/merger-holds"
if read_api_checkpoint || read_git_checkpoint; then
  # A stale or partial checkpoint cannot establish what is still waiting for the merger.
  if recent_checkpoint && [[ -f "$T/merger-done" && -f "$T/merger-queue" ]] &&
      [[ $STRICT != 1 || -f "$T/merger-holds" ]]; then
    if python3 -I - "$T" <<'PY'
import pathlib, re, sys
root = pathlib.Path(sys.argv[1])
try:
    for name in ('merger-done', 'merger-queue'):
        for row in (root / name).read_text().splitlines(keepends=True):
            assert row.endswith('\n') and '\0' not in row
            if name == 'merger-done' and row.startswith(('pr.', 'fault.')):
                assert re.fullmatch(r'(?:pr|fault)\.[1-9]\d*\.[0-9a-f]{40}\n', row)
            if name == 'merger-queue':
                fields = row.rstrip('\n').split('\t')
                assert len(fields) >= 7 and re.fullmatch(r'[0-9a-f]{40}', fields[1])
except (OSError, ValueError, AssertionError):
    sys.exit(1)
PY
    then echo ok > "$T/checkpoint-ok"; fi
  fi
fi
if [[ -f "$T/merger-done" ]]; then
  LC_ALL=C sed -nE 's/^pr\.([0-9]+)\.([0-9a-f]{40})$/\1\t\2/p' "$T/merger-done" > "$OUT/reviewed.tsv" || exit 1
else
  : > "$OUT/reviewed.tsv"
fi
: > "$OUT/green-queue.tsv"
export REJ_FROM
CHECKPOINT_TIME="${CHECKPOINT_SAVED:-0}" python3 -I - "$T" "$OUT" "$REJECTION_FILE" "$(dirname "$0")" <<'PY' || exit 1
import datetime, json, os, re, subprocess, sys, time
t, out = sys.argv[1], sys.argv[2]
sys.path.insert(0, sys.argv[4])
from batch_routes import latest_answers
done = latest_answers(t)
rej_from = os.environ.get("REJ_FROM", "")
commented = set(open(os.path.join(t, "commented.txt")).read().split()) if os.path.exists(os.path.join(t, "commented.txt")) else set()
rej = {}
passed = {}
for line in open(os.path.join(t, "rej.tsv")):
    p = line.split()
    # Prior census rows are positive evidence and do not depend on today's comment search.
    if len(p) >= 2 and p[0].isdigit() and re.fullmatch(r"[0-9a-f]{40}", p[1]):
        rej[(p[0], p[1])] = p[2] if len(p) >= 3 else ""
        if p[3:] == ["green"]:
            passed[p[0], p[1]] = p[2]
if os.path.exists(os.path.join(t, "runs.tsv")):
    for line in open(os.path.join(t, "runs.tsv")):
        p = line.rstrip("\n").split("\t")
        m = re.fullmatch(r"check-proof #(\d+)", p[0]) if len(p) >= 3 else None
        if m and re.fullmatch(r"[0-9a-f]{40}", p[1]):
            if p[2] >= rej_from or m.group(1) in commented:
                key = (m.group(1), p[1])
                rej[key] = max(rej.get(key, ""), p[2])
                if p[3:4] == ["success"]:
                    # A retry keeps the original run creation time.
                    passed[key] = max(passed.get(key, ""), p[4] if len(p) > 4 else p[2])
# Keep individual green runs distinguishable from rejections. Carry the time
# first seen, so repeatedly observing the same run never extends its wait.
receipts = os.path.join(t, "merger-done")
markers = set(open(receipts, errors="replace").read().splitlines()) if os.path.isfile(receipts) else set()
strict = os.environ.get("BATCH_CENSUS_STRICT") == "1"
faults, queued_at = {}, {}
if strict:
    # Undated checkpoint markers can outlive a completed batch retry. Only
    # a matching, timestamped fault verdict can supersede a known answer.
    for line in open(os.path.join(t, "verdicts.jsonl"), encoding="utf-8"):
        try:
            d = json.loads(line)
            key, stamp = (str(int(d["pr"])), str(d["head"])), int(d["t"])
        except (ValueError, TypeError, KeyError):
            continue
        if d.get("verdict") == "fault":
            faults[key] = max(faults.get(key, -1), stamp)
def current_fault_receipt(key, held_at=-1):
    """An undated marker cannot override evidence from a newer attempt."""
    pr, head = key
    if f"fault.{pr}.{head}" not in markers:
        return False
    if not strict:
        return True
    return (f"pr.{pr}.{head}" not in markers and
            faults.get(key, -1) >= max(done.get(key, (-1, ""))[0], queued_at.get(key, -1), held_at))

def recover_fault_receipts(held):
    # An exhausted check-proof run looks like a rejection in the API. Its
    # current fault receipt restores recovery through the exact-head path.
    for marker in markers:
        m = re.fullmatch(r"fault\.([1-9][0-9]*)\.([0-9a-f]{40})", marker)
        if m:
            key = m.groups()
            if f"pr.{key[0]}.{key[1]}" not in markers and current_fault_receipt(key, held.get(key, -1)):
                when, mark = done.get(key, (0, ""))
                done[key] = when, "fault" if strict else mark or "fault"
                rej.pop(key, None)

if not strict:
    recover_fault_receipts({})  # preserve legacy ordering; strict mode first verifies queue and holds
checkpoint = os.path.isfile(os.path.join(t, "merger-queue"))
if checkpoint:
    # An ambiguous queue title is enough reason to leave this head alone.
    queued, ambiguous = set(), set()
    green = set()
    for line in open(os.path.join(t, "merger-queue")):
        fields = line.rstrip("\n").split("\t")
        if len(fields) < 7:
            continue
        run, head, attempt, url, updated, conclusion, title = fields[:7]
        number = re.fullmatch(r"(?:batch|check-proof) #([1-9][0-9]*)", title)
        if number:
            key = number[1], head
            queued.add(key)
            if strict:
                try:
                    stamp = datetime.datetime.fromisoformat(updated.replace("Z", "+00:00"))
                    if stamp.tzinfo is not None and stamp.timestamp() > 0:
                        queued_at[key] = max(queued_at.get(key, -1), int(stamp.timestamp()))
                except (ValueError, OverflowError, OSError):
                    pass
        else:
            ambiguous.add(head)
        pr = re.fullmatch(r"check-proof #([1-9][0-9]*)", title)
        if (pr and conclusion == "success" and re.fullmatch(r"[1-9][0-9]*", run)
                and re.fullmatch(r"[1-9][0-9]*", attempt) and re.fullmatch(r"[0-9a-f]{40}", head)
                and url == f"https://github.com/{os.environ['REPO']}/actions/runs/{run}"):
            key = pr[1], head
            green.add(key)
            # A retry may be older than the run listing window. An exact
            # queued success supersedes a stale rejection for this revision.
            if key in rej or done.get(key, (0, ""))[1] == "failed":
                passed[key] = max(passed.get(key, ""), updated)
    with open(os.path.join(out, "green-queue.tsv"), "w") as hints:
        hints.write(os.environ["CHECKPOINT_TIME"] + "\n")
        hints.writelines(f"{pr}\t{head}\n" for pr, head in sorted(green))

rej.update(passed)  # Keep the success time, even if a failure was listed later.
for key, updated in passed.items():
    when, mark = done.get(key, (int(time.time()), ""))
    if f"pr.{key[0]}.{key[1]}" in markers:
        if mark == "green":
            del done[key]
        continue
    # A failed batch recheck is conclusive unless a later success is known.
    if mark == "failed":
        try:
            success = int(datetime.datetime.fromisoformat(updated.replace("Z", "+00:00")).timestamp())
        except (ValueError, OverflowError):
            continue
        if success <= when:
            continue
        when, mark = success, "green"
    done[key] = when, mark or "green"

# A deliberate hold is not a lost verdict. Confirm it against the trusted
# census checkout (sparse, so read the commit), never a submission's tree.
# Keep the answer and its timestamp so lifting the flag restores recovery.
def active_holds():
    path = os.path.join(t, "merger-holds")
    def git(*args):
        return subprocess.check_output(["git", "-C", os.environ["GITHUB_WORKSPACE"], *args], timeout=15)
    try:
        if not os.path.getsize(path):
            return {}
        rev = git("rev-parse", "--verify", "HEAD^{commit}").decode().strip()
        proofs = set(git("ls-tree", "-z", "--name-only", rev + ":proofs").split(b"\0"))
        flagged = set()
        for name in ("open_review", "community_review"):
            review = json.loads(git("show", f"{rev}:content/{name}.json"))
            flags = review.get("flagged", {})
            if not isinstance(flags, dict):
                raise ValueError("invalid review flags")
            flagged.update(flags)
        checkpoint_time = int(os.environ["CHECKPOINT_TIME"])
        held, seen = {}, set()
        with open(path) as rows:
            for row in rows:
                # The checkpoint has one row per revision. Conflicting rows
                # cannot establish which statement or timestamp is current.
                identity = row.partition("\t")[0]
                if identity in seen:
                    if strict:
                        raise ValueError("duplicate hold identity")
                    held.pop(tuple(identity.split(".", 1)), None)
                    continue
                seen.add(identity)
                m = re.fullmatch(r"([1-9][0-9]{0,8})\.([0-9a-f]{40})\t([A-Za-z0-9_.'-]+)\t"
                                 r"v1 \1 \2 \3 [0-9a-f]{40} (?:-|[0-9a-f]{40}) - ([0-9]{10})\n", row)
                if not m:
                    # The merger emits an empty context when no stable .ctx was saved.
                    if re.fullmatch(r"([1-9][0-9]{0,8})\.([0-9a-f]{40})\t([A-Za-z0-9_.'-]+)\t\n", row):
                        continue
                    if strict:
                        raise ValueError("invalid hold row")
                    continue
                pr, head, problem, stamp = m.groups()
                key = pr, head
                if not strict and current_fault_receipt(key):
                    continue  # explicit technical recovery takes precedence
                when, mark = done.get(key, (0, ""))
                if mark not in ("green", f"proofs/{problem}.lean"):
                    continue
                stamp = int(stamp)
                if when <= 0 or not (0 < stamp <= checkpoint_time):
                    if strict:
                        raise ValueError("invalid hold timestamps")
                    continue
                if when > checkpoint_time:
                    continue  # a census observation or batch answer can postdate the checkpoint
                # For green, when is first observation, which can lag the hold.
                # A path can be a later batch answer, so keep its time bound.
                if mark != "green" and when > stamp:
                    continue
                # The picker can replace green with a verified path while
                # preserving the original timestamp. Check later runs too.
                if mark == "green" or key in passed:
                    try:
                        success = datetime.datetime.fromisoformat(passed[key].replace("Z", "+00:00"))
                        if strict and (success.tzinfo is None or success.timestamp() <= 0):
                            raise ValueError("invalid success timestamp")
                        if success.tzinfo is None or not 0 < success.timestamp() <= stamp:
                            continue
                    except (KeyError, ValueError, OverflowError, OSError):
                        if strict:
                            raise
                        continue
                if (problem in flagged and f"{problem}.lean".encode() not in proofs
                        and not current_fault_receipt(key, stamp)):
                    held[key] = stamp
        return held
    except (OSError, subprocess.SubprocessError, ValueError, KeyError, AttributeError):
        if strict:
            sys.exit("census: could not confirm flagged holds; no round")
        print("census: could not confirm flagged holds, using ordinary recovery", file=sys.stderr)
        return {}

# Held by the land audit's stop (the merger's done/landhold.<pr>.<head>, tools/verdict_one.sh land_audit_hold): a checking
# server's accept that waits, with its queue row and its file turn, for the stock check. Listed at once (no 6-hour wait,
# queued or not) until the merger gives the head its verdict, and only while the newest verdict known for the head
# (verdicts.jsonl) is still the server's accept: the batch checker's new one is a new row, which lands in the turn kept.
newest = {}
for line in open(os.path.join(t, "verdicts.jsonl"), encoding="utf-8"):
    try:
        d = json.loads(line)
        k, when = (str(int(d["pr"])), str(d["head"])), int(d.get("t", 0))
    except Exception:
        continue
    remote = d.get("checker") == "remote" and d.get("verdict") == "accepted"
    old = newest.get(k)
    if old is None or when > old[0]:
        newest[k] = when, remote
    elif when == old[0]:
        newest[k] = when, old[1] and remote   # (the same second: the stock verdict, the newer word, wins)
with open(os.path.join(out, "recheck.tsv"), "w") as recovery:
    held = active_holds() if checkpoint else {}
    if strict:
        recover_fault_receipts(held)
    skipped = 0
    for (pr, head), (when, mark) in done.items():
        ordinary = (checkpoint and (when < time.time() - 6 * 3600 or when > time.time() + 300)
                    and (pr, head) not in queued and head not in ambiguous
                    and (mark not in ("", "failed") or f"b{pr}-{head[:12]}.3" in markers) and f"pr.{pr}.{head}" not in markers)
        landhold = (f"landhold.{pr}.{head}" in markers and f"pr.{pr}.{head}" not in markers
                    and newest.get((pr, head), (0, True))[1])
        if (ordinary or landhold) and (pr, head) in held:
            # (a flagged statement's deliberate hold skips the land audit's listing too: the merger's flag hold
            # (merger_loop.sh verdict(), order_hold) returns before the head gets its verdict, so the landhold mark
            # stays, and once the stock verdict ages out of verdicts.jsonl (3 h) the head would be listed again every
            # 3 hours until the flag lifts; once it lifts the head is no longer in held and is listed as before)
            skipped += 1
        elif ordinary or landhold:
            recovery.write(f"{pr}\t{head}\t{when}\n")
    if checkpoint:
        print(f"census: skipped {skipped} rechecks for flagged statements")
# Those whose check ran out of memory (batch_check.sh then had tried it alone, with all this checker gives one check):
# number, head, how many times, when last. Kept from census to census, since a verdict stays in verdicts.jsonl for three
# hours only. .github/batch_round.py takes none of them again: the same file would end the same way, with another comment.
memory, path = {}, os.path.join(out, "memory.tsv")
if os.path.exists(path):
    for line in open(path, encoding="utf-8"):
        if m := re.fullmatch(r"([1-9]\d*)\t([0-9a-f]{40})\t(\d+)\t(\d+)\n", line):
            memory[m[1], m[2]] = int(m[3]), int(m[4])
over = set()
for line in open(os.path.join(t, "verdicts.jsonl"), encoding="utf-8"):
    try:
        d = json.loads(line)
        if d["verdict"] == "fault" and d["reason"].startswith("checker produced no verdict: out of memory"):
            over.add((int(d["t"]), str(int(d["pr"])), d["head"]))
    except Exception:
        continue
for when, pr, head in sorted(over):
    times, last = memory.get((pr, head), (0, 0))
    if when > last:
        memory[pr, head] = times + 1, when
with open(path, "w", encoding="utf-8") as f:
    f.writelines(f"{pr}\t{head}\t{times}\t{when}\n" for (pr, head), (times, when) in memory.items())
seen, lines, now = {}, [], time.time()
retry_on = os.path.isfile(".github/merger-retry")
if retry_on:
    from merger_retry import newer_batch_verdict
for line in open(os.path.join(t, "verdicts.jsonl"), encoding="utf-8"):
    try:
        d = json.loads(line)
    except Exception:
        continue
    k = (d.get("pr"), d.get("head"))
    if k not in seen and now - d.get("t", 0) <= 10800:
        seen[k] = len(lines), d; lines.append(json.dumps(d, ensure_ascii=False) + "\n")
    elif k in seen and now - d.get("t", 0) <= 10800:
        # (the land audit: a checking server's accept kept here gives way to a newer verdict of the same head that is
        # not one, the batch checker's stock recheck of a held accept, so the next census and the merger read that)
        i, kept = seen[k]
        try:
            if retry_on:
                newer = newer_batch_verdict(d, kept)
            else:
                newer = (isinstance(kept, dict) and kept.get("checker") == "remote" and d.get("checker") != "remote"
                         and int(d.get("t", 0)) >= int(kept.get("t", 0)))
        except (TypeError, ValueError):
            newer = False
        if newer:
            seen[k] = i, d; lines[i] = json.dumps(d, ensure_ascii=False) + "\n"
with open(os.path.join(out, "done.tsv"), "w") as f:
    for (pr, head), (when, mark) in done.items():
        f.write(f"{pr}\t{head}\t{when}" + ("\t" + mark if mark else "") + "\n")
with open(os.path.join(out, sys.argv[3]), "w") as f:
    for (pr, head), when in sorted(rej.items()):
        f.write(f"{pr}\t{head}\t{when}" + ("\tgreen" if (pr, head) in passed else "") + "\n")
open(os.path.join(out, "verdicts.jsonl"), "w", encoding="utf-8").writelines(lines)
print("census: %d heads answered by the batch checker, %d rejected by check-proof, %d recent verdicts" % (len(done), len(rej), len(lines)))
PY
# Publish the checkpoint marker only after both the read and its derived tables completed.
if [[ -f "$T/checkpoint-ok" ]]; then cp "$T/checkpoint-ok" "$OUT/checkpoint-ok" || exit 1; fi
# A gap in the overlap does not erase previous progress, but it must survive
# independently of that watermark until the missing interval can be read.
# An incomplete first census saves no cursor: the next one starts from the beginning instead of replaying days.
if (( CURSOR > 0 )) || [[ ! -s "$T/rejection-gaps.tsv" ]]; then
  iso "$(( CURSOR > COVERED_THROUGH ? CURSOR : COVERED_THROUGH ))" > "$OUT/cursor" || exit 1
fi
if [[ "$REJECTION_FILE" == rej-partial.tsv ]]; then
  mv "$T/rejection-gaps.tsv" "$OUT/rejection-gaps.tsv" || exit 1
else
  echo ok > "$OUT/rejections-ok"
fi
if [[ -n "$DISCOVERY_PID" ]]; then
  # The discovery gets until CENSUS_DISCOVERY_WAIT after its start to end by itself (its own deadline above), then is
  # stopped as before. The exact routes come first (the previous census's at once), the heads after them
  # (tools/batch_check.sh discover). 10-11 Dec: stopped as soon as the census ended (under a minute after it started,
  # still in its heads part), it published "0 shared exact routes" every run, so all 64 shards described the same ~16,300 open merge refs (one
  # spent 38 of its 45 minutes on it). What it publishes is reused by the next census (prev/discovery.tsv, only the
  # still-open refs), so the routes add up from run to run.
  while (( EPOCHSECONDS < DISCOVERY_T0 + ${dwait:-0} )) && kill -0 "$DISCOVERY_PID" 2>/dev/null; do sleep 1; done
  kill -0 "$DISCOVERY_PID" 2>/dev/null && echo "census: route discovery still running after $(( EPOCHSECONDS - DISCOVERY_T0 ))s: stopped"
  kill -TERM "$DISCOVERY_PID" 2>/dev/null || true
  wait "$DISCOVERY_PID" 2>/dev/null || true
  mv "$T/discovery.tsv" "$OUT/discovery.tsv" || exit 1
  echo "census: $(wc -l < "$OUT/discovery.tsv") shared exact routes"
  # (the previous census's head answers for heads this one did not reach (stopped, skipped, or a listing cut short):
  # kept, newest last, at most CENSUS_HEAD_CACHE_MAX (60000) rows. A head's answer is its own files, fixed for that
  # commit, so an old row is never wrong, only unused. Head routes are not carried: only what this discovery described
  # is published, as before)
  if [[ -s $HEAD_CACHE ]]; then
    hmax=${CENSUS_HEAD_CACHE_MAX:-60000}; [[ $hmax =~ ^[0-9]{1,7}$ ]] || hmax=60000
    awk -F'\t' 'FILENAME == ARGV[1] {have[$1] = 1; next} !($1 in have)' "$T/heads.tsv" "$HEAD_CACHE" > "$T/heads.prev" &&
      cat "$T/heads.tsv" >> "$T/heads.prev" && tail -n "$hmax" "$T/heads.prev" > "$T/heads.tsv" || exit 1
  fi
  mv "$T/heads.tsv" "$OUT/heads.tsv" && mv "$T/head-routes.tsv" "$OUT/head-routes.tsv" || exit 1
  echo "census: $(wc -l < "$OUT/head-routes.tsv") pull requests with no merge ref described from their heads"
fi
if [[ -f .github/merger-retry ]]; then
  WS="$PWD" python3 -I tools/merger_retry.py batch-reconcile "$OUT" "$T/prev" || exit 1
fi
python3 -I "$(dirname "$0")/../.github/batch_counts.py" "$T" | tee -a "${GITHUB_STEP_SUMMARY:-/dev/null}" ||
  echo "- The round before this one: its counts are unknown" | tee -a "${GITHUB_STEP_SUMMARY:-/dev/null}"
rm -rf "$T"
if [[ $STRICT == 1 ]]; then
  # Validate the derived tables too. The workflow must not upload bcensus on any failure here or in round creation.
  python3 -IB - "$OUT" "$(dirname "$0")/../.github/batch_round.py" <<'PY' || exit 1
import runpy, sys
from pathlib import Path
runpy.run_path(sys.argv[2])['complete_census'](Path(sys.argv[1]))
PY
fi
