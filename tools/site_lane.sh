#!/usr/bin/env bash
# The site's own lane (batch-pr.yml run with the input lane=site-<n>: the jobs "site-<n>", each lane in its own
# concurrency group): claims from the site's queue back to back while the queue is long, instead of one claim per shard
# per pass of the batch loop (tools/batch_pr.sh site_pass, which waits behind the open batches: a pass takes up to the
# whole run). Each claim is tools/site_batch.sh, unchanged: the same claim from the site (oldest receipt first, whole
# submissions, lib/submitstore.ts), the same filing order against open pull requests and batches, the same checks,
# landing, report and credit. This lane only calls it more often. Claims never overlap (the site leases each receipt to
# one claim), so the lanes and the shards share the queue safely.
#   site_lane.sh      for SITE_LANE_MINUTES (200), then stops (the lane's run starts the lane's next run)
# Why it stopped, written to the file SITE_LANE_END_FILE names (if set) for the workflow: "time" (its time ran out: the
# run starts the lane's next run), "short" (the queue stayed short: the batch loop's next run starts the lane again) or
# "halted" (receipt numbers reused) or "config" (SITE_NO_LOCAL_LEAN=1 without the checking server in land mode: exit 9);
# a site gate worker also "off" (its switch) or "publisher" (the publisher's switch off, or its admission closed),
# SITE_LANE_GATE below.
# Nothing else changes with it.
# Each turn: the queue's length (GET /api/queue, counts.queued); below SITE_LANE_MIN_QUEUED (500) the lane waits
# SITE_LANE_IDLE_SECONDS (300) and looks again, and once it has stayed below for SITE_LANE_IDLE_EXIT_MINUTES (30) it
# stops (the shards' claims are enough then, and the runner is freed). Otherwise one claim, with:
# - the open batches, the list every job shares (tools/batch_lib.sh shared_open_batches), taken again once older than
#   SITE_LANE_LIST_MINUTES (10), and
#   handed to the claim as the loop hands its pass's list (SITE_OPEN_QUEUE, SITE_OPEN_QUEUE_AT): receipts received after
#   that list wait for the next one (tools/site_batch.sh open_listed), exactly as in the loop. A list that cannot be
#   completed is not handed over: the claim lists by itself (its own fallback);
#   kept by the lane between claims ($BC.queue.kept, list_kept): while the list it last took is under
#   SITE_LANE_LIST_KEEP_MINUTES (60; 0: never kept) old, the next is that list brought up to date (the batches opened,
#   reopened or updated since it was taken, less 120 s, each time: tools/batch_lib.sh _sob_reconcile, one search of a
#   few pages; from the list's own time, not the last search's, so a batch the search index showed late, even more than
#   SITE_LANE_LIST_LAG_SECONDS after it was updated, is still found by a later search) instead of a list taken
#   or made again (18 Dec, site-0: 14,134 batches, 28 minutes between two claims). Its time (SITE_OPEN_QUEUE_AT) is
#   when that search began less SITE_LANE_LIST_LAG_SECONDS (300: the search index's lag), so a batch opened since the
#   kept list is on it before any receipt it must go before is checked (open_listed: a receipt received after the list's
#   time waits for the next); a batch closed since stays on it until the next list taken, which only holds more (as a
#   shared list taken stale). The search failing, the list is taken as before;
#   (19 Dec: GitHub's git slow, the shared list's tags unreadable for minutes at a time, every claim of the lanes handed
#   its ~120 files back, "the open batches could not be read (filing order)") when no shared list can be had either, the
#   kept list is still brought up to date the same way while it is under SITE_LANE_LIST_KEEP_MAX_MINUTES (360; 0: never)
#   old. As safe as within the hour: the search reads every batch opened, reopened, retitled or retargeted since the
#   list's own time (less 120 s), and a batch closed since only holds more; the hour bounds how many batches that search
#   reads, not what the list is worth. And when there is still no list, no claim is made
#   (SITE_LANE_CLAIM_WITHOUT_LIST=1: as before, the claim lists by itself): a claim with no list hands back every file it
#   took, unchecked and deferred for a quarter of an hour, after waiting minutes for the same list itself; the lane looks
#   again in SITE_LANE_ERROR_SECONDS (a site gate worker: its backoff) and the receipts stay in the queue, untouched;
# - the loop's deadline rule (SITE_DEADLINE: the lane's end plus SITE_DEADLINE_AFTER_LOOP, 4200 s);
# - the loop's landing gap (BATCH_PUSH_GAP, 150 s after the last batch or site landing on main, any job's).
# A claim where nothing reached a check (exit 6) is followed at once by the next (SITE_LANE_EMPTY_CLAIMS, 20, in a row,
# then a pause of SITE_LANE_IDLE_SECONDS); a claim that found the queue empty, the
# site not live, or nothing claimable waits SITE_LANE_IDLE_SECONDS; a failed claim (the site or GitHub unreadable) waits
# SITE_LANE_ERROR_SECONDS (60). Receipt numbers reused (exit 5): an error annotation, and the lane stops (every claim
# stops there until the site's log is put right, docs/site-submissions.md).
# Needs what tools/site_batch.sh needs (REPO, WS, BC, GH_TOKEN, the OIDC token, OMA_FC, ELAN_HOME) and gh for the list.
# SITE_LANE_GATE=1: a site gate worker (.github/workflows/site-gate.yml, many at once, each a lane of its own), the same
# claims (tools/site_batch.sh, unchanged: claim, the filing order, the stock check in the sandbox, the landing) with two
# switches read before every claim from main, fetched first into refs/batch/main (tools/batch_lib.sh):
# - .github/site-gate (site_gate_on): not "use <expiry>" (absent, off, expired, unreadable): the worker stops ("off");
# - .github/publisher-lanes (publisher_lanes_on): the gate lands ONLY through the sole publisher. Not "use": no claim,
#   the worker stops at once ("publisher": it never holds a hosted runner the publisher may need while it cannot land).
#   Each claim runs with SITE_PUBLISHER_ONLY=1, so a switch that goes off during a claim's landing never makes it push
#   to main itself (tools/site_batch.sh land_accepted: the files keep their place);
# - the publisher's admission (tools/writer_admission.py admission: 035 publisher.admit_until, which the running
#   publisher's heartbeat keeps ahead of now): closed, unreadable or no decision store at all, the worker claims
#   nothing and stops once it has stayed so for SITE_GATE_PUBLISHER_GRACE_SECONDS (600; a publisher's handover), looking
#   again every SITE_LANE_ERROR_SECONDS ("publisher").
# and, to spare GitHub and the store with many workers at once:
# - a claim with nothing to check (exit 6) is followed by the next only SITE_LANE_EMPTY_CLAIMS (3 here) times in a row;
#   then, and after a claim that found nothing to claim, the worker backs off: SITE_GATE_BACKOFF_SECONDS (60) doubled
#   at each backoff in a row, at most SITE_GATE_BACKOFF_MAX_SECONDS (1800), jittered (half to whole), reset by a claim
#   that checked something;
# - the open batches' files (the map): built by every claim itself, never handed from one claim to the next (review
#   round 3: a map kept for minutes misses a file an earlier open batch added since, so a later receipt for that path
#   would go first). Each build lists every head again (one ls-remote) and reads only the heads it has not read before
#   (tools/batch_lib.sh build_open_paths: the file lists kept by head sha, BATCH_MAP_KEEP, restored at the job's start),
#   so a head pushed again is always read again. BATCH_OPEN_PATHS and SITE_MAP_REUSE_SECONDS are unset here;
# - the publisher's decision waited for at most SITE_LANE_WAIT (600 here, never more), the store polled every
#   OMA_WAIT_POLL_SECONDS (10, jittered to 15) on a connection of its own each time (OMA_WAIT_ONE_SHOT=1), not every 2 s
#   on one held open: a decision not read in time leaves the rows pending in the store and the files keep their place.
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
source "$ROOT/tools/batch_lib.sh" || { echo "cannot load tools/batch_lib.sh" >&2; exit 1; }
REPO="${REPO:?}"; WS="${WS:?}"; BC="${BC:?}"
SITE="${OMA_SITE:-https://lefttosolve.com}"
G=(git -C "$WS")
num() { [[ ${1:-} =~ ^[0-9]+$ ]] && printf '%s\n' "$((10#$1))" || printf '%s\n' "$2"; }   # $1 if a whole number, else $2
minutes=$(num "${SITE_LANE_MINUTES:-}" 200); min_queued=$(num "${SITE_LANE_MIN_QUEUED:-}" 500)
idle=$(num "${SITE_LANE_IDLE_SECONDS:-}" 300); idle_exit=$(num "${SITE_LANE_IDLE_EXIT_MINUTES:-}" 30)
list_every=$(num "${SITE_LANE_LIST_MINUTES:-}" 10); err_wait=$(num "${SITE_LANE_ERROR_SECONDS:-}" 60)
after=$(num "${SITE_DEADLINE_AFTER_LOOP:-}" 4200)
end=$(( $(date +%s) + $(num "${SITE_LANE_SECONDS:-}" $(( minutes * 60 ))) ))
empty_max=$(num "${SITE_LANE_EMPTY_CLAIMS:-}" 20)
keep_min=$(num "${SITE_LANE_LIST_KEEP_MINUTES:-}" 60); list_lag=$(num "${SITE_LANE_LIST_LAG_SECONDS:-}" 300)
keep_max=$(num "${SITE_LANE_LIST_KEEP_MAX_MINUTES:-}" 360); (( keep_max == 0 || keep_max >= keep_min )) || keep_max=$keep_min
export BATCH_PUSH_GAP="${BATCH_PUSH_GAP:-150}" BATCH_PUSH_STAMP="$BC.last-push"
log() { echo "$(date -u +%H:%M:%S) site lane: $*" >&2; }
mkdir -p "$BC" || exit 1
low_since=0; list_at=0; list_checked=0; claims=0; landed=0; empty=0; why=time
kept_at=0; kept_base=0   # (the kept list, $BC.queue.kept: up to date as of kept_at; taken whole at kept_base)
# list_kept: the kept list brought up to date into $BC.queue (and .paths, .updated: the batches updated since the list
# taken, for tools/batch_lib.sh _open_heads_take), OPEN_LIST_AT its new time; 1 (nothing changed) when there is none
# young enough, or the batches updated since could not be read. $1: how young, in minutes (default keep_min; keep_max
# when no shared list could be had)
list_kept() {
  local r f=$BC.queue.inc x m=${1:-$keep_min}
  r=$(date +%s)
  (( kept_at > 0 && m > 0 && r - kept_base < m * 60 )) || return 1
  for x in "" .paths; do cp -f "$BC.queue.kept$x" "$f$x" || return 1; done
  _sob_reconcile "$f" "$kept_base" || { log "the open batches updated since the kept list could not be read: the list taken again"; return 1; }
  # (the batches updated since the list taken: those of every reconcile since, not only this one's)
  sort -u "$f.updated" "$BC.queue.kept.updated" 2>/dev/null > "$f.upd" && mv -f "$f.upd" "$f.updated" || return 1
  r=$(( r - list_lag )); (( r > kept_at )) || r=$kept_at
  for x in "" .paths .updated; do cp -f "$f$x" "$BC.queue.kept$x" && mv -f "$f$x" "$BC.queue$x" || return 1; done
  OPEN_LIST_AT=$r; kept_at=$r
}
list_keep() {  # the list just taken ($BC.queue, OPEN_LIST_AT) kept for the next claims
  local x
  kept_at=0; kept_base=0
  for x in "" .paths; do cp -f "$BC.queue$x" "$BC.queue.kept$x" || return 1; done
  if [[ -f $BC.queue.updated ]]; then cp -f "$BC.queue.updated" "$BC.queue.kept.updated" || return 1; else : > "$BC.queue.kept.updated" || return 1; fi
  kept_at=$OPEN_LIST_AT; kept_base=$OPEN_LIST_AT
}
gate=0; gate_backs=0; adm_since=0
# SITE_LANE_OVERLAP=1 (not in the site gate): the next claim is taken and checked while the one before still lands (the
# landing waits for the merger's turn and the push gap; the checks are quick on the checking server). At most two
# claims at once, landing in the order they were claimed (the loop's overlap, below; tools/site_batch.sh
# SITE_LAND_AFTER). 0 (the default): one claim at a time, as before.
overlap=0
if [[ ${SITE_LANE_GATE:-0} == 1 ]]; then
  gate=1; export SITE_PUBLISHER_ONLY=1
  empty_max=$(num "${SITE_LANE_EMPTY_CLAIMS:-}" 3)
  back_base=$(num "${SITE_GATE_BACKOFF_SECONDS:-}" 60); (( back_base >= 1 )) || back_base=1
  back_max=$(num "${SITE_GATE_BACKOFF_MAX_SECONDS:-}" 1800); (( back_max >= back_base )) || back_max=$back_base
  adm_grace=$(num "${SITE_GATE_PUBLISHER_GRACE_SECONDS:-}" 600)
  lane_wait_max=$(num "${SITE_LANE_WAIT:-}" 600); (( lane_wait_max <= 600 )) || lane_wait_max=600
  export SITE_LANE_WAIT=$lane_wait_max OMA_WAIT_POLL_SECONDS="${OMA_WAIT_POLL_SECONDS:-10}" OMA_WAIT_ONE_SHOT=1
  unset BATCH_OPEN_PATHS BATCH_OPEN_PATHS_AT SITE_MAP_REUSE_SECONDS   # (every claim builds its own map: above)
fi
[[ ${SITE_LANE_OVERLAP:-0} == 1 ]] && (( ! gate )) && overlap=1
# (the site gate) back off: SITE_GATE_BACKOFF_SECONDS doubled at each backoff in a row, capped, jittered (half to whole)
backoff() {
  local b=$back_base k=0 s
  while (( k < gate_backs && b < back_max )); do b=$(( b * 2 )); k=$(( k + 1 )); done
  (( b <= back_max )) || b=$back_max
  s=$(( b - b / 2 + RANDOM % (b / 2 + 1) )); gate_backs=$(( gate_backs + 1 ))
  (( s <= end - $(date +%s) )) || s=$(( end - $(date +%s) )); (( s >= 1 )) || s=1   # (never past the worker's end)
  log "gate: $1: backing off ${s}s (backoff $gate_backs in a row)"; sleep "$s"
}
# One lane on a new checking server (docs/checking-boxes.md, "A new box on one site lane"). The repository variable
# SITE_AX_LANE names the lane (SHARD, "site-<n>"); empty, or another lane: the lane is as before. The server's address
# and gateway key come from LEANFAST_AX_URL, LEANFAST_AX_KEY_ID and LEANFAST_AX_SECRET, taken together or not at all, so
# a key is only ever sent to the box that issued it. Nothing is decided on that server's word (SITE_REMOTE_CHECK_ONLY=1,
# tools/site_batch.sh): its accepts and its rejections are checked here too. A setting missing or malformed, the usual
# server's own address or key, or a runner with no Lean: the lane keeps its usual server and says why, in one line. The
# LEANFAST_AX_* never reach a claim: they are read here and unset, whichever server is used.
# Before every claim (ax_claim) main's .github is read again: no stop there, and the replay's summary there, or the claim
# goes to the usual server, with its settings as they were (ax_off). So it does when GitHub cannot say. The first such
# claim also takes the hold, which no two runs have at once (.github/site-ax-stop.sh says what each of these is). At that
# server's first wrong verdict (tools/site_batch.sh check_only_stop, which leaves $SITE_AX_STOP_FILE) it gets no claim
# more in this run (ax_back), nor in a later one until a person clears the stop
ax_host() { local h=${1#*://}; h=${h%%/*}; h=${h%%:*}; printf '%s' "${h,,}"; }
ax_vars=(LEANFAST_URL LEANFAST_KEY_ID LEANFAST_SECRET SITE_REMOTE_CHECK_ONLY SITE_REMOTE_WAVES SITE_REMOTE_ACCEPT SITE_REMOTE_FAULT
  SITE_ACCEPT_SHADOW SITE_REMOTE_WAIT_MAX SITE_BATCH_MAX SITE_AX_STOP_FILE)
declare -A ax_was=() ax_new=(); ax=0   # (each as it was, and for the new server; ax=1: this lane may use it)
ax_lane() {
  local u=${LEANFAST_AX_URL:-} k=${LEANFAST_AX_KEY_ID:-} s=${LEANFAST_AX_SECRET:-} on=${SITE_AX_LANE:-} us=${LEANFAST_SECRET:-} why="" n
  unset LEANFAST_AX_URL LEANFAST_AX_KEY_ID LEANFAST_AX_SECRET SITE_AX_LANE SITE_REMOTE_CHECK_ONLY SITE_AX_STOP_FILE
  [[ -n $on && $on == "${SHARD:-}" ]] && (( ! gate )) || return 0
  if [[ ! $on =~ ^site-[0-9]$ ]]; then why="'${on:0:20}' is not a site lane"
  elif [[ -n ${SITE_SPLIT:-} || ${SITE_NO_LOCAL_LEAN:-0} != 0 || ${OMA_NO_LOCAL_CHECKS:-0} != 0 ]]; then why="this runner has no Lean, and a new server's verdicts must be checked here"
  elif [[ ${SITE_SECOND_TRY:-1} == 0 ]]; then why="SITE_SECOND_TRY=0 turns every checking server off"
  elif [[ -z $u || -z $k || -z $s ]]; then
    why="not set:$([[ -n $u ]] || echo " secret LEANFAST_AX_URL")$([[ -n $k ]] || echo " secret LEANFAST_AX_KEY_ID")$([[ -n $s ]] || echo " secret LEANFAST_AX_SECRET")"
  elif [[ ! $u =~ ^https://[A-Za-z0-9]([A-Za-z0-9.-]*[A-Za-z0-9])?(:[0-9]{1,5})?/?$ ]]; then why="LEANFAST_AX_URL is not https://<host>[:<port>]"
  elif [[ ! $k =~ ^[A-Za-z0-9._-]{1,64}$ || ! $s =~ ^([0-9A-Fa-f]{2}){16,}$ ]]; then why="LEANFAST_AX_KEY_ID or LEANFAST_AX_SECRET is malformed (a name; an even number of hex digits, 32 at least)"
  elif [[ -n ${LEANFAST_URL:-} && $(ax_host "$u") == "$(ax_host "$LEANFAST_URL")" ]]; then why="LEANFAST_AX_URL is the usual server's own host"
  elif [[ $k == "${LEANFAST_KEY_ID:-}" || ${s,,} == "${us,,}" ]]; then why="LEANFAST_AX_KEY_ID or LEANFAST_AX_SECRET is the usual server's own"
  fi
  if [[ -n $why ]]; then ax_not "$why"; return 0; fi
  for n in "${ax_vars[@]}"; do [[ ! -v $n ]] || ax_was[$n]=${!n}; done
  # (check mode waits 300 s for a server by default: too short to compare the slower files. Smaller claims: every file
  # is compiled here too)
  n=$(num "${SITE_AX_BATCH_MAX:-}" 60); (( n >= 1 && n <= 200 )) || n=60
  (( $(num "${SITE_BATCH_MAX:-}" 100) > n )) || n=${SITE_BATCH_MAX:-}
  ax_new=([LEANFAST_URL]=$u [LEANFAST_KEY_ID]=$k [LEANFAST_SECRET]=$s [SITE_REMOTE_CHECK_ONLY]=1 [SITE_REMOTE_WAVES]=1
    [SITE_REMOTE_ACCEPT]=check [SITE_REMOTE_FAULT]=local [SITE_ACCEPT_SHADOW]=0 [SITE_REMOTE_WAIT_MAX]=${SITE_REMOTE_WAIT_MAX:-1800}
    [SITE_BATCH_MAX]=$n [SITE_AX_STOP_FILE]=$BC.ax-stop)
  rm -f "$BC".ax-*; ax=1
}
ax_not() { log "SITE_AX_LANE=$SHARD: the new checking server is not used, the lane keeps its usual one: $1"; }
ax_off() { local v; for v in "${ax_vars[@]}"; do if [[ -v ax_was[$v] ]]; then export "$v=${ax_was[$v]}"; else unset "$v"; fi; done; }
# ax_claim: which server the claim about to start gets
ax_claim() {
  (( ax )) || return 0
  local v
  ax_off
  bash "$ROOT/.github/site-ax-stop.sh" read "$BC.ax-seen"; v=$?
  if (( v == 0 )) && [[ ! -e $BC.ax-hold ]]; then bash "$ROOT/.github/site-ax-stop.sh" hold "$BC.ax-hold" "$SHARD"; v=$?; (( v != 1 )) || v=4; fi
  case $v in
    0) for v in "${ax_vars[@]}"; do export "$v=${ax_new[$v]}"; done
       log "SITE_AX_LANE=$SHARD: this claim's files go to the new checking server, and every verdict of it is checked here" ;;
    1) ax=0; ax_not "it was stopped and nobody has cleared the stop (.github/site-ax-lane-stop on main says why; delete it to clear)" ;;
    3) ax=0; ax_not "no summary of a replay of 1,000 files or more with none wrong (.github/site-ax-replay on main, docs/checking-boxes.md)" ;;
    4) ax=0; ax_not "another run has it, or one that had it died or could not write its stop (the tag oma-site-ax/in-use says which; delete it once that is cleared)" ;;
    *) ax_not "whether it is stopped (.github on main, the tag oma-site-ax/in-use) could not be read: this claim only" ;;
  esac
}
# ax_back: a claim met a wrong verdict: the usual server for the rest of the run, and the stop on main
ax_back() {
  (( ax )) && [[ -e $BC.ax-stop ]] || return 0
  ax=0; ax_off; ax_free
}
# ax_free: at a stop and at the lane's end: the stop, if any, is on main, then the hold is taken away
ax_free() {
  local m
  [[ -e $BC.ax-hold || -e $BC.ax-hold.asked ]] || return 0
  bash "$ROOT/.github/site-ax-stop.sh" free "$BC.ax-hold" "$BC.ax-stop"
  case $? in
    0) [[ ! -e $BC.ax-stop ]] || log "the new checking server is stopped: the lane is back on its usual server, and no lane uses the new one until .github/site-ax-lane-stop is deleted from main" ;;
    1) m="the stop could NOT be written on main. No lane uses the new checking server all the same: the tag oma-site-ax/in-use is left there. To clear it, once the cause is known and fixed: delete that tag (docs/checking-boxes.md)"
       log "$m"; echo "::error title=New checking server, stop not saved::$m" ;;
    *) m="the tag oma-site-ax/in-use could not be taken away: no lane uses the new checking server until a person deletes it"
       log "$m"; echo "::warning title=New checking server, hold left::$m" ;;
  esac
}
ax_lane
unset SITE_OPEN_QUEUE SITE_OPEN_QUEUE_AT
# pre_claim: what comes before each claim (the gate's switches, the queue's length, the list of open batches): 0 claim
# now, 1 not now (looked at again, after its pause), 2 the lane stops ($why says why)
pre_claim() {
  ax_back   # (the new checking server's stop, above: nothing without one)
  # (the site gate: its switch, then the publisher's, on main as fetched now; SITE_LANE_GATE above)
  if (( gate )); then
    if ! timeout -k 5 120 "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" 2>/dev/null; then
      log "gate: main could not be fetched: again in ${err_wait}s"; sleep "$err_wait"; return 1
    fi
    gm=$("${G[@]}" rev-parse -q --verify refs/batch/main) || gm=""
    if ! site_gate_on "$gm"; then log "gate: .github/site-gate on main (${gm:0:12}) is not \"use <expiry>\": the worker stops"; why=off; return 2; fi
    plo=0; publisher_lanes_on "$gm" || plo=$?
    if (( plo )); then
      log "gate: .github/publisher-lanes on main (${gm:0:12}) is not \"use <expiry>\": the worker stops (it lands only through the publisher, never pushing to main itself, and frees its runner)"; why=publisher; return 2
    fi
    # the publisher's admission (035 publisher.admit_until, its heartbeat): a worker holds no runner while nothing lands
    adm=""; publisher_store_secret && { adm=$(lane_cli admission 2>/dev/null | tail -1) || adm=""; }
    if [[ $adm != open ]]; then
      (( adm_since )) || adm_since=$(date +%s)
      if (( $(date +%s) - adm_since >= adm_grace )); then
        log "gate: the publisher's admission is ${adm:-unreadable} (for ${adm_grace}s or more): the worker stops (it lands only through the publisher, and frees its runner)"; why=publisher; return 2
      fi
      log "gate: the publisher's admission is ${adm:-unreadable}: no claim; looking again in ${err_wait}s"; sleep "$err_wait"; return 1
    fi
    adm_since=0
  fi
  # the queue's length (public, at most a minute old): unreadable counts as long (the claim itself then says whether
  # the site is live and has anything to give)
  queued=$(curl -sS -m 20 "$SITE/api/queue" 2>/dev/null | jq -r '.counts.queued // empty | numbers' 2>/dev/null) || queued=""
  if [[ $queued =~ ^[0-9]+$ ]] && (( queued < min_queued )); then
    (( low_since )) || low_since=$(date +%s)
    if (( $(date +%s) - low_since >= idle_exit * 60 )); then log "the queue has stayed under $min_queued receipts for ${idle_exit} minutes ($queued now): the lane stops"; why=short; return 2; fi
    log "$queued receipts queued (under $min_queued): looking again in ${idle}s"; sleep "$idle"; return 1
  fi
  low_since=0
  # the open batches, taken again when the list is older than SITE_LANE_LIST_MINUTES (10): the list every job shares
  # (tools/batch_lib.sh shared_open_batches: one job lists for all, at most every 10 minutes; GitHub's search allows
  # 30 requests a minute, and one list of ~8,000 batches takes ~80). Its age counts from when it was listed, by
  # whichever job listed it
  # (looked at once a minute at most: a list taken stale while another job lists keeps its old time)
  if (( $(date +%s) - list_at >= list_every * 60 && $(date +%s) - list_checked >= 60 )); then
    list_checked=$(date +%s); unset SITE_OPEN_QUEUE SITE_OPEN_QUEUE_AT; list_at=0
    if kb=$kept_base && list_kept; then
      export SITE_OPEN_QUEUE="$BC.queue" SITE_OPEN_QUEUE_AT=$OPEN_LIST_AT; list_at=$OPEN_LIST_AT
      log "the open batches: $(wc -l < "$BC.queue"), the list kept from $(date -u -d "@$kb" +%H:%M:%S) brought up to date (as of $(date -u -d "@$OPEN_LIST_AT" +%H:%M:%S))"
    elif shared_open_batches "$BC.queue"; then export SITE_OPEN_QUEUE="$BC.queue" SITE_OPEN_QUEUE_AT=$OPEN_LIST_AT; list_at=$OPEN_LIST_AT
      log "the open batches: $(wc -l < "$BC.queue") listed"
      list_keep || { kept_at=0; log "the open batches: the list could not be kept for the next claims"; }
    elif kb=$kept_base && list_kept "$keep_max"; then
      export SITE_OPEN_QUEUE="$BC.queue" SITE_OPEN_QUEUE_AT=$OPEN_LIST_AT; list_at=$OPEN_LIST_AT
      log "the open batches: no shared list could be had: $(wc -l < "$BC.queue"), the list kept from $(date -u -d "@$kb" +%H:%M:%S) ($(( ($(date +%s) - kb) / 60 )) min old) brought up to date (as of $(date -u -d "@$OPEN_LIST_AT" +%H:%M:%S))"
    elif [[ ${SITE_LANE_CLAIM_WITHOUT_LIST:-0} == 1 ]]; then log "the open batches could not all be listed: the claim lists them itself"
    else log "the open batches could not all be listed: no claim until they are (a claim would hand its files back)"; fi
  fi
  # no list: no claim (above), looked for again in SITE_LANE_ERROR_SECONDS (a gate worker: its backoff), at most once a
  # minute (list_checked)
  if [[ -z ${SITE_OPEN_QUEUE:-} && ${SITE_LANE_CLAIM_WITHOUT_LIST:-0} != 1 ]]; then
    if (( gate )); then backoff "no list of the open batches"; else sleep $(( err_wait > 0 ? err_wait : 1 )); fi
    return 1
  fi
  ax_claim
  return 0
}
# post_claim <the claim's exit> <its log>: what follows a claim (its files landed counted; the lane stopped; the pause
# before the next): 0 the lane goes on, 2 it stops ($why says why)
post_claim() {
  local src=$1 clog=$2
  # (the claim's own log lines only, whole lines: "HH:MM:SS <message>"; a file's or the checking server's text appears
  # inside other lines, never as one of these)
  n=$(grep -oxE '[0-9]{2}:[0-9]{2}:[0-9]{2} claim c[0-9]+: [0-9]+ files, [0-9]+ landed' "$clog" | tail -1 | awk '{ print $(NF-1) }')
  [[ $n =~ ^[0-9]+$ ]] && landed=$(( landed + n ))
  if (( src == 5 )); then
    echo "::error title=Site queue halted::site_batch.sh: $(grep -m1 'receipt numbers are reused' "$clog" | cut -c1-300)"
    log "receipt numbers reused: the lane stops"; why=halted; return 2
  fi
  if (( src == 9 )); then   # (SITE_NO_LOCAL_LEAN=1 without the checking server in land mode: nothing can be checked)
    echo "::error title=Site lane stopped::site_batch.sh: $(grep -m1 'SITE_NO_LOCAL_LEAN=1' "$clog" | cut -c1-300)"
    log "SITE_NO_LOCAL_LEAN=1 without the checking server in land mode: the lane stops"; why=config; return 2
  fi
  # nothing reached a check (all decided or deferred first): the next claim at once, up to SITE_LANE_EMPTY_CLAIMS (20)
  # in a row (then a pause: the queue's claimable head is all deferred for now)
  if (( src == 6 )); then
    # (22 Dec) none checked while GitHub refuses the heads of open batches (HTTP 429: its map says so, and the pause is
    # on, tools/batch_lib.sh _map_cooldown): the next claim now would only defer its receipts as well, and list the
    # heads and fetch main for nothing. After the pause, at most BATCH_MAP_THROTTLE_SECONDS (300); not an empty claim
    local cool=0
    grep -qE '^open batches map: GitHub refuse[sd] ' "$clog" && cool=$(_map_cooldown "${BATCH_MAP_KEEP:-$WS/.git/oma-open-map}")
    if (( cool > 0 )); then
      (( cool <= end - $(date +%s) )) || cool=$(( end - $(date +%s) )); (( cool >= 1 )) || cool=1
      log "nothing to check while GitHub refuses the open batches' heads: the next claim in ${cool}s"; sleep "$cool"; return 0
    fi
    empty=$(( empty + 1 )); (( empty < empty_max )) && return 0
    if (( gate )); then empty=0; backoff "$empty_max claims in a row with nothing to check"; return 0; fi
    log "$empty claims in a row with nothing to check: again in ${idle}s"; empty=0; sleep "$idle"; return 0
  fi
  empty=0
  # (tools/site_batch.sh: no claim, the run's deadline too near for the checking server to get one in time. A later
  # claim is only nearer it: the lane ends, never a claim loop to its end)
  if grep -qE "^[0-9]{2}:[0-9]{2}:[0-9]{2} the run's deadline is too near for the checking server to get this claim \(.*\): nothing claimed$" "$clog"; then
    log "the run's deadline is too near for the checking server to get a claim: the lane ends"; why=time; return 2
  fi
  if grep -qxE "[0-9]{2}:[0-9]{2}:[0-9]{2} (the site is not live: nothing to take|the site's queue is empty|the run's deadline is too near for a claim's checks: nothing claimed|the checking server[^:]*: nothing claimed)" "$clog"; then
    if (( gate )); then backoff "nothing to claim now"; else log "nothing to claim now: again in ${idle}s"; sleep "$idle"; fi
  elif (( gate && src == 0 )); then gate_backs=0
  elif (( src != 0 )); then
    (( src == 4 )) && { list_at=0; list_checked=0; }   # the open batches could not be read: listed again before the next claim
    log "the claim failed (exit $src): again in ${err_wait}s"; sleep "$err_wait"
  fi
  return 0
}
# SITE_LANE_PURGE_MINUTES=M (unset or 0: none; at least 10): the queue's purge (tools/site_batch.sh --main-sync, which
# rejects without any check the receipts main already answers) from the lanes too, in turns: time is cut into turns of M
# minutes, turn n is the lane site-<n mod 6>'s, one purge a turn, and a lane that is not running leaves its turn empty.
# The loop's shard 0 keeps its own (tools/batch_pr.sh); alone, nothing was purged from its end to the next loop's first
# pass, about an hour. Two purges at once do no harm: the site rejects a receipt only while it is still queued as
# offered. In the background, never waited for, over by the lane's end (stopped then, purge_stop, when the lane ends
# early); the index of main brought up to date as a claim does (SITE_MAIN_SYNC_MODE=delta); one at a time in this checkout
# (--main-sync's own lock).
purge_min=$(num "${SITE_LANE_PURGE_MINUTES:-}" 0); (( purge_min == 0 || purge_min >= 10 )) || purge_min=10
purge_turn=-1; purge_pid=""; purge_me=""; [[ ${SHARD:-} =~ ^site-([0-5])$ ]] && purge_me=${BASH_REMATCH[1]}
maybe_purge() {
  (( purge_min > 0 && ! gate )) && [[ -n $purge_me ]] || return 0
  local n now; now=$(date +%s); n=$(( now / (purge_min * 60) ))
  (( n != purge_turn && n % 6 == purge_me && now < end )) || return 0
  purge_turn=$n
  log "the queue's purge: this lane's turn"
  BC="$BC.site-main" SITE_DEADLINE=$end SITE_MAIN_SYNC_MODE=delta SITE_MAIN_SYNC_FULL_SECONDS=300 \
    bash "$ROOT/tools/site_batch.sh" --main-sync < /dev/null & purge_pid=$!
}
# The purge still running when the lane ends (stopped early: short, halted, config) is stopped, it and every process under
# it: they hold the lane's output, and the job's next steps would wait for them, up to the purge's whole time. Each is
# held (STOP) until no new one is found, so none is missed, then TERM to all, and KILL to those left 3 s later. What the
# purge had not confirmed stays queued and is offered again.
purge_stop() {
  local k p all=" $purge_pid " new=" $purge_pid "
  [[ -n $purge_pid ]] && kill -0 "$purge_pid" 2> /dev/null || return 0
  log "the queue's purge: stopped with the lane"
  for (( k = 0; k < 50; k++ )); do
    [[ -n ${new// /} ]] || break
    kill -STOP $new 2> /dev/null
    new=$(ps -eo pid=,ppid= | awk -v A="$all" '
      { pid[NR] = $1; pp[NR] = $2 }
      END { n = split(A, a, " "); for (i = 1; i <= n; i++) old[a[i]] = in_[a[i]] = 1
        do { ch = 0; for (i = 1; i <= NR; i++) if (!(pid[i] in in_) && (pp[i] in in_)) { in_[pid[i]] = 1; ch = 1 } } while (ch)
        for (p in in_) if (!(p in old)) printf "%s ", p }')
    all+="$new "
  done
  kill -TERM $all 2> /dev/null; kill -CONT $all 2> /dev/null
  for (( k = 0; k < 30; k++ )); do
    p=$(ps -o stat= -p "$(tr -s ' ' ',' <<< "$all" | sed 's/^,//; s/,$//')" 2> /dev/null | grep -vc '^Z'); [[ $p == 0 ]] && break; sleep 0.1
  done
  kill -KILL $all 2> /dev/null; wait "$purge_pid" 2> /dev/null; purge_pid=""
}
if (( ! overlap )); then
while (( $(date +%s) < end )); do
  maybe_purge
  pre_claim; r=$?; (( r == 1 )) && continue; (( r == 2 )) && break
  claims=$(( claims + 1 ))
  rm -rf "$BC.site"; BC="$BC.site" SITE_DEADLINE=$(( end + after )) bash "$ROOT/tools/site_batch.sh" 2> "$BC.site.log"; src=$?
  cat "$BC.site.log" >&2
  post_claim "$src" "$BC.site.log" || break
done
else
# The overlap (SITE_LANE_OVERLAP=1, above): each claim runs in the background, in a slot of its own (0 or 1: its work
# directory $BC.site.<slot>, and the ref it fetches main into, refs/batch/main-s<slot>, BATCH_MAIN_REF, so a slower
# fetch of one never moves the other's main back), with markers named by the claim's number in the lane, never reused
# ($BC.ov/<n>.checked, .landed, .rc, .pid, .log). A claim starts only when none runs, or when the one running has ended
# its checks (<n>.checked: it is landing, or only lands a ladder's links, tools/site_batch_remote.sh r_checked_early,
# still sending the links' dependents), so at most two at once: one checking, one landing. Each is a process of its
# own, with its own lease renewals (tools/site_batch.sh renews its claim while it lives, whatever the other does). Each
# is told the marker of the claim before it (SITE_LAND_AFTER: <n-1>.landed, written by tools/site_batch.sh once its
# landing is over, and by the slot's shell when the claim ends, however it ended, or by this loop when neither the
# shell nor the claim runs any more), so the lane's claims land in the order they were claimed; a marker is removed only
# once no running claim can still wait for it. Each running claim's id is in $BC.ov/live (SITE_OUTBOX_LIVE): the other
# claim's outbox replay leaves its rows alone (tools/batch_lib.sh outbox_open). A claim that ends is read as in the loop
# above (post_claim, its pauses included), oldest first; the lane's time out, or a stop, starts nothing more and waits
# for the claims still running (their deadline, SITE_DEADLINE, bounds them as above).
OV_PID=(); OV_PST=(); OV_N=(); OV_SLOT=(); OV_AFTER=(); ov_stop=0
ov_poll=$(num "${SITE_LANE_OVERLAP_POLL:-}" 5); (( ov_poll >= 1 )) || ov_poll=1
rm -rf "$BC.ov"; mkdir -p "$BC.ov/live" || exit 1
# ov_st <pid>: the process's start time (/proc/<pid>/stat field 22, else ps's lstart), so a pid used again by another
# process is never taken for the claim's; nothing when there is no such process
ov_st() {
  local s
  if s=$(cat "/proc/$1/stat" 2> /dev/null) && [[ -n $s ]]; then s=${s##*) }; set -- $s; printf '%s\n' "${20:-}"; return 0; fi
  s=$(ps -o lstart= -p "$1" 2> /dev/null) && [[ -n $s ]] && printf '%s\n' "${s// /_}"
}
export -f ov_st
# ov_alive <pid> [<start time>]: running (a zombie is not), and the same process (its start time, when known)
ov_alive() {
  local s; s=$(ps -o stat= -p "$1" 2> /dev/null) || return 1; [[ -n $s && $s != Z* ]] || return 1
  [[ -z ${2:-} || $(ov_st "$1") == "$2" ]]
}
ov_start() {
  local n=$claims slot=0 aft="" prev="" m d k ov="$BC.ov"   # (ov: $BC before the claim's own BC below)
  for k in "${OV_SLOT[@]}"; do [[ $k == 0 ]] && slot=1; done
  # (FIFO: the claim lands after the newest claim still running, the one it was claimed after; none: at once)
  (( ${#OV_N[@]} )) && { aft=${OV_N[${#OV_N[@]} - 1]}; prev="$ov/$aft.landed"; }
  m="$ov/$n"; d="$BC.site.$slot"
  rm -rf "$d" "$m".*
  # The claim's own process writes its pid and start time (<n>.pid), then runs tools/site_batch.sh only while the slot's
  # shell is still its parent: a shell killed before that leaves no claim behind (nothing claimed), and one killed after
  # leaves the pid the loop below follows
  ( W=$BASHPID
    BC="$d" BATCH_MAIN_REF="refs/batch/main-s$slot" SITE_DEADLINE=$(( end + after )) SITE_CHECKED_FILE="$m.checked" \
      SITE_LANDED_FILE="$m.landed" SITE_LAND_AFTER="$prev" SITE_OUTBOX_LIVE="$ov/live" SITE_OUTBOX_LIVE_FILE="$ov/live/$n" \
      OV_M="$m" OV_W="$W" OV_SB="$ROOT/tools/site_batch.sh" \
      bash -c 'printf "%s %s\n" "$$" "$(ov_st "$$")" > "$OV_M.pid" || exit 1
        [[ $(ps -o ppid= -p "$$" 2> /dev/null | tr -d " ") == "$OV_W" ]] || exit 1
        unset OV_M OV_W; exec bash "$OV_SB"' 2> "$m.log" &
    wait "$!"; rc=$?
    rm -f "$ov/live/$n"; [[ -e $m.checked ]] || : > "$m.checked"; [[ -e $m.landed ]] || : > "$m.landed"; echo "$rc" > "$m.rc" ) &
  OV_PID+=("$!"); OV_PST+=("$(ov_st "$!")"); OV_N+=("$n"); OV_SLOT+=("$slot"); OV_AFTER+=("$aft")
  log "claim $n started in slot $slot${aft:+ (it lands after claim $aft: FIFO)}"
}
ov_mtime() { stat -c %Y "$1" 2> /dev/null || echo ""; }
ov_reap() {   # the claims that ended, oldest first: read as in the loop above; 2 when one stops the lane
  local k n m c cst src f keep_p=() keep_st=() keep_n=() keep_s=() keep_a=() r=0 low ck ld w
  for k in "${!OV_PID[@]}"; do
    n=${OV_N[$k]}; m="$BC.ov/$n"
    if [[ ! -e $m.rc ]]; then
      # (the slot's shell first, then the claim's <n>.pid: read before the shell's check, a shell killed in between would
      # leave a claim it had just started untracked; read after it, the claim's pid is there whenever it was started)
      c=""; cst=""
      if ov_alive "${OV_PID[$k]}" "${OV_PST[$k]}"; then c=shell; elif [[ -s $m.pid ]]; then read -r c cst < "$m.pid"; fi
      if [[ $c == shell ]] || { [[ $c =~ ^[0-9]+$ ]] && ov_alive "$c" "$cst"; }; then
        keep_p+=("${OV_PID[$k]}"); keep_st+=("${OV_PST[$k]}"); keep_n+=("$n"); keep_s+=("${OV_SLOT[$k]}"); keep_a+=("${OV_AFTER[$k]}"); continue
      fi
      # (neither the slot's shell nor its claim runs. The shell may have written the exit just now: read again, so an
      # exit 5 or 9 is never hidden. None: the shell was killed. Ended, failed; its markers written here, so the next
      # claim never waits for it)
      if [[ ! -e $m.rc ]]; then
        log "claim $n: its run ended without an exit status (its shell killed?): taken as failed"
        rm -f "$BC.ov/live/$n"; [[ -e $m.checked ]] || : > "$m.checked"; [[ -e $m.landed ]] || : > "$m.landed"
        ( set -C; echo 1 > "$m.rc" ) 2> /dev/null   # (noclobber: never over an exit status the shell wrote meanwhile)
      fi
    fi
    wait "${OV_PID[$k]}" 2> /dev/null; src=$(cat "$m.rc" 2> /dev/null); [[ $src =~ ^[0-9]+$ ]] || src=1
    cat "$m.log" >&2
    # (for the lane's own watch: how long its landing took after its checks, git's lock or commit-graph complaints in its
    # log, and a live-claim file its end did not remove)
    ck=$(ov_mtime "$m.checked"); ld=$(ov_mtime "$m.landed")
    w=$(grep -cE '\.lock|commit-graph' "$m.log" 2> /dev/null); [[ $w =~ ^[0-9]+$ ]] || w=0
    log "claim $n ended (exit $src): its landing ended $(( ${ld:-0} - ${ck:-0} ))s after its checks"
    (( w )) && log "claim $n: $w git lock or commit-graph lines in its log (see above)"
    if [[ -e $BC.ov/live/$n ]]; then log "claim $n: its live-claim file was left behind: removed"; rm -f "$BC.ov/live/$n"; fi
    post_claim "$src" "$m.log" || r=2
  done
  OV_PID=("${keep_p[@]}"); OV_PST=("${keep_st[@]}"); OV_N=("${keep_n[@]}"); OV_SLOT=("${keep_s[@]}"); OV_AFTER=("${keep_a[@]}")
  # (the markers no running claim can wait for any more: below every running claim's number and every running claim's
  # own wait target, the claim it lands after, which need not be the one just before it: a claim in between may have
  # ended early)
  low=$(( claims + 1 ))
  for k in "${OV_N[@]}" "${OV_AFTER[@]}"; do [[ $k =~ ^[0-9]+$ ]] && (( k < low )) && low=$k; done
  for f in "$BC.ov"/*.rc; do
    [[ -e $f ]] || continue; k=${f##*/}; k=${k%.rc}
    [[ $k =~ ^[0-9]+$ ]] && (( k < low )) && rm -f "$BC.ov/$k".*
  done
  return "$r"
}
while :; do
  ov_reap || ov_stop=1
  (( ov_stop )) || maybe_purge
  if (( ov_stop || $(date +%s) >= end )); then (( ${#OV_PID[@]} )) || break; sleep "$ov_poll"; continue; fi
  # (two running, or the one running still checking: nothing more now)
  if (( ${#OV_PID[@]} >= 2 )) || { (( ${#OV_PID[@]} == 1 )) && [[ ! -e $BC.ov/${OV_N[0]}.checked ]]; }; then sleep "$ov_poll"; continue; fi
  pre_claim; r=$?; (( r == 1 )) && continue; (( r == 2 )) && { ov_stop=1; continue; }
  claims=$(( claims + 1 ))
  ov_start
done
fi
if (( overlap )); then   # (the lane's own watch: nothing of a claim may outlive its run)
  left=$(ls "$BC.ov/live" 2> /dev/null | tr '\n' ' '); [[ -z $left ]] || log "live-claim files left at the lane's end: $left"
fi
purge_stop
ax_back; ax_free   # (a stop met by the run's last claim; the hold)
log "$claims claims, $landed files landed"
[[ -z ${SITE_LANE_END_FILE:-} ]] || echo "$why" > "$SITE_LANE_END_FILE" || log "cannot write $SITE_LANE_END_FILE"
exit 0
