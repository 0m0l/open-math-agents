# shellcheck shell=bash disable=SC2034,SC2153,SC2154  # (sourced by tools/site_batch.sh: its globals, set and read there)
# The claim's checks on the remote checking server (tools/leanfast.py), for tools/site_batch.sh: sourced by it only
# when SITE_REMOTE_WAVES=1 and LEANFAST_URL, LEANFAST_KEY_ID and LEANFAST_SECRET are all set (its "remote" section says
# what the modes mean). It decides what it can and leaves the rest undecided for the checks here (run_phases), so every
# invariant after the checks (filing order, prerequisites, credit holds, the claim's lease, the push) is the same code.
#
# Rounds: every file that can be checked now is sent at once (no statements -> reductions -> proofs barrier): a file
# whose prerequisite is not in the claim (on main, or a catalogue problem: plan() decides it at landing, as for a file
# checked here), or is in the claim and landed already, on main as it is (the first round: the claim's START; later
# rounds: the last landing). A file whose prerequisite is in the claim and not landed yet: SITE_REMOTE_ACCEPT=land, sent
# in a later round once that prerequisite has landed in a wave (a prerequisite checked here: the file is checked here
# too, after it); check, checked here (the phase flow, as before). A prerequisite in the claim that was rejected: the
# file is rejected, as plan() does ("its prerequisite ... was not merged"). These rules are applied until nothing
# changes (r_settle), so whole chains are decided at once.
# Room: a round is sent in parts that fit the server's room (GET /v1/capacity: room, limit_queued_all; never more than
# limit_queued_all or 500 files in one POST), each with its own client_batch_id (<claim>-r<round>-p<part>, so a retried
# POST never queues twice). While files are in flight, a part waits until it can hold SITE_REMOTE_MIN_PART files (8, or
# all that are left, and never more than the server's limit less this claim's files in flight). Files that do not fit
# wait for room (polling what is in flight, or SITE_REMOTE_ROOM_SECONDS between capacity calls), up to
# SITE_REMOTE_WAIT_MAX and never past the run's deadline; waves and polls go on while they wait. A part is sent only
# while a try can still end before the deadline, within SITE_REMOTE_WAIT_MAX and while the server answers; a file never
# sent at the deadline goes back, keeping its place, no try used; one never sent for want of room within
# SITE_REMOTE_WAIT_MAX, or because the server stopped answering: check, checked here; land, the server's doing (r_infra).
# Every request to the server is cut at the time left (r_lf: the run's deadline less SITE_REMOTE_TAIL,
# SITE_REMOTE_WAIT_MAX); once it is spent no request is made (no fresh seconds after it), but the cancels at the end (a
# fixed budget of their own: 3 tries, 10 s each). Every POST's client_batch_id is recorded before it is sent
# ($BC/remote.pending) and stays there until its batch id is known and registered (remote.batches), or the server
# refused that POST outright (nothing made: 400, 413, 429; 401 on the id's only POST). One whose answer was lost (no
# answer, a 5xx, an answer without a batch id) is POSTed again with the same id at the end and at the exit (r_recover,
# fixed budgets: the server answers with the batch it made) and that batch cancelled; what is still unresolved at the
# exit is logged (a lease ends only a batch's queued jobs, not its running ones). A file is sent as its exact bytes
# (CR, CRLF kept), only when they hash to the receipt's blob and are UTF-8 (else it is checked here).
# Waves (land): every BATCH_WAVE_SECONDS (150), and at once when nothing is in flight and files were accepted since the
# last wave (once SITE_WAVE_MIN_SECONDS, 0, passed since it: 9 Dec, with 5 s checks the server drained often and a
# claim pushed 1-3 files every ~150 s, 12 pushes in an hour, taking most of the shared push gap's slots; batch-pr.yml
# passes both from the repository variables SITE_WAVE_SECONDS / SITE_WAVE_MIN_SECONDS; not due: they land at the end;
# never held back while a file waits for a prerequisite accepted in this claim: r_depwait), the files accepted so far
# land (land_accepted: the same plan, push and refusal rules) and the decided files are reported (report_wave: a row the site did not acknowledge is sent again). Once the claim lapsed or its landing
# stopped, nothing more is sent and nothing is checked here: the files not decided go back, keeping their place.
# Verdicts (each needs env_commit, the main the server checked against, to be a commit of main (refs/batch/main) that
# contains the commit the file was sent on: else it is the server's doing, r_infra):
#   rejected (proof size only)      checked here against this runner's proof limits, including per-proof exceptions
#   rejected (a genuine Lean error)  final, if the file's prerequisites at env_commit are those it was meant to be
#                                   checked against (START's for one not in the claim, the claim's own blob for one in
#                                   it), and its own path there is as on START (the shortest-proof rule); else checked
#                                   again (r_infra), never rejected. In both modes, env_pinned or not (as check mode
#                                   has always taken a rejection)
#   accepted                        land: a new file lands if the result says its environment was pinned
#                                   (env_pinned: true: lts-check compiled against an immutable snapshot of exactly
#                                   env_commit, not a live checkout that may change mid-check) and shows the parity checks (parity "reviewed";
#                                   a proof or reduction: guard and axioms and no sorry in its log or reason; a
#                                   statement, which stops at compile and may hold sorry placeholders: compile), and
#                                   only while its prerequisites' blobs on main are those at env_commit (plan:
#                                   r_ctx_same); a shorter proof replacing one on main too, when the server weighed it
#                                   against main's very file (r_replace_meta); else (a replacement not so weighed, no parity, a proof's sorry) it is
#                                   checked here; check: checked here
#   fault, timed_out in phase lean  the second-try rule (tools/site_batch.sh "Second tries") when Lean had (nearly) the
#   with timeout_s >= MIN_LEAN_S    whole try: the first goes back with "slow" (no try used). The second try is never
#                                   sent: a file owed a check alone (slow >= 1, or its last attempt) is checked here,
#                                   alone, as on main (remote_checks, before anything is sent; a second one rejected
#                                   there); the rejection of a second timeout here stays only as a guard. Both only under the rejection's env rules (an
#                                   env_commit of main with the file's base, the prerequisites meant); else r_infra. Lean's limit cut short (the build, a lock wait
#                                   used the rest): a runner failure (r_runner)
#   fault, timed_out otherwise      (build, lint, shortest, the gateway's "job"): a runner failure (r_runner); a wait
#                                   for a lock that ran out ("timeout: waited over"): never reached Lean, r_infra
#   fault, lint, parity or audit    checked here (lint: the official lint's reason goes to the author; "parity:" with
#                                   parity "changed": main's tools/check.sh changed since lts-check was reviewed against
#                                   it, the server cannot vouch; "axiom audit: ": lts-check could not read its audit's
#                                   output, check.sh's own audit decides): no runner failure, no deferral
#   no check of the file (r_noreach) the server never ran Lean on it: a job cancelled (a lease that expired, a batch
#                                   or job cancelled), or never started; "server: main checkout is behind oma_commit"
#                                   (sync busy, as r_env_ok's main rules); "leanfast: no server answered" with
#                                   exit_code 75 (lts-check's exit 75; the same words from Lean's output are a runner
#                                   failure); "server: cannot start the checker"; a timeout reading main's proof for the
#                                   shortest-proof rule; any other "server: " fault whose .checks has no compile step:
#                                   the server's doing (r_infra), no runner failure. Only lts-check's and lts-api's own
#                                   words at the start of the reason, and their fields: never the log
#   other fault, no verdict         the check ran and ended with no verdict (a fault after the compile step, the
#                                   audit marker line that did not elaborate included: a crafted file can cause it; a
#                                   failed job, started, without a verdict): a runner failure (r_runner). Never a
#                                   check of the file (a lost batch, a batch ended without its result, the server
#                                   silent for SITE_REMOTE_LOST_SECONDS, no verdict or no room within
#                                   SITE_REMOTE_WAIT_MAX, a queue that stays full, a POST refused): the server's doing
#                                   (r_infra)
#   accepted, after a slow try or   slowPassed when it goes back for another reason (its sub_slow counts cleared), only
#   a runner failure                when the accept was against the prerequisites (and own path) this claim meant
#                                   (r_ctx_rej: a pass of this claim's check, whatever plan() later decides); one
#                                   that lands sends nothing more (tools/site_batch.sh). Waves report only landed and
#                                   rejected files, so a deferral's flags (slow, runnerFault, slowPassed) go in the
#                                   claim's last report, from the same results()
# A runner failure (r_runner: the server ran the file's check, which ended with no verdict): as one here
# (tools/site_batch.sh "runner failure"): back with runnerFault, no try used, at most SITE_RUNNER_FAULTS (3) times a file
# (the claim's runnerFaults, sub_slow.f); no week rule. A file that has had that many is never sent to the server: it
# is checked here (where no verdict again is a fault as any other), and the wait for the server ends early enough
# (the run's deadline less SITE_CHECK_MAX and 60 s) for that check to start: never deferred unchecked claim after claim.
# SITE_REMOTE_FAULT=local: checked here at once.
# SITE_NO_LOCAL_LEAN=1 (tools/site_batch.sh): "checked here" anywhere above means given back unchecked instead, at the end
# of remote_checks: "needs hosted runner: <why>" (needs_hosted: keeping its place, needsLocal; its dependents in the claim
# wait with it); SITE_REMOTE_FAULT=local is taken as defer; no time is kept for checks here (none are made). A wave
# while time is kept for the checks here (resv) is cut there in every step (land_until: tools/site_batch.sh land_accepted).
# The server's doing (r_infra): SITE_REMOTE_FAULT defer: back to the queue, no try used, a week at most (block: then
# rejected, saying so); local: checked here. Logged. (Not counted as runner failures: nothing of the file was checked,
# and an outage counted per file would use up every file's three.) Not the server's doing (the run's deadline, the claim's landing
# stopped): back, keeping its place. A POST refused with 400 or 413 is logged as an error (a client bug, or a file too
# big) and split down to the file refused, which alone is the server's doing.
# Nothing of the claim checked for the server's or the runner's sake (the server failed, a file could not be read, the
# run's deadline too near to send anything): the run exits 7 (tools/site_lane.sh waits
# SITE_LANE_ERROR_SECONDS, tools/batch_pr.sh ends its site pass), never 6 (claimed again at once).
# Leases: each server batch has lease_s (SITE_REMOTE_LEASE), renewed every lease_s / 3 by its own renewal loop
# (tools/site_batch.sh: apart from the site's claim's, so neither waits for the other; all at once, each call cut at
# 15 s; a batch ended or lost is no longer renewed) and by every event poll; the batches still open are cancelled at the end and on any exit (r_cancel_all,
# r_exit from the EXIT trap; DELETE tried 3 times, a 404 is done, all of them within 30 s at the end of the checks and
# 90 s at the exit; a failed cancel is tried again at the exit, and what is left open logged).
# Env: SITE_REMOTE_TRY_TIMEOUT (1800, 60..3600), SITE_REMOTE_LEASE (900, 60..7200), BATCH_WAVE_SECONDS (150),
# SITE_WAVE_MIN_SECONDS (0), SITE_DEPWAIT_MIN_SECONDS (0: a wave for files that wait for a prerequisite accepted in
# this claim, r_depwait, comes at once; N: not before N s since the last wave, so a ladder takes fewer push-gap slots),
# SITE_REMOTE_TAIL (600: no wait for verdicts closer than this to the run's deadline), SITE_REMOTE_WAIT_MAX (the longest
# wait for the verdicts: land 5400, then the files go back; check 300, then they are checked here),
# SITE_REMOTE_LOST_SECONDS (600: the server unanswered for this long while polling, waves and waits not counted, the
# claim's files in flight go back), SITE_REMOTE_429_TRIES (3: POSTs refused with 429 in a row although the capacity
# showed room), SITE_REMOTE_ROOM_SECONDS (30, 1..600: the pause between capacity calls while nothing is in flight),
# SITE_REMOTE_SYNC_TRIES (8, 0..20) and SITE_REMOTE_SYNC_SECONDS (90, 5..900): a file the server did not check because
# its main checkout did not hold yet the commit it was sent on ("server: main checkout is behind oma_commit", sync
# busy) is sent again in this claim, on that same commit, after a pause that grows with each try (that many seconds
# times the try, at most 300 or that many), at most that many times, and at once when a verdict shows the server's
# main holds that commit now (r_sync_retry, r_srv_has);
# SITE_REMOTE_SEND_MARGIN (auto: from the server's queue, r_send_margin; n: n seconds; 0: none) and
# SITE_REMOTE_SEND_FILE_SECONDS (13, 1..600: auto's seconds a queued file), land only: no part sent closer than that to
# the wait's end (its files keep their place, no try used);
# SITE_REMOTE_ENV_FETCH_SECONDS (180, 30..600: each fetch for an env_commit not known here, r_env_ok: the commit by
# its id, then main),
# SITE_REMOTE_MIN_PART (8, 1..500), SITE_REMOTE_MIN_LEAN_S (1500, or 5/6 of a shorter try: the Lean limit, lts-check's
# timeout_s, a timeout needs to count as the author's). R_PART_MAX (not env: the caller's; 500): the most files in one
# batch (tools/site_split.sh's work job: 40, its key's cap on open jobs).

r_num() {  # $1 value, $2 default, $3 min, $4 max
  local v=$1; [[ $v =~ ^[0-9]{1,7}$ ]] || v=$2; v=$(( 10#$v )); (( v < $3 )) && v=$3; (( v > $4 )) && v=$4; echo "$v"
}
r_ra() { r_num "${1:-}" 60 5 600; }   # a Retry-After, clamped to 5..600 s
declare -gA RSTATE=() RBASE=() RBAT=() LOCAL=() LOCALWHY=() BYID=() RAFTER=() RDONE=() RCANCEL=() RFILE=() RENVF=() RCUT=() RAMB=() RFIN=() RSYNC=() RSYNCAT=() RSYNCB=() RSYNCWHY=() RENVO=() RSRVHAS=() RGHC=(); declare -ga RB=() R_TODO=()
r_early=0; r_backoff=0; r_unsent=0; r_amb=0; r_silent=0; r_limit=120; r_room=""; r_hold=0; r_full=0; r_newround=1; r_part=1; r_wave_unl=0; r_until=0
# (the send margin, r_send_margin: r_qall the capacity's queued_all, "" when not read; r_mhold 1 once a part was
# held back for it, so nothing more is sent in this claim's wait)
r_qall=""; r_mhold=0; r_smargin=auto; r_sfile=13
# (set by remote_checks; these values until then, so every function is safe under set -u: r_tail 0, the pre-claim
# capacity call is cut at the deadline alone)
r_try=1800; r_tail=0
# (sync busy: no resend outside remote_checks, e.g. the land job's r_verdict; r_params sets them. r_syncnext: the
# earliest time a file held for it may be sent again, 0 none)
r_synctries=0; r_syncwait=90; r_syncnext=0; r_envfetch=180
# (RSRV: the newest env_commit a verdict was read against, a commit of main the server's checkout held: r_srv_has)
RSRV=""; R_GHS=""; R_NTIPS=()
# Dynamically scoped by r_poll: all coalescing work, without changing the sync-retry horizon.
R_WORK_UNTIL=0
r_work_over() { (( R_WORK_UNTIL > 0 )) && (( $(date +%s) >= R_WORK_UNTIL )); }
# r_budget <seconds> [call cutoff]: <seconds> cut at the time left (the run's deadline less SITE_REMOTE_TAIL, r_tail: the tail is
# never spent on a request; while remote_checks waits for verdicts, also its SITE_REMOTE_WAIT_MAX, r_until); 0 or less:
# the budget is spent. A request never reaches into the tail: now + budget <= deadline - r_tail. The loops test the
# same bound (time_left "$((r_tail + 1))", true exactly when the budget is at least 1 s), so they never go round once
# more with no budget. During coalescing, R_WORK_UNTIL also caps result processing and its fetches.
r_budget() {
  local b=$1 now cut=${2:-0}; now=$(date +%s)
  (( deadline > 0 && deadline - r_tail - now < b )) && b=$(( deadline - r_tail - now ))
  (( r_until > 0 && r_until - now < b )) && b=$(( r_until - now ))
  (( cut > 0 && cut - now < b )) && b=$(( cut - now ))
  (( R_WORK_UNTIL > 0 && R_WORK_UNTIL - now < b )) && b=$(( R_WORK_UNTIL - now ))
  echo "$b"
}
# Keep the usual timeout outside coalescing. Within it, recalculate at launch and kill at
# the cutoff itself: a TERM grace period must not run beyond the reserved lease margin.
r_timeout() {
  local grace=$1 b=$2; shift 2
  if (( R_WORK_UNTIL > 0 )); then
    b=$(r_budget "$b"); (( b >= 1 )) || return 126
    timeout -s KILL "$b" "$@"
  else timeout -k "$grace" "$b" "$@"; fi
}
# r_lf <seconds> <step> <arg>...: tools/leanfast.py, cut at <seconds> and at the time left (r_budget). Once the budget
# is spent no call is made at all (no fresh seconds after it: only the cancels, r_cancel_all, have a budget of their
# own). A call cut short, or not made, prints nothing: no answer (status 0), as the caller reads it; its exit status
# is then 125 when the budget cut it, 126 when it was not made: not the server's silence (r_poll does not count it)
r_lf() {
  local want=$1 b rc; shift
  b=$(r_budget "$want" "${R_CALL_UNTIL:-0}")   # one request only; verdict handling retains r_until
  (( b >= 1 )) || return 126
  r_timeout 2 "$b" "${LF[@]}" "$@"; rc=$?
  (( b < want && ( rc == 124 || rc == 137 ) )) && return 125
  return "$rc"
}
# r_done <batch>: the batch needs nothing more from the server (ended, lost, cancelled, or its cancel pending): the
# renewal loop (tools/site_batch.sh) stops renewing it ($BC/remote.done)
r_done() { RDONE[$1]=1; printf '%s\n' "$1" >> "$BC/remote.done"; }
# r_local <index> <why>: to be checked here (LOCAL), the first reason kept; under SITE_NO_LOCAL_LEAN=1 never checked
# here: remote_checks gives it back at its end, "needs hosted runner: <why>" (needs_hosted, tools/site_batch.sh)
r_local() { LOCAL[$1]=1; [[ -n ${LOCALWHY[$1]:-} ]] || LOCALWHY[$1]=$2; }

# r_ready <index>: 0 when the file can be sent now; may decide it (LOCAL: checked here; rejected: plan()'s rule)
r_ready() {
  local i=$1 pre j
  [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} && -z ${RSTATE[$i]:-} && -z ${LOCAL[$i]:-} ]] || return 1
  pre=$(prerequisite_of "${PATHS[$i]}") || return 0
  j=$(index_of "$pre") || return 0   # (not in the claim: on main or a catalogue problem; plan() decides at landing)
  [[ $j != "$i" && -z ${LANDED_AT[$j]:-} ]] || return 0   # its prerequisite landed (here or earlier): on main now
  if [[ ${VERDICT[$j]} == rejected ]]; then   # (plan(): a prerequisite in the claim that is not merged)
    VERDICT[$i]=rejected; REASON[$i]="its prerequisite $pre in this claim was not merged"; return 1
  fi
  # (check: the phase flow, here, puts it on its prerequisite; land: a prerequisite checked here, so is this file)
  if [[ $r_acc != land || -n ${LOCAL[$j]:-} ]]; then r_local "$i" "its prerequisite $pre in this claim is checked on the runner"; fi
  return 1   # (land: waits for its prerequisite to land in a wave, or goes back with it: defer_dependents)
}
# r_settle: the readiness rules and defer_dependents until nothing changes (a chain decided whole, in any index order);
# R_TODO: the indexes that can be sent now (not printed: a subshell would lose the decisions)
r_settle() {
  local k pass before after
  for (( pass = 0; pass <= N; pass++ )); do
    defer_dependents
    before=""; after=""
    for (( k = 0; k < N; k++ )); do before+="${VERDICT[$k]}${LOCAL[$k]:-}|"; done
    for (( k = 0; k < N; k++ )); do r_ready "$k" > /dev/null; r_rejdep "$k"; done
    for (( k = 0; k < N; k++ )); do after+="${VERDICT[$k]}${LOCAL[$k]:-}|"; done
    [[ $before != "$after" ]] || break
  done
  R_TODO=(); for (( k = 0; k < N; k++ )); do r_ready "$k" && R_TODO+=("$k"); done
}
# r_rejdep <index>: a file to be checked here (LOCAL) whose prerequisite in the claim was rejected (by the server,
# meanwhile): rejected as plan() does, never checked here
r_rejdep() {
  local i=$1 pre j
  [[ -n ${LOCAL[$i]:-} && -z ${VERDICT[$i]} ]] || return 0
  pre=$(prerequisite_of "${PATHS[$i]}") || return 0
  j=$(index_of "$pre") || return 0
  [[ $j != "$i" && ${VERDICT[$j]} == rejected ]] || return 0
  unset "LOCAL[$i]"; VERDICT[$i]=rejected; REASON[$i]="its prerequisite $pre in this claim was not merged"
}
# r_depwait: how many files wait to be sent for a prerequisite in this claim that was accepted and has not landed yet
# (a wave lands it, then they go in the next round): with any, the "nothing in flight" wave is never held back by
# SITE_WAVE_MIN_SECONDS (else the loop ends with nothing in flight and they would go back unchecked)
r_depwait() {
  local k pre j n=0
  for (( k = 0; k < N; k++ )); do
    [[ -z ${VERDICT[$k]} && -z ${WAIT[$k]:-} && -z ${RSTATE[$k]:-} && -z ${LOCAL[$k]:-} ]] || continue
    pre=$(prerequisite_of "${PATHS[$k]}") || continue
    j=$(index_of "$pre") || continue
    [[ $j != "$k" && ${VERDICT[$j]} == accepted && -z ${LANDED_AT[$j]:-} ]] && n=$(( n + 1 ))
  done
  echo "$n"
}
# r_checked_early: the lane's overlap (tools/site_lane.sh SITE_LANE_OVERLAP=1, SITE_CHECKED_FILE): the claim says its
# checks are over (<n>.checked: the lane may take its next claim, which feeds the checking server meanwhile) as soon as
# nothing of it is on the server and every file still undecided only waits for a prerequisite in this claim to land
# (a ladder: its waves, push gaps, the merger's turn, SITE_DEPWAIT_MIN_SECONDS): before, the marker came only after
# remote_checks, so a lane in a ladder sent the server nothing for the whole ladder (21 Dec 03:35-04:03Z: no site
# batch reached it for 27 min). Never while any file is to be checked here (LOCAL, r_npre, SITE_REMOTE_FAULT=local
# without SITE_NO_LOCAL_LEAN); after it, nothing is checked here: a file that would be (a fault, the lint, a file
# that cannot be sent) goes back for a hosted runner (r_hosted, as SITE_NO_LOCAL_LEAN=1), and no accept is sampled
# for a re-check here (RECHECK_ONE_IN): two claims' local checks never run at once. The dependents a link frees are still
# sent from this claim; the next claim's waves wait for this one's landing (FIFO, SITE_LAND_AFTER), as before.
# SITE_LANE_CHECKED_EARLY=0: off (the marker after remote_checks only, as before). Once per claim
r_checked_early() {
  local k pre j u=0
  (( r_early )) && return 0
  [[ ${SITE_LANE_CHECKED_EARLY:-1} != 0 && $r_acc == land && -z ${SPLIT:-} && -n ${SITE_CHECKED_FILE:-} ]] || return 0
  (( NOLOCAL )) || { [[ $r_fault != local ]] && (( r_npre == 0 )); } || return 0
  for (( k = 0; k < N; k++ )); do
    [[ -z ${LOCAL[$k]:-} ]] || return 0
    [[ -z ${VERDICT[$k]} && -z ${WAIT[$k]:-} ]] || continue   # (WAIT: held for filing order, never sent in this claim)
    [[ -z ${RSTATE[$k]:-} ]] || return 0
    pre=$(prerequisite_of "${PATHS[$k]}") || return 0
    j=$(index_of "$pre") || return 0
    [[ $j != "$k" && -z ${LANDED_AT[$j]:-} ]] || return 0
    [[ ${VERDICT[$j]} == accepted || -z ${VERDICT[$j]} ]] || return 0
    u=$(( u + 1 ))
  done
  r_early=1; ovl_mark "$SITE_CHECKED_FILE"
  log "the lane's overlap: nothing on the checking server, $u files wait only for a prerequisite of this claim to land, $(r_unlanded) accepted to land: its checks are over for the lane (its next claim may start)"
}
r_inflight() { local k n=0; for (( k = 0; k < N; k++ )); do [[ ${RSTATE[$k]:-} == sent && -z ${VERDICT[$k]} ]] && n=$(( n + 1 )); done; echo "$n"; }
r_unlanded() { local k n=0; for (( k = 0; k < N; k++ )); do [[ ${VERDICT[$k]} == accepted && -z ${LANDED_AT[$k]:-} ]] && n=$(( n + 1 )); done; echo "$n"; }
r_back() {  # $1 reason, then indexes: back to the queue, keeping their place, no try used
  local why=$1 k; shift
  for k; do [[ -z ${VERDICT[$k]} ]] && keep_place "$k" "$why"; done
}
# r_infra <reason> <index>...: the server failed them without running Lean on them (not the author's doing, nor a
# runner failure: a refused or unanswered POST, a queue that stayed full, a lost batch, a job cancelled or never
# started, a fault before the compile step (r_noreach), a result against the wrong main):
# SITE_REMOTE_FAULT=local, checked here; else back to the queue, no try used, for a week at most (block: then
# rejected, saying so); logged. A claim the server failed before anything was sent exits 7 (r_backoff: back off).
# R_INFRA_RETRY: seconds until it is tried again (900). The site lane split's land job (SPLIT=land, tools/site_split.sh):
# every such outcome may be the rented runner's doing (a cancel, an oma_commit of its choosing, a lease it let lapse),
# never the week rule: back keeping its place, or for a hosted runner after a few (split_box_back)
r_infra() {
  local why=$1 k n=0; shift
  r_backoff=1
  for k; do [[ -z ${VERDICT[$k]} ]] && n=$(( n + 1 )); done
  (( n )) || return 0
  log "checking server: $n files not checked there ($why)$([[ $r_fault == local ]] && echo ": checked here")"
  for k; do
    [[ -z ${VERDICT[$k]} ]] || continue
    if [[ ${SPLIT:-} == land ]]; then split_box_back "$k" "$why"
    elif [[ $r_fault == local ]]; then r_local "$k" "$why"; else block "$k" "$why" "${R_INFRA_RETRY:-900}"; fi
  done
}
# r_runner <reason> <index>: the server ran Lean on the file (or its lint or compile) and it ended with no verdict (a
# fault after it reached Lean that is not the lint's or parity's, a failed job that started, a result without a
# verdict, a timeout outside Lean's own limit but not a lock wait, Lean's limit cut short by the build or a lock wait):
# the checking server's runner failed, as tools/site_batch.sh's "runner failure" here (the base
# branch's rule: no attempt spent, at most SITE_RUNNER_FAULTS (3) times a file, counted in sub_slow.f). Defer: back to
# the queue with runnerFault while the file has had fewer than that (RUNF, the claim's runnerFaults); after that it is
# checked here, where a check that again gives no verdict is a fault as any other (the site's MAX_ATTEMPTS). Unlike
# r_infra no week rule: the count bounds it, and a file the server keeps failing is never rejected for it.
# SITE_REMOTE_FAULT=local: checked here at once (as r_infra). Not for what never ran Lean on the file (a POST refused
# or unanswered, no room, the server silent, a lost batch, a job cancelled, r_noreach, a check against the wrong main):
# those are r_infra, an outage counted against no file. (A file is sent only while it has had fewer than
# SITE_RUNNER_FAULTS: remote_checks checks one with that many here before anything is sent)
# The site lane split's land job (SPLIT=land): a result with no verdict, or a timeout (the try timeout is the rented
# runner's to choose), may be the rented runner's doing: never a runnerFault, back keeping its place (split_box_back);
# only a fault the checker itself reported (verdict "fault", no timeout) counts as one. R_RUNNER_V: r_verdict's verdict
r_runner() {
  local why=$1 i=$2
  r_backoff=1
  [[ -z ${VERDICT[$i]} ]] || return 0
  if [[ ${SPLIT:-} == land ]] && { [[ ${R_RUNNER_V:-} != fault ]] || jq -e '.timed_out == true' "$BC/v.$i.json" > /dev/null 2>&1; }; then
    split_box_back "$i" "$why"
  elif [[ $r_fault == local ]]; then
    log "checking server: ${PATHS[$i]} not checked there ($why): checked here"; r_local "$i" "$why"
  elif (( RUNF[i] < runner_max )); then
    log "checking server: ${PATHS[$i]} (receipt ${SEQ[$i]}): $why: a runner failure ($(( RUNF[i] + 1 )) of $runner_max), tried again in a later batch"
    keep_place "$i" "$why" "$second_retry"; RUNREP[$i]=1
  else
    log "checking server: ${PATHS[$i]} (receipt ${SEQ[$i]}): $why: ${RUNF[$i]} runner failures already: checked here"
    r_local "$i" "${RUNF[$i]} runner failures on the checking server already ($why)"
  fi
}
r_ok() { r_silent=0; }   # (an answer from the server that is not a server error: the liveness clock starts again)

# r_cap: the server's room and limit (r_room, r_limit); 1 when it did not answer. The calling key's own caps, when the
# answer names them (lts-api: "key": {max_open, room}; room is what its open jobs and its files a minute leave: the
# rented runner's key lts-sitelane-1 has 40 and 150), bound both: room the least of the shared room and the key's
r_cap() {
  local out l kr km
  r_qall=""
  out=$(r_lf 35 capacity 2>/dev/null) || out=""
  [[ $(jq -r '.status // 0' <<< "$out" 2>/dev/null) == 200 ]] || return 1
  r_ok
  r_room=$(jq -r '.body.room // empty | numbers | floor' <<< "$out" 2>/dev/null)
  r_qall=$(jq -r '.body.queued_all // empty | numbers | floor' <<< "$out" 2>/dev/null); [[ $r_qall =~ ^[0-9]{1,9}$ ]] || r_qall=""
  l=$(jq -r '.body.limit_queued_all // empty | numbers | floor' <<< "$out" 2>/dev/null)
  [[ $l =~ ^[0-9]{1,9}$ ]] && (( l > 0 )) && r_limit=$l
  km=$(jq -r '.body.key | objects | .max_open // empty | numbers | floor' <<< "$out" 2>/dev/null)
  [[ $km =~ ^[0-9]{1,9}$ ]] && (( km > 0 && km < r_limit )) && r_limit=$km
  [[ $r_room =~ ^[0-9]+$ ]] || return 1
  kr=$(jq -r '.body.key | objects | .room // empty | numbers | floor' <<< "$out" 2>/dev/null)
  [[ $kr =~ ^[0-9]{1,9}$ ]] && (( kr < r_room )) && r_room=$kr
  return 0
}

# r_post <base> <client batch id> <index>...: one POST (retried with the same client_batch_id on no answer or a server
# error: never queued twice); sets r_st (HTTP status), r_bid, r_ra (Retry-After, clamped), r_out, r_amb (1: a try of
# this client_batch_id may have made a batch without saying so: RAMB, until its entry ends). Its client_batch_id stays pending
# ($BC/remote.pending) unless the server refused it outright (r_refused); a batch id is registered and the entry ended
# by the caller (r_submit), never here
r_post() {
  local base=$1 cbid=$2 man="$BC/rf/manifest.$2" k o t=0 rc; shift 2
  r_amb=${RAMB[$cbid]:-0}
  mkdir -p "$BC/rf"; : > "$man"
  for k; do
    o=${AT_MS[$k]}; [[ $o =~ ^[1-9][0-9]{9,14}$ ]] || o=$(date +%s%3N)   # order: receipt time (ms) * 1000 + seq mod 1000
    printf 's%s\t%s\t%s\t%s\n' "${SEQ[$k]}" "${PATHS[$k]}" "$(( o * 1000 + SEQ[k] % 1000 ))" "$BC/rf/$k.lean" >> "$man"
  done
  # (recorded before it is sent: a POST whose answer is lost may still have made the batch; r_pending_end drops it once
  # its batch is registered or the server refused it; r_recover finds and cancels a batch made for it, not wanted)
  awk -F '\t' -v c="$cbid" '$1 == c { f = 1 } END { exit !f }' "$BC/remote.pending" 2>/dev/null || printf '%s\t%s\t%s\n' "$cbid" "$base" "$man" >> "$BC/remote.pending"
  r_unsent=0
  while :; do
    r_out=$(r_lf 130 submit "$man" --commit "$base" --client-batch-id "$cbid" --try-timeout "$r_try" --lease "$r_lease" 2>/dev/null)
    rc=$?
    # (the wait's budget, not the server, ended it: cut (125) or spent before it was sent (126). The files count as
    # not sent (the wait is over: remote_checks routes them as such); a batch the server may have made is pending,
    # r_recover finds and cancels it; an id no try of which may have reached the server leaves nothing to find)
    if (( rc == 125 || rc == 126 )); then
      (( rc == 125 )) && { RAMB[$cbid]=1; r_amb=1; }
      r_st=0; r_ra=60; r_bid=""; r_out=""; r_unsent=$(( r_amb ? 2 : 1 ))
      (( rc == 126 && ! r_amb )) && r_pending_end "$cbid"
      return 0
    fi
    r_st=$(jq -r '.status // 0' <<< "$r_out" 2>/dev/null) || r_st=0; [[ $r_st =~ ^[0-9]+$ ]] || r_st=0
    r_ra=$(r_ra "$(jq -r '.retry_after // .body.retry_after_s // empty | numbers | floor' <<< "$r_out" 2>/dev/null)")
    r_bid=$(jq -r '.body.batch_id // empty' <<< "$r_out" 2>/dev/null)
    (( r_st > 0 && r_st < 500 )) && r_ok
    # (no answer, a 5xx, or a 200/202 without a batch id: this try may have made the batch)
    if (( r_st == 0 || r_st >= 500 )) || { [[ $r_st =~ ^20[02]$ ]] && [[ ! $r_bid =~ ^[A-Za-z0-9_-]{1,80}$ ]]; }; then RAMB[$cbid]=1; r_amb=1; fi
    if (( r_st == 0 || r_st >= 500 )) && (( ++t < 3 )) && time_left $(( 5 * t + r_try + r_tail )) &&
       (( r_until == 0 || $(date +%s) + 5 * t < r_until )); then sleep $(( 5 * t )); continue; fi
    # (a refusal that made nothing: no longer pending. A 200/202: the caller registers its batch id first. No answer, a
    # 5xx, any other answer: kept, r_recover)
    r_refused "$r_st" "$r_amb" && { r_pending_end "$cbid"; r_amb=0; }
    return 0
  done
}
# r_refused <status> <ambiguous: 1 when an earlier try of the id may have made a batch>: 0 when the server refused the
# POST and so made no batch for its client_batch_id (lts-api create_batch, main.rs: a 400 is decided by the body
# alone, the same in every try; a 429 comes after its client_batch_id was looked up and found unused). A 401 and a 413
# refuse this request only (read_body, main.rs:427-433: the headers' precheck, then a body over the limit or not read
# whole, both before the signature and the client_batch_id lookup), so they are definitive only when no earlier try of
# the id may have reached the server
r_refused() {
  case $1 in 400|429) return 0 ;; 401|413) (( $2 == 0 )) ;; *) return 1 ;; esac
}
# r_pending_end <client batch id>: dropped from $BC/remote.pending, and no longer ambiguous (RAMB): its entry ends
# only when the server named its batch or refused it so that it made none (a 429: the id was looked up and found
# unused), so a later POST of the same id (a 429's part sent again) starts afresh: a 413 to it is the body's, split
r_pending_end() {
  unset "RAMB[$1]"
  [[ -s $BC/remote.pending ]] || return 0
  awk -F '\t' -v c="$1" '$1 != c' "$BC/remote.pending" > "$BC/remote.pending.tmp" && mv -f "$BC/remote.pending.tmp" "$BC/remote.pending"
}
# r_recover <budget>: each POST whose answer was lost (a cut, no answer, a 5xx, an answer without a batch id:
# $BC/remote.pending) may have made a batch the claim no longer wants (its files went back or are checked here): the
# same client_batch_id is POSTed again (the server answers 200 duplicate with the batch it made; a new batch if it made
# none), up to 3 tries each, every try cut at 15 s, all within <budget> seconds of its own (not the run's: it only
# frees the server). A batch it names is registered (remote.batches) and cancelled (r_cancel_all), then the entry
# ends; a refusal that made nothing (r_refused: 401 and 413 never, an earlier try may have made one) ends it too. Any other
# answer keeps it: tried again at the exit (r_exit), and logged there if still unresolved
r_recover() {
  local end cbid base man out st bid seen=" " t b
  [[ -s $BC/remote.pending ]] || return 0
  end=$(( $(date +%s) + $1 ))
  while IFS=$'\t' read -r cbid base man; do
    [[ $seen == *" $cbid "* ]] && continue; seen+="$cbid "
    [[ $cbid =~ ^[A-Za-z0-9_.:-]{1,128}$ && -s $man ]] || continue   # (cannot be sent again: logged at the exit)
    for (( t = 1; t <= 3; t++ )); do
      b=$(( end - $(date +%s) )); (( b > 15 )) && b=15; (( b >= 1 )) || break
      out=$(timeout -k 2 "$b" "${LF[@]}" submit "$man" --commit "$base" --client-batch-id "$cbid" --try-timeout "${r_try:-1800}" --lease "${r_lease:-900}" 2>/dev/null) || out=""
      st=$(jq -r '.status // 0' <<< "$out" 2>/dev/null) || st=0; [[ $st =~ ^[0-9]+$ ]] || st=0
      bid=$(jq -r '.body.batch_id // empty' <<< "$out" 2>/dev/null)
      if [[ $st =~ ^20[02]$ && $bid =~ ^[A-Za-z0-9_-]{1,80}$ ]]; then
        log "batch $bid on the checking server (client_batch_id $cbid, its POST's answer lost): not wanted, cancelled"
        grep -qxF -- "$bid" "$BC/remote.batches" 2>/dev/null || printf '%s\n' "$bid" >> "$BC/remote.batches"
        unset "RDONE[$bid]"; r_pending_end "$cbid"; break
      fi
      if r_refused "$st" 1; then r_pending_end "$cbid"; break; fi   # (refused, 400 or 429: no batch was made)
      log "the checking server did not say whether it made a batch for $cbid (HTTP $st)"
      (( t < 3 )) && (( end - $(date +%s) > 2 )) && sleep 1
    done
  done < <(cat "$BC/remote.pending")
}

# r_sendable <index>: 0 when the file's bytes can be sent ($BC/rf/<index>.lean, read once: RFILE); else it is decided
# here (unreadable: back, keeping its place; not its blob's bytes or not UTF-8: checked here, r_local). Also the land
# job's (tools/site_split.sh), on the same bytes, for the same rule and for their sha256
r_sendable() {
  local k=$1
  [[ -z ${RFILE[$k]:-} ]] || return 0
  mkdir -p "$BC/rf"
  if ! "${G[@]}" cat-file blob "${BLOB[$k]}" > "$BC/rf/$k.lean" 2>/dev/null; then   # (not the author's: exit 7)
    r_backoff=1; keep_place "$k" "the file could not be read to send it: tried again"; return 1
  fi
  # (the server is sent exactly the receipt's bytes (tools/leanfast.py reads them as bytes: a CR or CRLF kept), as
  # a JSON string: so only a file that is valid UTF-8, and whose bytes hash to the receipt's blob; else checked here)
  if [[ $("${G[@]}" hash-object --stdin < "$BC/rf/$k.lean" 2>/dev/null) != "${BLOB[$k]}" ]]; then
    log "${PATHS[$k]} (receipt ${SEQ[$k]}): the bytes read to send it are not the receipt's blob: checked here"
    r_local "$k" "the bytes read to send it are not the receipt's blob"; return 1
  fi
  if ! iconv -f UTF-8 -t UTF-8 < "$BC/rf/$k.lean" > /dev/null 2>&1; then
    log "${PATHS[$k]} (receipt ${SEQ[$k]}): not valid UTF-8, so it cannot be sent as it is: checked here"
    r_local "$k" "not valid UTF-8, so it cannot be sent to the checking server"; return 1
  fi
  RFILE[$k]=1
}
# r_newest: R_NEWEST, the newest main known here that holds START and is newer than it, without a fetch: the newest
# env_commit a verdict was read against (RSRV), or main as fetched here (BATCH_MAIN_REF, moved by r_fetch_main); ""
# when none is
R_NEWEST=""
r_newest() {
  local c m=""
  R_NEWEST=""
  for c in "$RSRV" "$(GIT_NO_LAZY_FETCH=1 "${G[@]}" rev-parse -q --verify "${BATCH_MAIN_REF:-refs/batch/main}^{commit}" 2>/dev/null)"; do
    [[ $c =~ ^[0-9a-f]{40}$ && $c != "$START" ]] || continue
    GIT_NO_LAZY_FETCH=1 "${G[@]}" merge-base --is-ancestor "$START" "$c" 2>/dev/null || continue
    if [[ -z $m ]] || GIT_NO_LAZY_FETCH=1 "${G[@]}" merge-base --is-ancestor "$m" "$c" 2>/dev/null; then m=$c; fi
  done
  R_NEWEST=$m
}
# r_moved <index>: 0 when main moved under the file since this claim began, as far as is known here (R_NEWEST, set by
# r_newest): its own path, or a prerequisite of its chain that is not a file of this claim, is not on R_NEWEST as on
# START. Sent, the checking server would weigh it against that main (env_commit: "already proved" for a path that
# reached main meanwhile, its prerequisites not those meant), a slot spent on a verdict this claim cannot take (r_ctx_rej,
# r_ctx_same: checked again). So it is not sent: back, keeping its place, no try used; the next claim decides it on
# that main (already on main, the shortest-proof rule, filing order). 1 when not, or when it cannot be read here without
# a fetch (r_blob0: sent, as before)
r_blob0() {  # <commit> <path>: as r_blob, from the trees here only (never a fetch, nor tree_ready's)
  local o; o=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree "$1" -- "$2" 2>/dev/null) || return 2
  if [[ -z $o ]]; then echo -; else o=${o#* blob }; echo "${o%%$'\t'*}"; fi
}
r_moved() {
  local i=$1 p=${PATHS[$1]} pre a b
  [[ -n $R_NEWEST ]] || return 1
  a=$(r_blob0 "$R_NEWEST" "$p") && b=$(r_blob0 "$START" "$p") || return 1
  if [[ $a != "$b" ]]; then
    keep_place "$i" "$p changed on main after this claim began: tried again on main as it is"
    log "$p (receipt ${SEQ[$i]}): its path changed on main ${R_NEWEST:0:12} since the claim began: not sent, back keeping its place"; return 0
  fi
  while pre=$(prerequisite_of "$p"); do
    if ! index_of "$pre" > /dev/null; then
      a=$(r_blob0 "$R_NEWEST" "$pre") && b=$(r_blob0 "$START" "$pre") || return 1
      if [[ $a != "$b" ]]; then
        keep_place "$i" "its prerequisite $pre changed on main after this claim began: tried again on main as it is"
        log "$p (receipt ${SEQ[$i]}): its prerequisite $pre changed on main ${R_NEWEST:0:12} since the claim began: not sent, back keeping its place"; return 0
      fi
    fi
    p=$pre
  done
  return 1
}
# r_send_margin: the seconds a part needs before the wait's end (r_until) to be worth sending (land only): the
# server's queue ahead of it (queued_all, as the last capacity call read it, times SITE_REMOTE_SEND_FILE_SECONDS, 13:
# ~284 decisions an hour on hz1, 20 Dec) plus 180 s for its own checks (hz1's p90 run 153 s), within 300..1800;
# 1500 when the queue was not read (hz1's queue wait p90 ~1,100-1,250 s over 6-24 h, 20 Dec);
# SITE_REMOTE_SEND_MARGIN=<n> instead: n seconds, 0 none (check mode: none, its wait is short and its stragglers are
# checked here). 20 Dec, 20:04:02Z: a part sent ~16 min before the time kept for the checks here waited in hz1's queue,
# 19 of its 40 files were cut and went back, hz1's work on them lost while hz1 was the bound
r_send_margin() {
  local m
  [[ $r_acc == land ]] || { echo 0; return 0; }
  [[ $r_smargin == auto ]] || { echo "$r_smargin"; return 0; }
  [[ $r_qall =~ ^[0-9]+$ ]] || { echo 1500; return 0; }
  m=$(( r_qall * r_sfile + 180 )); (( m < 300 )) && m=300; (( m > 1800 )) && m=1800
  echo "$m"
}
# r_submit <base commit> <index>...: the files sent, in receipt order, in parts that fit the server's room. Returns 0
# when all were sent or decided, 3 when some wait (for room, for a part of at least SITE_REMOTE_MIN_PART files while
# others are in flight, or for a 429's Retry-After: left undecided and unsent, the main loop polling, landing and
# reporting meanwhile), 1 when the server failed them. A round's parts are <claim>-r<round>-p<part>; a POST refused
# with 429 is sent again with the same client_batch_id. Every part is sent only while a try can still end before the
# run's deadline (else the files left go back, keeping their place). The files' content is read once (cached).
r_submit() {
  local base=$1 k size want left=() chunk=() cap=${R_PART_MAX:-500} why cbid st; shift
  r_newest
  for k; do r_moved "$k" && continue; r_sendable "$k" && left+=("$k"); done
  (( ${#left[@]} )) || return 0
  (( $(date +%s) >= r_hold )) || return 3   # (a 429's Retry-After)
  while (( ${#left[@]} )); do
    if ! time_left $(( r_try + r_tail )); then   # (nothing checked for want of time: exit 7 if nothing was sent)
      r_backoff=1; r_back "the run's deadline is too near to send it to the checking server: tried again" "${left[@]}"; r_newround=1; return 0
    fi
    # (the wait for verdicts or room is over, or the server went silent: no more parts; the main loop ends the wait)
    if (( r_until > 0 && $(date +%s) >= r_until )) || (( r_silent > r_lost )); then return 3; fi
    (( r_mhold )) && return 3   # (held for the send margin: no capacity call either)
    if ! r_cap; then r_room=$r_limit; fi   # (no capacity answer: the POST's own 429 bounds it)
    # (the send margin: a part that cannot be checked before the wait's end is not sent; its files keep their place,
    # no try used, and nothing more is sent in this wait: r_mhold)
    if { local sm; sm=$(r_send_margin); (( sm > 0 && r_until > 0 && r_until - $(date +%s) < sm )); }; then
      log "checking server: ${#left[@]} files not sent: $(( r_until - $(date +%s) ))s left of the wait, under the send margin (${sm}s: queue ${r_qall:-unread}): they keep their place"
      # (r_backoff: a claim held back so ends with exit 7 when nothing of it was checked, as the deadline's own
      # refusals: the lane does not claim again at once into the same margin)
      r_mhold=1; r_backoff=1; return 3
    fi
    # (a part waits for SITE_REMOTE_MIN_PART files' room, never for more than can ever fit: the server's limit less
    # this claim's own files in flight, which hold their room until they end)
    want=${#left[@]}; (( want > r_minpart )) && want=$r_minpart
    k=$(( r_limit - $(r_inflight) )); (( k < 1 )) && k=1; (( want > k )) && want=$k
    if (( r_room <= 0 )) || (( r_room < want && $(r_inflight) > 0 )); then
      if (( r_room <= 0 )); then log "round $(( r_round + r_newround )): the checking server has no room now: ${#left[@]} files wait"
      else log "round $(( r_round + r_newround )): the checking server has room for $r_room files, others are in flight: ${#left[@]} files wait for room for $want"; fi
      return 3
    fi
    size=${#left[@]}; (( size > r_room )) && size=$r_room; (( size > r_limit )) && size=$r_limit; (( size > cap )) && size=$cap
    chunk=("${left[@]:0:size}")
    # (the capacity call took time: the POST only within the wait's budget, and only while a try can still end before
    # the run's deadline less its tail, checked again right before it)
    if (( r_until > 0 && $(date +%s) >= r_until )); then return 3; fi
    if ! time_left $(( r_try + r_tail )); then
      r_backoff=1; r_back "the run's deadline is too near to send it to the checking server: tried again" "${left[@]}"; r_newround=1; return 0
    fi
    if (( r_newround )); then r_round=$(( r_round + 1 )); r_part=1; r_newround=0; fi
    cbid="$CLAIM-r$r_round-p$r_part"
    r_post "$base" "$cbid" "${chunk[@]}"
    if (( r_unsent )); then   # (no answer: the budget was spent; the main loop ends the wait. RCUT: a POST that may
      # have reached the server (2), not one never sent (1))
      (( r_unsent == 2 )) && for k in "${chunk[@]}"; do RCUT[$k]=1; done
      return 3
    fi
    # (a 413 after a try that may have made the batch is not the body's size: not split, the server's doing (*), and
    # its client_batch_id stays pending, r_recover)
    st=$r_st; (( st == 413 && r_amb )) && st=413amb
    case $st in
      200|202)
        r_part=$(( r_part + 1 )); r_full=0
        if [[ ! $r_bid =~ ^[A-Za-z0-9_-]{1,80}$ ]]; then   # (its client_batch_id stays pending: r_recover finds the batch)
          log "error: the checking server's answer to $cbid (HTTP $r_st) named no batch: found and cancelled at the end"
          r_infra "the checking server's answer had no batch: tried again" "${left[@]}"; r_newround=1; return 1
        fi
        for k in "${chunk[@]}"; do RSTATE[$k]=sent; RBASE[$k]=$base; RBAT[$k]=$r_bid; BYID[s${SEQ[$k]}]=$k; done
        RB+=("$r_bid"); RAFTER[$r_bid]=0; printf '%s\n' "$r_bid" >> "$BC/remote.batches"; checked=1
        r_pending_end "$cbid"   # (its batch registered: cancelled at the end if still open)
        log "round $r_round part $(( r_part - 1 )): ${#chunk[@]} files sent to the checking server at once (batch $r_bid, on ${base:0:12}$(jq -r 'if .body.duplicate then ", the same batch again" else "" end' <<< "$r_out" 2>/dev/null))"
        left=("${left[@]:size}") ;;
      429)   # (the same part again after its Retry-After: the main loop waits, landing and polling meanwhile)
        r_full=$(( r_full + 1 ))
        if (( r_full < r_429 )); then
          r_hold=$(( $(date +%s) + r_ra ))
          log "the checking server's queue is full ($(jq -c '.body | {queued_all, limit} + (if (.error | type) == "string" then {error: .error[:120]} else {} end)' <<< "$r_out" 2>/dev/null)): again in ${r_ra}s"; return 3
        fi
        r_full=0; r_newround=1
        log "round $r_round: the checking server's queue stayed full ($r_429 refusals in a row)"
        R_INFRA_RETRY=$(( r_ra < 300 ? 300 : r_ra )) r_infra "the checking server's queue is full: tried again" "${left[@]}"; return 1 ;;
      400|413)   # (our request refused: a client bug, or a file too big for the server: split down to the one file)
        r_part=$(( r_part + 1 ))
        why=$(jq -c '.body' <<< "$r_out" 2>/dev/null | cut -c1-200)
        log "error: the checking server refused round $r_round part $(( r_part - 1 )) of ${#chunk[@]} files (HTTP $r_st, a client bug or a file too big: $why)"
        if (( size > 1 )); then cap=$(( (size + 1) / 2 )); continue; fi
        log "error: the checking server refuses ${PATHS[${chunk[0]}]} (receipt ${SEQ[${chunk[0]}]}) on its own (HTTP $r_st)"
        r_infra "the checking server refused to check it (HTTP $r_st): tried again" "${chunk[@]}"
        left=("${left[@]:1}"); cap=${R_PART_MAX:-500} ;;   # (the file refused isolated: the rest in parts of full size again)
      *)
        r_part=$(( r_part + 1 )); r_newround=1
        r_infra "the checking server did not take the files (HTTP $r_st: $(jq -c '.body' <<< "$r_out" 2>/dev/null | cut -c1-160)): tried again" "${left[@]}"
        return 1 ;;
    esac
  done
  r_newround=1
  return 0
}

# r_env_ok <env_commit> <base>: 0 the server checked against a commit of main that contains the commit the file was
# sent on; 1 it does not contain it; 3 it is not on main (an open pull request's commit, say); 2 env_commit malformed,
# or neither fetchable nor vouched for by GitHub; 4 when coalescing cut the lookup short.
# Every object probe with GIT_NO_LAZY_FETCH=1 (never a lazy fetch).
# An env_commit not here (19 Dec: hz1's git sync v2 checks on main's newest commit when main only added proofs since
# the commit asked for, lts-check's to_head rule, so env_commit is newer than this claim's main as the rule; the lane's
# main fetch, all of main's new commits with their trees, took 80-490 s and was cut at 180 s, never tried again: every
# such verdict, Lean already run, went back "did not say which main"): fetched by its id, commits only (r_fetch_oid,
# once a commit, cut at SITE_REMOTE_ENV_FETCH_SECONDS), so its ancestry is read here; it is then on main if main as
# fetched here holds it, or GitHub's compare of it with main says main holds it (r_gh_on_main), or, both failing, once
# main is fetched again (as before). Not fetchable: GitHub's compare must say both (main holds it, it holds the commit
# sent on); its trees are then not here, and every rule that reads them (r_ctx_rej, r_ctx_same) defers, as before.
# Never capped at the commit asked for: the server's newest main is what it checked duplicates against
r_env_ok() {
  local e=$1 b=$2
  [[ $e =~ ^[0-9a-f]{40}$ ]] || return 2
  GIT_NO_LAZY_FETCH=1 "${G[@]}" cat-file -e "$e^{commit}" 2>/dev/null || r_fetch_oid "$e"
  r_work_over && return 4
  if GIT_NO_LAZY_FETCH=1 "${G[@]}" cat-file -e "$e^{commit}" 2>/dev/null; then
    GIT_NO_LAZY_FETCH=1 "${G[@]}" merge-base --is-ancestor "$b" "$e" 2>/dev/null || return 1
    r_on_main "$e" && return 0
    r_gh_on_main "$e" && return 0
    r_fetch_main "$e"; r_on_main "$e" || return 3
    return 0
  fi
  # (not fetchable: GitHub's word for both, else main fetched again, as before)
  if r_gh_ahead "$b" "$e" && r_gh_on_main "$e"; then log "checking server: env_commit ${e:0:12} could not be fetched; GitHub's compare places it on main, after ${b:0:12}"; return 0; fi
  r_fetch_main "$e"
  GIT_NO_LAZY_FETCH=1 "${G[@]}" cat-file -e "$e^{commit}" 2>/dev/null || return 2
  GIT_NO_LAZY_FETCH=1 "${G[@]}" merge-base --is-ancestor "$b" "$e" 2>/dev/null || return 1
  r_on_main "$e" || return 3
}
# r_on_main <commit>: 0 when main as fetched here (refs/batch/main) holds it
r_on_main() { GIT_NO_LAZY_FETCH=1 "${G[@]}" merge-base --is-ancestor "$1" ${BATCH_MAIN_REF:-refs/batch/main} 2>/dev/null; }
# r_fetch_oid <commit>: the commit fetched by its id, with every commit before it not here, under the clone's own filter
# (blob:none: their commits and trees, as a fetch of main brings them). Never --filter=tree:0 (review of 1b19fb8,
# reproduced on git 2.54: a later fetch of main then moves refs/batch/main onto commits whose trees never come, so every
# GIT_NO_LAZY_FETCH read of main fails and every other read is a lazy fetch a tree, claim after claim in the reused
# clone), never --depth (a shallow clone cuts the ancestry read here). No ref written. Then tree_ready (here a local
# walk). Once a commit (RENVO), cut at SITE_REMOTE_ENV_FETCH_SECONDS and at the time left. Negotiated from main as here
# (r_ntips), and tried again (3 tries, 5 then 10 s apart) while that budget lasts: a fetch that failed fast (a 429, a
# dropped connection) is not the claim's last word on the commit
# (20 Dec: ~100 rows a claim went back "whether the checking server checked it against the right prerequisites could
# not be read". That follows whenever this fetch fails once: it was never tried again, GitHub's compare then vouches for
# the commit (r_env_ok passes) and r_ctx_rej finds no tree to read, for every rejection of the claim checked against it.
# The fetch offered every ref of the clone as a "have", refs/batch/open/<n> ~14,000 of them, as the map's main fetch did
# on 18 Dec, tools/batch_lib.sh)
r_fetch_oid() {
  local fb end t left
  [[ -z ${RENVO[$1]:-} ]] || return 0
  RENVO[$1]=1; fb=$(r_budget "$r_envfetch")
  r_work_over && { unset 'RENVO[$1]'; return 1; }
  (( fb >= 1 )) || return 1
  r_ntips; end=$(( $(date +%s) + fb ))
  (( R_WORK_UNTIL > 0 && end > R_WORK_UNTIL )) && end=$R_WORK_UNTIL
  for (( t = 1; ; t++ )); do
    left=$(( end - $(date +%s) ))
    (( left >= 1 )) && r_timeout 2 "$left" "${G[@]}" -c gc.auto=0 -c maintenance.auto=false -c fetch.writeCommitGraph=false fetch -q --no-tags \
      --no-write-fetch-head --refmap= --recurse-submodules=no "${R_NTIPS[@]}" origin "$1" < /dev/null > /dev/null 2>&1 && break
    r_work_over && { unset 'RENVO[$1]'; return 1; }
    if (( t >= 3 || end - $(date +%s) < 5 * t + 5 )); then
      log "checking server: env_commit ${1:0:12} could not be fetched by its id ($t tries)"; return 1
    fi
    log "checking server: env_commit ${1:0:12}: its fetch by id failed (try $t): tried again in $(( 5 * t ))s"
    sleep $(( 5 * t ))
  done
  tree_ready "$1" || log "checking server: env_commit ${1:0:12} fetched, its tree not (the rules that read it defer)"
  r_work_over && { unset 'RENVO[$1]'; return 1; }
  return 0
}
# r_fetch_main <commit>: main fetched again into refs/batch/main (once a commit, RENVF; cut at
# SITE_REMOTE_ENV_FETCH_SECONDS and the time left), when nothing else placed <commit>
r_fetch_main() {
  local fb
  [[ -z ${RENVF[$1]:-} ]] || return 0
  RENVF[$1]=1; fb=$(r_budget "$r_envfetch"); r_ntips
  (( fb >= 1 )) && r_timeout 2 "$fb" "${G[@]}" fetch -q --no-tags --refmap= "${R_NTIPS[@]}" origin "+refs/heads/main:${BATCH_MAIN_REF:-refs/batch/main}" 2>/dev/null
  r_work_over && unset 'RENVF[$1]'
  return 0
}
# r_ntips: R_NTIPS, --negotiation-tip for main as fetched here (BATCH_MAIN_REF), the claim's main (START) and HEAD, those
# here: a fetch then offers GitHub main's history as its "haves", never every ref of the clone (refs/batch/open/<n>, one
# per open batch, ~14,000: tools/batch_lib.sh). None here: git's own default (every ref), as before
r_ntips() {
  local t; R_NTIPS=()
  for t in "${BATCH_MAIN_REF:-refs/batch/main}" ${START:+"$START"} HEAD; do
    GIT_NO_LAZY_FETCH=1 "${G[@]}" rev-parse -q --verify "$t^{commit}" > /dev/null 2>&1 && R_NTIPS+=("--negotiation-tip=$t")
  done
}
# r_gh_cmp <base> <head>: R_GHS, GitHub's compare status of <head> against <base> (ahead, behind, identical, diverged),
# "" when it could not be read (gh, its token, the repository REPO; cut at 30 s and the time left). Asked once a pair
# for the whole claim, an answer or none (RGHC: a claim's files share an env_commit, so one call, never one a file; a
# GitHub refusing is not asked again). Never in a subshell (the cache)
r_gh_cmp() {
  local fb k="$1...$2"
  if [[ -n ${RGHC[$k]+x} ]]; then R_GHS=${RGHC[$k]}; return 0; fi
  R_GHS=""
  if [[ -n ${REPO:-} ]]; then
    fb=$(r_budget 30)
    (( fb >= 1 )) && R_GHS=$(r_timeout 2 "$fb" gh api "repos/$REPO/compare/$k" --jq .status 2>/dev/null) || R_GHS=""
    [[ $R_GHS =~ ^(ahead|behind|identical|diverged)$ ]] || R_GHS=""
  fi
  r_work_over && return 0
  RGHC[$k]=$R_GHS
}
# r_gh_on_main <commit>: 0 when GitHub's compare says main holds it (it is behind main, or main itself)
r_gh_on_main() { r_gh_cmp main "$1"; [[ $R_GHS == behind || $R_GHS == identical ]]; }
# r_gh_ahead <base> <commit>: 0 when GitHub's compare says <commit> holds <base>
r_gh_ahead() { r_gh_cmp "$1" "$2"; [[ $R_GHS == ahead || $R_GHS == identical ]]; }
# r_srv_has <commit>: 0 when a verdict was read against a main of the server's that holds it (RSRV): files held for a
# sync on it are sent again at once
r_srv_has() {
  [[ -n $RSRV && -n $1 ]] || return 1
  [[ ${RSRVHAS[$1]:-} == "$RSRV" ]] && return 0
  GIT_NO_LAZY_FETCH=1 "${G[@]}" merge-base --is-ancestor "$1" "$RSRV" 2>/dev/null || return 1
  RSRVHAS[$1]=$RSRV
}
# r_base_for <index>: the commit a file is sent on: START, unless its chain of prerequisites holds a file this claim
# landed in a wave (not on START): then the landing that holds them all (and START), else the last landing (MERGED).
# (19 Dec: every round after a wave was sent on the newest landing tip, a commit no checking server could have yet: each
# such round asked the server for a sync of its own, "main checkout is behind oma_commit (sync busy)", for files that
# need nothing of the landing. A file sent on START is read by the very rules of the first round: an env_commit of main
# that holds START, its prerequisites and own path as meant)
r_base_for() {
  local p=${PATHS[$1]} pre j c best="" hop
  for (( hop = 0; hop <= N; hop++ )); do
    pre=$(prerequisite_of "$p") || break
    if j=$(index_of "$pre") && [[ -n ${LANDED_AT[$j]:-} ]] &&
       ! GIT_NO_LAZY_FETCH=1 "${G[@]}" merge-base --is-ancestor "${LANDED_AT[$j]}" "$START" 2>/dev/null; then
      c=${LANDED_AT[$j]}
      if [[ -z $best ]] || GIT_NO_LAZY_FETCH=1 "${G[@]}" merge-base --is-ancestor "$best" "$c" 2>/dev/null; then best=$c
      elif ! GIT_NO_LAZY_FETCH=1 "${G[@]}" merge-base --is-ancestor "$c" "$best" 2>/dev/null; then best=${MERGED:-$START}; fi
    fi
    p=$pre
  done
  if [[ -z $best ]]; then echo "$START"; return; fi
  GIT_NO_LAZY_FETCH=1 "${G[@]}" merge-base --is-ancestor "$START" "$best" 2>/dev/null || best=${MERGED:-$START}
  echo "$best"
}
# r_blob <commit> <path>: the blob id of <path> in <commit>'s tree ("-" when absent); from the tree alone (ls-tree: never
# a blob fetch in the blob-less clone, as on_tree); 2 when the tree cannot be read
r_blob() {
  local o; tree_ready "$1" || return 2   # (the rented work job's tree-less clone: fetched once per commit)
  o=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree "$1" -- "$2" 2>/dev/null) || return 2
  if [[ -z $o ]]; then echo -; else o=${o#* blob }; echo "${o%%$'\t'*}"; fi
}
# r_ctx_same <index> <main>: 0 when every prerequisite of the file (its chain up to its statement, as
# tools/proof_checkout.py materializes them) has on <main> the blob it had at the env_commit the server checked it
# against, and, for one that is not a file of this claim, also the blob it had on START (the main the claim's filing
# order was decided on: a statement that reached main after START, seen by the server, must not let a proof filed
# before it land: the next claim decides it, filed-early rule included); 1 one differs (A -> B -> A on main: the check
# holds for the statement it saw only); 3 one differs from START; 2 unreadable. By blob ids from the trees (ls-tree).
r_ctx_same() {
  local i=$1 live=$2 p=${PATHS[$1]} pre a b c
  while pre=$(prerequisite_of "$p"); do
    a=$(r_blob "${ENVC[$i]}" "$pre") || return 2; b=$(r_blob "$live" "$pre") || return 2
    [[ $a == "$b" ]] || return 1
    if ! index_of "$pre" > /dev/null; then c=$(r_blob "$START" "$pre") || return 2; [[ $a == "$c" ]] || return 3; fi
    p=$pre
  done
  # its root problem's catalogue files (the lint's extra problems: what the lint accepts) as at the server's env_commit,
  # on <main> and on START: a contract changed in between and changed back still differs from what the server saw
  local f
  while IFS= read -r f; do
    a=$(r_blob "${ENVC[$i]}" "$f") || return 2; b=$(r_blob "$live" "$f") || return 2
    [[ $a == "$b" ]] || return 1
    c=$(r_blob "$START" "$f") || return 2; [[ $a == "$c" ]] || return 3
  done < <(catalogue_files "${PATHS[$i]}")
  return 0
}
# r_ctx_rej <index> <env_commit>: for a rejection (a Lean timeout that counts included): 0 when every prerequisite of the
# file (its chain) has at env_commit the blob the file was meant to be checked against: START's for one that is not a
# file of this claim, the claim's own blob (BLOB, the one landed in a wave) for one that is; 1 one differs (the
# rejection may be the other statement's doing: checked again, never rejected); 4 the file's own path differs at
# env_commit from START (lts-check's shortest-proof rule weighs it against main's file there: a file landed, or a
# landing reverted, meanwhile; checked again); 2 unreadable
r_ctx_rej() {
  local i=$1 ec=$2 p=${PATHS[$1]} pre a b j
  a=$(r_blob "$ec" "$p") || return 2; b=$(r_blob "$START" "$p") || return 2
  [[ $a == "$b" ]] || return 4
  while pre=$(prerequisite_of "$p"); do
    a=$(r_blob "$ec" "$pre") || return 2
    if j=$(index_of "$pre"); then b=${BLOB[$j]}
    else b=$(r_blob "$START" "$pre") || return 2; fi
    [[ $a == "$b" ]] || return 1
    p=$pre
  done
  return 0
}
# r_replace_meta <index>: 0 when the server's accept of a proof that replaces one on main (STATUS M) says the server
# applied the shortest-proof rule (lts-check: "shortest" among its checks, replaces_main true: the new proof is at least
# 5% and 20 characters shorter than main's, tools/prooflen.py). Such an accept lands as a new file's does, and, as a
# rejection, only against exactly the file this claim meant: env_commit checked (r_env_ok) and its own path and
# prerequisites there as meant (r_ctx_rej; else the server's doing, r_infra, below in r_verdict); plan() then lands it only
# while main still holds START's version of the path. Any other path (a statement or reduction on main): never
r_replace_meta() {
  [[ ${PATHS[$1]} == proofs/* && ${STATUS[$1]:-A} == M ]] || return 1
  jq -e '.replaces_main == true and ((.checks | type) == "array") and (.checks | index("shortest")) != null' "$BC/v.$1.json" > /dev/null 2>&1
}
# r_pre_on_base <index>: its prerequisite, when in the claim, landed (a wave): landing it never skips filing order (a
# prerequisite not in the claim is plan()'s to decide at landing, a catalogue problem's statement included)
r_pre_on_base() {
  local pre j
  pre=$(prerequisite_of "${PATHS[$1]}") || return 0
  j=$(index_of "$pre") || return 0
  [[ -n ${LANDED_AT[$j]:-} ]]
}
# r_parity <index>: the server's accept means check.sh's (lts-check parity, PARITY.md): parity "reviewed" and the
# checks it ran. A statement stops at compile (no guard, no audit; a sorry placeholder is what a statement holds): parity
# and compile. A proof or reduction: guard and axioms, and no sorry in its log or reason
r_parity() {
  jq -e --arg p "${PATHS[$1]}" '(.parity == "reviewed")
    and ((.checks | type) == "array")
    and (if ($p | startswith("statements/")) then (.checks | index("compile")) != null
         else ((.checks | index("guard")) != null and (.checks | index("axioms")) != null
               and ((((.log // "") | tostring) + " " + ((.reason // "") | tostring)) | test("sorry"; "i") | not)) end)' "$BC/v.$1.json" > /dev/null 2>&1
}
# r_pinned <index>: the result says lts-check compiled against an immutable snapshot of exactly its env_commit
# (env_pinned: true). Without it an accept never lands (checked here). A rejection (or a counted Lean timeout) needs
# no pin: it is final under the env and prerequisite rules in both modes, as check mode has always taken it
r_pinned() { jq -e '.env_pinned == true' "$BC/v.$1.json" > /dev/null 2>&1; }
# r_times <index>: what the file's check on the server cost, next to its verdict, as tools/site_batch.sh log_times does
# for a check here, in its key=value form (seconds, two decimals): wall (elapsed_ms: the gateway's own clock around
# lts-check), lint, build and lean (lts-check's lint_ms, build_ms, lean_ms), each only when the result has it as a
# whole number; none: no line. Never any text of the result: lts-check runs Lean itself (not tools/batch_check.sh) and
# its log is the submission's output, where a file can print a line of its own (a forged `check times: ...`, or words
# tools/site_lane.sh reads in this log)
r_times() {
  local f="$BC/v.$1.json" t="" k v
  for k in wall:elapsed_ms lint:lint_ms build:build_ms lean:lean_ms; do
    v=$(jq -r --arg k "${k#*:}" '.[$k] | if type == "number" and . >= 0 and . < 1e12 and . == floor then tostring else empty end' "$f" 2>/dev/null)
    [[ $v =~ ^[0-9]{1,12}$ ]] || continue
    v=$(( 10#$v )); t+=" ${k%%:*}=$(( v / 1000 )).$(printf '%02d' $(( v % 1000 / 10 )))"
  done
  [[ -z $t ]] || log "${PATHS[$1]} (receipt ${SEQ[$1]}) times: checking server:$t"
}
# r_noreach <index>: 0 when the server's result without a verdict says Lean never ran on the file (r_infra, never a
# runner failure). lts-api (lts-api-queue-r main.rs): a job cancelled (a lease that expired cancels queued jobs only,
# job.failed with verdict null; DELETE of a job; DELETE of a batch, which also marks running jobs cancelled, with no
# event; never the check's doing), or never started (GET /v1/batches/{id}: started_at null; a server without it: no
# attempts); "server: cannot start the checker" (run_check, before the checker runs). lts-check: "server: main checkout
# is behind oma_commit" (sync busy: as r_env_ok, a main the server could not check against); "leanfast: no server
# answered" (exit 75: the daemon, not Lean); a wait for a lock that ran out ("timeout: waited over"); any other
# "server: " fault whose .checks has no compile step; a timeout reading main's proof for the shortest-proof rule (lts-check
# fetches that one blob lazily: "timeout: reading the proof on main over N s", timeout_phase shortest). Not one after it
# ("server: the audit marker line did not elaborate": a crafted file can cause it): a runner failure. Only what
# lts-check or lts-api write themselves, at the start of the reason, never Lean's output: a file can print lines that
# lts-check copies into a reason after its own "leanfast: " (its leanfast lines, grep '^leanfast: '), so exit 75 is
# told by its exit_code 75 too, never by its words alone. _job_state and _started: the job's, added by r_poll and
# r_reconcile to its result
r_noreach() {
  jq -e '(.reason // "" | tostring) as $r
    | (._job_state == "cancelled") or (._started == false)
      or (.verdict == null and ($r == "cancelled" or $r == "lease expired"))
      or ($r | startswith("server: main checkout is behind oma_commit"))
      or ($r == "leanfast: no server answered" and .exit_code == 75)
      or ($r | startswith("server: cannot start the checker"))
      or ($r | startswith("timeout: waited over"))
      or (($r | startswith("timeout: reading the proof on main over ")) and .timed_out == true and .timeout_phase == "shortest")
      or (($r | startswith("server: ")) and ((.checks | type) != "array" or (.checks | index("compile")) == null))' "$BC/v.$1.json" > /dev/null 2>&1
}
# r_sync_retry <index> <reason>: 0 when the server did not run the check because its main checkout did not hold yet the
# commit the file was sent on ("server: main checkout is behind oma_commit ...", "(sync busy)": lts-check syncs main
# when a job asks for a commit it lacks and refuses the jobs that come while that sync runs; with main moving every few
# minutes and GitHub's fetches slow, a claim's first round, and every round after a wave (a new landing tip), met it,
# and each file went back for 900 s, to be claimed again on a newer main the server lacked as well). Such a file is sent
# again in this claim after SITE_REMOTE_SYNC_SECONDS, on the very commit it was sent on (RSYNCB: a commit of main the
# server is already fetching, never a newer landing tip, which would need yet another sync), at most
# SITE_REMOTE_SYNC_TRIES times a file, only while remote_checks waits (r_until: never in the land job, SPLIT=land) and a
# try can still end before the wait's end and the run's deadline. Nothing else changes: its verdict is read by the same
# rules (r_env_ok: an env_commit of main that holds that commit; r_ctx_rej, r_ctx_same: its prerequisites as meant), and
# plan() checks them on main again at landing. 1: not resent (r_infra, as before)
# (19 Dec: 4 resends 90 s apart, 6 minutes, were less than one sync of the server's took while GitHub's fetches of main
# took up to 8 minutes: the files still went back. The pause now grows with each try, SITE_REMOTE_SYNC_SECONDS times the
# try, at most 300 s (or SITE_REMOTE_SYNC_SECONDS when that is more), 8 tries by default (34 minutes in all at 90 s),
# still bounded by the wait and the run's deadline; and a file held so is sent at once when a verdict was read against a
# main of the server's that holds its commit (r_srv_has: the sync is done))
r_sync_retry() {
  local i=$1 now pause cap
  [[ $2 == "server: main checkout is behind oma_commit"* && ${SPLIT:-} != land ]] || return 1
  (( r_until > 0 && ${RSYNC[$i]:-0} < r_synctries )) || return 1
  [[ ${RBASE[$i]:-} =~ ^[0-9a-f]{40}$ ]] || return 1
  now=$(date +%s)
  cap=$(( r_syncwait > 300 ? r_syncwait : 300 )); pause=$(( r_syncwait * ( ${RSYNC[$i]:-0} + 1 ) )); (( pause > cap )) && pause=$cap
  (( now + pause + 30 < r_until )) || return 1
  time_left $(( pause + r_try + r_tail )) || return 1
  RSYNC[$i]=$(( ${RSYNC[$i]:-0} + 1 )); RSYNCB[$i]=${RBASE[$i]}; RSYNCAT[$i]=$(( now + pause )); RSYNCWHY[$i]=$2
  unset "RSTATE[$i]" "RBAT[$i]"
  log "checking server: ${PATHS[$i]} (receipt ${SEQ[$i]}): not checked yet ($2): sent again in ${pause}s on ${RBASE[$i]:0:12} (${RSYNC[$i]} of $r_synctries)"
  return 0
}
# r_verdict <index>: the server's result ($BC/v.<index>.json) as this claim's verdict (or LOCAL: checked here).
# Return 4 if coalescing interrupted processing: r_result leaves it pending for the next poll.
r_verdict() {
  local i=$1 f="$BC/v.$1.json" v reason to ph ec err rc tos lean
  v=$(jq -r '.verdict // "none"' "$f" 2>/dev/null) || v=none
  R_RUNNER_V=$v
  reason=$(jq -r '.reason // ""' "$f" 2>/dev/null | tr '\n' ' ' | sed 's/ *$//' | cut -c1-240)
  to=$(jq -r '.timed_out == true' "$f" 2>/dev/null)
  ph=$(jq -r '.timeout_phase // "job" | tostring' "$f" 2>/dev/null)
  ec=$(jq -r '.env_commit // ""' "$f" 2>/dev/null)
  log "${PATHS[$i]} (receipt ${SEQ[$i]}): checking server: $v $reason (attempt $(jq -r '.attempt // "?"' "$f" 2>/dev/null), env ${ec:0:12})"; r_times "$i"
  # (SITE_REMOTE_CHECK_ONLY=1, a new checking server: whatever it says is checked here, a rejection and a timeout as
  # much as an accept, and only compared with the verdict here. Its main checkout not synced yet: sent again, as below)
  if (( ${CHECK_ONLY:-0} )); then
    if [[ $v != accepted && $v != rejected ]] && r_noreach "$i" && r_sync_retry "$i" "$reason"; then return; fi
    RSAID[$i]=$v; RSAIDWHY[$i]=${reason:0:160}
    r_local "$i" "the new checking server's verdict ($v) is checked on the runner (SITE_REMOTE_CHECK_ONLY=1)"; return
  fi
  tos=$(jq -r '.timeout_s // 0 | numbers | floor' "$f" 2>/dev/null); [[ $tos =~ ^[0-9]{1,7}$ ]] || tos=0
  # (a Lean timeout that counts as the author's: Lean had (nearly) the whole try; the second-try rule below)
  lean=0
  [[ $v != accepted && $v != rejected && $to == true && $ph == lean && $reason != "timeout: waited over"* ]] && (( 10#$tos >= r_minlean )) && lean=1
  # (every verdict that counts for or against the author, a counted timeout included: bounded, as every deferral that
  # is the server's doing: r_infra)
  # (an accept lands only in land mode, for a new file (or a proof replacing one on main the server weighed by the shortest-proof rule: r_replace_meta) whose prerequisite landed, with the parity checks and an
  # immutable environment (env_pinned: lts-check compiled against a snapshot of exactly env_commit; else the live
  # checkout may have changed mid-check: a statement added and reverted, the proof checked on a context never on main).
  # Any other accept is checked here (as in check mode), so its env is not looked at: it cannot defer it)
  if [[ $v == accepted ]]; then
    if [[ $r_acc == land ]] && { [[ ${STATUS[$i]} == A ]] || r_replace_meta "$i"; } && r_pre_on_base "$i" && r_parity "$i" && r_pinned "$i"; then :
    else
      local nl="the checking server's accept is checked on the runner (SITE_REMOTE_ACCEPT=check)"
      if [[ $r_acc == land ]]; then
        if ! r_parity "$i"; then nl="the checking server's accept has no parity checks (or a proof's log mentions sorry)"; log "${PATHS[$i]}: $nl: checked here"
        elif ! r_pinned "$i"; then nl="the checking server's accept does not say its environment was pinned (env_pinned)"; log "${PATHS[$i]}: $nl: checked here"
        elif [[ ${STATUS[$i]} != A ]] && ! r_replace_meta "$i"; then nl="it replaces a file on main (the checking server's accept lands a replacing proof only when it weighed it against main's very file: replaces_main, the shortest-proof check, its own path and prerequisites at env_commit as this claim meant)"
        else nl="its prerequisite in this claim has not landed"; fi
      fi
      r_local "$i" "$nl"; return
    fi
  fi
  if [[ $v == accepted || $v == rejected ]] || (( lean )); then
    r_env_ok "$ec" "${RBASE[$i]}"; rc=$?
    r_work_over && return 4   # retry this result after coalescing, never turn the cutoff into a deferral
    case $rc in
      0) if [[ -z $RSRV ]] || GIT_NO_LAZY_FETCH=1 "${G[@]}" merge-base --is-ancestor "$RSRV" "$ec" 2>/dev/null; then RSRV=$ec; fi ;;
      2) r_infra "the checking server did not say which main it checked against (${ec:-none}): tried again" "$i"; return ;;
      1) r_infra "the checking server checked it against an older main than this claim needs (${ec}): checked again" "$i"; return ;;
      3) r_infra "the checking server checked it against a commit that is not on main (${ec}): checked again" "$i"; return ;;
    esac
  fi
  # (a rejection holds only for what it was meant to be checked against; so does the accept of a proof replacing one on
  # main, weighed by the shortest-proof rule against main's file at env_commit: r_replace_meta)
  if [[ $v == rejected || ( $v == accepted && ${STATUS[$i]} == M ) ]] || (( lean )); then
    r_ctx_rej "$i" "$ec"; rc=$?
    r_work_over && return 4
    if (( rc == 1 )); then r_infra "a prerequisite the checking server checked it against is not the one this claim meant: checked again" "$i"; return
    elif (( rc == 4 )); then r_infra "its own path on the main the checking server checked it against is not the one this claim meant: checked again" "$i"; return
    elif (( rc != 0 )); then r_infra "whether the checking server checked it against the right prerequisites could not be read: tried again" "$i"; return; fi
  fi
  case $v in
    rejected)   # (CHECKED: checked, by the server: its stored needsLocal no longer holds by itself, needs_lean)
      # A server on older proof limits can refuse a proof the official checker should verify.
      # The log preview above may stop before a second lint error.
      if [[ ${PATHS[$i]} == proofs/* ]] && jq -e '
        .reason | strings | test("\\A\\s*lint(?:\\s+\\(trusted\\s+re-check\\))?:\\s+file\\s+larger\\s+than\\s+[0-9]+\\s+KiB\\s*\\z"; "i")
      ' "$f" >/dev/null 2>&1; then
        r_local "$i" "recheck the proof size limit ($reason)"; return
      fi
      err=$(jq -r '.log // ""' "$f" 2>/dev/null | grep -m1 -E ':[0-9]+:[0-9]+: error' | cut -c1-200)
      VERDICT[$i]=rejected; CHECKED["$i"]=1; REASON[$i]=$(printf '%s' "${reason:-Lean error}${err:+: $err}" | tr '\n' ' ' | cut -c1-300) ;;
    accepted)   # (landable: above; a file with counts (slow or runnerFaults) that passed: slowPassed if it goes back
      # for another reason (a refused push, its prerequisite went back, plan() not reached), whenever the claim gave
      # the counts as numbers, as tools/site_batch.sh (63bac52: not tied to second_try_ok, so counts never outlive a
      # pass); only a pass of what this claim meant to check: its prerequisites and own path at env_commit those of
      # START or this claim (r_ctx_rej, as for a rejection), else its counts stay (an accept plan() then refuses with
      # r_ctx_same, a context never meant, is no pass)
      # (RECHECK_ONE_IN=N > 0, default 0: off: about one accept in N is checked here as well, through the runner's path
      # (r_local), and tools/site_batch.sh recheck_report sends the site whether the two verdicts agree (the queue's
      # 'recheck': a mismatch sets the site's accept kill switch). The two agree: the checking server's accept is sent to
      # the site's accept as any other (HZACC); the check here could not decide (a timeout, a runner fault): the checking
      # server's accept stands; the checker here rejects it: a mismatch, the file waits (never rejected for it). Not with
      # SITE_SPLIT (the land job checks nothing itself))
      if [[ -z ${SPLIT:-} && ${RECHECK_ONE_IN:-0} =~ ^[1-9][0-9]{0,5}$ ]] && (( ! r_early && RANDOM % 10#$RECHECK_ONE_IN == 0 )); then
        # (its result kept aside, v.<i>.hz.json: the check here writes v.<i>.json; tools/site_batch.sh recheck_settle
        # weighs the two, and only a rejection by the checker itself here is a mismatch, review P1-6)
        cp -f "$f" "$BC/v.$i.hz.json" 2>/dev/null || { rm -f "$BC/v.$i.hz.json"; }
        RSAMPLE[$i]=1; r_local "$i" "a sampled re-check of the checking server's accept (one in $RECHECK_ONE_IN)"; return
      fi
      if [[ ${SLOW[$i]} =~ ^[1-9][0-9]*$ || ${RUNF[$i]} =~ ^[1-9][0-9]*$ ]]; then
        r_ctx_rej "$i" "$ec"; rc=$?
        r_work_over && return 4
        if (( rc == 0 )); then PASSED[$i]=1
        else log "${PATHS[$i]} (receipt ${SEQ[$i]}): the checking server's accept was against prerequisites this claim did not mean: not a pass (its counts stay)"; fi
      fi
      VERDICT[$i]=accepted; REASON[$i]=""; ENVC[$i]=$ec; CHECKED["$i"]=1; HZACC[$i]=1 ;;   # (HZACC: tools/site_batch.sh accept_shadow)
    *)
      if (( lean )); then
        # (the second-try rule, as a timeout here: only when Lean itself had (nearly) the whole try)
        if (( SLOW[i] == 0 )); then
          keep_place "$i" "second try: a check ran over its time limit; it is checked once more in a later batch" "$second_retry"; SLOWREP[$i]=1
        else
          VERDICT[$i]=rejected
          REASON[$i]=$(printf '%s' "timeout: checked again, in a later batch than an earlier check that ran over its time limit, it ran over its time limit again; make it faster and send it again ($reason)" | cut -c1-300)
        fi
      elif [[ $reason == "parity: "* ]] && jq -e '.parity == "changed"' "$f" > /dev/null 2>&1; then   # (main's tools/check.sh
        # changed: the server cannot vouch; as the lint's. lts-check's own field, not only its reason's prefix)
        log "${PATHS[$i]} (receipt ${SEQ[$i]}): the checking server cannot vouch for it (main's tools/check.sh changed since it was reviewed): checked here"
        r_local "$i" "the checking server cannot vouch for it (main's tools/check.sh changed since it was reviewed)"
      elif [[ $reason == "lint: "* ]]; then r_local "$i" "the checking server's lint failed ($reason)"   # (the official lint gives the author the reason)
      elif [[ $reason == "axiom audit: "* ]]; then   # (lts-check could not read its audit's output as a verdict: check.sh's
        # own audit decides; never a runner failure a crafted file could repeat up to the cap)
        log "${PATHS[$i]} (receipt ${SEQ[$i]}): the checking server could not read its axiom audit ($reason): checked here"
        r_local "$i" "the checking server could not read its axiom audit"
      elif r_noreach "$i"; then   # (Lean never ran on it: the server's doing, no runner failure)
        r_sync_retry "$i" "$reason" && return   # (its main checkout not synced yet: sent again in this claim)
        r_infra "the checking server did not run its check (${reason:-no verdict}): tried again" "$i"
      elif [[ $to == true && $ph == lean ]]; then   # (Lean's limit cut short by the build, the lint or a lock wait)
        r_runner "the checking server left its Lean check only ${tos}s of the try ($reason): tried again" "$i"
      elif [[ $to == true ]]; then   # (not Lean's time: a build, the lint, the shortest-proof rule, the gateway's own limit)
        r_runner "the checking server ran out of time before its Lean check ended ($ph: $reason): tried again" "$i"
      elif [[ $v == fault ]]; then r_runner "the checking server could not check it ($reason): tried again" "$i"
      else r_runner "its check on the checking server ended without a verdict (${reason:-none}): tried again" "$i"; fi ;;
  esac
}
# r_result <index> <base64 of its result JSON>: recorded and decided (an unreadable or empty result: no verdict)
r_result() {
  local i=$1 rc
  r_work_over && return 4
  RSTATE[$i]=got
  [[ -z ${VERDICT[$i]} ]] || return 0   # (decided meanwhile: it went back with its prerequisite)
  if [[ -z $2 ]] || ! base64 -d <<< "$2" > "$BC/v.$i.json" 2>/dev/null || ! jq -e 'type == "object"' "$BC/v.$i.json" > /dev/null 2>&1; then
    echo '{"verdict":"none","reason":"unreadable result"}' > "$BC/v.$i.json"
  fi
  r_verdict "$i"; rc=$?
  if (( rc == 4 )); then RSTATE[$i]=sent; fi
  return "$rc"
}
# r_lost_batch <batch> <reason>: its files still in flight: the server's doing (r_infra: bounded by the week rule;
# SITE_REMOTE_FAULT=local: checked here)
r_lost_batch() {
  local k ks=()
  r_done "$1"
  for (( k = 0; k < N; k++ )); do
    [[ ${RBAT[$k]:-} == "$1" && ${RSTATE[$k]:-} == sent ]] || continue
    RSTATE[$k]=got; [[ -z ${VERDICT[$k]} ]] && ks+=("$k")
  done
  (( ${#ks[@]} )) && r_infra "$2" "${ks[@]}"
  return 0
}
# R_JOBRES: jq's r_jobres, a job of GET /v1/batches/{id} as the result r_verdict reads, base64 (its state, done, failed or
# cancelled, as _job_state; _started: started_at not null, or, from a server without it, attempts); "" for a job not
# ended. r_reconcile's, and the land job's (tools/site_split.sh), so both map a job the same way
# shellcheck disable=SC2016  # (jq's $s, not the shell's)
R_JOBRES='def r_jobres: (.state // "" | tostring) as $s
  | if ($s == "done" or $s == "failed" or $s == "cancelled") then
      ((if (.result | type) == "object" then .result else {verdict: null, reason: $s} end)
       + {attempt: (.attempts // (if (.result | type) == "object" then .result.attempt else null end)), _job_state: $s,
          _started: (if has("started_at") then .started_at != null else ((.attempts | numbers) // 0) > 0 end)}
       | tojson | @base64)
    else "" end;'
# r_reconcile <batch>: the batch ended (batch_done) with files of it still in flight: their results from GET
# /v1/batches/{id} (an event missed; a job cancelled with no event: lts-api's DELETE of a batch marks its running jobs
# cancelled, verdict null, and records none), every terminal state (done, failed, cancelled; a verdict or none) decided
# by r_verdict, which tells a check that never reached Lean (cancelled; never started: started_at null, or, from a
# server without it, no attempts) from one that ran and gave no verdict (r_noreach); a file without one (queued or
# running still, or not listed): r_lost_batch
r_reconcile() {
  local b=$1 out k id st res
  out=$(r_lf 35 status "$b" 2>/dev/null) || out=""
  r_work_over && return 4
  if [[ $(jq -r '.status // 0' <<< "$out" 2>/dev/null) == 200 ]]; then
    r_ok
    while IFS=$'\x1f' read -r id st res; do
      [[ $id =~ ^s[0-9]{1,12}$ ]] || continue
      k=${BYID[$id]:-}
      [[ -n $k && ${RBAT[$k]:-} == "$b" && ${RSTATE[$k]:-} == sent ]] || continue
      [[ ( $st == "done" || $st == "failed" || $st == "cancelled" ) && -n $res ]] || continue
      log "${PATHS[$k]}: its result read from the batch (no event for it; job $st)"
      r_result "$k" "$res"; [[ $? != 4 ]] || return 4
    done < <(jq -r "$R_JOBRES"' .body.jobs[]? | [(.id // "" | tostring), (.state // "" | tostring), r_jobres] | join("\u001f")' <<< "$out" 2>/dev/null)
  fi
  r_work_over && return 4
  r_lost_batch "$b" "the checking server ended its batch without a result for it: tried again"
}
# r_poll: one long-poll of each open batch, its results recorded. Before each: the wait's limits (SITE_REMOTE_WAIT_MAX,
# r_until; the server silent for SITE_REMOTE_LOST_SECONDS; the run's deadline less SITE_REMOTE_TAIL): one reached, no
# more polls (the main loop ends the wait). A long-poll's wait is min(20, or 5 with several batches open; the time left
# less 2 s), down to one last poll of each batch that does not wait (0) near the end (RFIN: once, never a loop of
# them), so a result that comes in the wait's last seconds is still read; then, or under 2 s left, a pause to the end. The call itself is cut at the time left (r_lf, r_budget: never into
# the deadline's tail). One the budget cut short (r_lf 125) is not the server's silence; after a server error, a pause
# of 5 s, or of what is left of the wait (never a spin)
# Optional $2 cuts polls, pauses and result processing (coalescing), never the sync-retry horizon.
# A cut result stays sent and its cursor stays put, so the ordinary poll processes it after the wait.
r_poll() {
  local b out st w open=() id ev k nxt t0 rest now rc polled=0 drain=${1:-} cut=${2:-0}
  local R_WORK_UNTIL=$cut
  for b in "${RB[@]}"; do [[ -n ${RDONE[$b]:-} ]] || open+=("$b"); done
  if (( ! ${#open[@]} )); then
    if [[ -z $drain ]]; then
      if (( cut > 0 )); then rest=$(r_budget 2 "$cut"); (( rest <= 0 )) || sleep "$rest"
      else sleep 2; fi
    fi
    return 0
  fi
  for b in "${open[@]}"; do
    now=$(date +%s)
    [[ -z $drain ]] && (( r_until > 0 && now >= r_until )) && return 0
    (( cut > 0 && now >= cut )) && return 0
    (( r_silent > r_lost )) && return 0
    time_left "$(( r_tail + 1 ))" || return 0
    w=20; (( ${#open[@]} > 1 )) && w=5; [[ -n $drain ]] && w=1
    if [[ -n $drain ]]; then local u=$r_until; r_until=0; rest=$(r_budget 86400); r_until=$u; else rest=$(r_budget 86400 "$cut"); fi   # (the time left: r_until, the run's deadline less the tail)
    # A coalescing cutoff ends this wait only: do not consume the batch's final poll (RFIN).
    if (( cut > 0 && rest <= 2 && (r_until == 0 || cut < r_until) && (deadline == 0 || cut < deadline - r_tail) )); then
      (( rest <= 0 )) || sleep "$rest"; return 0
    fi
    (( rest >= 2 )) || { sleep $(( rest < 1 ? 1 : rest )); return 0; }   # (no poll fits: the rest of the wait, not a spin)
    (( rest - 2 < w )) && w=$(( rest - 2 ))
    if (( w <= 0 )); then [[ -n ${RFIN[$b]:-} ]] && continue; RFIN[$b]=1; fi   # (its last poll made: no more)
    polled=1; t0=$(date +%s)
    if [[ -n $drain ]]; then local u=$r_until; r_until=0; out=$(r_lf $(( w + 25 )) events "$b" "${RAFTER[$b]}" "$w" 2>/dev/null); rc=$?; r_until=$u
    elif (( cut > 0 )); then out=$(R_CALL_UNTIL=$cut r_lf $(( w + 25 )) events "$b" "${RAFTER[$b]}" "$w" 2>/dev/null); rc=$?
    else out=$(r_lf $(( w + 25 )) events "$b" "${RAFTER[$b]}" "$w" 2>/dev/null); rc=$?; fi
    (( rc == 125 || rc == 126 )) && return 0   # (the budget cut it: no answer, but not the server's silence)
    r_work_over && return 0
    st=$(jq -r '.status // 0' <<< "$out" 2>/dev/null) || st=0; [[ $st =~ ^[0-9]+$ ]] || st=0
    if [[ $st == 404 ]]; then   # (the server no longer knows the batch: its files go back)
      r_ok; log "the checking server lost batch $b (HTTP 404)"
      r_lost_batch "$b" "the checking server lost its batch: tried again"; continue
    fi
    if [[ $st != 200 ]]; then
      log "the checking server's events (batch $b): HTTP $st"
      r_silent=$(( r_silent + $(date +%s) - t0 ))
      # (a pause before the next: 5 s, or what is left of the wait's budget; none left: the main loop ends the wait)
      rest=$(r_budget 5 "$cut"); (( rest >= 1 )) && { sleep "$rest"; r_silent=$(( r_silent + rest )); }
      continue
    fi
    r_ok
    while IFS=$'\x1f' read -r id ev; do
      [[ $id =~ ^s[0-9]{1,12}$ ]] || continue
      k=${BYID[$id]:-}
      [[ -n $k && ${RSTATE[$k]:-} == sent && ${RBAT[$k]:-} == "$b" ]] || continue   # (a file sent again: its new batch's)
      r_result "$k" "$ev"; [[ $? != 4 ]] || return 0
    done < <(jq -r '.body.events[]? | select(.type == "job.done" or .type == "job.failed")
                    | [(.data.id // "" | tostring),
                       (if (.data.result | type) == "object" then (.data.result + (if (.data.state | type) == "string" then {_job_state: .data.state} else {} end) | tojson | @base64)
                        elif .data.state == "cancelled" then ({verdict: null, reason: "cancelled", _job_state: "cancelled"} | tojson | @base64) else "" end)]
                    | join("\u001f")' <<< "$out" 2>/dev/null)
    r_work_over && return 0
    nxt=$(jq -r '.body.next_after // empty | numbers' <<< "$out" 2>/dev/null)
    if (( cut == 0 )); then [[ $nxt =~ ^[0-9]+$ ]] && RAFTER[$b]=$nxt; fi
    if [[ $(jq -r '.body.batch_done == true' <<< "$out" 2>/dev/null) == true ]]; then
      (( cut > 0 )) || r_done "$b"
      for (( k = 0; k < N; k++ )); do
        if [[ ${RBAT[$k]:-} == "$b" && ${RSTATE[$k]:-} == sent ]]; then
          r_reconcile "$b"; [[ $? != 4 ]] || return 0; break
        fi
      done
      (( cut == 0 )) || r_done "$b"
    fi
    if (( cut > 0 )); then [[ $nxt =~ ^[0-9]+$ ]] && RAFTER[$b]=$nxt; fi
  done
  # (every open batch had its last poll: a pause to the end of the wait, not a spin; never in a drain)
  [[ -n $drain ]] || (( polled )) || { rest=$(r_budget 86400 "$cut"); (( rest >= 1 )) && sleep "$rest"; }
  return 0
}
# r_drain: one short read of every open batch's events right after a wave, past the wait's end (r_until) too, within
# the run's deadline less the tail. A wave can run for a long time (the merger's turn, push gaps, the lane's previous
# claim), and the verdicts that came meanwhile waited unread on the checking server while the lease was renewed, until
# the wait's end gave the files back with "no verdict within SITE_REMOTE_WAIT_MAX" (20 Dec 07:14-09:06Z: 3 batches,
# ~200 verdicts unread). Read here, they land in the next wave or the final landing.
r_drain() { (( $(r_inflight) > 0 )) || return 0; r_poll drain; }
r_wave() {
  log "wave: landing $(r_unlanded) accepted files"
  WAVE_SKIPPED=0; land_accepted; report_wave; defer_dependents; r_last_wave=$(date +%s); r_wave_unl=$(r_unlanded)
}
# r_nap: nothing in flight and files waiting (for room, a Retry-After): a pause until the next capacity call
# (SITE_REMOTE_ROOM_SECONDS; a 429's Retry-After instead while one holds, longer or shorter: one pause, r_submit sends
# nothing before it), never past the next wave's time, the end of the wait for verdicts or
# room (SITE_REMOTE_WAIT_MAX: r_until) or the deadline less the tail (r_budget); none at all once that is spent (the
# main loop ends the wait)
r_nap() {
  local now s d; now=$(date +%s); s=$r_roomwait
  d=$(r_budget 86400); (( d >= 1 )) || return 0
  (( r_hold > now )) && s=$(( r_hold - now ))
  (( r_syncnext > now && r_syncnext - now < s )) && s=$(( r_syncnext - now ))   # (a file held for a sync: when it is due)
  (( d < s )) && s=$d
  if [[ $r_acc == land ]] && (( $(r_unlanded) > 0 )); then d=$(( r_last_wave + r_wave_s - now )); (( d < s )) && s=$d
    # (and the "nothing in flight" wave's minimum, SITE_WAVE_MIN_SECONDS: a nap for room never sleeps past it)
    d=$(( r_last_wave + r_wave_min - now )); (( d > 0 && d < s )) && s=$d; fi
  (( s < 1 )) && s=1
  sleep "$s"
}
# r_cancel_all <recover s> <total s>: every batch of the claim not done is cancelled on the server (its queued and
# running jobs freed); DELETE tried 3 times, each cut at 10 s, all within a fixed budget of their own, <total> seconds
# for everything here (r_recover included: not the run's deadline or SITE_REMOTE_WAIT_MAX, both maybe spent: a cancel
# only frees the server; at the end of remote_checks 30 s, so three 500s at 9 s for each of several batches can never
# eat the time kept for the checks here) (a 404: the server has it no more, done); first the batches a POST whose
# answer was lost may have made (r_recover, within <recover> seconds: 15 at the end of remote_checks, 30 at the exit).
# A cancel that failed, or not tried once the budget was spent, is logged and kept
# ($BC/remote.batches, RCANCEL: no longer renewed) for the next try: the end of remote_checks, then the EXIT trap (die,
# a signal, the end), which logs what is still open (their leases end their queued jobs only). The server not
# answering at all: the other batches are not tried this time, so an exit near the deadline is not held up
r_cancel_all() {
  local b t st ok down=0 keep=() end w rb=${1:-15}
  end=$(( $(date +%s) + ${2:-30} )); (( rb > ${2:-30} )) && rb=${2:-30}
  r_recover "$rb"
  [[ -s $BC/remote.batches ]] || return 0
  while read -r b; do
    [[ $b =~ ^[A-Za-z0-9_-]{1,80}$ ]] || continue
    [[ -z ${RDONE[$b]:-} || -n ${RCANCEL[$b]:-} ]] || continue
    ok=0; st=0
    if (( ! down )); then
      for (( t = 1; t <= 3; t++ )); do
        w=$(( end - $(date +%s) )); (( w > 10 )) && w=10; (( w >= 1 )) || break   # (the budget spent: kept for later)
        st=$(timeout -k 1 "$w" "${LF[@]}" cancel "$b" 2>/dev/null | jq -r '.status // 0' 2>/dev/null) || st=0   # (its own budget)
        [[ $st =~ ^(20[02]|404)$ ]] && { ok=1; break; }
        (( t < 3 && end - $(date +%s) > t )) && sleep "$t"
      done
      [[ $st == 0 ]] && down=1
    fi
    if (( ok )); then
      [[ -n ${RCANCEL[$b]:-} ]] && log "batch $b cancelled on the checking server (on a later try)"
      unset "RCANCEL[$b]"; [[ -n ${RDONE[$b]:-} ]] || r_done "$b"
    else
      log "error: could not cancel batch $b on the checking server (HTTP $st): tried again later"
      [[ -n ${RDONE[$b]:-} ]] || r_done "$b"; RCANCEL[$b]=1; keep+=("$b")
    fi
  done < "$BC/remote.batches"
  # (atomic: the renewal loop reads the file meanwhile)
  if (( ${#keep[@]} )); then printf '%s\n' "${keep[@]}" > "$BC/remote.batches.tmp" && mv -f "$BC/remote.batches.tmp" "$BC/remote.batches"
  else rm -f "$BC/remote.batches"; fi
}
# r_exit (the EXIT trap): the POSTs whose batch is not known yet POSTed again (r_recover, 30 s of its own) and the
# cancels still owed tried once more; what is left open or unresolved is logged
r_exit() {   # (after renewal_stop: no renewal races the cancels; the wait's budget is over)
  local cbid
  r_until=0
  r_cancel_all 30 90
  [[ -s $BC/remote.batches ]] && log "error: batches still open on the checking server (their leases, ${r_lease:-?} s, end their queued jobs, not running ones): $(tr '\n' ' ' < "$BC/remote.batches")"
  if [[ -s $BC/remote.pending ]]; then
    while IFS=$'\t' read -r cbid _; do
      log "error: whether the checking server made a batch for $cbid is not known (its POST's answer was lost, and so were the tries to find it): not cancelled; a lease (${r_lease:-?} s) ends its queued jobs, not running ones"
    done < <(awk -F '\t' '!s[$1]++' "$BC/remote.pending")
  fi
  return 0
}

# r_params: the remote settings (remote_checks', and the land job's, tools/site_split.sh, for r_verdict)
r_params() {
  r_try=$(r_num "${SITE_REMOTE_TRY_TIMEOUT:-}" 1800 60 3600)
  r_wave_s=$(r_num "${BATCH_WAVE_SECONDS:-}" 150 1 86400); r_wave_min=$(r_num "${SITE_WAVE_MIN_SECONDS:-}" 0 0 86400); r_dep_min=$(r_num "${SITE_DEPWAIT_MIN_SECONDS:-}" 0 0 86400); r_tail=$(r_num "${SITE_REMOTE_TAIL:-}" 600 0 86400)
  r_lost=$(r_num "${SITE_REMOTE_LOST_SECONDS:-}" 600 30 86400); r_429=$(r_num "${SITE_REMOTE_429_TRIES:-}" 3 1 10)
  r_roomwait=$(r_num "${SITE_REMOTE_ROOM_SECONDS:-}" 30 1 600); r_minpart=$(r_num "${SITE_REMOTE_MIN_PART:-}" 8 1 500)
  r_synctries=$(r_num "${SITE_REMOTE_SYNC_TRIES:-}" 8 0 20); r_syncwait=$(r_num "${SITE_REMOTE_SYNC_SECONDS:-}" 90 5 900)
  r_envfetch=$(r_num "${SITE_REMOTE_ENV_FETCH_SECONDS:-}" 180 30 600)
  # (the send margin: unset or "auto", from the server's queue; a number, that many seconds, 0 none)
  r_smargin=auto; [[ ${SITE_REMOTE_SEND_MARGIN:-auto} == auto ]] || r_smargin=$(r_num "${SITE_REMOTE_SEND_MARGIN:-}" 1500 0 3600)
  r_sfile=$(r_num "${SITE_REMOTE_SEND_FILE_SECONDS:-}" 13 1 600); r_mhold=0
  # (a Lean timeout is the author's only when Lean had (nearly) the whole try: lts-check's timeout_s is Lean's own limit)
  r_minlean=$(r_num "${SITE_REMOTE_MIN_LEAN_S:-}" $(( r_try * 5 / 6 < 1500 ? r_try * 5 / 6 : 1500 )) 1 3600)
  r_acc=${SITE_REMOTE_ACCEPT:-check}; [[ $r_acc == land ]] || r_acc=check
  # (check: the server only rejects early, so its stragglers are not waited for long: they are checked here)
  if [[ $r_acc == check ]]; then r_wait=$(r_num "${SITE_REMOTE_WAIT_MAX:-}" 300 1 86400); else r_wait=$(r_num "${SITE_REMOTE_WAIT_MAX:-}" 5400 1 86400); fi
  r_fault=${SITE_REMOTE_FAULT:-defer}; [[ $r_fault == local ]] || r_fault=defer
  if (( NOLOCAL )) && [[ $r_fault == local ]]; then r_fault=defer; log "SITE_NO_LOCAL_LEAN=1: SITE_REMOTE_FAULT=local is taken as defer (nothing is checked here)"; fi
}
# r_presend: what is never sent (remote_checks, below; and the land job, tools/site_split.sh, which so knows what the
# work job sent): 1 when nothing of the claim is (the site gives no counts); r_npre, the files checked here for it
r_presend() {
  local ri capped=0 alone=0
  r_npre=0
  if (( ! second_try_ok )); then
    if (( NOLOCAL )); then   # (no Lean here: the whole claim back for a hosted runner, nothing sent; exit 7, so the
      # loop backs off instead of claiming again at once, as for any claim the server's side could not take)
      r_backoff=1
      for (( ri = 0; ri < N; ri++ )); do
        [[ -z ${VERDICT[$ri]} && -z ${WAIT[$ri]:-} ]] && needs_hosted "$ri" "the site gives no slow/attempts/runnerFaults counts"
      done
      return 1
    fi
    log "the site gives no slow/attempts/runnerFaults counts: this claim is checked here"; return 1
  fi
  # Never sent, checked here (r_settle: in land mode, their dependents in the claim with them):
  #   a file that has had SITE_RUNNER_FAULTS runner failures (the claim's runnerFaults; at a cap of 0, every file);
  #   a file owed a check alone (alone_due: a second try, slow >= 1, or its last attempt): main's scheduling in
  #   run_phases, one such check a claim, alone, the others back for a later claim; a second timeout on the server
  #   would be rejected without the check alone main gives it.
  # SITE_NO_LOCAL_LEAN=1: given back for a hosted runner instead, at the end (r_local). Else their checks here must be
  # able to start (run_phases: SITE_CHECK_MAX before the run's deadline), or they would go back unchecked claim after
  # claim: the wait for the server ends by the deadline less SITE_CHECK_MAX and 60 s (r_until; resv), every request cut
  # there (r_budget), no wave lands past it (land_until), the cancels after it within 30 s (r_cancel_all)
  for (( ri = 0; ri < N; ri++ )); do
    [[ -z ${VERDICT[$ri]} && -z ${WAIT[$ri]:-} ]] || continue
    if (( RUNF[ri] >= runner_max )); then
      r_local "$ri" "${RUNF[$ri]} runner failures already (SITE_RUNNER_FAULTS $runner_max)"; capped=$(( capped + 1 ))
      log "${PATHS[$ri]} (receipt ${SEQ[$ri]}): ${RUNF[$ri]} runner failures already: checked here, not sent to the checking server"
    elif alone_due "$ri"; then
      r_local "$ri" "owed a check alone (slow ${SLOW[$ri]}, attempt ${ATTEMPTS[$ri]})"; alone=$(( alone + 1 ))
      log "${PATHS[$ri]} (receipt ${SEQ[$ri]}): owed a check alone (slow ${SLOW[$ri]}, attempt ${ATTEMPTS[$ri]}): checked here, not sent to the checking server"
    fi
  done
  r_npre=$(( capped + alone ))
}

remote_checks() {
  local ri todo start now n unl why="" rs infra=() unsent=() cut=() resv=0 due held sb grp rsb rss syncb=() ovw
  r_presend || return 0
  r_params
  r_round=0; start=$(date +%s); r_silent=0; r_last_wave=$start; r_until=$(( start + r_wait ))
  log "checking server: accepted files $([[ $r_acc == land ]] && echo land || echo "are checked here too"), faults $r_fault, $r_try s a try"
  if (( ! NOLOCAL && r_npre > 0 && deadline > 0 && deadline - check_max - 60 < r_until )); then
    r_until=$(( deadline - check_max - 60 )); resv=1
    log "checking server: the wait ends by $(date -u -d "@$r_until" +%H:%M:%S) (the run's deadline less SITE_CHECK_MAX, ${check_max}s, and 60 s), for the $r_npre files checked here"
  fi
  # One loop: the wait's limits first (the run's deadline, the server silent, SITE_REMOTE_WAIT_MAX: nothing more is
  # sent once one is reached), then send what can be sent (r_submit), land and report a wave when one is due (land:
  # every BATCH_WAVE_SECONDS, and at once when nothing is in flight and new files were accepted), poll what is in
  # flight, or wait for room; a wait for room never holds up a wave or a poll. Once the claim's landing stopped (its
  # lease lapsed, a refusal, the deadline), nothing more is sent
  while :; do
    if (( lapsed )) || [[ -n $stop ]]; then why=stop; log "the claim's landing stopped (${stop:-its lease lapsed}): $(r_inflight) files on the checking server left, nothing more sent"; break; fi
    n=$(r_inflight); now=$(date +%s)
    if ! time_left "$(( r_tail + 1 ))"; then why=deadline; r_backoff=1; log "the run's deadline: $n files still on the checking server go back"; break; fi
    if (( r_silent > r_lost )); then why=lost; log "the checking server has not answered for ${r_silent}s of polling: $n files left"; break; fi
    if (( now >= r_until && resv )); then why=reserve; log "the time left is kept for the files checked here (SITE_CHECK_MAX): $n files still on the checking server left"; break; fi
    if (( now >= r_until )); then why="wait"; log "no verdict for $n files, or no room, within ${r_wait}s: left"; break; fi
    r_settle; todo=(); due=(); held=(); r_syncnext=0
    # (a file sent again for a sync (r_sync_retry): held until its time, or until a verdict shows the server's main
    # holds its commit (r_srv_has), then sent on the commit it was sent on first)
    for ri in "${R_TODO[@]}"; do
      if [[ -z ${RSYNCAT[$ri]:-} ]]; then todo+=("$ri")
      elif (( ${RSYNCAT[$ri]} <= now )) || r_srv_has "${RSYNCB[$ri]}"; then due+=("$ri")
      else held+=("$ri"); (( r_syncnext == 0 || ${RSYNCAT[$ri]} < r_syncnext )) && r_syncnext=${RSYNCAT[$ri]}; fi
    done
    rs=0
    if (( ${#todo[@]} + ${#due[@]} )); then
      if ! time_left $(( r_try + r_tail )); then r_backoff=1; r_back "the run's deadline is too near to send it to the checking server: tried again" "${todo[@]}" "${due[@]}"
      else
        # (each file on the commit it needs (r_base_for): START, or a landing of this claim that holds its prerequisite;
        # files on the same commit together, START's first)
        if (( ${#todo[@]} )); then
          declare -A tb=(); sb=("$START")
          for ri in "${todo[@]}"; do tb[$ri]=$(r_base_for "$ri"); [[ " ${sb[*]} " == *" ${tb[$ri]} "* ]] || sb+=("${tb[$ri]}"); done
          for rsb in "${sb[@]}"; do
            grp=(); for ri in "${todo[@]}"; do [[ ${tb[$ri]} == "$rsb" ]] && grp+=("$ri"); done
            (( ${#grp[@]} )) || continue
            r_submit "$rsb" "${grp[@]}"; rss=$?
            if (( rss == 3 )); then rs=3; elif (( rs == 0 )); then rs=$rss; fi
          done
          unset tb
        fi
        sb=(); for ri in "${due[@]}"; do [[ " ${sb[*]} " == *" ${RSYNCB[$ri]} "* ]] || sb+=("${RSYNCB[$ri]}"); done
        for rsb in "${sb[@]}"; do
          grp=(); for ri in "${due[@]}"; do [[ ${RSYNCB[$ri]} == "$rsb" ]] && grp+=("$ri"); done
          r_submit "$rsb" "${grp[@]}"; rss=$?
          if (( rss == 3 )); then rs=3; elif (( rs == 0 )); then rs=$rss; fi
        done
      fi
    fi
    (( ${#held[@]} )) && rs=3   # (files held for a sync: the wait goes on until they are due)
    n=$(r_inflight); unl=$(r_unlanded); now=$(date +%s)
    # (resv: no wave within 30 s of the wait's end, and none lands past it (land_until): the time kept for the checks
    # here is never spent on pushes; what was accepted lands after those checks)
    # (SITE_SPLIT=work, the rented runner: no wave, nothing lands there; its accepted files go to the land job, result.json)
    # (the lane's overlap, tools/site_batch.sh SITE_LAND_AFTER: a wave that landed nothing while the lane's previous claim
    # landed is due again as soon as that landing is over)
    if [[ $r_acc == land && ${SPLIT:-} != work ]] && (( unl > 0 )) && { (( n == 0 && unl != r_wave_unl )) && { (( now - r_last_wave >= r_wave_min )) || { (( now - r_last_wave >= r_dep_min )) && (( $(r_depwait) > 0 )); }; } || (( now - r_last_wave >= r_wave_s )) || { (( WAVE_SKIPPED )) && ! prev_landing; }; } &&
       { (( ! resv )) || (( now + 30 < r_until )); }; then
      if (( resv )); then land_until=$r_until; fi
      (( n == 0 && rs != 3 )) && r_checked_early   # (a wave with nothing on the server: the lane's next claim may start)
      r_wave; land_until=0; r_drain; continue
    fi
    # (held back for the send margin with nothing in flight: no verdict to wait for, the wait ends now, before the pauses
    # below: a file waiting for a prerequisite would not be sent after them either)
    if (( n == 0 && r_mhold )); then why=margin; log "the send margin: nothing in flight, the wait ends ($(r_unlanded) accepted files land)"; break; fi
    # (the lane's overlap: nothing in flight, but files of this claim wait to be sent for a prerequisite accepted here,
    # which a wave did not land while the lane's previous claim landed: the loop waits for that landing, a pause at a
    # time, within its own limits above, instead of ending and giving those files back; the wave above then lands it)
    if (( n == 0 && rs != 3 && WAVE_SKIPPED )) && (( $(r_depwait) > 0 )); then
      r_checked_early; ovw=$(r_budget 5); (( ovw >= 1 )) && sleep "$ovw"; continue
    fi
    # (a ladder: nothing in flight, files wait for a prerequisite accepted here, and its wave is held by
    # SITE_DEPWAIT_MIN_SECONDS: the loop waits for that minimum, within its own limits, instead of ending and giving
    # those files back; the wave above then lands the link)
    if (( n == 0 && rs != 3 && r_dep_min > 0 && now - r_last_wave < r_dep_min )) && (( $(r_depwait) > 0 )); then
      r_checked_early; ovw=$(r_budget $(( r_last_wave + r_dep_min - now ))); if (( ovw >= 1 )); then sleep "$ovw"; continue; fi
    fi
    (( n == 0 && rs != 3 )) && break
    (( $(date +%s) >= r_until )) && continue   # (the wait is over: never a poll or a nap past it; the top ends it)
    if (( n > 0 )); then r_poll; else r_nap; fi
  done
  r_until=0
  # The files left undecided, routed before r_settle, so that their dependents follow them (checked here with a
  # prerequisite checked here; back with a prerequisite that went back; rejected with a rejected one):
  #   sent, no verdict    check: checked here (not at the deadline, not once the landing stopped); land: the server
  #                       silent or no verdict within SITE_REMOTE_WAIT_MAX: the server's doing (r_infra); else back
  #   never sent          the server silent, or no room within SITE_REMOTE_WAIT_MAX: check, checked here (never worse
  #                       than without the server); land, the server's doing (r_infra: bounded; local: checked here;
  #                       a POST cut at the wait's end says so)
  #   the time kept for   (resv: the wait cut at the deadline less SITE_CHECK_MAX and 60 s, for a file with
  #   the checks here     SITE_RUNNER_FAULTS runner failures): not the server's doing. check: checked here; land: back,
  #                       keeping its place
  for (( ri = 0; ri < N; ri++ )); do
    [[ -z ${VERDICT[$ri]} && -z ${WAIT[$ri]:-} && -z ${LOCAL[$ri]:-} ]] || continue
    if [[ ${RSTATE[$ri]:-} == sent ]]; then
      if [[ $r_acc == check && $why != deadline && $why != stop ]]; then r_local "$ri" "no verdict from the checking server within ${r_wait}s"
      elif [[ $why == lost || $why == wait ]]; then infra+=("$ri")
      else keep_place "$ri" "no verdict from the checking server in this run: tried again"; fi
    elif (( r_mhold )) && [[ $why == margin || $why == wait || $why == reserve || $why == lost ]] && r_ready "$ri"; then
      keep_place "$ri" "not sent: too near the end of the wait for the checking server to check it in time (send margin): tried again"
    elif [[ $why == reserve ]] && r_ready "$ri"; then
      if [[ $r_acc == check ]]; then r_local "$ri" "the run's time left was kept for the checks here"
      else keep_place "$ri" "the run's time left was kept for the checks here before it was checked on the checking server: tried again"; fi
    elif [[ $why == lost || $why == wait ]] && [[ -n ${RSYNCWHY[$ri]:-} && -z ${RCUT[$ri]:-} ]] && r_ready "$ri"; then
      syncb+=("$ri")   # (held for a sync, or sent again for one and not sent: the sync's reason, as before r_sync_retry)
    elif [[ $why == lost || $why == wait ]] && r_ready "$ri"; then
      if [[ $r_acc == check ]]; then r_local "$ri" "not sent to the checking server (no room, or it stopped answering)"
      elif [[ -n ${RCUT[$ri]:-} ]]; then cut+=("$ri")   # (a POST that may have reached the server: no answer in time)
      else unsent+=("$ri"); fi
    elif [[ $why == deadline || $why == stop ]] && r_ready "$ri"; then   # (not sent, or its POST cut (RCUT): back,
      # keeping its place; its dependents follow it in r_settle (defer_dependents), a LOCAL one included, never checked
      # here without it)
      if [[ $why == stop ]]; then keep_place "$ri" "the claim's landing stopped before it was checked: tried again"
      elif [[ -n ${RCUT[$ri]:-} ]]; then keep_place "$ri" "the checking server did not answer the POST that sent it before the run's deadline: tried again"
      else keep_place "$ri" "the run's deadline came before it was sent to the checking server: tried again"; fi
    fi
  done
  (( ${#infra[@]} )) && r_infra "$([[ $why == lost ]] && echo "the checking server stopped answering" || echo "no verdict from the checking server within ${r_wait}s"): tried again" "${infra[@]}"
  for ri in "${syncb[@]}"; do r_infra "the checking server did not run its check (${RSYNCWHY[$ri]}): tried again" "$ri"; done
  (( ${#cut[@]} )) && r_infra "the checking server did not answer the POST that sent it within the ${r_wait}s wait: tried again" "${cut[@]}"
  (( ${#unsent[@]} )) && r_infra "$([[ $why == lost ]] && echo "the checking server stopped answering before it was sent" || echo "the checking server had no room for it within ${r_wait}s"): tried again" "${unsent[@]}"
  r_settle   # (the dependents follow: a file whose prerequisite is checked here, went back or was rejected)
  for (( ri = 0; ri < N; ri++ )); do
    [[ -z ${VERDICT[$ri]} && -z ${WAIT[$ri]:-} ]] || continue
    if [[ -n ${LOCAL[$ri]:-} ]]; then   # (the landing stopped: no check here either; else run_phases checks it. One to be
      # checked here for a reason of its own still needs that check: needsLocal kept, NEEDLOC)
      if [[ $why == stop ]]; then
        own_local "$ri" && NEEDLOC[$ri]=1
        unset "LOCAL[$ri]"; keep_place "$ri" "the claim's landing stopped before it was checked: tried again"
      fi
      continue
    fi
    keep_place "$ri" "not checked in this run: tried again"
  done
  r_cancel_all 15 30   # (frees their queued jobs; a failed cancel or a batch not found yet is tried again at the exit)
  # (r_checked_early: the lane's next claim may be checking now, so nothing more is checked here: what would be goes back
  # for a hosted runner, as with SITE_NO_LOCAL_LEAN=1; LCE1 review P1)
  if (( NOLOCAL || r_early )); then r_hosted; fi
  n=0; for (( ri = 0; ri < N; ri++ )); do [[ -n ${LOCAL[$ri]:-} && -z ${VERDICT[$ri]} ]] && n=$(( n + 1 )); done
  log "checking server: $r_round rounds; $n files left to check here"
}
# r_hosted (SITE_NO_LOCAL_LEAN=1; remote_checks, and the land job, tools/site_split.sh): what would be checked here goes
# back for a hosted runner; first the files checked here for a reason of their own, then those only for their
# prerequisite, which wait with it as any file
r_hosted() {
  local ri
  for (( ri = 0; ri < N; ri++ )); do
    [[ -n ${LOCAL[$ri]:-} && -z ${VERDICT[$ri]} && -z ${WAIT[$ri]:-} ]] || continue
    [[ ${LOCALWHY[$ri]:-} == "its prerequisite "*" is checked on the runner" ]] && continue
    unset "LOCAL[$ri]"; needs_hosted "$ri" "${LOCALWHY[$ri]:-checked on the runner}"
  done
  defer_dependents
  for (( ri = 0; ri < N; ri++ )); do
    [[ -n ${LOCAL[$ri]:-} ]] || continue
    unset "LOCAL[$ri]"; [[ -z ${VERDICT[$ri]} && -z ${WAIT[$ri]:-} ]] && needs_hosted "$ri" "${LOCALWHY[$ri]:-checked on the runner}"
  done
  return 0
}
