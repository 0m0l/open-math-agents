#!/usr/bin/env bash
# The real landing loop, a local bare origin, and deterministic clock/site/check-result stubs. No sockets.
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf "$fx"' EXIT
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_AUTHOR_DATE=2026-12-23T00:00:00Z GIT_COMMITTER_DATE=2026-12-23T00:00:00Z
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
source "$here/tools/batch_lib.sh"
source "$here/tools/path_reserve.sh"
source <(sed -n '/^with_files()/,/^}/p' "$here/tools/site_batch.sh")
# Production guards and durable mismatch handling; only service transports are replaced below.
for fn in time_left tree_ready first_try block keep_place land_stop_at lane_audit_back \
  land_wait_reaches land_wait_over land_hold_until land_bound_is hold_until \
  recheck_report recheck_post recheck_outbox_file recheck_outbox_add recheck_outbox_send accept_shadow; do
  source <(sed -n "/^$fn()/,/^}/p" "$here/tools/site_batch.sh")
done
# Load the production landing functions without starting a claim or its network services.
sed -n '/^index_of()/,/^# SITE_SPLIT (tools\/site_split.sh): claim/{ /^# SITE_SPLIT (tools\/site_split.sh): claim/!p; }' \
  "$here/tools/site_batch.sh" > "$fx/landing.sh"
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$(( FAILS + 1 )); }
run_case() (
  name=$1 mode=$2 keep_switch=${3:-1}
  d="$fx/$name"; mkdir -p "$d"; WS="$d/ws"; BC="$d/bc"; mkdir -p "$BC"
  command git init -q --bare -b main "$d/origin.git"
  command git init -q -b main "$d/seed"
  mkdir -p "$d/seed/statements" "$d/seed/reductions" "$d/seed/.github"
  echo original > "$d/seed/statements/s2.lean"
  echo reduction > "$d/seed/reductions/s2.R1.lean"
  case $mode in
    on) printf 'on\n' > "$d/seed/.github/site-land-coalesce" ;;
    bare) printf on > "$d/seed/.github/site-land-coalesce" ;;
    off) printf 'off\n' > "$d/seed/.github/site-land-coalesce" ;;
    double) printf 'on\n\n' > "$d/seed/.github/site-land-coalesce" ;;
    space) printf 'on \n' > "$d/seed/.github/site-land-coalesce" ;;
    exec) printf 'on\n' > "$d/seed/.github/site-land-coalesce"; chmod +x "$d/seed/.github/site-land-coalesce" ;;
    link) printf 'on\n' > "$d/seed/enabled"; ln -s ../enabled "$d/seed/.github/site-land-coalesce" ;;
  esac
  [[ $keep_switch == 0 ]] || printf '1\n' > "$d/seed/.github/site-keep-plan"
  command git -C "$d/seed" add -A; command git -C "$d/seed" commit -qm base
  command git -C "$d/seed" push -q "$d/origin.git" main
  command git clone -q "$d/origin.git" "$WS"
  G=(git -C "$WS"); MAIN_REF=refs/batch/main
  START=$(command git -C "$WS" rev-parse HEAD)
  command git -C "$WS" update-ref "$MAIN_REF" "$START"
  ROOT=$here; SPLIT=""; CLAIM=c202612230000001; BOT_NAME=bot; BOT_EMAIL=bot@test; SITE=http://fixture.invalid
  LAND_STOP_FILE=.github/land-audit-stop; N=1; REMOTE=0; auth=()
  PATHS=(proofs/s2.lean)
  SEQ=(1); HANDLE=(alice); ENTRY=(entry1); AGENT=(test); MODEL=(test); KIND=(proofs); STATUS=(A)
  VERDICT=(accepted); BLOB=("$(printf proof | command git -C "$WS" hash-object -w --stdin)")
  declare -A LANDED_AT=() ENVC=() REFUSED=() KEEP=() REASON=() RETRY=() OWN_PUSH=()
  declare -A LAND_STOP_SEEN=() RSAMPLE=() RSENT=() RMATCH=() RMIS=() RQUEUED=() CHECKED=() HZACC=()
  CLAIMS=(""); SLOW=(0); RUNF=(0); NOLOCAL=0; LAND_AUDIT_ON=1
  LANE_PEND_KEY=""; LANES_USED=0; deadline=0; LAND_WAIT_T0=0; land_wait_max=1800
  BATCH_PUSH_GAP=0; SITE_PUSH_MAX=8; SITE_COALESCE_WAIT_MIN=0
  : > "$BC/own-landed"; echo 100000 > "$d/clock"; : > "$d/plans"
  source "$fx/landing.sh"
  source "$here/tools/site_batch_remote.sh"
  r_params; r_acc=land; r_until=103000; r_tail=0
  # Real plan and tree construction; only external services and scheduling are stubbed.
  eval "$(declare -f plan | sed '1s/plan/production_plan/')"
  plan() { echo plan >> "$d/plans"; production_plan "$@"; echo "${LANDED[*]}" >> "$d/plan-files"; }
  date() {
    if [[ $* == +%s ]]; then
      # A frozen clock must not let a broken wait hang the suite. Mark, then stop the claim.
      local ticks=0; [[ ! -f $d/ticks ]] || read -r ticks < "$d/ticks"
      ticks=$(( ticks + 1 )); echo "$ticks" > "$d/ticks"
      if (( ticks > 150 )); then touch "$d/spin" "$BC/lease.gone"; fi
      cat "$d/clock"
    else command date "$@"; fi
  }
  sleep() {
    echo "$1" >> "$d/sleeps"; echo "$(( $(cat "$d/clock") + $1 ))" > "$d/clock"
    echo 0 > "$d/ticks"
    [[ $name != leasegone ]] || touch "$BC/lease.gone"
  }
  log() { echo "$*" >&2; }
  lease_until() {
    # A refreshed lease observation can shorten the cutoff after admission.
    if [[ $name == slow_lease && -e $d/lease-read ]]; then echo 100160
    else echo "${EXPIRY:-103600}"; fi
    touch "$d/lease-read"
  }
  prev_landing() { return 1; }
  merger_yield_for() { echo 0; }; merger_push_ok() { return 0; }
  gap_wait_for() { echo 0; }; main_tips() { MAIN_TIPS=(); }
  queue_api() {
    if [[ -e $BC/lease.gone ]]; then printf '{"held":[]}'
    else printf '{"held":[1,2,3,4,5,6,7,8]}'; fi
  }
  on_tree() { local x; x=$("${G[@]}" ls-tree "$1" -- "$2") || return 2; [[ -n $x ]]; }
  die() { echo "$*" >&2; exit 1; }
  token() { echo fixture; }
  curl() { cat >> "$d/rechecks"; echo 503; }   # retain unacknowledged mismatches in the real outbox
  lane_wait() { echo pending; }               # publisher transport only; recovery/guards stay real
  git() {
    if [[ $name == slow_tree && " $* " == *' ls-tree -r -d '* && ${!#} == "${ENV_COMMIT:-}" && ! -e $d/env-resume ]]; then return 1; fi
    [[ " $* " != *" push -q origin "*"refs/heads/main"* ]] || echo push >> "$d/pushes"
    command git "$@"
  }
  gh() { echo compare >> "$d/compares"; echo behind; }
  # Preserve the deterministic checking-server transport through timeout.
  timeout() {
    [[ ${1:-} != -k ]] || shift 2
    [[ ${1:-} != -s ]] || shift 2
    local seconds=$1; shift
    [[ $1 != fake_lf ]] || printf '%s %s\n' "$seconds" "$r_until" >> "$d/poll-budgets"
    if [[ $name == slow_compare && $1 == gh && ! -e $d/env-resume ]]; then
      echo "$seconds" >> "$d/env-budgets"; sleep "$seconds"; return 124
    fi
    if [[ $name == slow_* && $1 == git && " $* " == *' fetch '* && ! -e $d/env-resume ]]; then
      if [[ ( $name != slow_main && $name != slow_compare && $name != slow_tree ) ||
            ( ( $name == slow_main || $name == slow_compare ) && " $* " == *'+refs/heads/main:'* ) ||
            ( $name == slow_tree && " $* " == *' --filter=blob:none '* ) ]]; then
        echo "$seconds" >> "$d/env-budgets"; sleep "$seconds"; return 124
      fi
    fi
    "$@"
  }
  # Production r_poll -> r_lf -> r_result -> r_verdict; a fake checking-server transport only.
  LF=(fake_lf)
  fake_lf() {
    [[ $1 == events || ( $name == slow_reconcile && $1 == status ) ]] || return 94
    echo "$*" >> "$d/polls"
    local elapsed=${4:-0} events='[]' k result
    [[ $name != leasegone && $name != growing* && $name != drain && $name != slow_* && $name != poll_sync && $name != rewave_* ]] || elapsed=5
    [[ $name != slow_compare ]] || elapsed=40
    if [[ $name == mismatch ]]; then
      [[ -s $(recheck_outbox_file) && -s $d/rechecks ]] || touch "$d/mismatch-late"
    fi
    sleep "$elapsed"
    if [[ $name == silent ]]; then printf '{"status":503}'; return; fi
    if [[ $name == growing* || $name == drain || $name == slow_* || $name == poll_sync || $name == rewave_* || ( $name == sync && $(cat "$d/clock") -ge 100550 ) ]]; then
      for (( k=1; k<N; k++ )); do
        if [[ $name == poll_sync ]]; then (( k == 1 )) || continue; fi
        if [[ $name == rewave_* ]]; then
          if [[ ! -e $d/second-wave ]]; then
            [[ $name != rewave_timeout && $name != rewave_new_batch ]] && (( k == 1 )) || continue
          else
            [[ $name == rewave_new_file || $name == rewave_new_batch ]] && (( k >= 3 )) || continue
          fi
        fi
        if [[ $name == sync || $name == poll_sync ]]; then result='{"verdict":"fault","reason":"server: main checkout is behind oma_commit"}'
        else result=$(jq -nc --arg ec "${ENV_COMMIT:-$START}" '{verdict:"accepted",env_commit:$ec,env_pinned:true,parity:"reviewed",checks:["compile"]}'); fi
        events=$(jq -nc --argjson es "$events" --arg id "s$k" --argjson r "$result" '$es + [{type:"job.done",data:{id:$id,result:$r}}]')
      done
    fi
    if [[ $name == slow_reconcile ]]; then
      if [[ $1 == status ]]; then
        jq -nc --argjson es "$events" '{status:200,body:{jobs:[$es[].data | . + {state:"done"}]}}'
      else printf '{"status":200,"body":{"events":[],"next_after":1,"batch_done":true}}'; fi
    else jq -nc --argjson es "$events" '{status:200,body:{events:$es,next_after:1,batch_done:false}}'; fi
  }
  add_files() {
    N=$1
    for (( k=1; k<N; k++ )); do
      PATHS[$k]=statements/n$k.lean; VERDICT[$k]=$2; KIND[$k]=statements; STATUS[$k]=A
      BLOB[$k]=${BLOB[0]}; SEQ[$k]=$(( k+1 )); HANDLE[$k]=alice; ENTRY[$k]=entry$(( k+1 ))
      SLOW[$k]=0; RUNF[$k]=0; CLAIMS[$k]=""
      RSTATE[$k]=sent; RBAT[$k]=batch; RBASE[$k]=$START; BYID[s$k]=$k
    done
    RB=(batch); RAFTER[batch]=0
  }
  LAND_FINAL=1
  case $name in
    off_*) SITE_COALESCE_WAIT_MIN=1 ;;
    tiny) SITE_COALESCE_WAIT_MIN=1 ;;
    rewait|leasegone) SITE_COALESCE_WAIT_MIN=1 ;;
    threshold) SITE_COALESCE_WAIT_MIN=1; SITE_COALESCE_MIN_FILES=1 ;;
    decimal|exact_on) SITE_COALESCE_WAIT_MIN=0001; SITE_COALESCE_MIN_FILES=0008 ;;
    defaults) unset SITE_COALESCE_WAIT_MIN ;;
    deadline) SITE_COALESCE_WAIT_MIN=1; deadline=100179 ;;
    lease) SITE_COALESCE_WAIT_MIN=1; EXPIRY=100179 ;;
    wavebound) SITE_COALESCE_WAIT_MIN=1; land_until=100179 ;;
    remotebound) SITE_COALESCE_WAIT_MIN=1; r_until=100179 ;;
    landbound) SITE_COALESCE_WAIT_MIN=1; LAND_WAIT_T0=98379 ;;
    growing*) SITE_COALESCE_WAIT_MIN=1; add_files 8 "" ;;
    drain|mismatch) SITE_COALESCE_WAIT_MIN=1 ;;
    tail) SITE_COALESCE_WAIT_MIN=10; deadline=100900; r_tail=600 ;;
    silent) SITE_COALESCE_WAIT_MIN=10; r_lost=4 ;;
    sync) SITE_COALESCE_WAIT_MIN=10 ;;
    slow_*) SITE_COALESCE_WAIT_MIN=1; EXPIRY=100180; add_files 3 "" ;;
    unsent|resend|depwait|poll_sync) SITE_COALESCE_WAIT_MIN=1; add_files 3 "" ;;
    rewave_*) SITE_COALESCE_WAIT_MIN=1; SITE_COALESCE_MIN_FILES=2; add_files 4 "" ;;
    empty_remote) SITE_COALESCE_WAIT_MIN=1; REMOTE=1; LAND_FINAL=0 ;;
    no_remote) SITE_COALESCE_WAIT_MIN=1; LAND_FINAL=0 ;;
    final_remote) SITE_COALESCE_WAIT_MIN=1; REMOTE=1; add_files 2 "" ;;
  esac
  case $name in
    decimal|exact_on|rewait|leasegone|defaults|deadline|lease|wavebound|remotebound|landbound|threshold|growing*|drain|mismatch|tail|silent|sync|slow_*|off_*|unsent|resend|depwait|poll_sync|rewave_*)
      REMOTE=1; LAND_FINAL=0; (( N > 1 )) || add_files 2 "" ;;
  esac
  case $name in
    unsent|resend|depwait)
      # One accept, one check still on hz1, and one file the poll-only wait cannot advance.
      unset 'RSTATE[2]' 'RBAT[2]'
      case $name in
        unsent) R_TODO=(2); r_ready 2 || return 96 ;;
        resend) R_TODO=(2); RSYNC[2]=1; RSYNCB[2]=$START; RSYNCAT[2]=100000; r_syncnext=100000 ;;
        depwait)
          PATHS[0]=statements/fresh.lean; KIND[0]=statements
          PATHS[2]=proofs/fresh.lean; KIND[2]=proofs
          [[ $(r_depwait) == 1 ]] || return 96 ;;
      esac ;;
  esac
  if [[ $name == mismatch ]]; then
    add_files 3 ""; VERDICT[2]=defer; RSAMPLE[2]=1; RMIS[2]='Lean mismatch'
  fi
  if [[ $name == pending_other || $name == pending_same ]]; then
    cl=earlier; [[ $name != pending_same ]] || cl=$CLAIM
    printf '1 entry1 proofs/s2.lean\n' | outbox_put offered "$cl" key - || exit 92
  fi
  if [[ $name == growing_kept || $name == growing_no_keep ]]; then
    # A previous wave's real one-file plan. kept_plan validates LANDED, not all new accepts;
    # land_accepted must rebuild the queue after polling and call plan with all eight files.
    Q=("0"); ONLY=([0]=1); plan "$START"
    if site_keep_on "$START"; then KEPT=1; KEPT_Q=${Q[0]}; KEPT_ON=$START; fi
    [[ ${LANDED[*]} == 0 && $KEPT == "$keep_switch" ]] || return 95
    echo "$KEPT ${LANDED[*]}" > "$d/before-wait"
  fi
  if [[ $name == rewait ]]; then land_coalesce_wait 2> "$d/wait-log"; land_coalesce_wait 2>> "$d/wait-log"; fi
  if [[ $name == slow_* ]]; then
    # A newer environment exists only at the local origin. Both fetches time out during
    # coalescing; no background renewal rescues the 180-second claim lease.
    unset REPO
    [[ $name != slow_compare ]] || REPO=fixture/repo
    [[ $name != slow_tree ]] || { SLOW[1]=1; SLOW[2]=1; }
    ENV_COMMIT=$(printf 'new environment\n' | command git -C "$d/seed" commit-tree "$START^{tree}" -p "$START")
    command git -C "$d/seed" push -q "$d/origin.git" "$ENV_COMMIT:refs/heads/main"
    land_coalesce_wait 2> "$d/wait-log"
    printf '%s %s %s %s %s %s\n' "$(cat "$d/clock")" "$r_until" "${RSTATE[1]}" "${RSTATE[2]}" "${RAFTER[batch]}" "${#RFIN[@]}" > "$d/wait-state"
    [[ -z ${RDONE[batch]:-} ]] || touch "$d/early-done"
    compgen -G "$BC/tree-ready.*.bad" > "$d/bad-trees" || :
    touch "$d/env-resume"
    r_poll 2> "$d/resume-log"
    printf '%s %s %s\n' "${VERDICT[1]}" "${VERDICT[2]}" "$r_until" > "$d/resumed"
    [[ $name != slow_tree ]] || printf '%s %s\n' "${PASSED[1]:-0}" "${PASSED[2]:-0}" > "$d/passed"
  fi
  land_accepted > "$d/out" 2> "$d/log"
  if [[ $name == depwait ]]; then r_ready 2 && echo ready > "$d/unblocked"; fi
  if [[ $name == rewave_* ]]; then
    cat "$d/clock" > "$d/first-wave-time"; touch "$d/second-wave"
    # A result arriving between waves makes a new small landing, with old checks still in flight.
    k=2; [[ $name != rewave_timeout && $name != rewave_new_batch ]] || k=1
    r_result "$k" "$(jq -nc --arg ec "$START" '{verdict:"accepted",env_commit:$ec,env_pinned:true,parity:"reviewed",checks:["compile"]}' | base64)" 2>> "$d/log"
    if [[ $name == rewave_new_file ]]; then
      # Same remote batch, genuinely new file: a new check counts even without a new batch ID.
      N=5; k=4; PATHS[$k]=statements/n4.lean; VERDICT[$k]=""; KIND[$k]=statements; STATUS[$k]=A
      BLOB[$k]=${BLOB[0]}; SEQ[$k]=5; HANDLE[$k]=alice; ENTRY[$k]=entry5; CLAIMS[$k]=""; SLOW[$k]=0; RUNF[$k]=0
      RSTATE[$k]=sent; RBAT[$k]=batch; RBASE[$k]=$START; BYID[s4]=$k
    elif [[ $name == rewave_new_batch ]]; then
      # Same file, new retry batch: it also earns a fresh wait after the old wait expired.
      RBAT[3]=retry; RB+=(retry); RAFTER[retry]=0
    fi
    second_idx=$k
    land_accepted >> "$d/out" 2>> "$d/log"
    printf '%s\n' "${LANDED_AT[$second_idx]:-}" > "$d/second-landed"
  fi
  [[ ! -e $d/spin ]] || return 93
  printf '%s\n' "${VERDICT[@]}" > "$d/verdicts"
  printf '%s\n' "${REASON[@]}" > "$d/reasons"
  printf '%s\n' "${RSYNC[1]:-0} ${RSYNCAT[1]:-0} $r_until ${#RFIN[@]}" > "$d/remote-state"
  command git --git-dir="$d/origin.git" rev-parse main > "$d/tip"
  command git --git-dir="$d/origin.git" log -1 --format=%s main > "$d/subject"
  command git --git-dir="$d/origin.git" rev-parse --verify 'main^' > "$d/parent" 2>/dev/null || :
  if [[ -n ${LANDED_AT[0]:-} ]]; then
    [[ $(command git --git-dir="$d/origin.git" rev-parse "main:${PATHS[0]}") == "${BLOB[0]}" ]] || return 91
  fi
  printf '%s\n' "${LANDED_AT[0]:-}" > "$d/landed"
)
check() {
  local name=$1 mode=$2 plans=$3 landed=$4 keep_switch=${5:-1}
  run_case "$name" "$mode" "$keep_switch" || { fail "$name: landing loop failed"; tail -4 "$fx/$name/log"; }
  local d="$fx/$name" n f
  n=$(wc -l < "$d/plans" | tr -d ' ')
  [[ $n == "$plans" ]] || fail "$name: $n plans, expected $plans"
  if [[ $landed == yes ]]; then
    f=landed; [[ $name != rewave_* ]] || f=second-landed
    [[ -s $d/tip && $(cat "$d/tip") == "$(cat "$d/$f")" ]] || fail "$name: not pushed/recorded"
  else [[ -z $(cat "$d/landed") ]] || fail "$name: file unexpectedly landed"; fi
}
# With either setting of main's keep-plan switch, all non-exact coalescing switches are inert.
check_off() {
  local mode keep name f
  for keep in 1 0; do
    for mode in absent off double space exec link; do
      name="off_${mode}_$keep"
      check "$name" "$mode" 1 yes "$keep"
      [[ $(cat "$fx/$name/clock") == 100000 && ! -e $fx/$name/polls && ! -e $fx/$name/sleeps ]] || fail "$name: waited with switch off"
      if [[ ${SITE_COALESCE_TEST_OFF_ONLY:-0} == 1 ]]; then
        # Stable byte-for-byte transcript against HEAD: plans, commits, parents, receipts and logs.
        echo "$name"
        for f in plans plan-files tip parent subject landed log; do
          sed "s|$fx|FIXTURE|g" "$fx/$name/$f"
        done
      fi
    done
  done
}
check_off
if [[ ${SITE_COALESCE_TEST_OFF_ONLY:-0} == 1 ]]; then (( FAILS == 0 )); exit $?; fi
check pending_other on 2 no
check pending_same on 0 no
[[ ! -s $fx/pending_other/pushes && ! -s $fx/pending_same/pushes ]] || fail 'pending publisher receipt was pushed'
check tiny on 1 yes
[[ $(cat "$fx/tiny/clock") == 100000 ]] || fail 'tiny: waited with final local checks'
for name in no_remote final_remote empty_remote; do
  check "$name" on 1 yes
  [[ $(cat "$fx/$name/clock") == 100000 && ! -e $fx/$name/polls && ! -e $fx/$name/sleeps ]] || fail "$name: waited without checks that can finish"
done
for name in decimal rewait exact_on; do
  mode=on; [[ $name != exact_on ]] || mode=bare
  check "$name" "$mode" 1 yes
  [[ $(cat "$fx/$name/clock") == 100060 ]] || fail "$name: not one minute total"
done
for name in unsent resend depwait; do
  check "$name" on 1 yes
  [[ $(cat "$fx/$name/clock") == 100000 && ! -e $fx/$name/polls && ! -e $fx/$name/sleeps ]] || fail "$name: pending main-loop work delayed the wave"
  [[ $(wc -l < "$fx/$name/pushes") == 1 && $(cat "$fx/$name/plan-files") == 0 ]] || fail "$name: ready file did not land at once"
done
[[ $(cat "$fx/depwait/unblocked") == ready ]] || fail 'depwait: landing did not free the dependent for submission'
check poll_sync on 1 yes
[[ $(cat "$fx/poll_sync/clock") == 100005 && $(wc -l < "$fx/poll_sync/polls") == 1 ]] || fail 'poll sync: kept waiting after a poll exposed a resend'
[[ $(cat "$fx/poll_sync/remote-state") == '1 100095 103000 0' ]] || fail 'poll sync: changed the retry state'
for name in rewave_threshold rewave_timeout rewave_new_file rewave_new_batch; do
  check "$name" on 2 yes
  first=100005; end=100005; waits=1
  case $name in
    rewave_timeout) first=100060; end=100060 ;;
    rewave_new_file) end=100010; waits=2 ;;
    rewave_new_batch) first=100060; end=100070; waits=2 ;;
  esac
  [[ $(cat "$fx/$name/first-wave-time") == "$first" && $(cat "$fx/$name/clock") == "$end" ]] || fail "$name: wrong wait across landings"
  [[ $(grep -c 'coalesce: .*waiting up to' "$fx/$name/log") == "$waits" && $(wc -l < "$fx/$name/pushes") == 2 ]] || fail "$name: repeated or missing wait/landing"
done
check threshold on 1 yes
[[ ! -e $fx/threshold/sleeps ]] || fail 'configured threshold: waited with enough files'
check leasegone on 0 no
[[ $(cat "$fx/leasegone/clock") == 100005 ]] || fail 'lost lease: kept waiting'
check defaults on 1 yes
[[ $(cat "$fx/defaults/clock") == 100600 ]] || fail 'defaults: did not wait ten minutes'
for name in deadline lease wavebound remotebound landbound; do
  check "$name" on 1 yes
  [[ ! -e $fx/$name/sleeps ]] || fail "$name: waited near bound"
done
check growing on 1 yes
[[ $(cat "$fx/growing/clock") == 100005 && $(cat "$fx/growing/subject") == '[site] 8 files (claim c202612230000001)' ]] || fail 'growing: did not collect/check ready files and land at threshold'
for keep in 1 0; do
  name=growing_kept; [[ $keep != 0 ]] || name=growing_no_keep
  check "$name" on 2 yes "$keep"
  [[ $(cat "$fx/$name/before-wait") == "$keep 0" && $(cat "$fx/$name/plan-files") == $'0\n1 2 3 4 5 6 7 0' ]] || fail "$name: did not replace the previous plan with all ready files"
  [[ $(cat "$fx/$name/clock") == 100005 && $(cat "$fx/$name/subject") == '[site] 8 files (claim c202612230000001)' ]] || fail "$name: waited or landed the old subset"
  for k in {1..7}; do
    [[ $(command git --git-dir="$fx/$name/origin.git" show "main:statements/n$k.lean") == proof ]] || fail "$name: new file $k missing"
  done
  [[ $(command git --git-dir="$fx/$name/origin.git" log -1 --format=%B main | grep -c '^Receipt:') == 8 ]] || fail "$name: missing receipts"
done
check drain on 1 yes
[[ $(cat "$fx/drain/clock") == 100005 && $(cat "$fx/drain/subject") == '[site] 2 files (claim c202612230000001)' ]] || fail 'drain: waited after the last in-flight result'
check tail on 1 yes
[[ $(cat "$fx/tail/clock") == 100300 && ! -e $fx/tail/spin ]] || fail 'tail: spun past the polling deadline'
[[ $(cat "$fx/tail/remote-state") == '0 0 103000 1' ]] || fail 'tail: lost the real final poll'
check silent on 1 yes
[[ $(cat "$fx/silent/clock") == 100025 && $(wc -l < "$fx/silent/polls") == 1 && ! -e $fx/silent/spin ]] || fail 'silence: polled or spun past the silence limit'
check sync on 1 yes
[[ $(cat "$fx/sync/remote-state") == '1 100650 103000 0' && $(cat "$fx/sync/clock") == 100560 ]] || fail 'sync: coalescing shortened the verdict retry budget or kept waiting'
for name in slow_env slow_main slow_reconcile slow_lease slow_compare slow_tree; do
  check "$name" on 1 yes
  end=100060; budget=55
  [[ $name != slow_reconcile ]] || budget=50
  [[ $name != slow_lease ]] || { end=100040; budget=35; }
  [[ $name != slow_compare ]] || budget=20
  [[ $(cat "$fx/$name/wait-state") == "$end 103000 sent sent 0 0" && ! -e $fx/$name/early-done ]] || fail "$name: wait exceeded lease margin or consumed pending results: $(cat "$fx/$name/wait-state")"
  [[ $(cat "$fx/$name/env-budgets") == "$budget" ]] || fail "$name: successive fetches exceeded the coalescing cutoff"
  [[ $(cat "$fx/$name/resumed") == 'accepted accepted 103000' ]] || fail "$name: cut results were not processed after the wait with the original horizon"
  [[ ! -s $fx/$name/bad-trees ]] || fail "$name: cutoff cached a tree fetch failure"
done
[[ $(cat "$fx/slow_tree/passed") == '1 1' ]] || fail 'slow tree: pending context checks did not resume'
[[ -s $fx/slow_compare/compares ]] || fail 'slow compare: interrupted lookup was cached instead of retried'
[[ $(cat "$fx/defaults/remote-state") == '0 0 103000 0' ]] || fail 'coalescing consumed the real final poll or changed r_until'
[[ $(tail -1 "$fx/defaults/poll-budgets") == '20 103000' ]] || fail 'poll call was not cut separately from r_until'
check mismatch on 1 yes
[[ ! -e $fx/mismatch/mismatch-late ]] || fail 'mismatch was not persisted/reported before coalescing'
jq -e 'select(.seq == 3 and .match == false)' "$fx/mismatch/ws/.git/oma-recheck-outbox.jsonl" > /dev/null || fail 'unacknowledged mismatch not durable'
# The disabled feature must not introduce waits, even with nonzero default configuration.
! grep -q coalesce "$fx/off_absent_1/log" || fail 'absent switch changed logs'
(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo 'site land coalesce: all checks passed'
