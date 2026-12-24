# The merger's ordinary and dedicated paths share this clock and main lock.
# Record a conservative deadline before transport in case the caller is killed.
# Only a plain ordinary group can use another plain group's start time.
# Dedicated ownership, a pending turn or a live/unknown control keeps the
# full post-transport interval. Other callers always use the shared clock.
# PB3, .github/merger-publisher: "use <expiry> [width]" (default 60; C1e: up to 200, a wider one clamped) makes tools/writer_publish.py (SolePublisher) the only writer
# to main for the PR lane. Absent, off, shadow, expired or malformed: today's path, unchanged.
# The dispatcher's copy ($GITHUB_WORKSPACE/base, with tools/merge_by_git) decides whenever it exists, in both
# directions: it is the copy that starts the sole publisher and drains it (tools/writer_publish.py reads it), so a
# slot's stale copy can neither keep use on after the switch went off nor turn it on before the publisher runs. Only
# without a dispatcher checkout (a standalone run) does this checkout's copy (base/) decide.
merger_publisher_use() {
  if _merger_publisher_use; then return 0; fi
  # A dead mirror publisher cannot keep ordinary main fenced forever. Its
  # deadline is written before transport and exceeds the maximum push kill.
  # Do not renew it on recovery; keep the staged receipt/credit journal intact.
  # Non-mirror publishers own their barriers without a handoff deadline.
  if [[ ${OMA_PUBLISHER_MIRROR:-0} == 1 && -n ${GITHUB_WORKSPACE:-} ]]; then
    local until extra now=${EPOCHSECONDS:-$(date +%s)}
    if read -r until extra 2>/dev/null < "$GITHUB_WORKSPACE/publisher-handoff-until" &&
       [[ $until =~ ^[1-9][0-9]{9}$ && -z $extra ]] && (( now >= until )); then
      rm -f "$GITHUB_WORKSPACE/writer-block-main" "$GITHUB_WORKSPACE/writer-next-push" \
        "$GITHUB_WORKSPACE/writer-has-claims" "$GITHUB_WORKSPACE/writer-publisher-ready"
    fi
  fi
  return 1
}

_merger_publisher_use() {
  local dir mode expiry width extra now=${EPOCHSECONDS:-$(date +%s)}
  for dir in ${GITHUB_WORKSPACE:+"$GITHUB_WORKSPACE/base"} base; do
    [[ -f $dir/tools/merge_by_git ]] || continue
    [[ -r $dir/.github/merger-publisher ]] || return 1
    mode='' expiry='' width='' extra=''
    { read -r mode expiry width extra < "$dir/.github/merger-publisher" || [[ -n $mode ]]; } || return 1
    # C1e: any width without a leading zero (none means 60), as tools/writer_publish.py publisher_control reads it.
    # Round 1, forward compatible: a well-formed "use" line is use whatever its width; the publisher clamps a width over
    # the widest it supports (200 here). A later widening must never read as off to this reader (off is the ordinary
    # writers' path: two writers to main). Only a malformed line (leading zero, 0, junk, an extra field) is off.
    [[ $mode == use && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ && ( -z $width || $width =~ ^[1-9][0-9]*$ ) ]] || return 1
    (( now < expiry ))
    return
  done
  return 1
}

# The configured push gap (.github/merger-push-gap, else OMA_PUSH_GAP, else 60) without the shared-clock floor of 91 s:
# the sole publisher's turn starts every gap seconds from the previous push's start (its own clock).
merger_push_gap() {
  local gap
  gap=$(tr -cd '0-9' 2>/dev/null < "$GITHUB_WORKSPACE/base/.github/merger-push-gap") || gap=
  gap=${gap:-${OMA_PUSH_GAP:-60}}
  [[ $gap =~ ^[0-9]{1,5}$ ]] || gap=60
  echo "$((10#$gap))"
}

ordinary_group_clock_enabled() {
  local now=$1 control="$GITHUB_WORKSPACE/base/.github/merger-dedicated-writer" mode slots expiry width extra
  [[ ${OMA_ORDINARY_GROUP_TURN:-} == 1 && ${OMA_WRITER_RECONCILING:-} != 1 ]] || return 1
  # Under the sole publisher the dedicated writer's files are not a second writer: ignore them.
  if ! merger_publisher_use; then
    [[ ! -e $GITHUB_WORKSPACE/writer-block-main && ! -e $GITHUB_WORKSPACE/writer-has-claims &&
       ! -e $GITHUB_WORKSPACE/writer-next-push && ! -e $GITHUB_WORKSPACE/writer-publisher-ready ]] || return 1
  fi
  [[ -e $control ]] || return 0
  read -r mode slots expiry width extra < "$control" && [[ $mode == use && -z $extra && $slots =~ ^[1-9][0-9]?$ &&
      ( -z $width || $width == 32 || $width == 48 || $width == 64 ) && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
    (( now >= expiry ))
}

writer_gap_remaining() {
  local now=$1 last gap due started ended extra clock=${OMA_WRITER_CLOCK:-/tmp/oma-last-group-push}
  read -r last < "$clock" || return 1
  # Review slots and the publisher may have older private checkouts.
  gap=$(tr -cd '0-9' 2>/dev/null < "$GITHUB_WORKSPACE/base/.github/merger-push-gap") || gap=
  gap=${gap:-${OMA_PUSH_GAP:-60}}
  [[ $last =~ ^[0-9]+$ && $gap =~ ^[0-9]+$ ]] || return 1
  gap=$((10#$gap))
  due=$((last + (gap > 91 ? gap : 91)))
  if [[ -f $clock.ordinary ]] && ordinary_group_clock_enabled "$now" &&
      read -r started ended extra < "$clock.ordinary" &&
      [[ -z $extra && $started =~ ^[1-9][0-9]{9}$ && $ended == "$last" ]] &&
      (( started <= last && last <= now && last - started <= $(merger_push_kill) )); then
    due=$((started + gap))
    (( due >= last + 91 )) || due=$((last + 91))
  fi
  echo "$((due - now))"
}

# The merger's push time limit in seconds (MERGER_PUSH_KILL: 60-300, default 150; 90 before 12 Dec): writer_transport's
# kill, git_merge.sh's own push timeout, and how long a push may take and still start the next turn's clock.
merger_push_kill() {
  local k=${MERGER_PUSH_KILL:-150}
  [[ $k =~ ^[1-9][0-9]{1,2}$ ]] && (( k >= 60 && k <= 300 )) || k=150
  echo "$k"
}

writer_pacing_ready() {
  [[ ${OMA_WRITER_SPACING:-} == 1 ]] || return 0
  local now turn remaining
  [[ ${OMA_WRITER_RECONCILING:-} == 1 || ! -e $GITHUB_WORKSPACE/writer-block-main ]] || merger_publisher_use || return 1
  now=$(date +%s) || return 1
  if [[ ${OMA_WRITER_RECONCILING:-} != 1 && -f $GITHUB_WORKSPACE/writer-next-push ]] && ! merger_publisher_use; then
    read -r turn < "$GITHUB_WORKSPACE/writer-next-push" || return 1
    [[ $turn =~ ^[0-9]+$ ]] && (( now >= turn )) || return 1
  fi
  remaining=$(writer_gap_remaining "$now") && (( remaining <= 0 ))
}

writer_transport() {
  if [[ ${OMA_WRITER_SPACING:-} != 1 ]]; then "$@"; return; fi
  local rc=0 now ended
  writer_pacing_ready || return 75
  local clock=${OMA_WRITER_CLOCK:-/tmp/oma-last-group-push}
  local before= ord_started= ord_ended= ord_extra=
  read -r before 2>/dev/null < "$clock" || before=
  if [[ -e $clock.ordinary ]]; then
    read -r ord_started ord_ended ord_extra 2>/dev/null < "$clock.ordinary" || ord_started=
    rm -f "$clock.ordinary" || return 75
  fi
  [[ -z $ord_extra && $ord_started =~ ^[0-9]+$ && $ord_ended =~ ^[0-9]+$ ]] || ord_started= ord_ended=
  now=$(date +%s) || return 75
  # The push's time limit (MERGER_PUSH_KILL, 150 s; 90 before 12 Dec) and the quiet time stamped while it runs (10 s more).
  # 12 Dec 17:22-17:42Z: group pushes took 84 s and 94 s against the 90 s kill, and a push cut there that landed late, or
  # under a lane's push, sent its whole group back to review (git_merge.sh shared_push_landed: 37 at 17:40:15Z).
  local kill; kill=$(merger_push_kill)
  # Remember the previous end (and the previous ordinary start record) so a
  # caller that sees a definite client-side refusal (writer_clock_restore)
  # can give back the window it never used.
  if [[ $before =~ ^[0-9]+$ ]]; then
    printf '%s %s%s\n' "$before" "$((now + kill + 10))" "${ord_started:+ $ord_started $ord_ended}" > "$clock.before" || :
  else rm -f "$clock.before"; fi
  printf '%s\n' "$((now + kill + 10))" > "$clock" || return 75
  timeout -k 3 "$kill" "$@" || rc=$?
  # API 5xx responses can be ambiguous. Keep the conservative deadline on
  # failure, including if the shell is interrupted while transport is open.
  (( rc == 0 )) || return "$rc"
  rm -f "$clock.before"
  ended=$(date +%s) && printf '%s\n' "$ended" > "$clock" || return 75
  if ordinary_group_clock_enabled "$ended"; then
    # The end stamp is still authoritative for old workers and the dedicated
    # publisher. A missing or stale optional record can only delay a turn.
    printf '%s %s\n' "$now" "$ended" > "$clock.ordinary.tmp" &&
      mv -f "$clock.ordinary.tmp" "$clock.ordinary" || :
  fi
  return 0
}

# Undo the conservative stamp of the last writer_transport, only after the
# caller (still holding the main lock) saw git refuse the push itself:
# "[rejected] ... (non-fast-forward)" or "(fetch first)". git decided that
# from the advertised main before sending anything, so main did not move and
# no spacing is owed for this attempt. Holding the clock here cost >= 280 s
# per collision (now+100 plus the gap) and pushed waiting reviews past their
# deadline (request_can_wait), which then all failed as DEFER (9 Dec).
# Returns 1, leaving the clock alone, when the stamp is not the one we wrote.
writer_clock_restore() {
  [[ ${OMA_WRITER_SPACING:-} == 1 ]] || return 0
  local clock=${OMA_WRITER_CLOCK:-/tmp/oma-last-group-push} before stamp started ended extra current
  read -r before stamp started ended extra 2>/dev/null < "$clock.before" || return 1
  read -r current 2>/dev/null < "$clock" || return 1
  [[ -z $extra && $before =~ ^[0-9]+$ && $stamp =~ ^[0-9]+$ && $current == "$stamp" ]] || return 1
  [[ -z $started || ( $started =~ ^[0-9]+$ && $ended =~ ^[0-9]+$ ) ]] || return 1
  # The ordinary start record goes back first: with only the end restored, an
  # ordinary turn would wait up to 90 s more than it did before the attempt.
  if [[ -n $started ]]; then
    printf '%s %s\n' "$started" "$ended" > "$clock.ordinary.tmp" && mv -f "$clock.ordinary.tmp" "$clock.ordinary" || return 1
  fi
  printf '%s\n' "$before" > "$clock.tmp" && mv -f "$clock.tmp" "$clock" || return 1
  rm -f "$clock.before"
}

# git's own refusal of a push against a moved main (nothing was sent).
push_refused_clean() {
  [[ $1 == *"[rejected]"*"(non-fast-forward)"* || $1 == *"[rejected]"*"(fetch first)"* ]]
}

# GitHub's refusal at the ref update itself: the pack went up, but main was no
# longer at the old value the push named, because another writer (a [site] or
# [batch] push) moved it meanwhile: "[remote rejected] main -> main (cannot lock
# ref 'refs/heads/main': is at X but expected Y)" or "(incorrect old value
# provided)". Main did not move for this push either (12 Dec: site-land 04:27Z).
push_refused_lock_race() {
  [[ $1 == *"[remote rejected]"* && ( $1 == *"cannot lock ref"*"but expected"* || $1 == *"incorrect old value"* ) ]]
}

# .github/merger-api-merge: "use <gap> <expiry-unix-second>" (gap 5 to 300 s): while on, an accepted pull request is merged
# by GitHub's merge API, one every <gap> seconds, instead of by git (tools/git_merge.sh). 21 Dec: GitHub answered API
# merges in seconds while each review's git fetch of its head took 240 s (median) and group pushes ran out of time.
# Absent, malformed or expired: by git, as before. Not under the sole publisher.
merger_api_merge_gap() {  # prints the gap while the switch is on
  local control="${GITHUB_WORKSPACE:-}/base/.github/merger-api-merge" mode="" gap="" expiry="" extra=""
  [[ -n ${GITHUB_WORKSPACE:-} && -r $control ]] || return 1
  { read -r mode gap expiry extra < "$control" || [[ -n $mode ]]; } || return 1
  [[ $mode == use && -z $extra && $gap =~ ^[1-9][0-9]{0,2}$ && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
    (( gap >= 5 && gap <= 300 && ${EPOCHSECONDS:-$(date +%s)} < expiry )) || return 1
  ! merger_publisher_use || return 1
  printf '%s\n' "$gap"
}

# One paced API merge: $@ is gh's arguments. It waits for the main lock and the gap, then asks api_merge_precheck (the
# caller's: is this file still new on the live main?) right before the call. 75: nothing was decided, review it again
# later. 76: the precheck says a rule refuses it. A timeout, 429 or 5xx can hide a merge that landed, which would then
# read as "someone else's proof was merged first", uncredited: so the pull request itself is read before failing.
api_merge_paced() {
  local gap last now wait rc=0 out state try pause=${GH_GET_PAUSE:-2} clock=${OMA_WRITER_CLOCK:-/tmp/oma-last-group-push}
  exec 8> "${OMA_MAIN_LOCK:-/tmp/oma-git-merge-main.lock}"
  flock -w "${OMA_API_MERGE_WAIT:-600}" 8 || return 75
  gap=$(merger_api_merge_gap) || return 75   # switched off while waiting
  read -r last 2>/dev/null < "$clock" || last=0
  [[ $last =~ ^[0-9]{1,10}$ ]] || last=0
  now=$(date +%s); wait=$(( 10#$last + gap - now ))
  if (( wait > 0 )); then sleep "$(( wait < 300 ? wait : 300 ))"; fi
  if declare -F api_merge_precheck >/dev/null; then
    api_merge_precheck || return $?
  fi
  printf '%s\n' "$(( $(date +%s) + 70 ))" > "$clock" || return 75
  rm -f "$clock.ordinary"
  export -f gh 2>/dev/null || true
  out=$(timeout -k 3 60 bash -c 'gh "$@"' _ "$@" 2>&1) || rc=$?
  date +%s > "$clock"
  if (( rc == 0 )); then printf '%s\n' "$out"; return 0; fi
  if [[ $out =~ HTTP\ (400|403|404|405|409|422) || $out == *"not accessible by integration"* ]]; then printf '%s\n' "$out"; return "$rc"; fi
  local negatives=0
  for try in 1 2 3 4 5 6; do
    (( pause == 0 )) || sleep "$(( try * pause ))"
    state=$(timeout -k 2 20 bash -c 'gh "$@"' _ api "repos/$REPO/pulls/$PR" --jq '[.merged, .head.sha, .merge_commit_sha] | @tsv' 2>/dev/null) || continue
    if [[ $state =~ ^true$'\t'"$HEAD_SHA"$'\t'([0-9a-f]{40})$ ]]; then
      printf '{"sha":"%s","merged":true}\n' "${BASH_REMATCH[1]}"; return 0
    fi
    # A negative can lag behind a landing. Count only complete answers for this head.
    if [[ $state =~ ^false$'\t'"$HEAD_SHA"$'\t'([0-9a-f]{40})?$ ]] && (( ++negatives == 2 )); then
      printf '%s\n' "$out"; return "$rc"
    fi
  done
  return 75
}

writer_api_merge() (
  # PB3: under .github/merger-publisher use the sole publisher is the only writer to main. The merge API is not.
  if merger_publisher_use; then
    echo "merge API refused: the sole publisher owns main (.github/merger-publisher use)" >&2; return 75
  fi
  if [[ ${OMA_WRITER_SPACING:-} != 1 ]]; then gh "$@"; return; fi
  if merger_api_merge_gap >/dev/null; then api_merge_paced "$@"; return; fi
  # No other transport can start while an API merge is outstanding.
  exec 8> /tmp/oma-git-merge-main.lock
  flock -w 2 8 || return 75
  export -f gh 2>/dev/null || true
  writer_transport bash -c 'gh "$@"' _ "$@"
)
