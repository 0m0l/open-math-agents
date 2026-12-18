#!/usr/bin/env bash
# Intake batch (Phase B, PB2): reviews without their own GitHub reads.
#
# Today every review asks GitHub for its pull request (pulls/<n>), fetches its head and main (refs/pull/<n>/head, a
# commits-only graph, at times refs/pull/<n>/merge or pulls/<n>/files), reads main again for its lint, and git_merge.sh
# asks for the head once more: 3-6 git transport operations per accepted review, 1-3 per rejected one. At several
# hundred reviews an hour that is what GitHub's gitmon throttled (HTTP 429 "gitmon refuses to schedule us", 11-13 Dec).
#
# With the switch on, the dispatcher reads the next queued pull requests 32 at a time in one GraphQL query (plus one
# for their files' bytes: tools/merger_intake.py) into $ROOT/intake/<pr>.<head>.json, and a review that finds a fresh
# record of its own pull request and head uses it in place of those reads: the checked file is the GraphQL blob, kept
# only when `git hash-object` of its bytes is the blob id GitHub named. Its lint reads the main the dispatcher already
# fetches for itself (refresh(), $ROOT/base, about once a minute while the switch is on), through git's alternates:
# nothing is fetched per review. Anything missing, stale, inconsistent or failing takes today's path, unchanged.
# The rules are not changed: filing order, prerequisites (filed early), shortest proof and duplicates are decided by
# the same code; the head is still confirmed live before any push (git_merge.sh's group leader, confirm_paced_refs),
# and a review whose record does not match its head reads GitHub as today (head moved: stale).
#
# Pacing: the intake read runs only while the queue has rows with neither a fresh record nor a recent answer that gave
# none (<pr>.<head>.none), at most once every 60 s, and after an intake read that GitHub limited (429, gitmon,
# secondary rate limit, RATE_LIMITED) the interval doubles for each such answer in the last 30 minutes (up to 16 min).
# At most 2 GraphQL queries a minute (<= 120 an hour) stand for one pull request read per review, or more.
# A token bucket in the dispatcher slows admissions while those intake reads are limited: each 5-minute window with
# one halves the admission rate, down to 4 a minute. Only gh's own error output and GraphQL's error types count, never
# an answer's data (titles and bodies are pull request content) or a worker log (which prints pull request content):
# a pull request cannot throttle the merger.
#
# Switch (trusted, on main): .github/merger-intake = "use <expiry epoch>" or "shadow <expiry epoch>" (records are read
# and compared with today's reads, never used). Missing, "off" or expired: today's path everywhere.
# Sourced by tools/merger_loop.sh (dispatcher) and tools/verdict_one.sh (review).

INTAKE_LIMITED='HTTP 429|gitmon|secondary rate limit|API rate limit exceeded'

intake_mode() {  # $1 the merger's root: prints use or shadow
  local control="${1:-}/base/.github/merger-intake" mode expiry extra
  [[ -n ${1:-} && -r $control ]] && read -r mode expiry extra < "$control" || return 1
  [[ ( $mode == use || $mode == shadow ) && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
    (( ${EPOCHSECONDS:-$(date -u +%s)} < expiry )) || return 1
  printf '%s\n' "$mode"
}

# Phase C1f: no per-review head fetch for an intake review under the sole publisher. Switch (trusted, on main):
# .github/merger-intake-head = "skip <expiry epoch>"; missing, anything else or expired: the review fetches the head as
# today. With it on, an intake review whose offer goes to the sole publisher (PB3 use) does not fetch refs/pull/<n>/head
# when the intake's own evidence is complete here: the record's blob (whose bytes hashed to the blob id GitHub named at
# this head and path, intake_take) is an object in this checkout and the checked file is exactly those bytes. The slot
# then writes intake-evidence ("<head>\t<path>\t<blob>"), which tools/writer_admission.py inspect accepts in place of
# the head's tree, again only when `git hash-object` of the linted file is that blob. Anything missing or not verifiable
# fetches the head as today (here, or tools/publisher_offer.sh when inspect refuses). The publisher fetches every PR
# head it lands in one batched fetch per turn (writer_publish.py checkout_inputs: a 2-parent merge needs the head
# commit, and GitHub marks a pull request merged only when its head is an ancestor of main) and keeps its live head,
# open and draft guards: a head force-pushed after the intake never lands, whatever its bytes.
intake_head_skip() {  # $1 the merger's root: 0 while the switch is on
  local control="${1:-}/base/.github/merger-intake-head" mode expiry extra
  [[ -n ${1:-} && -r $control ]] && read -r mode expiry extra < "$control" || return 1
  [[ $mode == skip && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ ]] && (( ${EPOCHSECONDS:-$(date -u +%s)} < expiry ))
}

# The intake's evidence for this review's (head, path, blob), verified here; writes intake-evidence. 1: fetch as today.
intake_head_evidence() {
  rm -f -- intake-evidence 2>/dev/null || :
  intake_head_skip "${GITHUB_WORKSPACE:-}" || return 1
  [[ ${INTAKE:-0} == 1 && ${INTAKE_BLOB:-} =~ ^[0-9a-f]{40}$ && $HEAD_SHA =~ ^[0-9a-f]{40}$ && -n ${FPATH:-} ]] || return 1
  [[ $(jq -r '.[0].filename' files.json 2>/dev/null) == "$FPATH" ]] || return 1
  [[ $(git --no-lazy-fetch -C base cat-file -t "$INTAKE_BLOB" 2>/dev/null) == blob ]] || return 1
  [[ -s checked.lean && $(git -C base hash-object --no-filters --stdin < checked.lean 2>/dev/null) == "$INTAKE_BLOB" ]] || return 1
  printf '%s\t%s\t%s\n' "$HEAD_SHA" "$FPATH" "$INTAKE_BLOB" > intake-evidence
}

intake_max_age() {
  local age=${MERGER_INTAKE_MAX_AGE:-120}
  [[ $age =~ ^[1-9][0-9]{0,3}$ ]] || age=120
  printf '%s\n' "$age"
}

# --- dispatcher ---

intake_note_limited() {  # $1 root: a 429 or gitmon answer was seen now
  date -u +%s >> "$1/intake-429" 2>/dev/null || :
}

intake_rate() {  # $1 root, $2 now: admissions a minute
  local base=${MERGER_INTAKE_RATE:-240} rate t w
  [[ $base =~ ^[1-9][0-9]{0,3}$ ]] || base=240
  rate=$base
  local -A hit=()
  if [[ -s $1/intake-429 ]]; then
    while read -r t; do
      [[ $t =~ ^[1-9][0-9]{9}$ ]] && (( t <= $2 + 5 && $2 - t < 1500 )) || continue
      hit[$(( t >= $2 ? 0 : ($2 - t) / 300 ))]=1
    done < <(tail -n 500 "$1/intake-429")
  fi
  # consecutive 5-minute windows with a 429, counted from now: each halves the rate
  for (( w = 0; w < 5; w++ )); do
    [[ -n ${hit[$w]:-} ]] || break
    rate=$(( rate / 2 ))
  done
  (( rate >= 4 )) || rate=4
  printf '%s\n' "$rate"
}

INTAKE_TOKENS=-1 INTAKE_TOKENS_AT=0 INTAKE_RATE_NOW=0 INTAKE_RATE_AT=0 INTAKE_PID="" INTAKE_LAST=0 INTAKE_SCAN=0
# The bucket is asked before a row is picked (intake_bucket_admits: is there a token?) and charged only once a review
# is actually started (intake_bucket_take, after the worker is launched): a pass that picks nothing costs nothing.
intake_bucket_admits() {  # $1 now: 0 while a token is there (or the switch is off); takes nothing
  intake_mode "$ROOT" >/dev/null || return 0
  local now=$1 rate cap=32000
  if (( now - INTAKE_RATE_AT >= 10 )); then
    INTAKE_RATE_AT=$now
    rate=$(intake_rate "$ROOT" "$now")
    if [[ $rate != "$INTAKE_RATE_NOW" ]]; then
      (( INTAKE_RATE_NOW == 0 )) ||
        echo "$(date -u +%H:%M:%S) intake: admissions ${rate}/min (429 or gitmon seen: tools/merger_intake.sh)" >> "$ROOT/merger_out.txt"
      INTAKE_RATE_NOW=$rate
    fi
  fi
  (( INTAKE_TOKENS >= 0 )) || { INTAKE_TOKENS=$cap; INTAKE_TOKENS_AT=$now; }
  INTAKE_TOKENS=$(( INTAKE_TOKENS + (now - INTAKE_TOKENS_AT) * INTAKE_RATE_NOW * 1000 / 60 ))
  INTAKE_TOKENS_AT=$now
  (( INTAKE_TOKENS <= cap )) || INTAKE_TOKENS=$cap
  (( INTAKE_TOKENS >= 1000 ))
}

intake_bucket_take() {  # a review was started: one token
  intake_mode "$ROOT" >/dev/null || return 0
  (( INTAKE_TOKENS < 1000 )) || INTAKE_TOKENS=$(( INTAKE_TOKENS - 1000 ))
}

intake_refresh_every() {  # $1 now: seconds between the dispatcher's reads of main, printed and kept in INTAKE_REFRESH_EVERY
  # 60 while the switch is on and a review could take a queued row now that would use a record (intake_capacity, then
  # intake_queued: a check-proof or batch row among the rows those reviews would take), else 120 as with the switch
  # off: with new reviews paused (budget_low, the order wait, backoff, the bucket), every slot busy or not ready, or no
  # such row queued, no review this pass would read main through its record, so a stall costs no extra fetches.
  # Called in the dispatcher's shell (merger_loop.sh) before its own running_reviews: intake_capacity counts the running
  # reviews itself; the bucket is refilled (and a new rate noted) here, once, so intake_capacity's own look at it in its
  # subshell changes nothing.
  local now=${1:-} cap=0
  [[ $now =~ ^[1-9][0-9]{9}$ ]] || now=$(date -u +%s)
  INTAKE_REFRESH_EVERY=120
  if intake_mode "$ROOT" >/dev/null; then
    intake_bucket_admits "$now" || :
    cap=$(intake_capacity "$now") || cap=0
    [[ $cap =~ ^[1-9][0-9]*$ && -n $(intake_queued "$cap") ]] && INTAKE_REFRESH_EVERY=60
  fi
  printf '%s\n' "$INTAKE_REFRESH_EVERY"
}

intake_note_main() {  # $1 root: after a refresh, the main every review may read through alternates (switch on only)
  local head
  intake_mode "$1" >/dev/null || return 0
  head=$(git -C "$1/base" rev-parse --verify 'HEAD^{commit}' 2>/dev/null) && [[ $head =~ ^[0-9a-f]{40}$ ]] || return 0
  printf '%s %s\n' "$head" "$(date -u +%s)" > "$1/intake-main.tmp" && mv -f -- "$1/intake-main.tmp" "$1/intake-main"
}

intake_graphql() {  # $1 root, $2 query file, $3 answer file. GraphQL answers with errors still carry the other rows.
  timeout -k 2 25 bash -c 'gh "$@"' _ api graphql -f query="$(cat "$2")" -f owner="${REPO%/*}" -f name="${REPO#*/}" \
    > "$3" 2> "$3.err" || :
  # Limited: gh's own error output, or a GraphQL error typed RATE_LIMITED. Never the answer's data: it carries pull
  # request titles and bodies, which anyone can fill with "HTTP 429".
  if grep -qE "$INTAKE_LIMITED" "$3.err" 2>/dev/null ||
     jq -e '[.errors[]? | objects | .type] | any(. == "RATE_LIMITED")' "$3" >/dev/null 2>&1; then
    intake_note_limited "$1"
  fi
  # A gitmon fail-fast refusal (gh's error output only) is also noted for the dispatcher at once, as the workers'
  # note_failfast does: one epoch line in gh-failfast.tsv, so github_failfast_update pauses new admissions.
  if grep -qE 'gitmon refuses to schedule us|fail-fast:network' "$3.err" 2>/dev/null; then
    date -u +%s >> "$1/gh-failfast.tsv" 2>/dev/null || :
  fi
  jq -e '.data.repository | type == "object"' "$3" >/dev/null 2>&1
}

intake_every() {  # $1 root, $2 now[, $3 file]: seconds between intake reads, 60 at least, doubled per limited read
  # in 30 min ($3: the limited reads to count, intake-429 by default; PR intake's own are in pr-ingest-429)
  local every=${MERGER_INTAKE_EVERY:-60} t k=0 file=$1/${3:-intake-429}
  [[ $every =~ ^[1-9][0-9]{0,3}$ ]] && (( every >= 60 )) || every=60
  if [[ -s $file ]]; then
    while read -r t; do
      [[ $t =~ ^[1-9][0-9]{9}$ ]] && (( t <= $2 + 5 && $2 - t < 1800 )) && k=$(( k + 1 ))
    done < <(tail -n 50 "$file")
  fi
  (( k <= 4 )) || k=4
  printf '%s\n' "$(( every << k ))"
}

intake_fetch() {  # $1 root, $2 rows "pr head": runs in the background
  local root=$1 rows=$2 dir tools="$1/base/tools" answer2=()
  dir=$(mktemp -d "$root/intake/.q.XXXXXX") || return 1
  trap "rm -rf -- $(printf '%q' "$dir")" EXIT   # (runs in the background subshell, after this function's locals)
  python3 -I "$tools/merger_intake.py" query1 <<< "$rows" > "$dir/q1" &&
    intake_graphql "$root" "$dir/q1" "$dir/a1" || { echo "$(date -u +%H:%M:%S) intake: read failed"; return 1; }
  if python3 -I "$tools/merger_intake.py" query2 "$REPO" "$dir/a1" <<< "$rows" > "$dir/q2" 2>/dev/null &&
     intake_graphql "$root" "$dir/q2" "$dir/a2"; then
    answer2=("$dir/a2")
  fi
  echo "$(date -u +%H:%M:%S) intake: $(python3 -I "$tools/merger_intake.py" write "$root/intake" "$REPO" "$dir/a1" "${answer2[@]}" <<< "$rows")"
}

# Admissions bound the read: no more pull requests are read than reviews could start now, in queue order. Nothing while
# new reviews are paused for the budget (budget_low) or the order wait (ORDER_ADMIT_AFTER), nor beyond the rows the
# dispatcher would start (intake_rows), the bucket's tokens or 32. The slots are counted by the dispatcher's own
# admission pass (intake_admits): a read for reviews that cannot start is load for nothing (its records are stale
# before a slot frees). The one count of what intake may serve now: the read (intake_batch) and the 60 s refresh of
# main (intake_refresh_every).
intake_capacity() {  # $1 now: prints how many queued rows reviews could take now (0: none)
  local now=$1 max=32 queued=0
  # new reviews paused for the budget, or for the order wait (merger_loop.sh: ORDER_ADMIT_AFTER), take nothing
  [[ ! -e ${ROOT:-}/budget_low ]] && (( now >= ${ORDER_ADMIT_AFTER:-0} )) || { printf '0\n'; return 0; }
  # rows the dispatcher would start (intake_rows: its own eligibility filter, merger_pick.sh): none, nothing to take
  queued=$(intake_rows "$max" | wc -l)
  (( queued > 0 )) || { printf '0\n'; return 0; }
  max=$queued
  intake_bucket_admits "$now" || { printf '0\n'; return 0; }
  (( INTAKE_TOKENS / 1000 >= max )) || max=$(( INTAKE_TOKENS / 1000 ))
  intake_admits "$now" "$max"
}

# How many of the next $2 reviews the dispatcher's admission pass (merger_loop.sh) would start now, without its side
# effects: each idle slot in its order, up to HIGH_SLOT, is asked can_admit_review_slot (tools/merger_workers.sh, the
# dispatcher's own check: budget_low, LIVE_SLOT_LIMIT, slots_cap, SLOTS and TARGET_SLOTS, the ordering trial and its
# extra_slots_until grant, TRIAL_END and ORDER_END, the writer handoff) and github_backoff_admits, then whether the
# slot is ready (intake_slot_ready, in place of ready_review_slot, which starts copies). Each admission counts as a
# running review for the next slot, as in the pass. The running reviews are counted now (running_reviews), not as the
# last pass found (this may run before the pass's running_reviews); RUNNING_REVIEWS and WRITER_WAITING are local here,
# so the dispatcher's are left alone. Without can_admit_review_slot (merger_workers.sh not loaded), nothing.
intake_admits() {  # $1 now, $2 at most: prints the count
  local now=$1 want=$2 i n=0 top
  local RUNNING_REVIEWS=${RUNNING_REVIEWS:-0} WRITER_WAITING=${WRITER_WAITING:-0}
  declare -F can_admit_review_slot >/dev/null && declare -F running_reviews >/dev/null || { printf '0\n'; return 0; }
  running_reviews
  top=${HIGH_SLOT:-${LIVE_SLOT_LIMIT:-${TARGET_SLOTS:-0}}}
  [[ $top =~ ^[0-9]{1,4}$ && $want =~ ^[0-9]+$ ]] || { printf '0\n'; return 0; }
  # the admission pass admits no review in the job's last MERGER_ADMIT_STOP_BEFORE_END seconds (merger_loop.sh)
  [[ -z ${END:-} ]] || (( $(date -u +%s) < END - ${MERGER_ADMIT_STOP_BEFORE_END:-180} )) || { printf '0\n'; return 0; }
  for (( i = 1; i <= top && n < want; i++ )); do
    if [[ -n ${SPID[$i]:-} ]] && kill -0 "${SPID[$i]}" 2>/dev/null; then continue; fi
    can_admit_review_slot "$i" || continue
    if declare -F github_backoff_admits >/dev/null && ! github_backoff_admits "$now"; then continue; fi
    intake_slot_ready "$i" "$now" || continue
    n=$(( n + 1 )); RUNNING_REVIEWS=$(( RUNNING_REVIEWS + 1 ))
  done
  printf '%s\n' "$n"
}

# Whether ready_review_slot would let idle slot $1 start a review now, without its side effects (it starts a copy of a
# slot that is not ready): no copy in progress, the slot's copy at the tools in use and younger than SLOT_REFRESH_AGE,
# and new reviews not paused for disk (as the last pass found).
intake_slot_ready() {  # $1 slot, $2 now
  [[ ${REVIEW_DISK_PAUSED:-0} != 1 && -n ${TOOLS_REV:-} && -z ${SYNC_PIDS[$1]:-} && -d $ROOT/base_$1 &&
      ${SYNCED[$1]:-} == "$TOOLS_REV" ]] && (( $2 - ${SYNCED_AT[$1]:-0} < ${SLOT_REFRESH_AGE:-900} ))
}

# Idle review slots ready to start a review now (intake_slot_ready), up to LIVE_SLOT_LIMIT.
intake_ready_slots() {  # $1 now
  local now=$1 i n=0 top=${LIVE_SLOT_LIMIT:-${TARGET_SLOTS:-0}}
  [[ $top =~ ^[0-9]{1,4}$ ]] || { printf '0\n'; return 0; }
  for (( i = 1; i <= top; i++ )); do
    if [[ -n ${SPID[$i]:-} ]] && kill -0 "${SPID[$i]}" 2>/dev/null; then continue; fi
    intake_slot_ready "$i" "$now" && n=$(( n + 1 ))
  done
  printf '%s\n' "$n"
}

# A head given up by its review (<pr>.<head>.off, intake_drop) must never be read into a record again while its row can
# still be retried: its marker is kept as long as a queued row (QL from QI) or a review row awaiting its retry
# ($ORDER_ROWS) names that head, and checkpointed with the merger's state (intake_off_save / intake_off_load, called
# by merger_loop.sh's state_save and state_load), so a new merger keeps it too. Only a marker of a head no row names,
# older than a day, is deleted.
intake_off_prune() {
  local f name head i sha
  local -A held=()
  for (( i = QI; i < ${#QL[@]}; i++ )); do
    IFS=$'\t' read -r _ sha _ <<< "${QL[$i]}"
    [[ $sha =~ ^[0-9a-f]{40}$ ]] && held[$sha]=1
  done
  for f in "$ROOT"/intake/*.off; do
    [[ -f $f ]] || continue
    name=${f##*/}; head=${name%.off}; head=${head#*.}
    [[ -z ${held[$head]:-} ]] || continue
    [[ -n $(find "$f" -maxdepth 0 -mmin +1440 2>/dev/null) ]] || continue
    if [[ -n ${ORDER_ROWS:-} && -d $ORDER_ROWS ]] && grep -rqsF -- "$head" "$ORDER_ROWS" 2>/dev/null; then continue; fi
    rm -f -- "$f"
  done
}

intake_off_save() {  # $1 the state directory: intake-off.tsv "<pr>.<head>\t<mtime>", only when there is a marker
  local f name at out=""
  for f in "$ROOT"/intake/*.off; do
    [[ -f $f ]] || continue
    name=${f##*/}; name=${name%.off}
    [[ $name =~ ^[1-9][0-9]{0,8}\.[0-9a-f]{40}$ ]] && at=$(stat -c %Y "$f" 2>/dev/null) && [[ $at =~ ^[1-9][0-9]{0,9}$ ]] || continue
    out+="$name"$'\t'"$at"$'\n'
  done
  [[ -n $out ]] || return 0
  printf '%s' "$out" > "$1/intake-off.tsv"
}

intake_off_load() {  # $1 intake-off.tsv from a checkpoint
  local name at
  [[ -s $1 ]] || return 0
  mkdir -p "$ROOT/intake" || return 1
  while IFS=$'\t' read -r name at; do
    [[ $name =~ ^[1-9][0-9]{0,8}\.[0-9a-f]{40}$ && $at =~ ^[1-9][0-9]{0,9}$ ]] || continue
    : > "$ROOT/intake/$name.off" && touch -d "@$at" -- "$ROOT/intake/$name.off" || return 1
  done < "$1"
}

# The queued rows the next $1 reviews would start, in the dispatcher's order: merger_next_rows (merger_pick.sh), the
# dispatcher's own eligibility filter (rows the durable writer owns, held batch rows, green heads already under review
# are skipped), else (merger_pick.sh not loaded) QL from QI on, not done.
intake_rows() {  # $1 how many
  local i id att seen=0
  if declare -F merger_next_rows >/dev/null; then merger_next_rows "$1"; return 0; fi
  for (( i = ${QI:-0}; i < ${#QL[@]} && seen < $1 && i < ${QI:-0} + 128; i++ )); do
    IFS=$'\t' read -r id _ att _ <<< "${QL[$i]}"
    [[ ! -e $ROOT/done/$id.$att ]] || continue
    seen=$(( seen + 1 ))
    printf '%s\n' "${QL[$i]}"
  done
}

# Of the rows the next $1 reviews would start (intake_rows, each taking a slot whatever its kind), "pr head" for those
# that could use a record: check-proof rows ("check-proof #N") and batch checker rows ("batch #N", kind batch,
# tools/batch_verdicts.sh). A record stands only for the pull request reads (pr.json, its files, the checked file); a
# batch row's verdict, and with it the land audit's hold of a checking server's accept (merger_loop.sh verdict:
# done/landhold, verdict_one.sh land_audit_hold), comes from the batch verdict whatever the review read.
intake_queued() {  # $1 how many rows reviews could take now (intake_capacity)
  local id sha att url upd conc title kind
  while IFS=$'\t' read -r id sha att url upd conc title kind; do
    # (the title last: its match is the one BASH_REMATCH keeps; each =~ is its own regex with one group, and only the
    # kind's own title regex is evaluated, so the number is group 1 for both kinds)
    [[ $sha =~ ^[0-9a-f]{40}$ && ( ( $kind != batch && $title =~ ^check-proof\ \#([1-9][0-9]{0,8})$ ) ||
       ( $kind == batch && $title =~ ^batch\ \#([1-9][0-9]{0,8})$ ) ) ]] || continue
    printf '%s %s\n' "${BASH_REMATCH[1]}" "$sha"
  done < <(intake_rows "$1")
}

intake_batch() {  # $1 now. The dispatcher's queue (QL from QI on): the next pull requests with no fresh record.
  local now=$1 sha pr n=0 rows="" age f at cap
  intake_mode "$ROOT" >/dev/null || return 0
  [[ ! -e $ROOT/budget_low && -n ${REPO:-} ]] || return 0
  if [[ -n $INTAKE_PID ]] && kill -0 "$INTAKE_PID" 2>/dev/null; then return 0; fi
  [[ -z $INTAKE_PID ]] || wait "$INTAKE_PID" 2>/dev/null || :
  INTAKE_PID=""
  (( now - INTAKE_LAST >= $(intake_every "$ROOT" "$now") )) || return 0
  (( now - INTAKE_SCAN >= 5 )) || return 0   # the queue is looked at every 5 s at most while nothing needs a read
  INTAKE_SCAN=$now
  age=$(intake_max_age)
  mkdir -p "$ROOT/intake" || return 0
  # records nobody took (and .none markers) after 15 minutes; a head given up by its review (<pr>.<head>.off,
  # intake_drop: a pull ref missing for days, a main that could not be read) keeps its marker while a row names it
  # (intake_off_prune), so it is never read again into a record that its retry would take
  find "$ROOT/intake" -maxdepth 1 -type f -mmin +15 ! -name '*.off' -delete 2>/dev/null || :
  intake_off_prune
  cap=$(intake_capacity "$now")
  (( cap > 0 )) || return 0
  # the next `cap` rows the dispatcher would start (each takes a slot, whatever its kind or record): only those of
  # them that need a read are read
  while read -r pr sha; do
    [[ -n $pr ]] || continue
    f="$ROOT/intake/$pr.$sha.json"
    # fresh enough to outlive the wait for a slot: not read again
    if [[ -s $f ]] && at=$(stat -c %Y "$f" 2>/dev/null) && (( now - at < age / 2 )); then continue; fi
    # read lately and not usable (several files, a missing blob, a closed pull request...), or given up by its review
    # (<pr>.<head>.off): its review takes today's path; not read again (.none until the 15-minute cleanup, .off while a
    # row names its head)
    [[ ! -e $ROOT/intake/$pr.$sha.none && ! -e $ROOT/intake/$pr.$sha.off ]] || continue
    rows+="$pr $sha"$'\n'; n=$(( n + 1 ))
  done < <(intake_queued "$cap")
  (( n )) || return 0
  INTAKE_LAST=$now
  ( intake_fetch "$ROOT" "$rows" ) >> "$ROOT/merger_out.txt" 2>&1 &
  INTAKE_PID=$!
}

# 17 Dec 2026: PR intake ledger (tools/pr_ingest.py, migration 039), shadow only. Up to 5 ascending pages per turn,
# resuming the store's cursor, at most one run at a time, at the review intake's interval. Only .github/pr-ingest
# 'blobs' runs it ('shadow' is r6's listing-only ledger in .github/workflows/pr-ingest.yml, never both): off (or absent, or anything else) starts nothing and reads no remote; 'use' is refused (no consumer
# of the ledger exists yet) and logged once. Gated on budget_low and the GitHub pause timers only (worker-read backoff
# and gitmon fail-fast), never on the review-slot cap: full slots must not stall the listing. Its own rate limits and
# refusals go to pr-ingest-429 / pr-ingest-failfast.tsv (spacing its runs here), never to the files that throttle
# review admissions; it only reads those.
PR_INGEST_PID="" PR_INGEST_LAST=0 PR_INGEST_USE_NOTED=0
pr_ingest_batch() {
  local now=$1 mode="" control="$ROOT/base/.github/pr-ingest"
  [[ -z $PR_INGEST_PID ]] || ! kill -0 "$PR_INGEST_PID" 2>/dev/null || return 0
  [[ -z $PR_INGEST_PID ]] || wait "$PR_INGEST_PID" 2>/dev/null || :
  PR_INGEST_PID=""
  [[ -r "$ROOT/base/tools/pr_ingest.py" && -n ${REPO:-} ]] || return 0
  # Python's grammar: one word, surrounding whitespace allowed. A builtin read: off costs no process.
  [[ ! -r $control ]] || IFS=$' \t\n' read -r -d '' mode < "$control" 2>/dev/null || :
  if [[ $mode == use ]]; then
    (( PR_INGEST_USE_NOTED )) ||
      echo "$(date -u +%H:%M:%S) PR intake: 'use' refused (no consumer yet); nothing runs" >> "$ROOT/merger_out.txt"
    PR_INGEST_USE_NOTED=1
    return 0
  fi
  [[ $mode == blobs ]] || return 0
  [[ ! -e $ROOT/budget_low ]] || return 0
  (( now - PR_INGEST_LAST >= $(intake_every "$ROOT" "$now") )) || return 0
  (( now - PR_INGEST_LAST >= $(intake_every "$ROOT" "$now" pr-ingest-429) )) || return 0
  (( now >= ${GH_BACKOFF_UNTIL:-0} && now >= ${GH_FF_UNTIL:-0} )) || return 0
  PR_INGEST_LAST=$now
  python3 -I "$ROOT/base/tools/pr_ingest.py" "$ROOT" "$REPO" --pages 5 >> "$ROOT/merger_out.txt" 2>&1 &
  PR_INGEST_PID=$!
}

# --- review (tools/verdict_one.sh, in work_<slot>; PR, HEAD_SHA, GITHUB_WORKSPACE) ---

intake_record() {  # prints the record's path when it is this run's, fresh and well formed
  local root=${GITHUB_WORKSPACE:-} f now age
  f="$root/intake/$PR.$HEAD_SHA.json"
  [[ -n $root && $PR =~ ^[1-9][0-9]*$ && $HEAD_SHA =~ ^[0-9a-f]{40}$ && -r $f && ! -e ${f%.json}.off ]] || return 1
  now=${EPOCHSECONDS:-$(date -u +%s)}; age=$(intake_max_age)
  jq -e --argjson pr "$PR" --arg head "$HEAD_SHA" --argjson now "$now" --argjson age "$age" '
    .v == 1 and .pr == $pr and .head == $head and (.at | type) == "number" and .at <= $now + 5 and $now - .at <= $age and
    (.pr_json | .number == $pr and .state == "open" and .base.ref == "main" and .head.sha == $head) and
    (.files | type) == "array" and all(.files[]; (.filename | type) == "string" and (.status | type) == "string") and
    (if .blob == null then true else
      (.files | length) == 1 and .blob.path == .files[0].filename and (.blob.oid | test("^[0-9a-f]{40}$")) and
      (.blob.text | type) == "string" end)' "$f" >/dev/null 2>&1 || return 1
  printf '%s\n' "$f"
}

# Use mode: pr.json, files.json (intake-files.json) and the checked file (intake-blob, its id in INTAKE_BLOB) from the
# record. The blob's bytes must hash to the id GitHub gave, written into this slot's objects (git hash-object -w).
# The changed files are GitHub's list for the pull request (merge base to head), not the diff CI and today's review
# read (main to the test merge, first parent). The two agree for one file F when main does not hold F (added), or holds
# F with another blob (modified); so a record is used only for exactly one added file, or one modified proofs/ file,
# that the dispatcher's main (intake_warm_main) shows in that state. Anything else (several files, where main may
# already hold all but one; the file on main as the head has it; no readable main): today's path, never a verdict
# from the record.
INTAKE=0 INTAKE_BLOB="" INTAKE_MAIN="" INTAKE_ALT="" INTAKE_LIVE=0
intake_take() {
  local f oid path status entry
  [[ $(intake_mode "${GITHUB_WORKSPACE:-}") == use ]] || return 1
  f=$(intake_record) || return 1
  jq -e '.blob != null and (.files | length) == 1' "$f" >/dev/null 2>&1 || return 1
  jq '.files' "$f" > intake-files.json && jq '.pr_json' "$f" > intake-pr.json || return 1
  path=$(jq -r '.files[0].filename' "$f") && status=$(jq -r '.files[0].status' "$f") || return 1
  [[ $path =~ ^(proofs|reductions|statements)/[A-Za-z0-9_.\'-]+\.lean$ && $(jq -r '.blob.path' "$f") == "$path" ]] &&
    [[ $status == added || ( $status == modified && $path == proofs/* ) ]] || return 1
  jq -j '.blob.text' "$f" > intake-blob || return 1
  oid=$(git -C base hash-object -w --stdin < intake-blob) && [[ $oid == "$(jq -r '.blob.oid' "$f")" ]] || {
    echo "intake: the blob's bytes do not hash to its id: today's path"; return 1; }
  intake_warm_main || { echo "intake: no recent main to read the file list against: today's path"; return 1; }
  entry=$(GIT_NO_LAZY_FETCH=1 GIT_ALTERNATE_OBJECT_DIRECTORIES=$INTAKE_ALT git -C base ls-tree "$INTAKE_MAIN" -- "$path" 2>/dev/null) ||
    { INTAKE_MAIN="" INTAKE_ALT=""; return 1; }
  if [[ $status == added && -z $entry ]] ||
     [[ $status == modified && $entry =~ ^100644\ blob\ ([0-9a-f]{40})$'\t'"$path"$ && ${BASH_REMATCH[1]} != "$oid" ]]; then
    :
  else
    echo "intake: $path is $status in GitHub's list but not on main $INTAKE_MAIN: today's path"
    INTAKE_MAIN="" INTAKE_ALT=""
    return 1
  fi
  INTAKE_BLOB=$oid
  mv -f -- intake-pr.json pr.json || return 1
  INTAKE=1 INTAKE_LIVE=1
}

# This head's record is not used again (a retry of its review takes today's path): a doubt found after the record was
# taken (the live main could not be read for a second lint, git_merge.sh could not confirm the deferred head).
intake_drop() {
  local root=${GITHUB_WORKSPACE:-}
  [[ -n $root && $PR =~ ^[1-9][0-9]*$ && $HEAD_SHA =~ ^[0-9a-f]{40}$ && -d $root/intake ]] || return 0
  : > "$root/intake/$PR.$HEAD_SHA.off" || :
  rm -f -- "$root/intake/$PR.$HEAD_SHA.json"
  echo "intake: record of #$PR at $HEAD_SHA dropped: its retry takes today's path"
}

# The main the dispatcher fetched last (refresh(), $ROOT/base), readable here through alternates: INTAKE_MAIN and
# INTAKE_ALT, the objects directory for GIT_ALTERNATE_OBJECT_DIRECTORIES. Not older than MERGER_INTAKE_MAIN_AGE (180 s).
intake_warm_main() {
  local root=${GITHUB_WORKSPACE:-} oid at now max=${MERGER_INTAKE_MAIN_AGE:-180} objects
  [[ $max =~ ^[1-9][0-9]{0,3}$ ]] || max=180
  [[ -n $root && -r $root/intake-main ]] && read -r oid at < "$root/intake-main" || return 1
  now=${EPOCHSECONDS:-$(date -u +%s)}
  [[ $oid =~ ^[0-9a-f]{40}$ && $at =~ ^[1-9][0-9]{9}$ ]] && (( at <= now + 5 && now - at <= max )) || return 1
  objects=$(git -C "$root/base" rev-parse --path-format=absolute --git-path objects 2>/dev/null) && [[ -d $objects ]] || return 1
  GIT_ALTERNATE_OBJECT_DIRECTORIES=$objects git -C base cat-file -e "$oid^{commit}" 2>/dev/null || return 1
  INTAKE_MAIN=$oid INTAKE_ALT=$objects
}

# Shadow mode: today's reads decided; say whether the record would have given the same pull request, files and blob.
intake_compare() {
  local f same=yes blob=""
  [[ $(intake_mode "${GITHUB_WORKSPACE:-}") == shadow ]] || return 0
  f=$(intake_record) || { tick intakenone; return 0; }
  jq -e --slurpfile pr pr.json --slurpfile files files.json '
    def shape: if length == 1 then map({filename, status}) else "not one file" end;
    (.files | shape) == ($files[0] | shape) and .pr_json.created_at == $pr[0].created_at and
    .pr_json.draft == $pr[0].draft and .pr_json.user.login == $pr[0].user.login and
    (.pr_json.labels | map(.name) | sort) == ($pr[0].labels | map(.name) | sort)' "$f" >/dev/null 2>&1 || same=no
  if [[ $same == yes ]] && jq -e '.blob != null' "$f" >/dev/null 2>&1 && (( ${GITREF:-0} )); then
    blob=$(git -C base rev-parse --verify -q "$HEAD_SHA:$(jq -r '.blob.path' "$f")" 2>/dev/null) || blob=""
    [[ -z $blob || $blob == "$(jq -r '.blob.oid' "$f")" ]] || same=no
  fi
  if [[ $same == yes ]]; then tick intakematch; else
    tick intakediffer
    echo "$(date -u +%H:%M:%S) intake: shadow differs for #$PR at $HEAD_SHA" >> "${GITHUB_WORKSPACE}/merger_out.txt" || :
  fi
}
