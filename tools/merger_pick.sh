# The queue rows and the spooled ones, one per line. A failed `gh api` prints GitHub's error body on stdout without a
# newline; a spool file ending in one was glued to the first row of the next file (30 Nov: three 404 bodies in front
# of the row of run 46441276222, #157494, which the malformed-row guard then dropped with the run). Every file now ends
# its last line, and GitHub error bodies at the start of a line are removed, so the row behind them is kept.
queue_input() {  # $1 the list of spool files
  { printf '%s\n' "${QL[@]:$QI}" && xargs -r awk 1 < "$1"; } |
    sed -E 's/^(\{"message":"[^"]*"(,"[a-z_]+":"[^"]*")*\})+//'
}
# A contributor can restore an earlier head without creating another check run.
# Only retire ordinary checks for the same PR, full head and conclusion.
load_sorted_merger_queue() {
  local -a ready=() dir entry
  FLAG_SKIPPED=0
  : > dupes.txt || return 1
  # A run that owns a saved review row or file turn is never dropped as a duplicate: its worker must retire them
  # (a cold restore can bring back an older run's file turn next to a newer run of the same head).
  for dir in "${ORDER_ROWS:-$ROOT/review-rows}" "$ROOT/writer-turns"; do
    [[ -d $dir ]] || continue
    for entry in "$dir"/[!.]*; do
      [[ ! -f $entry ]] || printf '%s\n' "${entry##*/}" || return 1
    done
  done > dupes.claimed || return 1
  sort -t$'\t' -k2,2n -k3,3nr next.tsv |
    awk -F'\t' -v D="$ROOT/done" -v A=dupes.claimed '
      BEGIN { while ((getline k < A) > 0) claimed[k] = 1; close(A) }
      $10 != "" || $9 !~ /^check-proof #[1-9][0-9]*$/ || length($4) != 40 || $4 ~ /[^0-9a-f]/ {print; next}
      ($3 "." $5) in claimed {print; next}
      !seen[$9, $4, $8]++ {print; next}
      {print D "/" $3 "." $5 > "dupes.txt"}' > next_u.tsv || return 1
  # Bash can buffer mapfile reads from a regular file. A pipe makes this step
  # dominate dispatch time on a large queue and hides failures in the producer.
  sort -t$'\t' -k1,1n -k2,2n -k3,3n next_u.tsv | cut -f3- > ordered.tsv || return 1
  skip_flagged_holds ordered.tsv
  mapfile -t ready < ordered.tsv || return 1
  if [[ -s dupes.txt ]]; then
    xargs -r touch < dupes.txt || return 1
    DROPPED=$((DROPPED + $(wc -l < dupes.txt)))
  fi
  QL=("${ready[@]}"); QI=0
  xargs -r rm -f < spool.list || echo "queue: some incoming files will be retried" >&2
}

# Match the identity written by batch_verdicts.sh, including rechecks.
canonical_batch_identity() {
  local id=$1 sha=$2 url=$3 title=$4 pr run
  [[ -n ${REPO:-} && $sha =~ ^[0-9a-f]{40}$ && $title =~ ^batch\ #([1-9][0-9]*)$ ]] || return 1
  pr=${BASH_REMATCH[1]}
  [[ $id == "b$pr-${sha:0:12}" || $id =~ ^b$pr-${sha:0:12}-r[1-9][0-9]*$ ]] || return 1
  run=${url#"https://github.com/$REPO/actions/runs/"}; run=${run%%#*}
  [[ $run =~ ^[1-9][0-9]*$ && $url == "https://github.com/$REPO/actions/runs/$run#pr-$pr-${sha:0:12}" ]]
}

# Runs of a PR head held for a flagged statement, with nothing changed on main since that hold (flaghold_skip_set,
# tools/flagged_hold.sh), leave the queue without a slot and without a done/ marker: the scans queue them again, as
# after a hold, and they are decided once a review file, a proof of the id or the head changes, or the hold is 6 h old.
# Only an ordinary check-proof row or a batch row of that exact PR and head is skipped; a remerge or redo row is not.
# Any failure here keeps every row (the rows then get their hold in a slot, as before).
skip_flagged_holds() {  # $1 the ordered rows, filtered in place; FLAG_SKIPPED is the number dropped
  local dir entry
  FLAG_SKIPPED=0
  declare -F flaghold_skip_set >/dev/null || return 0
  flaghold_skip_set "$ROOT" "${NOW:-$(date -u +%s)}" > flagskip.txt 2>/dev/null && [[ -s flagskip.txt ]] || return 0
  # A saved review or writer turn still needs its worker to retire it.
  for dir in "${ORDER_ROWS:-$ROOT/review-rows}" "$ROOT/writer-turns"; do
    [[ -e $dir ]] || continue
    [[ -d $dir && -r $dir && -x $dir ]] || return 0
    for entry in "$dir"/[!.]*; do
      [[ ! -f $entry ]] || printf '%s\n' "${entry##*/}" || return 0
    done
  done > flagskip.claimed || return 0
  awk -F'\t' -v S=flagskip.txt -v A=flagskip.claimed -v C=flagskip.count '
    BEGIN { while ((getline k < S) > 0) skip[k] = 1; close(S)
            while ((read_claim = (getline k < A)) > 0) claimed[k] = 1; close(A)
            if (read_claim < 0) exit 1 }
    { id = $1; sha = $2; title = $7; mode = $8; n = ""
      if (mode == "" && id ~ /^[0-9]+$/ && title ~ /^check-proof #[1-9][0-9]*$/) n = substr(title, 14)
      else if (mode == "batch" && title ~ /^batch #[1-9][0-9]*$/) {
        n = substr(title, 8); p = "b" n "-" substr(sha, 1, 12)
        if (id != p && !(index(id, p "-r") == 1 && substr(id, length(p) + 3) ~ /^[1-9][0-9]*$/)) n = ""
      }
      if (n != "" && length(sha) == 40 && sha ~ /^[0-9a-f]+$/ &&
          ((n "." sha) in skip) && !((id "." $3) in claimed)) { c++; next }
      print }
    END { print c + 0 > C }' "$1" > "$1.flag" && read -r FLAG_SKIPPED < flagskip.count &&
    [[ $FLAG_SKIPPED =~ ^[0-9]+$ ]] && mv -f -- "$1.flag" "$1" || { FLAG_SKIPPED=0; rm -f -- "$1.flag"; }
  return 0
}

# Maintainers may defer a specific, diagnosed batch rejection while an
# independent check reviews the same revision. Keep the entire original row.
declare -A HELD_BATCH_ROWS=()
load_held_batch_rows() {
  local file="$ROOT/base/.github/merger-held-batch.tsv" row id sha attempt url updated conclusion title mode extra
  HELD_BATCH_ROWS=()
  [[ -r $file ]] || return 0
  while IFS= read -r row || [[ -n $row ]]; do
    IFS=$'\t' read -r id sha attempt url updated conclusion title mode extra <<< "$row"
    [[ $attempt == 3 && $mode == batch && $conclusion == failure && -z $extra ]] || continue
    canonical_batch_identity "$id" "$sha" "$url" "$title" || continue
    HELD_BATCH_ROWS[$id]=$row
  done < "$file"
}

# Coalescing green reviews needs only exact revision identities. It can run
# at the baseline slot count without changing the writer's filing-order policy.
review_coalescing_mode() {
  local control="$ROOT/base/.github/merger-coalesce-reviews" mode expiry extra
  COALESCE_REVIEWS=0
  [[ -r $control ]] && read -r mode expiry extra < "$control" || return 0
  if [[ $mode == use && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ ]] && (( NOW < expiry )); then
    COALESCE_REVIEWS=1
  fi
}

# Hints avoid repeated dispatch. A worker independently reads the exact store
# state before reviewing a legacy row whose title cannot identify its PR.
declare -A DURABLE_WRITER_HEADS=() DURABLE_WRITER_RUNS=()
load_durable_writer_hints() {
  DURABLE_WRITER_HEADS=(); DURABLE_WRITER_RUNS=()
  local head run
  while IFS=$'\t' read -r head run; do
    if [[ $head =~ ^[1-9][0-9]{0,8}\.[0-9a-f]{40}$ && $run =~ ^[A-Za-z0-9][A-Za-z0-9_.-]*\.[1-9][0-9]*$ ]]; then
      DURABLE_WRITER_HEADS[$head]=1
      DURABLE_WRITER_RUNS[$run]=${head#*.}
    fi
  done < "$ROOT/writer-pending.tsv"
  return 0
}

# Whether the dispatcher would select the row QL[$1] now (the eligibility filter of pick_merger_row); sets PICKED_HEAD
# and PICKED_SETTLED for it. Rows the durable writer owns, held batch rows not yet delivered and green heads already
# under review (SLOT_HEADS) are not selected.
merger_row_eligible() {  # $1 the row's position in QL
  local id sha attempt url updated conclusion title mode number active
  IFS=$'\t' read -r id sha attempt url updated conclusion title mode <<< "${QL[$1]}"
  PICKED_HEAD=""; PICKED_SETTLED=0
  if (( ${#DURABLE_WRITER_HEADS[@]} )) && [[ $sha =~ ^[0-9a-f]{40}$ && $id =~ ^[A-Za-z0-9][A-Za-z0-9_.-]*$ &&
       $attempt =~ ^[1-9][0-9]*$ ]]; then
    [[ ${DURABLE_WRITER_RUNS[$id.$attempt]:-} != "$sha" ]] || return 1
    if [[ -z $mode && $id =~ ^[0-9]+$ && $title =~ ^check-proof\ \#([1-9][0-9]{0,8})$ ]]; then
      number=${BASH_REMATCH[1]}
      [[ -z ${DURABLE_WRITER_HEADS[$number.$sha]:-} ]] || return 1
    elif [[ $mode == batch && $title =~ ^batch\ \#([1-9][0-9]{0,8})$ ]]; then
      number=${BASH_REMATCH[1]}
      if [[ $id == "b$number-${sha:0:12}" || $id =~ ^b$number-${sha:0:12}-r[1-9][0-9]*$ ]]; then
        [[ -z ${DURABLE_WRITER_HEADS[$number.$sha]:-} ]] || return 1
      fi
    fi
  fi
  if [[ $mode == batch && $conclusion == failure && -n $id && ${HELD_BATCH_ROWS[$id]:-} == "${QL[$1]}" ]]; then
    number=${title#batch #}
    [[ -f "$ROOT/done/pr.$number.$sha" ]] || return 1
    PICKED_SETTLED=1
  fi
  if [[ ( ${OMA_ORDER_MODE:-use} == use || ${COALESCE_REVIEWS:-0} == 1 ) &&
        $conclusion == success && $sha =~ ^[a-f0-9]{40}$ ]]; then
    if [[ -z $mode && $id =~ ^[0-9]+$ && $title =~ ^check-proof\ \#([0-9]+)$ ]]; then
      PICKED_HEAD="${BASH_REMATCH[1]}.$sha"
    elif [[ $mode == batch && $title =~ ^batch\ \#([0-9]+)$ ]]; then
      number=${BASH_REMATCH[1]}
      if [[ $id == "b$number-${sha:0:12}" || $id =~ ^b$number-${sha:0:12}-r[0-9]+$ ]]; then
        PICKED_HEAD="$number.$sha"
      fi
    fi
  fi
  if [[ -n $PICKED_HEAD ]]; then
    for active in "${SLOT_HEADS[@]}"; do
      [[ $active == "$PICKED_HEAD" ]] && return 1
    done
  fi
  return 0
}

# Select one queue row without dispatching a second green check for a busy PR revision.
# QL[QI:] stays checkpointable. Only the selected row advances past the cursor.
pick_merger_row() {
  local pos index row
  local limit=$(( QI + 2 * SLOTS + 1 + ${#HELD_BATCH_ROWS[@]} + ${#DURABLE_WRITER_HEADS[@]} ))
  for ((pos=QI; pos<${#QL[@]} && pos<limit; pos++)); do
    merger_row_eligible "$pos" || continue
    # Move the selected item to the cursor. Deferred items retain their order,
    # their run IDs and their original completion markers (if any).
    row=${QL[pos]}
    for ((index=pos; index>QI; index--)); do QL[index]=${QL[index-1]}; done
    QL[QI]=$row
    return 0
  done
  return 1
}

# The next $1 rows the dispatcher would start a review for (merger_loop.sh's admission loop, one per free slot), printed
# one per line, without changing the queue or SLOT_HEADS: on copies of QL and QI it picks as that loop does
# (pick_merger_row, under the same condition), so rows the filter holds back are not counted; a picked green head is
# busy for the rows after it, and only heads of reviews still running count (a finished slot's head is cleared before
# that slot picks). Rows already done/, malformed rows and settled rows retired without a worker take no slot.
merger_next_rows() {  # $1 how many
  local want=$1 n=0 i row id att PICKED_HEAD PICKED_SETTLED gated=0
  local -A live=()
  if declare -p SLOT_HEADS >/dev/null 2>&1; then
    for i in "${!SLOT_HEADS[@]}"; do
      [[ -n ${SPID[$i]:-} ]] && kill -0 "${SPID[$i]}" 2>/dev/null && live[$i]=${SLOT_HEADS[$i]}
    done
  fi
  local -a QL=("${QL[@]}")
  local QI=${QI:-0}
  local -A SLOT_HEADS=()
  for i in "${!live[@]}"; do SLOT_HEADS[$i]=${live[$i]}; done
  [[ ${OMA_ORDER_MODE:-} == use ]] ||
    (( ${COALESCE_REVIEWS:-0} || ${#HELD_BATCH_ROWS[@]} || ${#DURABLE_WRITER_HEADS[@]} )) && gated=1
  while (( n < want && QI < ${#QL[@]} )); do
    PICKED_HEAD=""; PICKED_SETTLED=0
    if (( gated )); then pick_merger_row || break; fi
    row=${QL[$QI]}; QI=$(( QI + 1 ))
    IFS=$'\t' read -r id _ att _ <<< "$row"
    [[ ! -e $ROOT/done/$id.$att && "$id.$att" =~ ^[A-Za-z0-9][A-Za-z0-9_.-]*$ ]] || continue
    if (( PICKED_SETTLED )) && [[ ! -e "${ORDER_ROWS:-$ROOT/review-rows}/$id.$att" &&
                                  ! -e "$ROOT/writer-turns/$id.$att" ]]; then continue; fi
    n=$(( n + 1 ))
    [[ -z $PICKED_HEAD ]] || SLOT_HEADS[next$n]=$PICKED_HEAD
    printf '%s\n' "$row"
  done
}

# A partial result is discarded by the caller. The usual sort, deduplication
# and completion markers stay with the dispatcher on both paths.
rank_ordinary_review_rows() {
  local control="$ROOT/base/.github/merger-queue-rank" mode expiry extra
  [[ -r $control && ! -s pending.txt ]] || return 1
  read -r mode expiry extra < "$control" || return 1
  [[ $mode == use && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ ]] && (( NOW < expiry )) || return 1
  python3 -I "$ROOT/base/tools/merger_rank.py" > next.tsv && [[ ! -s pending.txt ]]
}

rank_merger_queue() {
  rank_ordinary_review_rows && return 0
  local ID SHA ATT URL UPD CONC TITLE MODE N P PRIO=" "
  # tools/merger_priority.txt: PRs served in the P=0 lane (still by PR number); only ids no other queued PR touches
  [ -s "$ROOT/base/tools/merger_priority.txt" ] && PRIO=" $(sed 's/#.*//; s/[^0-9]/ /g' "$ROOT/base/tools/merger_priority.txt" | tr -s ' \n' '  ') "
  : > next.tsv || return 1
  while IFS=$'\t' read -r ID SHA ATT URL UPD CONC TITLE MODE; do
    [ -n "$ID" ] || continue
    [ -n "$CONC" ] || { echo "$ID" >> watch.txt; continue; }   # not finished yet
    [ "$CONC" = skipped ] && continue   # check-proof switched off (vars.OMA_CHECK_PROOF): the batch checker answers
    # a fork's first run waiting for approval never runs (no artifact, no verdict): the batch checker answers it
    [ "$CONC" = action_required ] && { touch "done/$ID.$ATT"; continue; }
    [ -e "done/$ID.$ATT" ] && continue
    [ -s pending.txt ] && grep -qx "$SHA" pending.txt 2>/dev/null && { touch "done/$ID.$ATT"; continue; }   # an old verdict job reports it
    N=999999; [[ "$TITLE" =~ ([0-9]+)$ ]] && N=${BASH_REMATCH[1]}
    # rejections and faults first: they merge nothing, so the filing order does not apply to them, and their authors
    # should hear at once; accepted runs stay oldest pull request first
    P=1; [ "$CONC" = success ] || [ -n "${MODE:-}" ] || P=0
    [[ $PRIO == *" $N "* ]] && P=0
    # Temporary priority for an exact, successful check only. Expires 18 Dec 2026 UTC.
    # A new revision, run, attempt or route stays in the ordinary queue.
    if [[ $CONC == success && -z ${MODE:-} && $TITLE == "check-proof #$N" &&
          $URL == "https://github.com/lefttosolve2/open-math-agents/actions/runs/$ID" &&
          ${NOW:-} =~ ^[1-9][0-9]{9}$ && $NOW < 1797552000 ]]; then
      case "$N:$SHA:$ID:$ATT" in
        302915:5f71feb8ba61c16068cb14f8c6256218a8633715:49819640457:1) P=0 ;;
        302922:4d46dfccf234bb06f69af793e303416244ccecda:49819857790:1) P=0 ;;
        303023:c1a16285fa340fd36479c70856d8f8cf6a37707f:49834996849:1) P=0 ;;
        303063:960cc9e0718aa237b81c3c369632f60d68f4c75a:49839989244:1) P=0 ;;
        303089:95ae51a4659d6d627873163808789790b054dfeb:49841188179:1) P=0 ;;
        303091:0244973713a7bb8379bd9f059e3c2c16f7a234c9:49840945737:1) P=0 ;;
        303156:51aba19ebbd4445c5a2ba9f2c9eae7fbf0acdaa5:49847713214:1) P=0 ;;
        303167:a5e6e6dd3037deaa62d93e214f58187123699d34:49849358869:1) P=0 ;;
        303172:2dc8f920f7a5befd07f6104894a3dbb249010999:49849696331:1) P=0 ;;
        303192:8899964deaaee06da254954edcbfee12bf26241d:49853339691:1) P=0 ;;
        303039:6bbf88d65579e391036d2eba1c706c88a0d25924:49836504117:1) P=0 ;;
        303109:e4a60917376680f7f185a11d614aaf3a375c2086:49843268465:1) P=0 ;;
        303131:4af1ef7db9476d8c546149109f831c8c3d9d40a2:49843950100:1) P=0 ;;
        303152:d5ecf3a16059cffe4f9d460129bf31e8744fdcc1:49847595605:1) P=0 ;;
        303174:e6b4a61d3f9aa1d8d486d530e579b0dec0850cdc:49850366958:1) P=0 ;;
        303177:3b5d21954e4d7f234423fed96d9dc80397928848:49850542310:1) P=0 ;;
        303181:e39f0db2d7a504992adc20457ae530846c6fd330:49853484437:1) P=0 ;;
      esac
    fi
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$P" "$N" "$ID" "$SHA" "$ATT" "$URL" "$UPD" "$CONC" "$TITLE" "${MODE:-}" >> next.tsv || return 1
  done < all.tsv
}

# A maintainer can pause a whole PR in tools/merger_hold.txt. Index the ordinary
# one-number-per-line entries once per refresh. Unusual lines stay with verdict().
declare -A MANUALLY_HELD_PRS=()
MANUAL_HOLD_POLICY=""
load_manual_pr_holds() {
  local file="$ROOT/base/tools/merger_hold.txt" line
  MANUALLY_HELD_PRS=(); MANUAL_HOLD_POLICY=""
  [[ -s $file && -r $file ]] && MANUAL_HOLD_POLICY=$(< "$file") || return 0
  while IFS= read -r line; do
    line=${line%%#*}
    [[ $line =~ ^[[:space:]]*([1-9][0-9]{0,8})[[:space:]]*$ ]] || continue
    MANUALLY_HELD_PRS[${BASH_REMATCH[1]}]=1
  done <<< "$MANUAL_HOLD_POLICY"
}

defer_manually_held_batch() {
  local id=$1 sha=$2 attempt=$3 url=$4 title=$5 mode=$6 slot=$7 pr
  [[ $mode == batch && $attempt == 3 && $title =~ ^batch\ #([1-9][0-9]{0,8})$ ]] || return 1
  pr=${BASH_REMATCH[1]}
  [[ -n ${MANUALLY_HELD_PRS[$pr]:-} ]] && canonical_batch_identity "$id" "$sha" "$url" "$title" || return 1
  [[ ! -e "$ROOT/done/pr.$pr.$sha" && ! -e "$ORDER_ROWS/$id.$attempt" &&
     ! -e "$ROOT/writer-turns/$id.$attempt" && -s "$ROOT/batch/$id/verdict.json" &&
     -f "$ROOT/batch/$id/pr.txt" && $(< "$ROOT/batch/$id/pr.txt") == "$pr" ]] || return 1
  # The worker consults its own checkout. If either checkout changed since the
  # index was loaded, let the worker apply its policy and normal recovery rules.
  local shared="$ROOT/base/tools/merger_hold.txt" worker="$ROOT/base_$slot/tools/merger_hold.txt"
  [[ -r $shared && -r $worker && $(< "$shared") == "$MANUAL_HOLD_POLICY" &&
     $(< "$worker") == "$MANUAL_HOLD_POLICY" ]] || return 1
  TZ=UTC printf '%(%H:%M:%S)T #%s run %s.%s: held (tools/merger_hold.txt), review slot left available\n' \
    "$NOW" "$pr" "$id" "$attempt" >> "$ROOT/vlog.txt"
}
