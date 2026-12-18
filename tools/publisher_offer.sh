# PB3 review slot ending (sourced by tools/verdict_one.sh): under .github/merger-publisher use, an accepted and re-linted
# pull request is offered to the durable store (tools/writer_admission.py offer-lane, migration 035) and the slot ends.
# tools/writer_publish.py (SolePublisher) is then the only writer that lands it on main.
#   acknowledged | conflict: the store holds this head's decision (pending)      -> writer-pending.flag, exit 0
#   merged:                  this exact head already landed through the store    -> exit 0
#   full | closed | retry | DB or evidence error: nothing durable to rely on     -> exit 75 ("retry, not a failure")
# Exit 75 keeps the review row (review-rows/<run>.<attempt>, the slot's OMA_ORDER_ROW) and saves its file turn
# (writer-turns/<run>.<attempt>, OMA_WRITER_TURN: "<pr>\t<path>", the restore_request shape), so the row keeps its
# filing-order claim and a younger review of the same file cannot pass it; the dispatcher re-reviews it.
# Needs: PR HEAD_SHA FPATH MODE OMA_ORDER_ROW, pr.json and writer-lint-base in the slot directory, RELINT (trusted lint).
# The offer names the head's blob from the head commit, or, when the review has no head commit (git reads paused, or
# its head fetch failed), from api-evidence: the (head, path, blob) its API read verified (tools/verdict_one.sh), or
# from C1f's intake-evidence. No head fetch here for api-evidence (only C1f's refused intake evidence fetches it,
# publisher_offer_head): the publisher fetches the heads it lands in one batched fetch per turn.
publisher_offer_turn() {
  [[ -n ${OMA_WRITER_TURN:-} && $PR =~ ^[1-9][0-9]{0,8}$ && -n $FPATH ]] || return 0
  mkdir -p -- "${OMA_WRITER_TURN%/*}" && printf '%s\t%s\n' "$PR" "$FPATH" > "$OMA_WRITER_TURN.tmp" &&
    mv -- "$OMA_WRITER_TURN.tmp" "$OMA_WRITER_TURN"
}
publisher_inspect() {
  python3 -I "$tool" inspect "$PWD" "$OMA_ORDER_ROW" "$PR" "$HEAD_SHA" "$FPATH" "$MODE" \
    "${RELINT:-/tmp/relint.json}" > publisher-inspect.json 2>/dev/null
}
# C1f: the review skipped its head fetch on the intake's evidence (intake-evidence) and inspect could not verify it:
# fetch the head as before and inspect again (from the head's own tree). Without that evidence: nothing to do.
publisher_offer_head() {
  [[ -e intake-evidence ]] || return 1
  rm -f -- intake-evidence
  tick intakehead
  timeout 30 git -C base fetch -q --no-tags --depth 1 origin "refs/pull/$PR/head" 2>/dev/null
}
publisher_offer() {
  local status=error filing="" tool=${PUBLISHER_ADMISSION_TOOL:-base/tools/writer_admission.py}
  declare -F tick >/dev/null || tick() { :; }
  tick publisheroffer
  # The filing time orders same-path decisions across lanes (PR createdAt).
  filing=$(jq -r '.created_at // empty' pr.json 2>/dev/null) || filing=""
  [[ $filing =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]] || filing=""
  # The turn is saved before the offer: an offer whose reply is lost may have committed.
  if [[ -n $filing && -n ${OMA_ORDER_ROW:-} ]] && publisher_offer_turn &&
     { publisher_inspect || { publisher_offer_head && publisher_inspect; }; } &&
     jq -ce '{files: [{path: .path, blob: .blob, mode: .mode}], receipts: [], parents: [.head],
              checked_base: .checked_base, policy_tree: .policy_tree, queue_row: .queue_row}' \
       publisher-inspect.json > publisher-request.json; then
    status=$(python3 -I "$tool" offer-lane pr "$PR" "$HEAD_SHA" "$filing" publisher-request.json 2>/dev/null) || status=error
  fi
  case "$status" in
    acknowledged|conflict)
      touch writer-pending.flag; tick publisherpending
      echo "publisher offer: $status (decision stored, the publisher lands it)"; exit 0 ;;
    merged)
      tick publishermerged; echo "publisher offer: merged (this head already landed)"; exit 0 ;;
    *)
      # A row whose turn could not be saved still keeps its review row: the next review saves the turn again.
      publisher_offer_turn || :
      tick publisherretry
      echo "publisher offer deferred (${status:-error}): review row kept for retry"; exit 75 ;;
  esac
}
