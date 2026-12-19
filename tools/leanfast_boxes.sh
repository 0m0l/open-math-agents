# shellcheck shell=bash disable=SC2154  # (sourced by tools/site_batch.sh: its log, LF, SPLIT)
# More than one checking server (boxes: hz1, hz2, ... of one class, each with the same snapshot and lts_check_commit,
# its own receipt key, and the same client keys as hz1: LEANFAST_KEY_ID / LEANFAST_SECRET, the rented runner's
# LEANFAST_SITELANE_*, with the same read grant). The repository variable LEANFAST_URLS lists their base URLs (commas
# or spaces between, in a fixed order); LEANFAST_URL stays set (to the first box, hz1) as the switch the workflows'
# early checks read. Unset or empty: this file is not even read, and LEANFAST_URL alone is used, as before.
# One claim goes to one box: tools/site_batch.sh sets LEANFAST_URL to it before anything asks the server, and every
# call of that claim (capacity, POST, events, status, renew, cancel: tools/leanfast.py) reads it from there.
#   lf_box_pick     (a claim, a lane's or a shard's; the split's claim job): box (slot mod N), slot = the trailing
#                   number of LEANFAST_SLOT, else of SHARD (site-1: 1; a loop shard 3: 3; none: 0), so lane site-k
#                   always starts on box k mod N. With two boxes or more it asks that box's GET /v1/capacity first
#                   (LEANFAST_PROBE_SECONDS, 20); a 429: busy, not down, its Retry-After waited out (LEANFAST_429_WAIT,
#                   60 s at most) and that box kept; no answer, 5xx or an auth refusal (anything but 2xx or 429): the next
#                   box, in list order, for this claim only (the next claim asks its own box again). Every box down:
#                   the slot's own (the claim then goes on as with one server down). The box chosen is LF_BOX_ID (the
#                   first 16 hex of the sha256 of its URL): the split's claim job writes it to claim.json (lfBox).
#   lf_box_claimed  (the split's work and land jobs, claim.json with lfBox): the box the claim job chose, found among
#                   this job's LEANFAST_URLS and LEANFAST_URL by its id; never another: not found (e.g. rented-lane's
#                   copy of rented-lane.yml without LEANFAST_URLS), LEANFAST_URL is emptied, so nothing is sent (work:
#                   exit 9, the run fails) and nothing is looked up (land: every file back, keeping its place).

# lf_boxes: LEANFAST_URLS (commas, spaces or newlines between, CRLF too), one URL a line (no trailing /), each once, in order; an
# empty entry is skipped, one that is not an http(s) URL left out (logged, to stderr). Also tools/batch_check.sh's
lf_boxes() {
  local -a a; local u seen=" "
  IFS=$', \t\r\n' read -r -d '' -a a <<< "${LEANFAST_URLS:-}" || true   # (-d '': every line, not the first only; \r: CRLF lines)
  for u in "${a[@]}"; do
    u=${u%/}; [[ -n $u ]] || continue
    [[ $u =~ ^https?://[A-Za-z0-9.:_-]+(/[A-Za-z0-9._~/-]*)?$ ]] || { log "LEANFAST_URLS: an entry that is not an http(s) URL is left out" >&2; continue; }
    [[ $seen == *" $u "* ]] && continue
    seen+="$u "; printf '%s\n' "$u"
  done
}
lf_box_id() { printf '%s' "${1%/}" | sha256sum | cut -c1-16; }
lf_slot() {
  local s=${LEANFAST_SLOT:-${SHARD:-}}
  if [[ $s =~ ([0-9]{1,6})$ ]]; then echo $(( 10#${BASH_REMATCH[1]} )); else echo 0; fi
}
# lf_box_up <url>: 0 when that box answers GET /v1/capacity with 2xx or 429 (a 429 is a box that is up and busy, never
# one to leave: its Retry-After is waited out, at most LEANFAST_429_WAIT (60) s, 5 s when it names none, and the
# box asked once more so the claim's own capacity call comes after the wait; that box is kept whatever it answers then)
lf_box_up() {
  local out st ra w=${LEANFAST_PROBE_SECONDS:-20} cap=${LEANFAST_429_WAIT:-60}
  [[ $w =~ ^[0-9]{1,3}$ ]] && (( 10#$w >= 1 )) || w=20
  [[ $cap =~ ^[0-9]{1,4}$ ]] || cap=60
  out=$(LEANFAST_URL=$1 timeout -k 2 "$(( 10#$w ))" "${LF[@]}" capacity 2> /dev/null) || out=""
  st=$(jq -r '.status // 0' <<< "$out" 2> /dev/null) || st=0
  [[ $st =~ ^[0-9]{1,3}$ ]] || st=0
  LF_PROBE_STATUS=$st
  if (( st == 429 )); then
    ra=$(jq -r '.retry_after // empty' <<< "$out" 2> /dev/null) || ra=""
    [[ $ra =~ ^[0-9]{1,6}$ ]] || ra=5
    (( 10#$ra <= 10#$cap )) || ra=$(( 10#$cap ))
    log "checking server: HTTP 429 to its capacity (busy, not down): its Retry-After waited out (${ra}s), the same box kept"
    sleep "$(( 10#$ra ))"
    LEANFAST_URL=$1 timeout -k 2 "$(( 10#$w ))" "${LF[@]}" capacity > /dev/null 2>&1 || true
    return 0
  fi
  (( st >= 200 && st < 300 ))
}
# lf_cap_429 (the claim's own capacity call, more than one box: its answer on stdin): a 429 is the box busy, not down:
# its Retry-After waited out (as lf_box_up) and the same box asked once more; that answer printed, else the one read
lf_cap_429() {
  local out ra cap=${LEANFAST_429_WAIT:-60}
  out=$(cat)
  if [[ $(jq -r '.status // 0' <<< "$out" 2> /dev/null) == 429 ]]; then
    [[ $cap =~ ^[0-9]{1,4}$ ]] || cap=60
    ra=$(jq -r '.retry_after // empty' <<< "$out" 2> /dev/null) || ra=""
    [[ $ra =~ ^[0-9]{1,6}$ ]] || ra=5
    (( 10#$ra <= 10#$cap )) || ra=$(( 10#$cap ))
    log "checking server: HTTP 429 to the claim's capacity (busy, not down): its Retry-After waited out (${ra}s), the same box asked again"
    sleep "$(( 10#$ra ))"
    out=$(r_lf 35 capacity 2> /dev/null) || true
  fi
  printf '%s\n' "$out"
}
lf_box_pick() {
  local -a boxes; local n s k i b
  mapfile -t boxes < <(lf_boxes)
  n=${#boxes[@]}; LF_BOX_ID=""
  (( n )) || { log "LEANFAST_URLS: no usable URL in it: LEANFAST_URL alone, as before"; return 0; }
  s=$(lf_slot); k=$(( s % n ))
  # (asked only when the claim would use the server: with one box, or the server off, nobody is asked here)
  if (( n > 1 )) && [[ ${SITE_REMOTE_WAVES:-0} == 1 && -n ${LEANFAST_KEY_ID:-} && -n ${LEANFAST_SECRET:-} && ${SITE_SECOND_TRY:-1} != 0 ]]; then
    for (( i = 0; i < n; i++ )); do
      b=$(( (s + i) % n ))
      if lf_box_up "${boxes[b]}"; then
        (( b == k )) || log "checking server: box $(( k + 1 )) of $n did not answer usably: box $(( b + 1 )) for this claim"
        k=$b; break
      fi
      case $LF_PROBE_STATUS in
        401|403|404)   # (loud, and an annotation on the run; the box by its number, never its URL)
          log "leanfast box $(( b + 1 )) of $n: HTTP $LF_PROBE_STATUS to its capacity: key missing on this box? (this claim goes to the next box)"
          echo "::warning title=leanfast box $(( b + 1 ))::HTTP $LF_PROBE_STATUS to its capacity: key missing on this box?" >&2 ;;
        *) log "checking server: box $(( b + 1 )) of $n: HTTP $LF_PROBE_STATUS to its capacity" ;;
      esac
      (( i < n - 1 )) || log "checking server: no box answered: box $(( k + 1 )) (this lane's own) kept"
    done
  fi
  export LEANFAST_URL=${boxes[k]}
  LF_BOX_ID=$(lf_box_id "${boxes[k]}")
  log "checking server: box $(( k + 1 )) of $n (LEANFAST_URLS, slot $s, id $LF_BOX_ID)"
}
lf_box_claimed() {  # $1 claim.json's lfBox
  local -a boxes; local b
  mapfile -t boxes < <(lf_boxes; [[ -z ${LEANFAST_URL:-} ]] || printf '%s\n' "${LEANFAST_URL%/}")
  for b in "${boxes[@]}"; do
    if [[ $(lf_box_id "$b") == "$1" ]]; then export LEANFAST_URL=$b; log "checking server: the claim job's box (id $1)"; return 0; fi
  done
  export LEANFAST_URL=""
  log "checking server: the claim job's box (id $1) is not one of this job's (LEANFAST_URLS, LEANFAST_URL): the checking server is not used"
}
