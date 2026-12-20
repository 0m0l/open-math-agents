# The final reservation of a path, publisher's side (sourced, or run as `bash tools/path_reserve.sh reserve ...`;
# trusted code, never pull request content). Julian's P1 (19 Dec 2026 13:36Z), the cross-lane race: a pull request
# passed the accepted-hold check (tools/batch_pr.sh filing order, tools/site_receipt.sh), a site receipt of the same path
# was credited at acceptance after that check, and the pull request still landed: two credit identities for one path.
# The fix is one shared reservation per path on the site (D1 sub_path_reserve, lib/acceptshadow.ts PATH_RESERVE_*):
# the accept takes it in the transaction that credits, and every publisher takes it right before every push that may
# land the path. Whoever is first holds the path; a publisher that does not get it does not push that path (held, never
# rejected for it; nothing is revoked) and an accept that finds a live lease does not credit ('path_reserved').
#
# Switch: .github/path-reserve on main ("on" or "on <unix time>" until then; anything else, or no file, is off; a file
# or commit that cannot be read is unknown: held, never off), read
# by each caller on the main it is about to push onto. Off: the site is never asked and nothing changes (today's
# behaviour). On: fail closed: a push goes ahead only on an answer that reserves every path it lands. It must be on
# before OMA_ACCEPT_CREDIT is "1" (docs/accept-at-hz1.md); with the credit off and no credited row unmirrored the site
# answers every path ok and writes nothing (with OMA_ACCEPT_SHADOW "1" it writes the leases: the shadow's
# 'path_reserved').
#
# POST $OMA_SITE/api/queue {action: "path_reserve", oidc, holder, items: [{path, seq?}], ttl}: the OIDC token of the
# workflow running (batch-pr.yml or backlog.yml on main; SITE_OIDC instead when set). A lease lasts ttl seconds
# (OMA_PATH_RESERVE_TTL, default 1800, 300-3600): the caller pushes only within PATH_RESERVE_MIN_LEFT (300) seconds of
# its end at the latest, and reserves again before every push attempt. A lease the push never used blocks acceptance
# until it has expired and the site's index of main was observed after that, then it is dead: no release call.
#
# path_reserve_on <control file>: 0 when the switch is on (now), 1 off (no file, or not "on"), 2 unknown (the file is
#   there but cannot be read): the caller holds (pushes nothing), as on no answer.
# path_reserve <holder> <lost file> <path>[#<seq>]...: 0 every path reserved; 1 some path held by a receipt credited at
#   acceptance (<lost file>: "<path>\t<by>" per path); 2 no usable answer (no token, no HTTP 200, unparsable, a lease
#   too short): the caller holds every path and tries again later. "#<seq>": the path is that site receipt's own landing
#   (tools/site_batch.sh), never held by that receipt's own acceptance. At most 200 paths a call (more: several calls).
# Tests: OMA_PATH_RESERVE_ANSWER, a file holding the site's answer (JSON, HTTP 200) instead of asking; its request is
#   appended to OMA_PATH_RESERVE_LOG when set.

path_reserve_on() {
  local mode="" until="" extra=""
  # (no file: off; a file that exists but cannot be read: unknown, 2, which every caller holds on (fail closed: the
  # a4ebb677 review, P1 3: an unreadable switch read as off))
  [[ -n ${1:-} && ( -e $1 || -L $1 ) ]] || return 1
  [[ -f $1 && -r $1 ]] || return 2
  if ! read -r mode until extra < "$1" 2>/dev/null; then
    [[ -n $mode ]] || { [[ -s $1 ]] && return 2; return 1; }
  fi
  [[ $mode == on && -z $extra ]] || return 1
  [[ -z $until ]] && return 0
  [[ $until =~ ^[1-9][0-9]{9}$ ]] && (( ${EPOCHSECONDS:-$(date -u +%s)} < until ))
}

# path_reserve_on_commit <repository directory> <commit>: the switch as committed at <commit> (git show), for callers
# that hold main as a commit, not a checkout: 0 on, 1 off (no file at that commit, or not "on"), 2 unknown (the commit
# or the file could not be read): hold.
path_reserve_on_commit() {
  local f rc ls
  ls=$(git -C "$1" ls-tree "$2" -- .github/path-reserve 2>/dev/null) || return 2
  [[ -n $ls ]] || return 1
  f=$(mktemp "${TMPDIR:-/tmp}/path-reserve-switch.XXXXXX") || return 2
  git -C "$1" show "$2:.github/path-reserve" > "$f" 2>/dev/null || { rm -f -- "$f"; return 2; }
  rc=0; path_reserve_on "$f" || rc=$?
  rm -f -- "$f"; return "$rc"
}

path_reserve_token() {
  if [[ -n ${SITE_OIDC:-} ]]; then printf '%s' "$SITE_OIDC"; return 0; fi
  [[ -n ${ACTIONS_ID_TOKEN_REQUEST_URL:-} && -n ${ACTIONS_ID_TOKEN_REQUEST_TOKEN:-} ]] || return 1
  curl -sS -m 20 -H "Authorization: bearer $ACTIONS_ID_TOKEN_REQUEST_TOKEN" "$ACTIONS_ID_TOKEN_REQUEST_URL&audience=lefttosolve.com" | jq -er '.value'
}

path_reserve() {
  local holder=$1 lost=$2; shift 2
  local ttl="${OMA_PATH_RESERVE_TTL:-1800}" site="${OMA_SITE:-https://lefttosolve.com}" items a p s body ans code tries=0 oidc now left
  [[ $ttl =~ ^[0-9]{3,4}$ ]] && (( 10#$ttl >= 300 && 10#$ttl <= 3600 )) || ttl=1800
  : > "$lost" || return 2
  (( $# )) || return 0
  (( $# <= 200 )) || { echo "path reserve: more than 200 paths in one call" >&2; return 2; }
  items=$(for a in "$@"; do
      p=${a%%#*}; s=""; [[ $a == *#* ]] && s=${a##*#}
      if [[ $s =~ ^[1-9][0-9]{0,15}$ ]]; then jq -nc --arg p "$p" --argjson s "$s" '{path: $p, seq: $s}'; else jq -nc --arg p "$p" '{path: $p}'; fi
    done | jq -sc 'unique_by(.path)') || return 2
  body=$(mktemp "${TMPDIR:-/tmp}/path-reserve.XXXXXX") || return 2
  ans=""
  if [[ -n ${OMA_PATH_RESERVE_ANSWER:-} ]]; then
    [[ -z ${OMA_PATH_RESERVE_LOG:-} ]] || jq -nc --arg h "$holder" --argjson i "$items" --argjson t "$ttl" '{holder: $h, items: $i, ttl: $t}' >> "$OMA_PATH_RESERVE_LOG"
    cp -- "$OMA_PATH_RESERVE_ANSWER" "$body" 2>/dev/null && code=200 || code=000
  else
    while (( tries < 3 )); do
      (( tries++ > 0 )) && sleep "${OMA_PATH_RESERVE_RETRY_SLEEP:-3}"
      # (no way to get a token at all, neither SITE_OIDC nor the workflow's token request: asking again cannot help)
      [[ -n ${SITE_OIDC:-} || -n ${ACTIONS_ID_TOKEN_REQUEST_URL:-} ]] || { code="000 (no OIDC token)"; break; }
      oidc=$(path_reserve_token 2>/dev/null) && [[ -n $oidc ]] || { code="000 (no OIDC token)"; continue; }
      # (the token reaches jq in its environment and the body reaches curl on its stdin: never in a command's arguments)
      code=$(OIDC="$oidc" jq -nc --arg h "$holder" --argjson i "$items" --argjson t "$ttl" \
          '{action: "path_reserve", oidc: env.OIDC, holder: $h, items: $i, ttl: $t}' |
        curl -sS -m 30 -o "$body" -w '%{http_code}' -H 'Content-Type: application/json' --data-binary @- "${site%/}/api/queue" 2>/dev/null) || code=000
      [[ $code =~ ^(5[0-9][0-9]|000|408)$ ]] || break
    done
  fi
  if [[ $code != 200 ]]; then rm -f -- "$body"; echo "path reserve: no answer (HTTP $code)" >&2; return 2; fi
  # every path answered, each ok or held; a reservation that reserved something carries a lease long enough to push in
  now=${EPOCHSECONDS:-$(date -u +%s)}
  if ! jq -e --argjson i "$items" '. as $a | type == "object" and .ok == true and (.results | type) == "object"
        and ([$i[].path] | all(. as $p | ($a.results[$p].ok | type) == "boolean"))' "$body" > /dev/null 2>&1; then
    rm -f -- "$body"; echo "path reserve: unparsable answer" >&2; return 2
  fi
  if jq -e '.reserved == true' "$body" > /dev/null 2>&1; then
    left=$(jq -r '.until // empty' "$body") && left=$(date -u -d "$left" +%s 2>/dev/null) || left=0
    if (( left - now < ${PATH_RESERVE_MIN_LEFT:-300} )); then rm -f -- "$body"; echo "path reserve: the lease ends too soon to push" >&2; return 2; fi
  fi
  jq -r --argjson i "$items" '. as $a | $i[] | .path as $p | select($a.results[$p].ok != true) | [$p, ($a.results[$p].by // "unknown")] | @tsv' "$body" > "$lost" ||
    { rm -f -- "$body"; return 2; }
  rm -f -- "$body"
  [[ -s $lost ]] && return 1
  return 0
}

# Run as a command (tools/writer_publish.py): bash tools/path_reserve.sh reserve <holder> <lost file> <path>...
if [[ ${BASH_SOURCE[0]} == "$0" ]]; then
  set -uo pipefail
  case ${1:-} in
    reserve) shift; path_reserve "$@"; exit $? ;;
    on) shift; path_reserve_on "$@"; exit $? ;;
    *) echo "usage: path_reserve.sh reserve <holder> <lost file> <path>[#<seq>]... | on <control file>" >&2; exit 2 ;;
  esac
fi
