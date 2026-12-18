#!/usr/bin/env bash
# Bulk mirror of the files the checking server (hz1) accepted with a signed receipt (credit at hz1 acceptance): the site
# credits such a file at acceptance and keeps it in its queue as state 'accepted', mirror_state 'pending'; this job puts
# up to ACCEPT_MIRROR_MAX (2000) of them on main in ONE commit, instead of one push per claim, and tells the site which
# receipts are on main ('mirrored'). Mirroring NEVER changes credit or points, and never rewrites the receipt chain: it
# only copies bytes the site already decided on, and reports where they are.
#
# OFF unless SITE_ACCEPT_MIRROR=1 (the repository variable; anything else: exit 0 before any call, to the site or GitHub).
#
# The queue (app/api/queue, the batch job's OIDC token from batch-pr.yml on main, as tools/site_batch.sh):
#   mirror_pending {limit, after?} -> {ok, more, files: [{seq, path, sha256, gitBlob, content, acceptedAt, envCommit,
#           receipt: {record, sig, key_id}}]}: accepted receipts with mirror_state 'pending', seq ascending, seq > after,
#           at most limit (the site caps it at 2000, and at its byte cap); read only. (git_blob is taken as a synonym of
#           gitBlob.)
#   mirrored {seqs (1-2000), mirror_sha, already?, lagSeconds?} -> {ok, updated}: those receipts' bytes are on main in
#           mirror_sha (already: they were there before this job, at main's tip mirror_sha); the site sets mirror_state
#           'done'. Idempotent; never credit.
# (docs/accept-mirror.md)
#
# Per round: the pending rows read (pages of ACCEPT_MIRROR_PAGE, 200, up to ACCEPT_MIRROR_MAX); each file checked
# against its receipt (the record's seq, path, verdict "accepted", sha256 and git_blob, and the row's own sha256 and
# gitBlob, all against the bytes served; with ACCEPT_MIRROR_KEYS, also its Ed25519 signature over the record's exact
# bytes): any mismatch is logged and the file is never mirrored (left pending). Then main fetched; a path main already
# has with the same blob: reported mirrored (already) with no commit; a path main has with another blob: a conflict,
# logged, left pending; two pending receipts of one path with different bytes: the lower one only. The rest: ONE
# commit on main as fetched, built without a checkout (a temporary index: read-tree, update-index, write-tree, as
# tools/site_batch.sh with_files), "[site] <n> files (claim m...)" by the job's identity, one "Mirrored: <seq> <path>
# <sha256>" line and one "Land-audit: leanfast <path> <env commit>" line per file (tools/land_audit.py audits them: no
# stock check ran). No "Receipt:" line: nothing that credits from main's history (tools/site_batch.sh site_commits,
# tools/site_split.sh) ever reads a mirror commit as a landing.
# The push keeps the landings' etiquette (tools/batch_lib.sh): the merger's turn (merger_yield_for, merger_push_ok;
# SITE_LAND_YIELD_CAP, 600 s, of waits at most), the push gap (gap_wait_for, BATCH_PUSH_GAP / BATCH_PUSH_STAMP), main
# as fetched as the lease (--force-with-lease). A refused push: main moved (a race) or a server error: main fetched
# again, the commit made again on it, tried again with a growing pause, ACCEPT_MIRROR_TRIES (6) times; a push whose
# answer was lost is found on main (ls-remote, or the next fetch) and counts as pushed. Nothing pushed while
# .github/publisher-lanes on main is "use" (the sole publisher lands everything then), nor while .github/land-audit-stop
# is on main (the checking server's accepts may not land without the stock check), nor past ACCEPT_MIRROR_DEADLINE.
#
# Needs: WS (a blob-less clone of main with history, `origin` = GitHub; its refs move, never a checkout), BC (work dir),
# GH_TOKEN (the push), a GitHub OIDC token (GitHub Actions' id-token, or SITE_OIDC). Optional: OMA_SITE
# (https://lefttosolve.com), ACCEPT_MIRROR_MAX (2000), ACCEPT_MIRROR_PAGE (200), ACCEPT_MIRROR_ROUNDS (1),
# ACCEPT_MIRROR_TRIES (6), ACCEPT_MIRROR_DEADLINE (epoch seconds), ACCEPT_MIRROR_KEYS (JSON {key_id: base64 raw Ed25519
# public key}; test key ids, hz1-test*, only with ACCEPT_MIRROR_ALLOW_TEST_KEYS=1, never in production),
# BATCH_PUSH_GAP, BATCH_PUSH_STAMP, SITE_LAND_YIELD_CAP.
# Kill switch: the site's mirror actions refusing (OMA_ACCEPT_KILL or the D1 kill row: HTTP 409 accept_killed;
# OMA_ACCEPT_CREDIT off: HTTP 409 accept_credit_off; also taken: 403/423 with such an error, and any 404) stop the run at once, nothing pushed; checked again right before every push.
# Mirror lag: accepted_at (the row's acceptedAt) -> on main, logged per report (min, median, max) and sent with it.
# Exit: 0 done (or off, or nothing pending, or stopped by the kill switch); 1 an error; 3 stopped by a switch on main
# (publisher lanes, land audit stop).
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
log() { echo "$(date -u +%H:%M:%S) accept-mirror: $*" >&2; }
die() { log "$1"; exit "${2:-1}"; }
if [[ ${SITE_ACCEPT_MIRROR:-0} != 1 ]]; then log "off (SITE_ACCEPT_MIRROR is not 1): nothing read, nothing pushed"; exit 0; fi
source "$ROOT/tools/batch_lib.sh" || die "cannot load tools/batch_lib.sh"
WS="${WS:?}"; BC="${BC:?}"; mkdir -p "$BC" || exit 1
SITE="${OMA_SITE:-https://lefttosolve.com}"
G=(git -C "$WS")
SUB_RE="^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$"
BOT_NAME="github-actions[bot]"; BOT_EMAIL="41898282+github-actions[bot]@users.noreply.github.com"
num() { local v=${1:-}; [[ $v =~ ^[0-9]{1,7}$ ]] && (( 10#$v >= $3 && 10#$v <= $4 )) && echo $(( 10#$v )) || echo "$2"; }   # value, default, min, max
# (ACCEPT_MIRROR_MAX at most 2000: the site's 'mirrored' takes 1-2000 seqs and caps mirror_pending's limit at 2000)
MAX=$(num "${ACCEPT_MIRROR_MAX:-}" 2000 1 2000); PAGE=$(num "${ACCEPT_MIRROR_PAGE:-}" 200 1 2000)
ROUNDS=$(num "${ACCEPT_MIRROR_ROUNDS:-}" 1 1 1000); TRIES=$(num "${ACCEPT_MIRROR_TRIES:-}" 6 1 50)
deadline=${ACCEPT_MIRROR_DEADLINE:-0}; [[ $deadline =~ ^[0-9]{1,12}$ ]] || deadline=0; deadline=$(( 10#$deadline ))
time_left() { (( deadline == 0 || $(date +%s) + ${1:-0} <= deadline )); }
auth=()
[[ -n ${GH_TOKEN:-} ]] && auth=(-c "http.https://github.com/.extraheader=AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)")

# --- the site (the same token and call as tools/site_batch.sh: a fresh OIDC token per call, the body on stdin) -------
token() {
  if [[ -n ${SITE_OIDC:-} ]]; then printf '%s' "$SITE_OIDC"; return 0; fi
  [[ -n ${ACTIONS_ID_TOKEN_REQUEST_URL:-} ]] || return 1
  curl -sS -m 30 -H "Authorization: bearer $ACTIONS_ID_TOKEN_REQUEST_TOKEN" "$ACTIONS_ID_TOKEN_REQUEST_URL&audience=lefttosolve.com" | jq -er '.value'
}
# The kill switch (the site's OMA_ACCEPT_KILL, or credit at acceptance off: OMA_ACCEPT_CREDIT): the mirror actions refuse
# with one of these errors (HTTP 403, 409 or 423), or HTTP 404 (an older site without the actions: the same); the
# mirror then stops at once, nothing pushed. killed: the site's answer.
KILL_ERRORS='^(accept_killed|accept_kill|accept_off|accept_credit_off|accept_disabled|mirror_disabled|mirror_off)$'
rm -f "$BC/mirror.killed"
killed() { head -c 200 "$BC/mirror.killed" 2>/dev/null | tr -cd '[:alnum:] _.-'; }
queue_api() {  # $1 a JSON object (the action and its fields); prints the answer; fails unless HTTP 200 (3 tries); 4: the
  # kill switch (killed: the site's answer), never tried again
  local t code oidc e ao="$BC/api.$BASHPID.out"
  for t in 1 2 3; do
    code=000
    if oidc=$(token); then
      code=$(OIDC="$oidc" jq -c '. + {oidc: env.OIDC}' <<< "$1" |
        curl -sS -m 60 -o "$ao" -w '%{http_code}' -H 'Content-Type: application/json' --data-binary @- "$SITE/api/queue" 2>/dev/null) || code=000
      [[ $code == 200 ]] && { cat "$ao"; rm -f "$ao"; return 0; }
      if [[ $code =~ ^(403|404|409|423)$ ]]; then
        e=$(jq -r '.error // "" | strings' "$ao" 2>/dev/null) || e=""
        # (in a file too: the callers read the answer in a command substitution, a subshell)
        if [[ $e =~ $KILL_ERRORS || $code == 404 ]]; then printf 'HTTP %s%s\n' "$code" "${e:+ $e}" > "$BC/mirror.killed"; rm -f "$ao"; return 4; fi
      fi
    fi
    log "the site's queue ($(jq -r '.action' <<< "$1")): try $t of 3 failed, HTTP $code$(jq -r '.error // empty | strings | select(test("^[A-Za-z0-9_]{1,40}$")) | ": " + .' "$ao" 2>/dev/null)"
    rm -f "$ao"; (( t == 3 )) || sleep $(( 5 * t ))
  done
  return 1
}

# --- optional: the receipt's signature (lib/hzreceipt.ts verifyReceipt's key rule and its exact-bytes rule) -----------
KEYDIR="$BC/mirror-keys"; rm -rf "$KEYDIR"; HAVE_KEYS=0
if [[ -n ${ACCEPT_MIRROR_KEYS:-} ]]; then
  mkdir -p "$KEYDIR" || exit 1
  while IFS=$'\t' read -r kid kb; do
    [[ $kid =~ ^[A-Za-z0-9_.:-]{1,64}$ ]] || continue
    [[ $(base64 -d <<< "$kb" 2>/dev/null | wc -c) == 32 ]] || { log "key $kid: not 32 bytes of base64, not taken"; continue; }
    if [[ $kid == hz1-test* ]]; then [[ ${ACCEPT_MIRROR_ALLOW_TEST_KEYS:-0} == 1 ]] || { log "key $kid: a test key, not taken"; continue; }
    else [[ $(base64 -d <<< "$kb" | sha256sum | cut -c1-16) == "$kid" ]] || { log "key $kid: its id is not the first 16 hex of its sha256, not taken"; continue; }; fi
    # (the raw key as DER SubjectPublicKeyInfo: the Ed25519 prefix, then the 32 bytes)
    { printf '\x30\x2a\x30\x05\x06\x03\x2b\x65\x70\x03\x21\x00'; base64 -d <<< "$kb"; } |
      openssl pkey -pubin -inform DER -outform PEM -out "$KEYDIR/$kid.pem" 2>/dev/null && HAVE_KEYS=1
  done < <(jq -r 'to_entries[] | select(.value | type == "string") | [.key, .value] | @tsv' <<< "$ACCEPT_MIRROR_KEYS" 2>/dev/null)
  (( HAVE_KEYS )) || die "ACCEPT_MIRROR_KEYS set but no key in it can be used: nothing mirrored"
fi
sig_ok() {  # $1 the receipt (JSON): 0 when its sig verifies over the record's exact bytes under a key taken above
  local kid f="$BC/sig.$BASHPID"
  kid=$(jq -r '.key_id // "" | strings' <<< "$1")
  [[ $kid =~ ^[A-Za-z0-9_.:-]{1,64}$ && -r $KEYDIR/$kid.pem ]] || return 1
  [[ $(jq -r '.record | fromjson | .key_id // ""' <<< "$1" 2>/dev/null) == "$kid" ]] || return 1
  jq -j '.record' <<< "$1" > "$f.msg" && jq -r '.sig' <<< "$1" | base64 -d > "$f.sig" 2>/dev/null || { rm -f "$f".*; return 1; }
  openssl pkeyutl -verify -pubin -inkey "$KEYDIR/$kid.pem" -rawin -in "$f.msg" -sigfile "$f.sig" > /dev/null 2>&1; local rc=$?
  rm -f "$f".*; return $rc
}

# --- main --------------------------------------------------------------------------------------------------------------
fetch_main() {  # main into refs/batch/main; LIVE its commit
  local w=120; time_left 0 || return 1
  merger_t0=$(date +%s)   # (the look's start: tools/batch_lib.sh merger_yield_for)
  timeout -k 5 "$w" "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" 2>/dev/null || return 1
  LIVE=$("${G[@]}" rev-parse -q --verify refs/batch/main) || return 1
}
# switches on main as fetched: 0 the mirror may push, 3 it may not (and why, logged)
switches_ok() {
  local o p=0
  publisher_lanes_on "$LIVE" || p=$?
  if (( p == 0 )); then log ".github/publisher-lanes on main is use (the sole publisher lands): nothing pushed here"; return 3; fi
  if (( p == 2 )); then log ".github/publisher-lanes on main could not be read: nothing pushed"; return 3; fi
  o=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree "$LIVE" -- .github/land-audit-stop 2>/dev/null) || { log "main's tree could not be read: nothing pushed"; return 3; }
  [[ -z $o ]] || { log "the land audit stop (.github/land-audit-stop) is on main: no checking server's accept lands without the stock check"; return 3; }
  return 0
}

# one round: rows read, checked, mirrored; MORE=1 when a full batch was taken (another round may find more)
declare -a SEQ=() PATHS=() BLOB=() SHA=() ENV=() ACC=()
round() {
  local after=0 got=0 ans n k b s lim rc
  SEQ=(); PATHS=(); BLOB=(); SHA=(); ENV=(); ACC=(); MORE=0
  : > "$BC/mirror.rows"
  while (( got < MAX )); do
    lim=$(( MAX - got < PAGE ? MAX - got : PAGE ))
    rc=0; ans=$(queue_api "$(jq -nc --argjson l "$lim" --argjson a "$after" '{action: "mirror_pending", limit: $l} + (if $a > 0 then {after: $a} else {} end)')") || rc=$?
    if (( rc == 4 )); then log "the site refuses the mirror (kill switch: $(killed)): stopped, nothing pushed"; return 4; fi
    if (( rc )); then (( got )) && break; log "the site's mirror_pending failed: nothing mirrored"; return 1; fi
    n=$(jq '.files | if type == "array" then length else 0 end' <<< "$ans" 2>/dev/null) || n=0
    (( n )) || break
    jq -c '.files[]' <<< "$ans" >> "$BC/mirror.rows"
    got=$(( got + n ))
    k=$(jq '[.files[].seq | numbers] | max // 0' <<< "$ans"); [[ $k =~ ^[0-9]+$ ]] && (( k > after )) || break
    after=$k
    jq -e '.more == true' <<< "$ans" > /dev/null 2>&1 || (( n >= lim )) || break
  done
  (( got >= MAX )) && MORE=1
  (( got )) || { log "nothing pending"; return 0; }
  # each row against its receipt, from the bytes served (one jq for every row's fields; the bytes, row by row)
  local skipped=0 n_row=0 why j row cf="$BC/mirror.content" rseq rpath ctype rcs rcp rcv rcsha rcblob renv rsha rblob racc
  declare -A BYPATH=()
  jq -r '. as $row | [(.seq | numbers | floor | tostring) // "", (.path | strings) // "", (.content | type),
          ((.receipt.record | strings | fromjson? | objects) as $r | if $r then [($r.seq // "" | tostring), ($r.path // "" | tostring),
            ($r.verdict // "" | tostring), ($r.sha256 // "" | tostring), ($r.git_blob // "" | tostring),
            (($r.env_commit // "" | strings | select(test("^[0-9a-f]{40}$"))) // ($row.envCommit // "" | strings | select(test("^[0-9a-f]{40}$"))) // "")] else ["-", "", "", "", "", ""] end)[],
          (.sha256 // "" | tostring), (.gitBlob // .git_blob // "" | tostring),
          (((.acceptedAt // .accepted_at) | strings | sub("\\.[0-9]+Z$"; "Z") | fromdateiso8601? | floor | tostring) // "")] | map(gsub("[\t\n]"; " ")) | @tsv' \
    "$BC/mirror.rows" > "$BC/mirror.fields" || { log "the rows could not be read: nothing mirrored"; return 1; }
  # (mirror.rows and mirror.fields line by line together: one row each, jq -c output holds no newline)
  while IFS=$'\t' read -r rseq rpath ctype rcs rcp rcv rcsha rcblob renv rsha rblob racc <&3 && IFS= read -r row <&4; do
    n_row=$(( n_row + 1 ))
    [[ $rseq =~ ^[1-9][0-9]{0,11}$ && $rpath =~ $SUB_RE ]] || { log "a row with no usable seq or path: skipped"; skipped=$(( skipped + 1 )); continue; }
    [[ $rcs != - ]] || { log "receipt $rseq ($rpath): no readable receipt record: skipped, left pending"; skipped=$(( skipped + 1 )); continue; }
    jq -j '.content | strings' <<< "$row" > "$cf" || { log "receipt $rseq: its bytes could not be read: skipped"; skipped=$(( skipped + 1 )); continue; }
    b=$("${G[@]}" hash-object -w -- "$cf") || b=""; s=$(sha256sum < "$cf" | cut -c1-64)
    why=""
    [[ $ctype == string ]] || why+="no content; "
    [[ $rcs == "$rseq" ]] || why+="receipt seq $rcs; "
    [[ $rcp == "$rpath" ]] || why+="receipt path differs; "
    [[ $rcv == accepted ]] || why+="receipt verdict '$rcv'; "
    [[ $rcsha == "$s" ]] || why+="sha256 $s, receipt $rcsha; "
    [[ $rcblob == "$b" ]] || why+="git blob $b, receipt $rcblob; "
    [[ $rsha == "$s" ]] || why+="the row's sha256 differs; "
    [[ $rblob == "$b" ]] || why+="the row's git blob differs; "
    if (( HAVE_KEYS )) && [[ -z $why ]] && ! sig_ok "$(jq -c '.receipt' <<< "$row")"; then why+="signature not verified; "; fi
    if [[ -n $why ]]; then log "receipt $rseq ($rpath): MISMATCH, never mirrored, left pending: ${why%; }"; skipped=$(( skipped + 1 )); continue; fi
    if [[ -n ${BYPATH[$rpath]:-} ]]; then
      j=${BYPATH[$rpath]}
      if [[ ${BLOB[$j]} != "$b" ]]; then log "receipt $rseq ($rpath): another pending receipt (${SEQ[$j]}) of this path has other bytes: left pending"; skipped=$(( skipped + 1 )); continue; fi
    else BYPATH[$rpath]=${#SEQ[@]}; fi
    SEQ+=("$rseq"); PATHS+=("$rpath"); BLOB+=("$b"); SHA+=("$s"); ENV+=("$renv"); ACC+=("$racc")
  done 3< "$BC/mirror.fields" 4< "$BC/mirror.rows"
  rm -f "$cf"
  log "${#SEQ[@]} of $got pending files match their receipts ($skipped skipped)"
  (( ${#SEQ[@]} )) || return 0
  mirror
}

# the files whose indexes are in ADD on main as LIVE: a commit (C), or none when every file is there already
plan_on_live() {
  local i idx onmain
  ADD=(); ALREADY=(); CONFLICT=()
  idx="$BC/mirror.index"; rm -f "$idx"
  GIT_NO_LAZY_FETCH=1 GIT_INDEX_FILE=$idx "${G[@]}" read-tree "$LIVE" || { rm -f "$idx"; return 1; }
  # main's blob at each path, from the index (one pass over it; no blob read)
  # (the paths are SUB_RE's, never quoted by ls-files; a quoted path of main's is not one of them)
  printf '%s\n' "${PATHS[@]}" > "$BC/mirror.want"
  onmain=$(GIT_INDEX_FILE=$idx "${G[@]}" ls-files -s -- proofs statements reductions |
    awk -F'\t' 'FNR == NR { W[$0] = 1; next } ($2 in W) { split($1, m, " "); print $2 "\t" m[2] }' "$BC/mirror.want" -) || { rm -f "$idx"; return 1; }
  declare -A MB=()
  while IFS=$'\t' read -r p b; do [[ -n $p ]] && MB[$p]=$b; done <<< "$onmain"
  for (( i = 0; i < ${#SEQ[@]}; i++ )); do
    if [[ -z ${MB[${PATHS[$i]}]:-} ]]; then ADD+=("$i")
    elif [[ ${MB[${PATHS[$i]}]} == "${BLOB[$i]}" ]]; then ALREADY+=("$i")
    else CONFLICT+=("$i"); fi
  done
  C=""
  if (( ${#ADD[@]} )); then
    for i in "${ADD[@]}"; do printf '100644 %s\t%s\n' "${BLOB[$i]}" "${PATHS[$i]}"; done |
      GIT_INDEX_FILE=$idx "${G[@]}" update-index --add --index-info || { rm -f "$idx"; return 1; }
    local tree; tree=$(GIT_INDEX_FILE=$idx "${G[@]}" write-tree) || { rm -f "$idx"; return 1; }
    # (the message from a file: 2000 files' lines are past the 128 KB a single argument may hold)
    message > "$BC/mirror.msg" || { rm -f "$idx"; return 1; }
    C=$(GIT_AUTHOR_NAME=$BOT_NAME GIT_AUTHOR_EMAIL=$BOT_EMAIL GIT_COMMITTER_NAME=$BOT_NAME GIT_COMMITTER_EMAIL=$BOT_EMAIL \
         "${G[@]}" commit-tree "$tree" -p "$LIVE" -F "$BC/mirror.msg") || { rm -f "$idx"; return 1; }
  fi
  rm -f "$idx"
}
message() {
  local i
  printf '[site] %d files (claim %s)\n\n' "${#ADD[@]}" "$MID"
  printf 'Mirror of files the checking server accepted with a signed receipt (credited by the site at acceptance; this\ncommit changes no credit).\n\n'
  for i in "${ADD[@]}"; do printf 'Mirrored: %s %s %s\n' "${SEQ[$i]}" "${PATHS[$i]}" "${SHA[$i]}"; done
  for i in "${ADD[@]}"; do printf 'Land-audit: leanfast %s%s\n' "${PATHS[$i]}" "${ENV[$i]:+ ${ENV[$i]}}"; done
}
# the mirror lag, accepted_at -> on main (now), of the files whose indexes follow: {min, median, max, n} in seconds (n:
# the files with an accepted_at); {} when none has one
lag_of() {
  local now i; now=$(date +%s)
  for i; do [[ ${ACC[$i]:-} =~ ^[0-9]{1,12}$ ]] && echo $(( now - 10#${ACC[$i]} )); done |
    jq -sc 'sort | if length == 0 then {} else {min: .[0], median: .[(length - 1) / 2 | floor], max: .[-1], n: length} end'
}
report_mirrored() {  # $1 commit, $2 already (true/false), then indexes
  local c=$1 al=$2 seqs lag rc=0; shift 2
  (( $# )) || return 0
  seqs=$(for i; do echo "${SEQ[$i]}"; done | jq -sc '.')
  lag=$(lag_of "$@"); [[ -n $lag ]] || lag='{}'
  if [[ $lag != '{}' ]]; then
    log "mirror lag (accepted_at -> on main), $(jq -r '"\(.n) files: min \(.min)s, median \(.median)s, max \(.max)s"' <<< "$lag")$( [[ $al == true ]] && echo ' (already on main)')"
  else log "mirror lag: no accepted_at in the rows"; fi
  queue_api "$(jq -nc --argjson s "$seqs" --arg c "$c" --argjson a "$al" --argjson l "$lag" '{action: "mirrored", seqs: $s, mirror_sha: $c, lagSeconds: $l} + (if $a then {already: true} else {} end)')" > /dev/null || rc=$?
  if (( rc == 0 )); then
    log "reported mirrored: $# receipts in ${c:0:12}$( [[ $al == true ]] && echo ' (already on main)')"
  elif (( rc == 4 )); then
    log "the site refused the report of $# mirrored receipts (kill switch: $(killed)); their bytes are on main in ${c:0:12}: nothing more is pushed"; REPORT_FAILED=1; KILL_STOP=1
  else
    log "the report of $# mirrored receipts (${c:0:12}) failed: the next run finds them on main and reports them then"; REPORT_FAILED=1
  fi
}

mirror() {
  local try=0 w rc out yield_t0=0 waits=0 kind i
  MID="m$(date -u +%Y%m%d%H%M%S)$RANDOM"
  while :; do
    time_left 0 || { log "the run's deadline: not pushed, left pending"; return 0; }
    fetch_main || { try=$(( try + 1 )); (( try < TRIES )) || { log "main could not be fetched: left pending"; return 1; }; sleep $(( 5 * try )); continue; }
    # a push of this round whose answer was lost, on main after all
    if [[ -n ${PUSHED:-} ]] && "${G[@]}" merge-base --is-ancestor "$PUSHED" "$LIVE" 2>/dev/null; then
      log "the push of ${PUSHED:0:12} is on main (its answer was lost)"; landed "$PUSHED"; return 0
    fi
    plan_on_live || die "cannot build the mirror commit"
    # (a mirror_conflict: the site credited an accept for a path main has with other bytes. Left pending, the others
    # go on: one conflict never stops the fast path. Loud: a warning annotation in the job's summary)
    for i in "${CONFLICT[@]}"; do
      log "receipt ${SEQ[$i]} (${PATHS[$i]}): mirror_conflict, main has other bytes at this path: left pending"
      echo "::warning title=Accept mirror conflict::receipt ${SEQ[$i]} (${PATHS[$i]}): main ${LIVE:0:12} has other bytes at this path; left pending, the other files go on"
    done
    (( ${#CONFLICT[@]} == 0 )) || log "${#CONFLICT[@]} mirror_conflict(s) left pending; ${#ADD[@]} files to add, ${#ALREADY[@]} already on main"
    # (reported once: drop_already takes them out before the next attempt)
    if (( ${#ALREADY[@]} )); then report_mirrored "$LIVE" true "${ALREADY[@]}"; fi
    (( ! KILL_STOP )) || return 4
    [[ -n $C ]] || { log "nothing to commit"; return 0; }
    rc=0; switches_ok || rc=$?; (( rc == 0 )) || return "$rc"
    # the merger's turn, then the push gap (tools/batch_lib.sh), as a [site] landing
    w=$(merger_yield_for "$LIVE")
    if (( w > 0 && waits < 90 )) && { local y=${SITE_LAND_YIELD_CAP:-600}; [[ $y =~ ^[0-9]{1,5}$ ]] || y=600; (( 10#$y == 0 || yield_t0 == 0 || $(date +%s) - yield_t0 < 10#$y )); }; then
      (( yield_t0 )) || yield_t0=$(date +%s); waits=$(( waits + 1 )); (( waits % 6 == 1 )) && log "the merger's turn: waiting for its next opening"
      drop_already; sleep "$w"; continue
    fi
    w=$(gap_wait_for "$LIVE")
    if (( w > 0 && waits < 90 )); then time_left "$w" || { log "the push gap runs past the deadline: left pending"; return 0; }
      log "push gap: in ${w}s"; waits=$(( waits + 1 )); drop_already; sleep "$w"; continue; fi
    merger_push_s=150
    if (( waits < 90 )) && ! merger_push_ok "$LIVE"; then waits=$(( waits + 1 )); log "the merger's opening passed while the commit was built: not pushed"; drop_already; continue; fi
    w=$merger_push_s; (( w >= 10 )) || w=150
    # the kill switch, right before the push (it may have been thrown since the rows were read): refused, nothing pushed;
    # the site not answering: not pushed either (a try spent, tried again)
    rc=0; queue_api '{"action": "mirror_pending", "limit": 1}' > /dev/null || rc=$?
    if (( rc == 4 )); then log "the site refuses the mirror (kill switch: $(killed)): stopped before the push, nothing pushed"; return 4; fi
    if (( rc )); then
      try=$(( try + 1 )); (( try < TRIES )) || { log "the site could not confirm the mirror is not stopped: nothing pushed, left pending"; return 1; }
      log "the site did not answer the check before the push: not pushed, again"; drop_already; sleep $(( 5 * try )); continue
    fi
    [[ $(GIT_NO_LAZY_FETCH=1 "${G[@]}" rev-parse "$C^") == "$LIVE" ]] || die "unexpected parent of the mirror commit"
    out=$(timeout -k 5 "$w" "${G[@]}" "${auth[@]}" push -q origin --force-with-lease="refs/heads/main:$LIVE" "$C:refs/heads/main" 2>&1); rc=$?
    if (( rc == 0 )) || [[ $(timeout 30 "${G[@]}" "${auth[@]}" ls-remote --refs --heads origin refs/heads/main 2>/dev/null | cut -f1) == "$C" ]]; then
      landed "$C"; return 0
    fi
    kind=other; grep -qiE 'fetch first|non-fast-forward|stale info|cannot lock ref|incorrect old value|failed to update ref' <<< "$out" && kind=race
    grep -qiE 'GH006|protected branch|merge queue|must be signed|permission to .* denied|write access|returned error: 40[13]|authentication failed|declined|rule violations|push protection' <<< "$out" &&
      { log "push refused for a reason a retry does not change: $(grep -E 'rejected|error|remote:|fatal' <<< "$out" | head -2 | tr '\n' ' ' | cut -c1-200): left pending"; return 1; }
    [[ $kind == race ]] || PUSHED=$C   # (a server error may hide a push that landed: looked for on main at the next fetch)
    try=$(( try + 1 ))
    log "push $try of $TRIES refused ($kind, ${#ADD[@]} files): $(grep -E 'rejected|error|remote:|fatal' <<< "$out" | head -1 | cut -c1-160)"
    (( try < TRIES )) || { log "no push went through: left pending"; return 1; }
    drop_already
    local unit=5; [[ $kind == race ]] && unit=1
    sleep $(( unit * 2 ** (try - 1) + RANDOM % 3 ))
  done
}
drop_already() {  # the files reported already on main are not planned again (ADD renumbered: a lost push's files)
  local -a s=() p=() b=() h=() e=() a=() t=(); local i; local -A al=() to=()
  for i in "${ALREADY[@]}"; do al[$i]=1; done
  (( ${#al[@]} )) || return 0
  for (( i = 0; i < ${#SEQ[@]}; i++ )); do
    [[ -n ${al[$i]:-} ]] && continue
    to[$i]=${#s[@]}; s+=("${SEQ[$i]}"); p+=("${PATHS[$i]}"); b+=("${BLOB[$i]}"); h+=("${SHA[$i]}"); e+=("${ENV[$i]}"); t+=("${ACC[$i]}")
  done
  for i in "${ADD[@]}"; do [[ -n ${to[$i]:-} ]] && a+=("${to[$i]}"); done
  SEQ=("${s[@]}"); PATHS=("${p[@]}"); BLOB=("${b[@]}"); SHA=("${h[@]}"); ENV=("${e[@]}"); ACC=("${t[@]}"); ADD=("${a[@]}"); ALREADY=()
}
landed() {  # $1 the mirror commit, on main
  [[ -z ${BATCH_PUSH_STAMP:-} ]] || date +%s > "$BATCH_PUSH_STAMP"
  log "mirrored ${#ADD[@]} files in $1"
  report_mirrored "$1" false "${ADD[@]}"
  PUSHED=""
}

REPORT_FAILED=0; PUSHED=""; KILL_STOP=0
for (( r = 1; r <= ROUNDS; r++ )); do
  time_left 60 || { log "the run's deadline"; break; }
  rc=0; round || rc=$?
  if (( rc == 4 || KILL_STOP )); then log "stopped by the site's kill switch ($(killed)): exit 0, nothing more pushed"; exit 0; fi
  (( rc == 0 )) || exit "$rc"
  (( MORE )) || break
done
exit 0
