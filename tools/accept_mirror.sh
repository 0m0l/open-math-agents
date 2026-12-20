#!/usr/bin/env bash
# Bulk mirror of the files the checking server (hz1) accepted with a signed receipt (credit at hz1 acceptance): the site
# credits such a file at acceptance and keeps it in its queue as state 'accepted', mirror_state 'pending'; this job puts
# up to ACCEPT_MIRROR_MAX (2000) of them on main in ONE commit, instead of one push per claim, and tells the site which
# receipts are on main ('mirrored'). Mirroring NEVER changes credit or points, and never rewrites the receipt chain: it
# only copies bytes the site already decided on, and reports where they are.
#
# OFF unless SITE_ACCEPT_MIRROR=1 (the repository variable; anything else: exit 0 before any call, to the site or GitHub).
# On, it refuses to run (exit 1, before any call) without ACCEPT_MIRROR_KEYS, hz1's pinned production keys: every
# receipt's Ed25519 signature is checked here again; a test key id (hz1-test*, or any id with "test" in it) is never taken.
#
# The queue (app/api/queue, the batch job's OIDC token from batch-pr.yml on main, as tools/site_batch.sh):
#   mirror_pending {limit, after?} -> {ok, more, files: [{seq, path, sha256, gitBlob, content, acceptedAt, envCommit,
#           claim, hzKeyId, hzSeq, receipt: {record, sig, key_id}}]}: accepted receipts with mirror_state 'pending', seq
#           ascending, seq > after,
#           at most limit (the site caps it at 2000, and at its byte cap; a row whose body cannot be served yet ends the
#           page: an empty page with more: true ends this round, the cursor kept); read only. (git_blob is taken as a
#           synonym of gitBlob.)
#   mirrored {seqs (1-2000), mirror_sha, already?, lagSeconds?} -> {ok, updated}: those receipts' bytes are on main in
#           mirror_sha (already: they were there before this job, at main's tip mirror_sha); the site sets mirror_state
#           'done'. Idempotent; never credit. ACCEPT_MIRROR_MAX is capped at 2000: more would land and never be done.
# (docs/accept-mirror.md)
#
# The receipt's seq (fix of 19 Dec 2026, lib/hzreceipt.ts verifyReceipt/sameClaimBatch, docs/accept-at-hz1.md): hz1's
# signed record carries hz1's OWN result counter as seq, never the site's receipt number. A record is this row's when
# its seq is the row's seq (as before), or, with another seq, when it was made for the very claim the site credited the
# row for: its client_batch_id is "<claim>-r<round>-p<part>" (the site lanes) or "<claim>-p<part>" (the accept lane) for
# the row's claim (no "-" in a claim id); its path, sha256 and git_blob are checked against the bytes either way. When
# the site serves the receipt id it bound to the row (hzKeyId, hzSeq: sub_accept hz_key_id, hz_seq, one row per hz1
# receipt), the record's key_id and seq must be exactly that. Anti-replay (the site's receipt_reused): one hz1 receipt
# (key_id, seq) mirrors at most one row of a round; a second row with the same one is left pending and logged.
#
# Per round: the pending rows read after a cursor (pages of ACCEPT_MIRROR_PAGE, 200, up to ACCEPT_MIRROR_MAX rows and
# ACCEPT_MIRROR_MB (64) MB of content; the cursor, $BC/mirror.cursor, moves past every row read, stuck ones too, so
# rows left pending never starve the later ones, saved once the round is done (not when the deadline stopped it before
# its push); back to 0 once the end of the queue is reached, at most once a run). Each file checked
# against its receipt (the record's seq, path, verdict "accepted", sha256 and git_blob, and the row's own sha256 and
# gitBlob, all against the bytes served; its Ed25519 signature over the record's exact bytes; the record's
# snapshot_commit // env_commit // the row's envCommit, 40 hex, for the Land-audit line): any mismatch is logged and the file is never mirrored
# (left pending). Then main fetched; a path main already has with the same blob: reported mirrored (already) with no
# commit; a path main has with another blob: a conflict, logged, left pending and not looked at again in this job
# ($BC/mirror.skip), unless an earlier mirror commit of this very row put its bytes there (its 'mirrored' report lost,
# then a shorter proof replaced them on main: reported mirrored in that earlier commit, mirrored_earlier); when main's bytes there came from a merged pull request, said so (the site's path barrier should
# have refused that accept: claude/shadow-accept-r2, live P1-2); two pending receipts of one path with different bytes:
# the lower one only. The rest: ONE commit on main as fetched, built without a checkout and without reading any blob of
# main's (a temporary index: read-tree, update-index, write-tree --missing-ok, all with GIT_NO_LAZY_FETCH=1, as
# tools/batch_lib.sh), "[site] <n> files (claim m...)" by the job's identity, one "Mirrored: <seq> <path> <sha256>" line
# and one "Land-audit: leanfast <path> <commit>" line per file (tools/land_audit.py audits them: no stock check ran).
# No "Receipt:" line: nothing that credits from main's history (tools/site_batch.sh site_commits, tools/site_split.sh)
# ever reads a mirror commit as a landing.
# The push keeps the landings' etiquette (tools/batch_lib.sh): the merger's turn (merger_yield_for, then merger_push_ok
# checked again AFTER the site's kill-switch check, right before the push, which also sets the push's timeout), every
# wait for the merger (both checks) capped at SITE_LAND_YIELD_CAP (600) s from the first, then pushed as outside any
# turn; the push gap (gap_wait_for, BATCH_PUSH_GAP / BATCH_PUSH_STAMP), main as fetched as the lease
# (--force-with-lease). A refused push: main moved (a race) or a server error: main fetched again, the commit made again
# on it, tried again with a growing pause, ACCEPT_MIRROR_TRIES (6) times; a push whose answer was lost is found on main
# (ls-remote, or the next fetch) and counts as pushed. Nothing pushed while .github/publisher-lanes on main is "use"
# (the sole publisher lands everything then) or cannot be read (its blob fetched once when not in the clone; failing
# that: nothing pushed), nor while .github/land-audit-stop is on main (the checking server's accepts may not land
# without the stock check), nor past ACCEPT_MIRROR_DEADLINE. Those switches are read right after each fetch of main,
# the first one at a round's start: while one is on, no row is read, checked or planned (exit 3).
#
# Needs: WS (a blob-less clone of main, shallow is fine (--depth 500; every fetch of main is --depth=500 too, so a
# merged pull request that forked long ago never brings its whole history), `origin` = GitHub; its refs move, never a
# checkout), BC (work dir, kept across the job's calls), GH_TOKEN (the push), a GitHub OIDC token (GitHub Actions'
# id-token, or SITE_OIDC), ACCEPT_MIRROR_KEYS (JSON {key_id: base64 raw Ed25519 public key}; key_id the first 16 hex of
# the key's sha256). Optional: OMA_SITE (https://lefttosolve.com), ACCEPT_MIRROR_MAX (2000, at most 2000),
# ACCEPT_MIRROR_PAGE (200), ACCEPT_MIRROR_MB (64), ACCEPT_MIRROR_ROUNDS (1), ACCEPT_MIRROR_TRIES (6),
# ACCEPT_MIRROR_DEADLINE (epoch seconds; a round it stops before the push ends the run and keeps the cursor),
# ACCEPT_MIRROR_ORIGIN_S (120: the run's seconds, all conflicts together, for looking up where main's conflicting bytes
# came from), BATCH_PUSH_GAP, BATCH_PUSH_STAMP, SITE_LAND_YIELD_CAP.
# Kill switch: the site's mirror actions refusing (OMA_ACCEPT_KILL or the D1 kill row: HTTP 409 accept_killed;
# OMA_ACCEPT_CREDIT off: HTTP 409 accept_credit_off; also taken: 403/423 with such an error, and any 404) stop the run at
# once, nothing pushed; checked again right before every push.
# Mirror lag: accepted_at (the row's acceptedAt) -> on main, logged per report (min, median, max) and sent with it.
# Exit: 0 done (or off, or nothing pending, or stopped by the kill switch); 1 an error (or no pinned keys); 3 stopped by
# a switch on main (publisher lanes on or unreadable, land audit stop); 6 the mirror switched off mid-run
# (.github/accept-mirror-stop on main, or the variable SITE_ACCEPT_MIRROR read again as not 1); 5 a 'mirrored' report failed (the files are on
# main; the cursor is back at 0, so the next pass finds them there and reports them as already on main).
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
log() { echo "$(date -u +%H:%M:%S) accept-mirror: $*" >&2; }
die() { log "$1"; exit "${2:-1}"; }
if [[ ${SITE_ACCEPT_MIRROR:-0} != 1 ]]; then log "off (SITE_ACCEPT_MIRROR is not 1): nothing read, nothing pushed"; exit 0; fi
if [[ -z ${ACCEPT_MIRROR_KEYS:-} ]]; then
  echo "::error title=Accept mirror::ACCEPT_MIRROR_KEYS (hz1's pinned production keys) is not set: the mirror refuses to run"
  die "ACCEPT_MIRROR_KEYS (hz1's pinned production keys) is not set: refusing to run, nothing read, nothing pushed"
fi
source "$ROOT/tools/batch_lib.sh" || die "cannot load tools/batch_lib.sh"
WS="${WS:?}"; BC="${BC:?}"; mkdir -p "$BC" || exit 1
SITE="${OMA_SITE:-https://lefttosolve.com}"
G=(git -C "$WS")
SUB_RE="^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$"
BOT_NAME="github-actions[bot]"; BOT_EMAIL="41898282+github-actions[bot]@users.noreply.github.com"
num() { local v=${1:-}; [[ $v =~ ^[0-9]{1,7}$ ]] && (( 10#$v >= $3 && 10#$v <= $4 )) && echo $(( 10#$v )) || echo "$2"; }   # value, default, min, max
# (MAX at most 2000: the site's 'mirrored' refuses more seqs than that, so more would land and never be marked done)
MAX=$(num "${ACCEPT_MIRROR_MAX:-}" 2000 1 2000); PAGE=$(num "${ACCEPT_MIRROR_PAGE:-}" 200 1 2000)
BYTES=$(( $(num "${ACCEPT_MIRROR_MB:-}" 64 1 512) * 1048576 ))
ROUNDS=$(num "${ACCEPT_MIRROR_ROUNDS:-}" 1 1 1000); TRIES=$(num "${ACCEPT_MIRROR_TRIES:-}" 6 1 50)
YCAP=$(num "${SITE_LAND_YIELD_CAP:-}" 600 1 3600)
deadline=${ACCEPT_MIRROR_DEADLINE:-0}; [[ $deadline =~ ^[0-9]{1,12}$ ]] || deadline=0; deadline=$(( 10#$deadline ))
time_left() { (( deadline == 0 || $(date +%s) + ${1:-0} <= deadline )); }
auth=()
[[ -n ${GH_TOKEN:-} ]] && auth=(-c "http.https://github.com/.extraheader=AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)")

# --- the pinned keys (lib/hzreceipt.ts verifyReceipt's key rule and its exact-bytes rule): mandatory ------------------
KEYDIR="$BC/mirror-keys"; rm -rf "$KEYDIR"; mkdir -p "$KEYDIR" || exit 1; HAVE_KEYS=0
while IFS=$'\t' read -r kid kb; do
  [[ $kid =~ ^[A-Za-z0-9_.:-]{1,64}$ ]] || { log "a key with an unusable id: not taken"; continue; }
  if [[ ${kid,,} == *test* ]]; then log "key $kid: a test key, never taken"; continue; fi
  [[ $(base64 -d <<< "$kb" 2>/dev/null | wc -c) == 32 ]] || { log "key $kid: not 32 bytes of base64, not taken"; continue; }
  [[ $(base64 -d <<< "$kb" | sha256sum | cut -c1-16) == "$kid" ]] || { log "key $kid: its id is not the first 16 hex of its sha256, not taken"; continue; }
  # (the raw key as DER SubjectPublicKeyInfo: the Ed25519 prefix, then the 32 bytes)
  { printf '\x30\x2a\x30\x05\x06\x03\x2b\x65\x70\x03\x21\x00'; base64 -d <<< "$kb"; } |
    openssl pkey -pubin -inform DER -outform PEM -out "$KEYDIR/$kid.pem" 2>/dev/null && HAVE_KEYS=1
done < <(jq -r 'to_entries[] | select(.value | type == "string") | [.key, .value] | @tsv' <<< "$ACCEPT_MIRROR_KEYS" 2>/dev/null)
if (( ! HAVE_KEYS )); then
  echo "::error title=Accept mirror::no key in ACCEPT_MIRROR_KEYS can be used (production keys only): the mirror refuses to run"
  die "no key in ACCEPT_MIRROR_KEYS can be used: refusing to run, nothing read, nothing pushed"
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

# whether a record's client_batch_id ($2) is one of claim $1's batches: "<claim>-r<round>-p<part>" (the site lanes) or
# "<claim>-p<part>" (the accept lane); lib/hzreceipt.ts sameClaimBatch, the same rule
same_claim_batch() {
  local c=${1:-} b=${2:-}
  [[ $c =~ ^[A-Za-z0-9_]{8,64}$ && $b == "$c-"* ]] || return 1
  [[ ${b:$(( ${#c} + 1 ))} =~ ^(r[0-9]{1,6}-)?p[0-9]{1,6}$ ]]
}

# --- the site (the same token and call as tools/site_batch.sh: a fresh OIDC token per call, the body on stdin) -------
token() {
  if [[ -n ${SITE_OIDC:-} ]]; then printf '%s' "$SITE_OIDC"; return 0; fi
  [[ -n ${ACTIONS_ID_TOKEN_REQUEST_URL:-} ]] || return 1
  curl -sS -m 30 -H "Authorization: bearer $ACTIONS_ID_TOKEN_REQUEST_TOKEN" "$ACTIONS_ID_TOKEN_REQUEST_URL&audience=lefttosolve.com" | jq -er '.value'
}
# The kill switch (the site's OMA_ACCEPT_KILL, or credit at acceptance off: OMA_ACCEPT_CREDIT): the mirror actions refuse
# with one of these errors (HTTP 409 as the site does; 403 or 423 too), or HTTP 404 (an older site without the actions: the same); the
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

# --- main --------------------------------------------------------------------------------------------------------------
fetch_main() {  # main into refs/batch/main, 500 commits deep from its tip; LIVE its commit
  local w=120; time_left 0 || return 1
  merger_t0=$(date +%s)   # (the look's start: tools/batch_lib.sh merger_yield_for)
  # (--depth=500 on every fetch, as the clone: without it, a merge of a pull request whose branch forked before the
  # clone's shallow boundary brings that branch's whole history, down to main's root (Neon's repro: a depth-10 clone of
  # a 101-commit repo held 73 commits after one fetch). 500 from main's tip along every parent holds main's last 200
  # first-parent commits (the merger's turn) and its last hour (the push gap), so nothing is ever deepened; nothing
  # here reads older history)
  timeout -k 5 "$w" "${G[@]}" fetch -q --no-tags --depth=500 origin "+refs/heads/main:refs/batch/main" 2>/dev/null || return 1
  LIVE=$("${G[@]}" rev-parse -q --verify refs/batch/main) || return 1
  return 0
}
# .github/publisher-lanes on main as fetched (tools/batch_lib.sh publisher_lanes_on's rule: "use <expiry>" unexpired: the
# lanes go through the sole publisher). Fail closed: 0 use, 1 off (no such file, or a mode other than an unexpired use),
# 2 unreadable. The switch's blob is read with no lazy fetch from the clone, else from the job's own checkout ($ROOT,
# when its blob id is main's); else (a switch edited on main since the job started, which the blob-less clone does not
# have) fetched ONCE from GitHub (then in the clone); failing that: unreadable, nothing pushed.
mirror_publisher_lanes() {
  local line oid mode exp f=$ROOT/.github/publisher-lanes
  line=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree "$1" -- .github/publisher-lanes 2>/dev/null) || return 2
  [[ -n $line ]] || return 1
  oid=$(awk '$2 == "blob" { print $3; exit }' <<< "$line")
  [[ $oid =~ ^[0-9a-f]{40}([0-9a-f]{24})?$ ]] || return 2
  if GIT_NO_LAZY_FETCH=1 "${G[@]}" cat-file -e "$oid" 2>/dev/null; then
    line=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" cat-file blob "$oid" 2>/dev/null) || return 2
  elif [[ -f $f && $("${G[@]}" hash-object --no-filters -- "$f" 2>/dev/null) == "$oid" ]]; then
    line=$(cat -- "$f") || return 2
  else
    log ".github/publisher-lanes on main changed since the job started: its blob fetched"
    line=$(timeout -k 5 60 "${G[@]}" cat-file blob "$oid" 2>/dev/null) || return 2
  fi
  line=${line%%$'\n'*}
  read -r mode exp _ <<< "$line"
  [[ $mode == use && $exp =~ ^[0-9]{1,12}$ ]] && (( 10#$exp > $(date +%s) )) && return 0
  return 1
}
# The mirror's own off switch mid-run. SITE_ACCEPT_MIRROR is read once, at the job's start (the env of a job that runs
# for up to 2 hours): setting it to 0 does not reach a running job. So, after every fetch of main (each round's start,
# before every push): .github/accept-mirror-stop on main stops the run at once (exit 6, nothing more pushed, the
# cursor kept; the workflow does not start the job again) -- the reliable mid-run switch; and, best effort, the
# repository variable itself is read again (gh api, GITHUB_REPOSITORY, at most once a minute): a value read that is not
# 1 stops the run the same way. A read that fails (GITHUB_TOKEN may not read variables) is logged once and ignored.
VAR_AT=0; VAR_WARNED=0
mirror_var_off() {   # 0: the variable reads other than 1 now; 1: it reads 1, or could not be read, or not checked
  local v now
  [[ ${ACCEPT_MIRROR_VAR_CHECK:-1} == 1 && -n ${GITHUB_REPOSITORY:-} ]] || return 1
  now=$(date +%s); (( now - VAR_AT < 60 )) && return 1
  if v=$(timeout -k 5 20 gh api "repos/$GITHUB_REPOSITORY/actions/variables/SITE_ACCEPT_MIRROR" --jq .value 2>/dev/null); then
    VAR_AT=$now
    [[ $v == 1 ]] && return 1
    log "the repository variable SITE_ACCEPT_MIRROR now reads '${v:0:20}', not 1: the mirror stops (nothing more pushed)"; return 0
  fi
  (( VAR_WARNED )) || log "the repository variable SITE_ACCEPT_MIRROR could not be read mid-run (ignored; .github/accept-mirror-stop on main is the mid-run switch)"
  VAR_WARNED=1; VAR_AT=$now; return 1
}
# switches on main as fetched: 0 the mirror may push, 3 it may not (and why, logged), 6 the mirror is switched off
switches_ok() {
  local o p=0
  mirror_publisher_lanes "$LIVE" || p=$?
  if (( p == 0 )); then log ".github/publisher-lanes on main is use (the sole publisher lands): nothing pushed here"; return 3; fi
  if (( p == 2 )); then log ".github/publisher-lanes on main could not be read: nothing pushed"; return 3; fi
  o=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree "$LIVE" -- .github/land-audit-stop 2>/dev/null) || { log "main's tree could not be read: nothing pushed"; return 3; }
  [[ -z $o ]] || { log "the land audit stop (.github/land-audit-stop) is on main: no checking server's accept lands without the stock check"; return 3; }
  o=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree "$LIVE" -- .github/accept-mirror-stop 2>/dev/null) || { log "main's tree could not be read: nothing pushed"; return 3; }
  [[ -z $o ]] || { log "the mirror's stop (.github/accept-mirror-stop) is on main: the mirror stops (nothing more pushed)"; return 6; }
  mirror_var_off && return 6
  return 0
}

# --- the cursor and the job's skip list (both in $BC, kept across this job's calls) -----------------------------------
CURSOR=$(head -c 20 "$BC/mirror.cursor" 2>/dev/null); [[ $CURSOR =~ ^[0-9]{1,12}$ ]] && CURSOR=$(( 10#$CURSOR )) || CURSOR=0
RUN_START=$CURSOR; WRAPPED=0; NEXT=$CURSOR
save_cursor() { printf '%s\n' "$CURSOR" > "$BC/mirror.cursor.$$" && mv -f "$BC/mirror.cursor.$$" "$BC/mirror.cursor"; }
touch "$BC/mirror.skip"
skip_reason() { awk -F'\t' -v s="$1" -v b="$2" '$1 == s && $2 == b { print $3; exit }' "$BC/mirror.skip"; }   # seq, blob
skip_note() { printf '%s\t%s\t%s\n' "$1" "$2" "$3" >> "$BC/mirror.skip"; }

# One round's rows: the pending rows after the cursor, up to MAX rows and BYTES of content (a first row alone over
# BYTES: taken alone). NEXT, the cursor after a clean round (round() saves it then, never before: rows a round left
# unpushed, as at the run's deadline, are read again): the last row read (stuck rows too: the later ones are reached);
# back to 0 at the end of the queue (the stuck ones are looked at again on the next pass). MORE=1: another round may
# find more. A run goes back to the first row at most once, and only when it started past it: rows stuck at the head
# of the queue are read once per run, never once per round.
read_rows() {
  local after=$CURSOR start=$CURSOR got=0 bytes=0 ans page np n k b lim rc ended=0 cut=0
  : > "$BC/mirror.rows"
  while (( got < MAX && bytes < BYTES )); do
    lim=$(( MAX - got < PAGE ? MAX - got : PAGE ))
    rc=0; ans=$(queue_api "$(jq -nc --argjson l "$lim" --argjson a "$after" '{action: "mirror_pending", limit: $l} + (if $a > 0 then {after: $a} else {} end)')") || rc=$?
    if (( rc == 4 )); then log "the site refuses the mirror (kill switch: $(killed)): stopped, nothing pushed"; return 4; fi
    if (( rc )); then (( got )) && { cut=1; break; }; log "the site's mirror_pending failed: nothing mirrored"; return 1; fi
    np=$(jq '.files | if type == "array" then length else 0 end' <<< "$ans" 2>/dev/null) || np=0
    [[ $np =~ ^[0-9]+$ ]] || np=0
    if (( np == 0 )); then
      # (an empty page with more: a row the site cannot serve yet; this round stops there, the cursor kept)
      if jq -e '.more == true' <<< "$ans" > /dev/null 2>&1; then cut=1; log "an empty page with more rows behind it: the site cannot serve the next row yet"; else ended=1; fi
      break
    fi
    page=$(jq -c --argjson rem $(( BYTES - bytes )) --argjson any "$got" '
      (.files | if type == "array" then . else [] end) | reduce .[] as $x ({b: 0, out: [], stop: false};
        if .stop then . else
          ((try ($x.content | strings | utf8bytelength) catch 0) // 0) as $n
          | if .b + $n > $rem and ((.out | length) > 0 or $any > 0) then .stop = true else .b += $n | .out += [$x] end
        end)' <<< "$ans") || { log "the site's answer could not be read: nothing mirrored"; return 1; }
    n=$(jq '.out | length' <<< "$page"); b=$(jq '.b' <<< "$page")
    # (the byte cap reached at the first row of a page after the first: nothing of the page taken; the cursor stays
    # past the last row read, never back to 0)
    if (( n == 0 )) && jq -e '.stop' <<< "$page" > /dev/null; then log "the round's byte cap ($(( BYTES / 1048576 )) MB) reached at $got rows"; break; fi
    jq -c '.out[]' <<< "$page" >> "$BC/mirror.rows"
    got=$(( got + n )); bytes=$(( bytes + b ))
    k=$(jq '[.out[] | try .seq catch null | numbers | floor] | max // 0' <<< "$page")
    # (a site whose seqs do not move forward: the end, never a loop)
    [[ $k =~ ^[0-9]+$ ]] && (( k > after )) || { ended=1; break; }
    after=$k
    jq -e '.stop' <<< "$page" > /dev/null && { log "the round's byte cap ($(( BYTES / 1048576 )) MB) reached at $got rows"; break; }
    if ! jq -e '.more == true' <<< "$ans" > /dev/null 2>&1 && (( np < lim )); then ended=1; break; fi
  done
  MORE=0
  if (( ended )); then
    # (nothing after the cursor: the next round starts from the first row, once a run, when the run started past it)
    NEXT=0; if (( got == 0 && start > 0 && RUN_START > 0 && ! WRAPPED )); then MORE=1; WRAPPED=1; fi
  else
    NEXT=$after; (( cut )) || MORE=1
  fi
  GOT=$got
}

# one round: rows read, checked, mirrored
declare -a SEQ=() PATHS=() BLOB=() SHA=() ENV=() ACC=() ADD=() ALREADY=() CONFLICT=() EARLIER=()
round() {
  local rc
  # (nothing of the previous round's is used again: a lost push of the previous round is found on main as "already")
  SEQ=(); PATHS=(); BLOB=(); SHA=(); ENV=(); ACC=(); ADD=(); ALREADY=(); CONFLICT=(); EARLIER=(); C=""; PUSHED=""; MORE=0; GOT=0; DEFERRED=0
  # (the switches on main first: while one is on, nothing of the queue is read, checked or planned (a 5-minute pass was
  # its page reads, signature checks, plan and lookups for no push); exit 3 at once, the cursor kept. A fetch that fails
  # here: the rows read as before, and mirror()'s fetches (their tries) and its switch check decide before any push)
  if fetch_main; then rc=0; switches_ok || rc=$?; (( rc == 0 )) || return "$rc"; fi
  rc=0; read_rows || rc=$?; (( rc == 0 )) || return "$rc"
  rc=0; round_rows || rc=$?
  # (the cursor saved only after a clean round: rows the run's deadline left unpushed (DEFERRED), or a failed or
  # stopped round's, are read again by the next pass; a failed report has set it back to 0 itself)
  if (( rc == 0 && ! DEFERRED && ! REPORT_FAILED && ! KILL_STOP )); then CURSOR=$NEXT; save_cursor; fi
  return "$rc"
}
round_rows() {
  (( GOT )) || { (( MORE )) || log "nothing pending"; return 0; }
  # each row against its receipt, from the bytes served (one jq for every row's fields, \x1f between them and a last
  # field END: an empty or missing field never shifts the others; the bytes, row by row)
  local skipped=0 why j row cf="$BC/mirror.content" b s r rseq rpath ctype rcs rcp rcv rcsha rcblob renv rsha rblob racc rend
  local rcbid rckid rclaim rhzkey rhzseq hzid
  declare -A BYPATH=() BYHZ=()
  jq -r 'def s: if . == null then "" else tostring end;
    try (
      ((.receipt.record | strings | fromjson? | objects) // null) as $r
      | [ ((.seq | numbers | floor | tostring) // ""), ((.path | strings) // ""), (.content | type),
          (if $r == null then "-" elif ($r.seq | type) == "number" then ($r.seq | tostring) else "not a number" end),
          ($r.path | s), ($r.verdict | s), ($r.sha256 | s),
          ($r.git_blob | s), (($r.snapshot_commit // $r.env_commit // .envCommit // .env_commit) | s),
          (.sha256 | s), ((.gitBlob // .git_blob) | s),
          (((.acceptedAt // .accepted_at) | strings | sub("\\.[0-9]+Z$"; "Z") | fromdateiso8601? | floor | tostring) // ""),
          ($r.client_batch_id | s), ($r.key_id | s), (.claim | s), ((.hzKeyId // .hz_key_id) | s), ((.hzSeq // .hz_seq) | s),
          "END" ]
      | map(gsub("[\u001f\n\r]"; " ")) | join("\u001f")
    ) catch "-"' "$BC/mirror.rows" > "$BC/mirror.fields" || { log "the rows could not be read: nothing mirrored"; return 1; }
  # (mirror.rows and mirror.fields line by line together: one row each, jq -c output holds no newline)
  while IFS=$'\x1f' read -r rseq rpath ctype rcs rcp rcv rcsha rcblob renv rsha rblob racc rcbid rckid rclaim rhzkey rhzseq rend <&3 && IFS= read -r row <&4; do
    [[ $rend == END ]] || { log "a row that could not be parsed: skipped"; skipped=$(( skipped + 1 )); continue; }
    [[ $rseq =~ ^[1-9][0-9]{0,11}$ && $rpath =~ $SUB_RE ]] || { log "a row with no usable seq or path: skipped"; skipped=$(( skipped + 1 )); continue; }
    [[ $rcs != - ]] || { log "receipt $rseq ($rpath): no readable receipt record: skipped, left pending"; skipped=$(( skipped + 1 )); continue; }
    jq -j '.content | strings' <<< "$row" > "$cf" || { log "receipt $rseq: its bytes could not be read: skipped"; skipped=$(( skipped + 1 )); continue; }
    b=$("${G[@]}" hash-object -w -- "$cf") || b=""; s=$(sha256sum < "$cf" | cut -c1-64)
    r=$(skip_reason "$rseq" "$b")
    if [[ -n $r ]]; then log "receipt $rseq ($rpath): $r (noted earlier in this job): skipped, left pending"; skipped=$(( skipped + 1 )); continue; fi
    why=""
    [[ $ctype == string ]] || why+="no content; "
    # (the seq: the row's own, or hz1's own counter for a record made for this row's claim; the receipt id the site
    # bound to the row, when served, exactly the record's)
    if [[ $rcs != "$rseq" ]]; then
      if [[ ! $rcs =~ ^[0-9]{1,15}$ ]]; then why+="receipt seq $rcs; "
      elif ! same_claim_batch "$rclaim" "$rcbid"; then why+="receipt seq $rcs (hz1's own) but its client_batch_id is not one of the row's claim's batches; "; fi
    fi
    if [[ -n $rhzseq || -n $rhzkey ]] && [[ $rhzseq != "$rcs" || $rhzkey != "$rckid" ]]; then why+="the receipt id the site bound to the row differs from the record's; "; fi
    [[ $rcp == "$rpath" ]] || why+="receipt path differs; "
    [[ $rcv == accepted ]] || why+="receipt verdict '$rcv'; "
    [[ $rcsha == "$s" ]] || why+="sha256 $s, receipt $rcsha; "
    [[ $rcblob == "$b" ]] || why+="git blob $b, receipt $rcblob; "
    [[ $rsha == "$s" ]] || why+="the row's sha256 differs; "
    [[ $rblob == "$b" ]] || why+="the row's git blob differs; "
    # (the commit the Land-audit line names, the receipt's snapshot_commit // env_commit: 40 hex, or no landing; an
    # empty one would write a commitless line that the land audit cannot place)
    [[ $renv =~ ^[0-9a-f]{40}$ ]] || why+="no snapshot_commit / env_commit of 40 hex in the receipt (nor the row's envCommit); "
    if [[ -z $why ]] && ! sig_ok "$(jq -c '.receipt' <<< "$row")"; then why+="signature not verified under a pinned key; "; fi
    if [[ -n $why ]]; then log "receipt $rseq ($rpath): MISMATCH, never mirrored, left pending: ${why%; }"; skipped=$(( skipped + 1 )); continue; fi
    # (one hz1 receipt, its key_id and seq, mirrors at most one row: the site's receipt_reused)
    hzid="$rckid:$rcs"
    if [[ -n ${BYHZ[$hzid]:-} ]]; then log "receipt $rseq ($rpath): receipt_reused, hz1 receipt $hzid already taken by receipt ${BYHZ[$hzid]} in this round: left pending"; skipped=$(( skipped + 1 )); continue; fi
    BYHZ[$hzid]=$rseq
    if [[ -n ${BYPATH[$rpath]:-} ]]; then
      j=${BYPATH[$rpath]}
      if [[ ${BLOB[$j]} != "$b" ]]; then log "receipt $rseq ($rpath): another pending receipt (${SEQ[$j]}) of this path has other bytes: left pending"; skipped=$(( skipped + 1 )); continue; fi
    else BYPATH[$rpath]=${#SEQ[@]}; fi
    SEQ+=("$rseq"); PATHS+=("$rpath"); BLOB+=("$b"); SHA+=("$s"); ENV+=("$renv"); ACC+=("$racc")
  done 3< "$BC/mirror.fields" 4< "$BC/mirror.rows"
  rm -f "$cf"
  log "${#SEQ[@]} of $GOT pending files match their receipts ($skipped skipped)"
  (( ${#SEQ[@]} )) || return 0
  mirror
}

# the files whose indexes are in ADD on main as LIVE: a commit (C), or none when every file is there already. No blob
# of main's is read (none is in the blob-less clone: reading one fetched it from GitHub, one at a time, ~156k of them):
# the index from main's trees, main's blob ids from it, write-tree --missing-ok, every step with GIT_NO_LAZY_FETCH=1.
plan_on_live() {
  local i idx onmain
  ADD=(); ALREADY=(); CONFLICT=(); EARLIER=()
  idx="$BC/mirror.index"; rm -f "$idx"
  GIT_NO_LAZY_FETCH=1 GIT_INDEX_FILE=$idx "${G[@]}" read-tree "$LIVE" || { rm -f "$idx"; return 1; }
  # main's blob at each path, from the index (one pass over it; no blob read)
  # (the paths are SUB_RE's, never quoted by ls-files; a quoted path of main's is not one of them)
  printf '%s\n' "${PATHS[@]}" > "$BC/mirror.want"
  onmain=$(GIT_NO_LAZY_FETCH=1 GIT_INDEX_FILE=$idx "${G[@]}" ls-files -s -- proofs statements reductions |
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
      GIT_NO_LAZY_FETCH=1 GIT_INDEX_FILE=$idx "${G[@]}" update-index --add --index-info || { rm -f "$idx"; return 1; }
    local tree; tree=$(GIT_NO_LAZY_FETCH=1 GIT_INDEX_FILE=$idx "${G[@]}" write-tree --missing-ok) || { rm -f "$idx"; return 1; }
    # (the message from a file: 2000 files' lines are past the 128 KB a single argument may hold)
    message > "$BC/mirror.msg" || { rm -f "$idx"; return 1; }
    C=$(GIT_NO_LAZY_FETCH=1 GIT_AUTHOR_NAME=$BOT_NAME GIT_AUTHOR_EMAIL=$BOT_EMAIL GIT_COMMITTER_NAME=$BOT_NAME GIT_COMMITTER_EMAIL=$BOT_EMAIL \
         "${G[@]}" commit-tree "$tree" -p "$LIVE" -F "$BC/mirror.msg") || { rm -f "$idx"; return 1; }
  fi
  rm -f "$idx"
}
message() {
  local i
  printf '[site] %d files (claim %s)\n\n' "${#ADD[@]}" "$MID"
  printf 'Mirror of files the checking server accepted with a signed receipt (credited by the site at acceptance; this\ncommit changes no credit).\n\n'
  for i in "${ADD[@]}"; do printf 'Mirrored: %s %s %s\n' "${SEQ[$i]}" "${PATHS[$i]}" "${SHA[$i]}"; done
  for i in "${ADD[@]}"; do [[ ${ENV[$i]} =~ ^[0-9a-f]{40}$ ]] || return 1; printf 'Land-audit: leanfast %s %s\n' "${PATHS[$i]}" "${ENV[$i]}"; done
}
# mirrored_earlier <index>: the row's bytes were put on main by an EARLIER mirror commit, since replaced there (live-prep
# review P2, 19 Dec 21:07Z: the shorter-proof race). A mirror commit whose 'mirrored' report was lost (exit 5: the
# cursor back at 0, "the next pass finds them on main") and whose file a shorter proof then replaced on main: the next
# pass found other bytes at the path, a conflict, and the row stayed pending forever (holding its path). Here: the
# first-parent commit of main's history (within the clone) that set the path with a "Mirrored: <seq> <path> <sha256>"
# line for this very row AND whose tree has the row's blob at the path (trees only, no blob read). Sets EARLIER_C to
# that commit; 1 when there is none (or the look ran out of the run's time). Shares conflict_origin's budget
# (ORIGIN_LEFT; called in this shell, never in a command substitution, so the budget it spends is counted).
mirrored_earlier() {
  local i=$1 t t0 h rc
  EARLIER_C=""
  t=$ORIGIN_LEFT; (( t <= 60 )) || t=60
  if (( deadline > 0 && deadline - $(date +%s) < t )); then t=$(( deadline - $(date +%s) )); fi
  (( t >= 1 )) || return 1
  t0=$(date +%s)
  h=$(GIT_NO_LAZY_FETCH=1 timeout -k 5 "$t" "${G[@]}" log -1 --first-parent --format=%H --fixed-strings \
        --grep="Mirrored: ${SEQ[$i]} ${PATHS[$i]} ${SHA[$i]}" "$LIVE" -- "${PATHS[$i]}" 2>/dev/null); rc=$?
  ORIGIN_LEFT=$(( ORIGIN_LEFT - ($(date +%s) - t0) )); (( ORIGIN_LEFT > 0 )) || ORIGIN_LEFT=0
  (( rc == 0 )) && [[ $h =~ ^[0-9a-f]{40}$ ]] || return 1
  [[ $(GIT_NO_LAZY_FETCH=1 "${G[@]}" rev-parse -q --verify "$h:${PATHS[$i]}" 2>/dev/null) == "${BLOB[$i]}" ]] || return 1
  EARLIER_C=$h
}
# where main's other bytes at a conflicting path came from: the first-parent commit of main's that last set them (trees
# only, no blob read; within the clone's history). Sets ORIGIN_R, "<kind>\t<text>": pr (a merged pull request: the
# site's path barrier should have refused the accept, claude/shadow-accept-r2 live P1-2), site (another [site]
# landing), other. Every look of the run shares one budget, ORIGIN_LEFT (ACCEPT_MIRROR_ORIGIN_S, 120 s), each look at
# most 60 s and never past the run's deadline: once it is spent, the conflicts left are still noted (kind other), not
# looked up (a full queue of conflicts at 60 s each was hours, before any deadline check)
ORIGIN_LEFT=$(num "${ACCEPT_MIRROR_ORIGIN_S:-}" 120 0 3600); ORIGIN_SPENT_LOGGED=0
conflict_origin() {
  local o h subj n sh t t0 rc
  t=$ORIGIN_LEFT; (( t <= 60 )) || t=60
  if (( deadline > 0 && deadline - $(date +%s) < t )); then t=$(( deadline - $(date +%s) )); fi
  if (( t < 1 )); then
    (( ORIGIN_SPENT_LOGGED )) || log "the run's time for looking up where main's conflicting bytes came from is spent: the other conflicts are noted without it"
    ORIGIN_SPENT_LOGGED=1
    ORIGIN_R=$'other\tmain has other bytes at this path (where they came from not looked up: the run\'s time for that is spent)'; return 0
  fi
  sh=$("${G[@]}" rev-parse --path-format=absolute --git-path shallow 2>/dev/null) || sh=""
  t0=$(date +%s)
  o=$(GIT_NO_LAZY_FETCH=1 timeout -k 5 "$t" "${G[@]}" log -1 --first-parent --format='%H%x09%s' "$LIVE" -- "$1" 2>/dev/null); rc=$?
  ORIGIN_LEFT=$(( ORIGIN_LEFT - ($(date +%s) - t0) )); (( ORIGIN_LEFT > 0 )) || ORIGIN_LEFT=0
  if (( rc == 124 || rc == 137 )); then ORIGIN_R=$'other\tmain has other bytes at this path (where they came from not looked up in time)'; return 0; fi
  (( rc == 0 )) || o=""
  h=${o%%$'\t'*}; subj=${o#*$'\t'}
  # (no commit found, or the clone's shallow boundary: that commit only looks as if it set the path)
  if [[ ! $h =~ ^[0-9a-f]{40}$ ]] || { [[ -n $sh && -f $sh ]] && grep -qxF "$h" "$sh"; }; then
    ORIGIN_R=$'other\tmain has other bytes at this path, set before the clone\'s history'; return 0
  fi
  if [[ $subj =~ ^\[site\]\  ]]; then ORIGIN_R=$(printf 'site\tmain has other bytes at this path, landed by %s (%s)' "${h:0:12}" "${subj:0:80}"); return 0; fi
  # (a squash merge "<title> (#N)", a merge commit "Merge pull request #N from <branch>" (main's first parent: the merge
  # itself, never the branch's commits), or the batch PR's "[batch] ...")
  if [[ $subj =~ ^Merge\ pull\ request\ \#([0-9]{1,10})(\ |$) ]] || [[ $subj =~ \(#([0-9]{1,10})\)$ ]] || [[ $subj =~ ^\[batch\]\  ]]; then
    n=${BASH_REMATCH[1]:-}
    ORIGIN_R=$(printf 'pr\tmain has other bytes at this path from a merged pull request%s (%s): the site'"'"'s path barrier for merged pull requests (claude/shadow-accept-r2, live P1-2) should have refused this accept; needs the site'"'"'s decision' \
      "${n:+ #$n}" "${h:0:12}"); return 0
  fi
  ORIGIN_R=$(printf 'other\tmain has other bytes at this path, set by %s (%s)' "${h:0:12}" "${subj:0:80}")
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
    # (the cursor back to the first row: the next pass reads them again, finds them on main and reports them as already
    # there; no more rounds in this call, nothing more pushed while the site does not take reports)
    log "the report of $# mirrored receipts (${c:0:12}) failed: the next pass finds them on main and reports them then"
    echo "::warning title=Accept mirror report::the 'mirrored' report of $# receipts (${c:0:12}) failed; they are on main and are reported on the next pass"
    REPORT_FAILED=1; CURSOR=0; save_cursor
  fi
}

# the merger's turn, all of its waits (the yield before, and merger_push_ok after the site's check) under one cap:
# SITE_LAND_YIELD_CAP (600) s from the first such wait, or 90 waits; past it, pushed as outside any turn (150 s)
yield_capped() { (( waits >= 90 )) || (( yield_t0 > 0 && $(date +%s) - yield_t0 >= YCAP )); }
yield_wait() { (( yield_t0 )) || yield_t0=$(date +%s); waits=$(( waits + 1 )); }

mirror() {
  local try=0 w rc out yield_t0=0 waits=0 kind i r planned=""
  MID="m$(date -u +%Y%m%d%H%M%S)$RANDOM"; PUSHED=""
  while :; do
    time_left 0 || { log "the run's deadline: not pushed, left pending"; MORE=0; DEFERRED=1; return 0; }
    fetch_main || { try=$(( try + 1 )); (( try < TRIES )) || { log "main could not be fetched: left pending"; return 1; }; sleep $(( 5 * try )); continue; }
    # a push of this round whose answer was lost, on main after all
    if [[ -n ${PUSHED:-} ]] && "${G[@]}" merge-base --is-ancestor "$PUSHED" "$LIVE" 2>/dev/null; then
      log "the push of ${PUSHED:0:12} is on main (its answer was lost)"; landed "$PUSHED"; return 0
    fi
    # the switches on main as just fetched, before the plan, the conflicts' lookups and the reports (a lost push of
    # this round, above, is still found and reported first)
    rc=0; switches_ok || rc=$?; (( rc == 0 )) || return "$rc"
    # (the plan (main's ~156k-entry index read, the commit built) made once per commit of main: the waits below (the
    # merger's turn, the push gap) fetch again and reuse it while main has not moved; drop_done has taken out what was
    # reported or noted, so C and ADD still hold for LIVE)
    if [[ $planned != "$LIVE" ]]; then plan_on_live || die "cannot build the mirror commit"; planned=$LIVE; fi
    # (a mirror_conflict: the site credited an accept for a path main has with other bytes. Left pending, the others
    # go on: one conflict never stops the fast path; not looked at again in this job (mirror.skip). Loud: a warning
    # annotation in the job's summary, with where main's bytes came from)
    # (a conflict whose bytes an earlier mirror commit of this row put on main, since replaced by a shorter proof: its
    # report was lost; reported now as mirrored in THAT commit (already), never a conflict: mirrored_earlier)
    if (( ${#CONFLICT[@]} )); then
      local -a still=()
      for i in "${CONFLICT[@]}"; do
        if mirrored_earlier "$i"; then
          log "receipt ${SEQ[$i]} (${PATHS[$i]}): mirrored earlier in ${EARLIER_C:0:12} (its report was lost), replaced on main since: reported mirrored there"
          report_mirrored "$EARLIER_C" true "$i"; EARLIER+=("$i")
        else still+=("$i"); fi
      done
      CONFLICT=("${still[@]}")
    fi
    if (( ${#CONFLICT[@]} )); then
      for i in "${CONFLICT[@]}"; do
        conflict_origin "${PATHS[$i]}"; kind=${ORIGIN_R%%$'\t'*}; r=${ORIGIN_R#*$'\t'}
        if [[ $kind == pr ]]; then
          log "receipt ${SEQ[$i]} (${PATHS[$i]}): mirror_conflict_pr_merged, $r: left pending, not retried in this job"
          echo "::warning title=Accept mirror conflict (merged pull request)::receipt ${SEQ[$i]} (${PATHS[$i]}): $r"
          skip_note "${SEQ[$i]}" "${BLOB[$i]}" "mirror_conflict_pr_merged"
        else
          log "receipt ${SEQ[$i]} (${PATHS[$i]}): mirror_conflict, $r: left pending, not retried in this job"
          echo "::warning title=Accept mirror conflict::receipt ${SEQ[$i]} (${PATHS[$i]}): $r (main ${LIVE:0:12}); left pending, the other files go on"
          skip_note "${SEQ[$i]}" "${BLOB[$i]}" "mirror_conflict"
        fi
      done
      log "${#CONFLICT[@]} mirror_conflict(s) left pending; ${#ADD[@]} files to add, ${#ALREADY[@]} already on main"
    fi
    # (reported once; the conflicts noted once: drop_done takes both out before the next attempt)
    if (( ${#ALREADY[@]} )); then report_mirrored "$LIVE" true "${ALREADY[@]}"; fi
    drop_done
    (( ! KILL_STOP )) || return 4
    (( ! REPORT_FAILED )) || { log "a report failed: nothing more pushed in this call"; return 0; }
    [[ -n $C ]] || { log "nothing to commit"; return 0; }
    # the merger's turn, then the push gap (tools/batch_lib.sh), as a [site] landing
    if ! yield_capped; then
      w=$(merger_yield_for "$LIVE")
      if (( w > 0 )); then yield_wait; (( waits % 6 == 1 )) && log "the merger's turn: waiting for its next opening"; sleep "$w"; continue; fi
    fi
    w=$(gap_wait_for "$LIVE")
    if (( w > 0 && waits < 90 )); then time_left "$w" || { log "the push gap runs past the deadline: left pending"; MORE=0; DEFERRED=1; return 0; }
      log "push gap: in ${w}s"; waits=$(( waits + 1 )); sleep "$w"; continue; fi
    # the kill switch, right before the push (it may have been thrown since the rows were read): refused, nothing pushed;
    # the site not answering: not pushed either (a try spent, tried again). Not started within 60 s of the run's
    # deadline (one try's time): left pending, as at the deadline itself
    time_left 60 || { log "the run's deadline is too close for the site's check before the push: not pushed, left pending"; MORE=0; DEFERRED=1; return 0; }
    rc=0; queue_api '{"action": "mirror_pending", "limit": 1}' > /dev/null || rc=$?
    if (( rc == 4 )); then log "the site refuses the mirror (kill switch: $(killed)): stopped before the push, nothing pushed"; return 4; fi
    if (( rc )); then
      try=$(( try + 1 )); (( try < TRIES )) || { log "the site could not confirm the mirror is not stopped: nothing pushed, left pending"; return 1; }
      log "the site did not answer the check before the push: not pushed, again"; sleep $(( 5 * try )); continue
    fi
    # the merger's opening checked AFTER the site's check (which can take minutes), and the push's time from it
    merger_push_s=150
    if ! yield_capped && ! merger_push_ok "$LIVE"; then
      yield_wait; log "the merger's opening passed before the push: not pushed"; continue
    fi
    w=$merger_push_s; (( w >= 10 )) || w=150
    time_left 0 || { log "the run's deadline: not pushed, left pending"; MORE=0; DEFERRED=1; return 0; }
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
    local unit=5; [[ $kind == race ]] && unit=1
    sleep $(( unit * 2 ** (try - 1) + RANDOM % 3 ))
  done
}
drop_done() {  # the files reported already on main, and the conflicts, are not planned again (ADD renumbered)
  local -a s=() p=() b=() h=() e=() a=() t=(); local i; local -A al=() to=()
  for i in "${ALREADY[@]}" "${CONFLICT[@]}" "${EARLIER[@]}"; do al[$i]=1; done
  (( ${#al[@]} )) || return 0
  for (( i = 0; i < ${#SEQ[@]}; i++ )); do
    [[ -n ${al[$i]:-} ]] && continue
    to[$i]=${#s[@]}; s+=("${SEQ[$i]}"); p+=("${PATHS[$i]}"); b+=("${BLOB[$i]}"); h+=("${SHA[$i]}"); e+=("${ENV[$i]}"); t+=("${ACC[$i]}")
  done
  for i in "${ADD[@]}"; do [[ -n ${to[$i]:-} ]] && a+=("${to[$i]}"); done
  SEQ=("${s[@]}"); PATHS=("${p[@]}"); BLOB=("${b[@]}"); SHA=("${h[@]}"); ENV=("${e[@]}"); ACC=("${t[@]}"); ADD=("${a[@]}"); ALREADY=(); CONFLICT=(); EARLIER=()
}
landed() {  # $1 the mirror commit, on main
  [[ -z ${BATCH_PUSH_STAMP:-} ]] || date +%s > "$BATCH_PUSH_STAMP"
  log "mirrored ${#ADD[@]} files in $1"
  report_mirrored "$1" false "${ADD[@]}"
  PUSHED=""
}

REPORT_FAILED=0; PUSHED=""; KILL_STOP=0; C=""
log "rounds of at most $MAX rows and $(( BYTES / 1048576 )) MB, from the cursor $CURSOR"
for (( r = 1; r <= ROUNDS; r++ )); do
  time_left 60 || { log "the run's deadline"; break; }
  rc=0; round || rc=$?
  if (( rc == 4 || KILL_STOP )); then log "stopped by the site's kill switch ($(killed)): exit 0, nothing more pushed"; exit 0; fi
  if (( rc == 6 )); then log "switched off mid-run: exit 6, nothing more pushed (the cursor kept)"; exit 6; fi
  (( rc == 0 )) || exit "$rc"
  if (( REPORT_FAILED )); then log "a 'mirrored' report failed: no more rounds now (exit 5; the next pass reports them)"; exit 5; fi
  (( MORE )) || break
done
exit 0
