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
#           receipt: {record, sig, key_id}}]}: accepted receipts with mirror_state 'pending', seq ascending, seq > after,
#           at most limit (the site caps it at 2000, and at its byte cap; a row whose body cannot be served yet ends the
#           page: an empty page with more: true ends this round, the cursor kept); read only. (git_blob is taken as a
#           synonym of gitBlob.)
#   mirror_requeue {seqs, acceptances, reason} -> {ok, updated}: matching pending acceptances return to the queue.
#   mirrored {seqs (1-2000), mirror_sha, already?, lagSeconds?} -> {ok, updated}: those receipts' bytes are on main in
#           mirror_sha (already: they were there before this job, at main's tip mirror_sha); the site sets mirror_state
#           'done'. Idempotent; never credit. ACCEPT_MIRROR_MAX is capped at 2000: more would land and never be done.
# (docs/accept-mirror.md)
#
# Per round: the pending rows read after a cursor (pages of ACCEPT_MIRROR_PAGE, 200, up to ACCEPT_MIRROR_MAX rows and
# ACCEPT_MIRROR_MB (64) MB of content; the cursor, $BC/mirror.cursor, moves past every row read, stuck ones too, so
# rows left pending never starve the later ones, saved once the round is done (not when the deadline stopped it before
# its push); back to 0 once the end of the queue is reached, at most once a run). Each file checked
# against its receipt (the persisted hz1 counter/claim binding, path, verdict "accepted", sha256 and git_blob, and the row's own sha256 and
# gitBlob, all against the bytes served; its Ed25519 signature over the record's exact bytes; the record's
# snapshot_commit // env_commit // the row's envCommit, 40 hex, for the Land-audit line): any mismatch is logged and the file is never mirrored
# (left pending). Then main fetched; a path main already has with the same blob: reported mirrored (already) with no
# commit; a path main has with another blob: a conflict, logged, left pending and not looked at again in this job
# ($BC/mirror.skip); when main's bytes there came from a merged pull request, said so (the site's path barrier should
# have refused that accept: claude/shadow-accept-r2, live P1-2); two pending receipts of one path with different bytes:
# the lower one only. The rest: ONE commit on main as fetched, built without a checkout (a temporary index:
# read-tree, update-index, write-tree --missing-ok, all with GIT_NO_LAZY_FETCH=1, as tools/batch_lib.sh).
# The separate recheck reads only selected rule/data and incumbent blobs. The commit is "[site] <n> files (claim m...)"
# by the job's identity, with one "Mirrored: <seq> <path> <sha256>" line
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
# Needs: WS (a depth-1, blob-less clone of main; every main fetch is depth 1 too),
# `origin` = GitHub; its refs move, never a checkout. BC (work dir, kept across the job's calls), GH_TOKEN (compare and push), a GitHub OIDC token (GitHub Actions'
# id-token, or SITE_OIDC), ACCEPT_MIRROR_KEYS (JSON {key_id: base64 raw Ed25519 public key}; key_id the first 16 hex of
# the key's sha256). Optional: OMA_SITE (https://lefttosolve.com), ACCEPT_MIRROR_MAX (2000, at most 2000),
# ACCEPT_MIRROR_PAGE (200), ACCEPT_MIRROR_MB (64), ACCEPT_MIRROR_ROUNDS (1), ACCEPT_MIRROR_TRIES (6),
# ACCEPT_MIRROR_DEADLINE (epoch seconds; a round it stops before the push ends the run and keeps the cursor),
# ACCEPT_MIRROR_ORIGIN_S (120: the run's seconds, all conflicts together, for looking up where main's conflicting bytes
# came from), ACCEPT_MIRROR_ENV_S (60), GITHUB_REPOSITORY (owner/repo; defaults to the GitHub origin),
# GITHUB_API_URL (https://api.github.com),
# BATCH_PUSH_GAP, BATCH_PUSH_STAMP, SITE_LAND_YIELD_CAP.
# Kill switch: the site's mirror actions refusing (OMA_ACCEPT_KILL or the D1 kill row: HTTP 409 accept_killed;
# OMA_ACCEPT_CREDIT off: HTTP 409 accept_credit_off; also taken: 403/423 with such an error, and any 404) stop the run at
# once, nothing pushed; checked again right before every push.
# Mirror lag: accepted_at (the row's acceptedAt) -> on main, logged per report (min, median, max) and sent with it.
# Already-proved hits are never landed: mirror_requeue returns their exact acceptance to the queue.
# Intra-batch losers stay pending until a subsequent exact-parent check sees the winner on main.
# Exit: 0 done (or off, or nothing pending, or stopped by the kill switch); 1 an error (or no pinned keys); 3 stopped by
# a switch on main (publisher lanes on or unreadable, land audit stop); 5 a queue report failed or is unsupported
# (the cursor resets to 0 for retry; already-proved hits remain unlanded).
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
# Use Git's URL matcher for scope comparisons, in config order: extraheaders from a less specific
# earlier scope remain active until an empty reset. Credentials travel in the environment, never argv.
origin_url=$("${G[@]}" remote get-url origin) || die "cannot read origin URL"
headers=$("${G[@]}" config --get-regexp '^http\.(.*\.)?extraheader$' 2>/dev/null); rc=$?
(( rc <= 1 )) || die "cannot read workspace HTTP headers"
declare -a auth_matches=()
declare -A auth_seen=()
auth_marker="acceptmirrorscope${BASHPID}"
auth_scope=""; header=""
if [[ $origin_url == http://* || $origin_url == https://* ]]; then
  while IFS= read -r h; do
    [[ -n $h ]] || continue
    k=${h%% *}; v=${h#"$k"}; v=${v# }
    [[ $k == http.*extraheader ]] || die "cannot parse workspace HTTP headers"
    if [[ -z ${auth_seen[$k]:-} ]]; then
      rc=0; "${G[@]}" -c "${k%extraheader}$auth_marker=match" config --get-urlmatch "http.$auth_marker" "$origin_url" >/dev/null 2>&1 || rc=$?
      case $rc in
        0) auth_matches+=("$k"); auth_seen[$k]=yes ;;
        1) auth_seen[$k]=no ;;
        *) die "cannot match workspace HTTP headers" ;;
      esac
    fi
    [[ ${auth_seen[$k]} == yes ]] || continue
    if [[ -n $auth_scope && $auth_scope != "$k" ]]; then
      matched=$("${G[@]}" -c "${auth_scope%extraheader}$auth_marker=best" -c "${k%extraheader}$auth_marker=candidate" \
        config --get-urlmatch "http.$auth_marker" "$origin_url") || die "cannot match workspace HTTP headers"
      [[ $matched == candidate ]] || continue
    fi
    auth_scope=$k
    [[ -n $v ]] || header=""
    [[ ${v,,} != authorization:* ]] || header=$v
  done <<< "$headers"
  [[ -n $auth_scope && $auth_scope != http.extraheader ]] || auth_scope="http.$origin_url.extraheader"
  if [[ -n ${GH_TOKEN:-} ]]; then
    header="AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)"
  fi
fi
git_config_env() {
  local n=${GIT_CONFIG_COUNT:-0}
  export "GIT_CONFIG_KEY_$n=$1" "GIT_CONFIG_VALUE_$n=$2" GIT_CONFIG_COUNT=$(( n + 1 ))
}
git_config_env http.extraheader ''
for k in "${auth_matches[@]}"; do [[ $k == http.extraheader ]] || git_config_env "$k" ''; done
# A final reset at the selected scope also clears additive values from earlier, less specific scopes.
if [[ -n $auth_scope ]]; then
  git_config_env "$auth_scope" ''
  [[ -z $header ]] || git_config_env "$auth_scope" "$header"
fi
unset header headers h k v matched auth_matches auth_seen auth_scope auth_marker
unset -f git_config_env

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
fetch_main() {  # only main's tip/tree into refs/batch/main; LIVE its commit
  local w=120 lock; time_left 0 || return 1
  # WS belongs exclusively to this serial job; no fetch is still running between calls. Recover a
  # shallow transaction left by SIGKILL (including when the entire previous mirror was killed).
  lock=$("${G[@]}" rev-parse --git-path shallow.lock) || return 1
  [[ $lock == /* ]] || lock=$WS/$lock
  [[ ! -e $lock ]] || { log "recovering stale workspace shallow.lock"; rm -f -- "$lock" || return 1; }
  merger_t0=$(date +%s)   # (the look's start: tools/batch_lib.sh merger_yield_for)
  # Keep EVERY fetch shallow, including a tip merging a very old PR branch. Env trees
  # are fetched separately at depth 1; ancestry is exclusively the compare API's job.
  timeout -k 5 "$w" "${G[@]}" -c fetch.negotiationAlgorithm=noop fetch -q --no-tags --depth=1 --filter=blob:none \
    origin "+refs/heads/main:refs/batch/main" 2>/dev/null || return 1
  LIVE=$("${G[@]}" rev-parse -q --verify refs/batch/main) || return 1
  return 0
}
# History cached per LIVE, shared by recovery and merger cadence. Optional args
# are env commits to reach. Resume at the missing first parent (not API list
# order, which includes side branches); the cached tail is a durable cursor in BC.
mirror_history() {
  local out headers code=000 t0 spent cap head=$LIVE pages=0 wanted
  HISTORY_FILE="$BC/mirror.history/$LIVE.json"
  wanted=$(printf '%s\n' "$@" | jq -Rsc 'split("\n")[:-1]') || return 2
  mkdir -p "$BC/mirror.history" || return 2
  out="$HISTORY_FILE.raw"; headers="$HISTORY_FILE.headers"
  while :; do
    if [[ -f $HISTORY_FILE ]]; then
      (( $# )) || return 0
      jq -e --argjson wanted "$wanted" '.complete or
        ((.commits | map(.sha)) as $seen | ($wanted - $seen | length) == 0)' "$HISTORY_FILE" >/dev/null && return 0
      head=$(jq -er '.commits[-1].parents[0]' "$HISTORY_FILE") || return 2
    fi
    # A bounded pass must not turn its partial cache into a permanent stopping point.
    (( pages < 10 )) || break
    compare_paused && break
    [[ $COMPARE_REPO =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ && $COMPARE_REPO != *..* ]] || break
    basis_budget
    cap=$BASIS_COMPARE_LEFT; (( cap <= 30 )) || cap=30
    (( cap <= BASIS_LEFT - BASIS_ENV_S )) || cap=$((BASIS_LEFT - BASIS_ENV_S))
    basis_cap "$cap"; (( BASIS_CAP > 0 )) || break
    : > "$headers"; t0=$(date +%s); pages=$((pages + 1))
    code=$(printf 'Authorization: Bearer %s\n' "${GH_TOKEN:-}" |
      timeout -k 5 "$BASIS_CAP" curl -q -s --max-time "$BASIS_CAP" --header @- \
        --header 'Accept: application/vnd.github+json' --dump-header "$headers" --output "$out" --write-out '%{http_code}' \
        "$COMPARE_API/repos/$COMPARE_REPO/commits?sha=$head&per_page=100" 2>/dev/null) || code=000
    spent=$(( $(date +%s) - t0 )); (( spent >= 0 )) || spent=0
    BASIS_LEFT=$((BASIS_LEFT - spent)); (( BASIS_LEFT >= 0 )) || BASIS_LEFT=0
    BASIS_COMPARE_LEFT=$((BASIS_COMPARE_LEFT - spent)); (( BASIS_COMPARE_LEFT >= 0 )) || BASIS_COMPARE_LEFT=0
    compare_rate_limit "$code" "$headers" || break
    [[ $code == 200 ]] && python3 -I "$ROOT/tools/mirror_history.py" "$head" "$out" > "$HISTORY_FILE.page" 2>/dev/null || break
    if [[ -f $HISTORY_FILE ]]; then
      # Both fragments are validated first-parent chains; reject any overlap/cycle.
      jq -es '.[0] as $old | .[1] as $new |
        select($old.commits[-1].parents[0] == $new.commits[0].sha) |
        {commits: ($old.commits + $new.commits), complete: $new.complete} |
        select((.commits | map(.sha) | unique | length) == (.commits | length))' \
        "$HISTORY_FILE" "$HISTORY_FILE.page" > "$HISTORY_FILE.tmp" || break
    else
      mv -f "$HISTORY_FILE.page" "$HISTORY_FILE.tmp" || return 2
    fi
    mv -f "$HISTORY_FILE.tmp" "$HISTORY_FILE" || return 2
    rm -f "$out" "$headers" "$HISTORY_FILE.page"
  done
  rm -f "$out" "$headers" "$HISTORY_FILE.page" "$HISTORY_FILE.tmp"
  [[ -f $HISTORY_FILE ]] && return 0
  return 2
}
# The latest merger can sit beneath one or more site landings. The caller loads
# the bounded history before either cadence check; no implicit Git history fetch.
merger_group() {
  [[ -f $BC/mirror.history/$1.json ]] || return 0
  jq -r '.commits | map(select((.parents | length) == 2 and
    (.message | split("\n")[0] | (test("^\\[(batch|site)\\] ") | not) and test("\\(#[0-9]+\\)$")))) |
    .[0] // empty | "\(.sha) \(.time)"' "$BC/mirror.history/$1.json"
}
merger_history_ok() {
  local my_y my_o my_sl my_idle my_d my_f
  merger_params || return 0
  yield_capped && return 0
  # This is cadence evidence only. A cached partial walk ages out even when main
  # stays still; it is NEVER evidence that a lost push is absent (recover_pushed).
  [[ -f $HISTORY_FILE ]] || return 1
  jq -e --argjson cutoff "$(( $(date +%s) - my_idle ))" \
    '.complete or (.commits[-1].time <= $cutoff)' "$HISTORY_FILE" >/dev/null ||
    [[ -n $(merger_group "$LIVE") ]]
}
# A lost push is recovered only on the first-parent chain, with this mirror's
# exact message/trailers and the receipt blobs still present at both commits.
recover_pushed() {
  local msg i line p meta commit parent
  local -a wanted=()
  local -A lines=() blobs=()
  parent=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" rev-parse "$PUSHED^") || return 2
  [[ $LIVE != "$parent" ]] || return 1
  mirror_history || return 2
  if ! jq -e --arg sha "$PUSHED" 'any(.commits[]; .sha == $sha)' "$HISTORY_FILE" >/dev/null; then
    jq -e --arg sha "$parent" 'any(.commits[]; .sha == $sha)' "$HISTORY_FILE" >/dev/null && return 1
    return 2
  fi
  msg=$(jq -er --arg sha "$PUSHED" '.commits[] | select(.sha == $sha) | .message' "$HISTORY_FILE") || return 2
  [[ ${msg%%$'\n'*} == "[site] ${#ADD[@]} files (claim $MID)" ]] || return 2
  while IFS= read -r line; do [[ -z $line ]] || lines[$line]=1; done <<< "$msg"
  for i in "${ADD[@]}"; do
    [[ -n ${lines["Mirrored: ${SEQ[$i]} ${PATHS[$i]} ${SHA[$i]}"]:-} &&
       -n ${lines["Land-audit: leanfast ${PATHS[$i]} ${ENV[$i]}"]:-} ]] || return 2
    wanted+=("${PATHS[$i]}")
  done
  (( ${#wanted[@]} )) || return 2
  # Two exact-path tree queries for the batch, never one Git process per receipt.
  for commit in "$PUSHED" "$LIVE"; do
    GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree "$commit" -- "${wanted[@]}" > "$BC/mirror.recovered-tree" || return 2
    blobs=()
    while IFS=$'\t' read -r meta p; do
      [[ $meta == '100644 blob '* ]] || return 2
      blobs[$p]=${meta#100644 blob }
    done < "$BC/mirror.recovered-tree"
    for i in "${ADD[@]}"; do [[ ${blobs[${PATHS[$i]}]:-} == "${BLOB[$i]}" ]] || return 2; done
  done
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
    line=$(GIT_NO_LAZY_FETCH=0 timeout -k 5 60 "${G[@]}" cat-file blob "$oid" 2>/dev/null) || return 2
  fi
  line=${line%%$'\n'*}
  read -r mode exp _ <<< "$line"
  [[ $mode == use && $exp =~ ^[0-9]{1,12}$ ]] && (( 10#$exp > $(date +%s) )) && return 0
  return 1
}
# switches on main as fetched: 0 the mirror may push, 3 it may not (and why, logged)
switches_ok() {
  local o p=0
  mirror_publisher_lanes "$LIVE" || p=$?
  if (( p == 0 )); then log ".github/publisher-lanes on main is use (the sole publisher lands): nothing pushed here"; return 3; fi
  if (( p == 2 )); then log ".github/publisher-lanes on main could not be read: nothing pushed"; return 3; fi
  o=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree "$LIVE" -- .github/land-audit-stop 2>/dev/null) || { log "main's tree could not be read: nothing pushed"; return 3; }
  [[ -z $o ]] || { log "the land audit stop (.github/land-audit-stop) is on main: no checking server's accept lands without the stock check"; return 3; }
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
declare -A MB=()
declare -a SEQ=() PATHS=() BLOB=() SHA=() ENV=() SENV=() PREREQS=() ACC=() ACCEPTANCE=() EXPIRES=() ADD=() ALREADY=() CONFLICT=() HELD=()
round() {
  local rc
  # (nothing of the previous round's is used again: a lost push of the previous round is found on main as "already")
  SEQ=(); PATHS=(); BLOB=(); SHA=(); ENV=(); SENV=(); PREREQS=(); ACC=(); ACCEPTANCE=(); EXPIRES=(); ADD=(); ALREADY=(); CONFLICT=(); HELD=(); C=""; PUSHED=""; MORE=0; GOT=0; DEFERRED=0
  BASIS_CHECK=(); BASIS_BUDGET_LIVE=""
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
  local skipped=0 why j row cf="$BC/mirror.content" b s r rseq rpath ctype rcs rcp rcv rcsha rcblob renv rsenv rsha rblob racc rpre rend rexp
  receipt_expiries "$BC/mirror.rows" > "$BC/mirror.expires" || return 1
  jq -r 'def s: if . == null then "" else tostring end;
    # lib/acceptshadow.ts normPrereqs / PRE_RE (only statement/reduction inputs).
    def prereqs:
      (if type == "array" then .
       elif type == "object" then to_entries | map({path: .key, blob: .value})
       else null end) as $ps
      | if $ps == null then "!invalid"
        elif all($ps[]; type == "object" and
          (.path | type == "string" and test("\\A(statements|reductions)/(?:[A-Za-z0-9_\u0027-][A-Za-z0-9_.\u0027-]*/){0,8}[A-Za-z0-9_.\u0027-]+\\.lean\\z") and (contains("..") | not)) and
          (.blob | type == "string" and test("\\A[0-9a-f]{40}\\z")))
        then $ps | map(.path) | unique | join(" ") else "!invalid" end;
    try (
      ((.receipt.record | strings | fromjson? | objects) // null) as $r
      | [ ((.seq | numbers | floor | tostring) // ""), ((.path | strings) // ""), (.content | type),
          (if $r == null then "-" else ($r.seq | s) end), ($r.path | s), ($r.verdict | s), ($r.sha256 | s),
          ($r.git_blob | s), (($r.snapshot_commit // $r.env_commit // .envCommit // .env_commit) | s), ($r.env_commit | s),
          (.sha256 | s), ((.gitBlob // .git_blob) | s),
          (((.acceptedAt // .accepted_at) | strings | sub("\\.[0-9]+Z$"; "Z") | fromdateiso8601? | floor | tostring) // ""),
          ($r.prereqs | prereqs), "END" ]
      | map(gsub("[\u001f\n\r]"; " ")) | join("\u001f")
    ) catch "-"' "$BC/mirror.rows" > "$BC/mirror.fields" || { log "the rows could not be read: nothing mirrored"; return 1; }
  # (mirror.rows and mirror.fields line by line together: one row each, jq -c output holds no newline)
  while IFS=$'\x1f' read -r rseq rpath ctype rcs rcp rcv rcsha rcblob renv rsenv rsha rblob racc rpre rend rexp <&3 && IFS= read -r row <&4 && IFS= read -r rexp <&5; do
    [[ $rend == END ]] || { log "a row that could not be parsed: skipped"; skipped=$(( skipped + 1 )); continue; }
    [[ $rseq =~ ^[1-9][0-9]{0,11}$ && $rpath =~ $SUB_RE ]] || { log "a row with no usable seq or path: skipped"; skipped=$(( skipped + 1 )); continue; }
    [[ $rcs != - ]] || { log "receipt $rseq ($rpath): no readable receipt record: skipped, left pending"; skipped=$(( skipped + 1 )); continue; }
    jq -j '.content | strings' <<< "$row" > "$cf" || { log "receipt $rseq: its bytes could not be read: skipped"; skipped=$(( skipped + 1 )); continue; }
    b=$("${G[@]}" hash-object -w -- "$cf") || b=""; s=$(sha256sum < "$cf" | cut -c1-64)
    r=$(skip_reason "$rseq" "$b")
    # Revalidate signed rows even for already-proved skips: the saved report is
    # retried only for its exact acceptance identity below.
    if [[ -n $r && $r != already_proved:* && $r != basis_changed ]]; then
      log "receipt $rseq ($rpath): $r (noted earlier in this job): skipped, left pending"
      skipped=$(( skipped + 1 )); continue
    fi
    why=""
    [[ $ctype == string ]] || why+="no content; "
    # hz1's counter is independent of the site's queue seq (lib/hzreceipt.ts).
    if ! jq -e '(.receipt.record | fromjson) as $r | .acceptance as $a |
        ($a | type == "object") and $a.seq == .seq and
        ($r.seq | type == "number" and . == floor and abs <= 9007199254740991) and
        $a.hzSeq == $r.seq and $a.hzKeyId == $r.key_id and $a.hzKeyId == .receipt.key_id and
        ($a.acceptedAt | type == "string" and length > 0 and length <= 40) and
        (($r.seq == .seq) or
         (($a.claim | type == "string" and test("^[A-Za-z0-9_]{8,64}$")) and
          ($r.client_batch_id | type == "string" and startswith($a.claim + "-") and
            (ltrimstr($a.claim + "-") | test("^(r[0-9]{1,6}-)?p[0-9]{1,6}$")))))' <<< "$row" >/dev/null 2>&1; then
      why+="receipt identity / claim binding differs; "
    fi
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
    SEQ+=("$rseq"); PATHS+=("$rpath"); BLOB+=("$b"); SHA+=("$s"); ENV+=("$renv"); SENV+=("$rsenv"); PREREQS+=("$rpre"); ACC+=("$racc"); EXPIRES+=("$rexp"); ACCEPTANCE+=("$(jq -c '.acceptance // null' <<< "$row")")
  done 3< "$BC/mirror.fields" 4< "$BC/mirror.rows" 5< "$BC/mirror.expires"
  rm -f "$cf"
  log "${#SEQ[@]} of $GOT pending files match their receipts ($skipped skipped)"
  (( ${#SEQ[@]} )) || return 0
  mirror
}

# Normalize the signed expires field to epoch milliseconds, as verifyReceipt accepts seconds,
# milliseconds or an ISO date. Invalid/missing values are expired, never permission to land.
receipt_expiries() {
  python3 -I - "$1" <<'PYEXP'
import datetime, json, math, sys
for line in open(sys.argv[1]):
    exp = 0
    try:
        value = json.loads(json.loads(line)["receipt"]["record"])["expires"]
        if type(value) is int and abs(value) <= 9007199254740991:
            exp = value if value > 1000000000000 else value * 1000
        elif isinstance(value, str):
            date = datetime.datetime.fromisoformat(value.replace("Z", "+00:00"))
            if date.tzinfo is None:
                date = date.replace(tzinfo=datetime.timezone.utc)
            exp = math.floor(date.timestamp() * 1000)
    except (KeyError, TypeError, ValueError, OverflowError):
        pass
    print(exp if 0 < exp <= 9007199254740991 else 0)
PYEXP
}

# Landed rows are recovered first. Unknown history cannot justify a definitive requeue.
retry_requeues() {
  local i reason
  [[ -s $BC/mirror.already-proved.jsonl ]] || return 0
  for (( i=0; i<${#SEQ[@]}; i++ )); do
    [[ -z ${RECOVERED[$i]:-} ]] || continue
    reason=$(jq -rs --argjson seq "${SEQ[$i]}" --argjson acceptance "${ACCEPTANCE[$i]}" \
      '[.[] | select(.seq == $seq and .acceptance == $acceptance)] | last | .reason // empty' \
      "$BC/mirror.already-proved.jsonl") || return 1
    [[ -n $reason ]] || continue
    HELD+=("$i")
    [[ -z ${RECOVERY_UNKNOWN[$i]:-} ]] || continue
    report_already_proved "$i" "$reason" retry || return 1
    (( ! KILL_STOP && ! REPORT_FAILED )) || return 0
  done
}

# Check the same review gate as site_batch.sh plan/accept_admit: new proofs, exact statement id,
# both review files at LIVE. An unreadable flag set holds; it never means unflagged.
review_on_live() {
  local i id rc unknown=0
  local -A held=()
  for i in "${HELD[@]}" "${ALREADY[@]}"; do held[$i]=1; done
  for (( i=0; i<${#SEQ[@]}; i++ )); do
    [[ -z ${held[$i]:-} && ${PATHS[$i]} == proofs/* && -z ${MB[${PATHS[$i]}]:-} ]] || continue
    id=${PATHS[$i]#proofs/}; id=${id%.lean}; rc=2
    # One unreadable flag set at LIVE holds every remaining proof: no re-read per row.
    (( unknown )) || { rc=0; flagged_on "$LIVE" "$id" || rc=$?; }
    (( rc != 2 )) || unknown=1
    (( rc != 1 )) || continue
    HELD+=("$i")
    if (( rc == 0 )); then log "receipt ${SEQ[$i]} (${PATHS[$i]}): flagged_in_review: left pending"
    else log "receipt ${SEQ[$i]} (${PATHS[$i]}): flags_unknown: left pending"; fi
  done
}

# Called when planning AND after all waits/site checks, immediately before each push.
# ALREADY holds completed landings; a later expiry cannot undo them.
expiry_on_live() {
  local i now
  local -A held=()
  now=$(python3 -I -c 'import time; print(time.time_ns() // 1000000)') || return 1
  for i in "${HELD[@]}" "${ALREADY[@]}"; do held[$i]=1; done
  for (( i=0; i<${#SEQ[@]}; i++ )); do
    [[ -z ${held[$i]:-} ]] || continue
    (( ${EXPIRES[$i]:-0} <= now )) || continue
    HELD+=("$i")
    if [[ -n ${RECOVERY_UNKNOWN[$i]:-} || ${MB[${PATHS[$i]}]:-} == "${BLOB[$i]}" ]]; then
      log "receipt ${SEQ[$i]}: receipt expired but earlier landing unresolved: left pending"; continue
    fi
    report_already_proved "$i" "receipt expired" || return 1
    (( ! KILL_STOP && ! REPORT_FAILED )) || return 0
  done
}

# Recover reports across workflow turnover using the existing bounded first-parent API history.
# A candidate must be an actual bot mirror commit that changed this path to the signed blob.
# Missing history/trees is inconclusive, never permission to requeue an earlier landing.
declare -A RECOVERED=() RECOVERY_UNKNOWN=()
recover_landings() {
  local i seq path sha c parent blob before meta author email committer cemail subject complete=0
  local -A wanted=() history=() checked=()
  RECOVERED=(); RECOVERY_UNKNOWN=()
  for (( i=0; i<${#SEQ[@]}; i++ )); do wanted[${SEQ[$i]}]=$i; done
  if ! mirror_history "${SENV[@]}"; then
    for (( i=0; i<${#SEQ[@]}; i++ )); do
      [[ ${SENV[$i]} == "$LIVE" ]] || RECOVERY_UNKNOWN[$i]=1
    done
    return 0
  fi
  jq -e '.complete' "$HISTORY_FILE" >/dev/null && complete=1
  while IFS= read -r c; do history[$c]=1; done < <(jq -r '.commits[].sha' "$HISTORY_FILE")
  jq -r '.commits | reverse[] | select((.parents | length) == 1) as $c |
    select($c.message | split("\n")[0] | test("^\\[site\\] [0-9]+ files \\(claim m[0-9]+\\)$")) |
    $c.message | split("\n")[] | select(test("^Mirrored: [0-9]+ [^ ]+ [0-9a-f]{64}$")) |
    split(" ") | [.[1], .[2], .[3], $c.sha, $c.parents[0]] | @tsv' "$HISTORY_FILE" > "$BC/mirror.candidates" || return 1
  while IFS=$'\t' read -r seq path sha c parent; do
    [[ -n ${wanted[$seq]+x} ]] || continue; i=${wanted[$seq]}
    [[ -z ${RECOVERED[$i]:-} && $path == "${PATHS[$i]}" && $sha == "${SHA[$i]}" ]] || continue
    if [[ -z ${checked[$c]:-} ]]; then
      if ! basis_recover "$c" || ! basis_recover "$parent"; then
        RECOVERY_UNKNOWN[$i]=1; continue
      fi
      meta=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" show -s --format='%an%x1f%ae%x1f%cn%x1f%ce%x1f%s' "$c") || {
        RECOVERY_UNKNOWN[$i]=1; continue;
      }
      IFS=$'\x1f' read -r author email committer cemail subject <<< "$meta"
      checked[$c]=no
      if [[ $author == "$BOT_NAME" && $email == "$BOT_EMAIL" && $committer == "$BOT_NAME" && $cemail == "$BOT_EMAIL" &&
            $subject =~ ^\[site\]\ [0-9]+\ files\ \(claim\ m[0-9]+\)$ ]]; then checked[$c]=yes; fi
    fi
    [[ ${checked[$c]:-} == yes ]] || continue
    blob=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree "$c" -- "$path") || { RECOVERY_UNKNOWN[$i]=1; continue; }
    [[ $blob == "100644 blob ${BLOB[$i]}"$'\t'"$path" ]] || continue
    before=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree "$parent" -- "$path") || { RECOVERY_UNKNOWN[$i]=1; continue; }
    [[ $before != "$blob" ]] || continue
    RECOVERED[$i]=$c; unset 'RECOVERY_UNKNOWN[$i]'
  done < "$BC/mirror.candidates"
  if (( ! complete )); then
    for (( i=0; i<${#SEQ[@]}; i++ )); do
      [[ -z ${RECOVERED[$i]:-} && -z ${history[${SENV[$i]:-missing}]:-} && ${SENV[$i]} != "$LIVE" ]] || continue
      RECOVERY_UNKNOWN[$i]=1
    done
  fi
}

# The files in ADD on main as LIVE: a commit (C), or none when every file is there already.
# Index construction reads no blobs; the separate exact-parent recheck reads only selected inputs:
# the index from main's trees, main's blob ids from it, write-tree --missing-ok, every step with GIT_NO_LAZY_FETCH=1.
plan_on_live() {
  local i idx onmain
  ADD=(); ALREADY=(); CONFLICT=(); HELD=()
  idx="$BC/mirror.index"; rm -f "$idx"
  GIT_NO_LAZY_FETCH=1 GIT_INDEX_FILE=$idx "${G[@]}" read-tree "$LIVE" || { rm -f "$idx"; return 1; }
  # main's blob at each path, from the index (one pass over it; no blob read)
  # (the paths are SUB_RE's, never quoted by ls-files; a quoted path of main's is not one of them)
  printf '%s\n' "${PATHS[@]}" > "$BC/mirror.want"
  onmain=$(GIT_NO_LAZY_FETCH=1 GIT_INDEX_FILE=$idx "${G[@]}" ls-files -s -- proofs statements reductions |
    awk -F'\t' 'FNR == NR { W[$0] = 1; next } ($2 in W) { split($1, m, " "); print $2 "\t" m[2] }' "$BC/mirror.want" -) || { rm -f "$idx"; return 1; }
  MB=()
  while IFS=$'\t' read -r p b; do [[ -n $p ]] && MB[$p]=$b; done <<< "$onmain"
  recover_landings || { rm -f "$idx"; return 1; }
  for (( i=0; i<${#SEQ[@]}; i++ )); do
    [[ -z ${RECOVERED[$i]:-} ]] || ALREADY+=("$i")
  done
  retry_requeues || { rm -f "$idx"; return 1; }
  (( ! KILL_STOP && ! REPORT_FAILED )) || { C=""; rm -f "$idx"; return 0; }
  basis_on_live || { rm -f "$idx"; return 1; }
  (( ! KILL_STOP && ! REPORT_FAILED )) || { C=""; rm -f "$idx"; return 0; }
  expiry_on_live || { rm -f "$idx"; return 1; }
  (( ! KILL_STOP && ! REPORT_FAILED )) || { C=""; rm -f "$idx"; return 0; }
  review_on_live || { rm -f "$idx"; return 1; }
  recheck_on_live || { rm -f "$idx"; return 1; }
  (( ! KILL_STOP && ! REPORT_FAILED )) || { C=""; rm -f "$idx"; return 0; }
  declare -A HD=(); for i in "${HELD[@]}"; do HD[$i]=1; done
  for (( i = 0; i < ${#SEQ[@]}; i++ )); do
    [[ -z ${HD[$i]:-} && -z ${RECOVERED[$i]:-} ]] || continue
    if [[ -z ${MB[${PATHS[$i]}]:-} ]]; then ADD+=("$i")
    elif [[ ${MB[${PATHS[$i]}]} == "${BLOB[$i]}" ]]; then ALREADY+=("$i")
    else CONFLICT+=("$i"); fi
  done
  basis_batch || { rm -f "$idx"; return 1; }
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
# Return only the observed acceptance to the site queue; never infer a new identity on retry.
report_already_proved() {  # index, reason, optional retry of saved evidence
  local i=$1 reason=$2 rc=0
  if [[ ${3:-} != retry ]]; then
    jq -nc --argjson seq "${SEQ[$i]}" --arg path "${PATHS[$i]}" --arg blob "${BLOB[$i]}" --arg reason "$reason" --arg main "$LIVE" --argjson acceptance "${ACCEPTANCE[$i]}" \
    '{seq:$seq,path:$path,blob:$blob,reason:$reason,main:$main,acceptance:$acceptance}' >> "$BC/mirror.already-proved.jsonl" || return 1
  fi
  queue_api "$(jq -nc --argjson seq "${SEQ[$i]}" --argjson acceptance "${ACCEPTANCE[$i]}" --arg reason "$reason" \
    '{action:"mirror_requeue",seqs:[$seq],acceptances:[$acceptance],reason:$reason}')" > /dev/null || rc=$?
  if (( rc == 0 )); then
    log "receipt ${SEQ[$i]} (${PATHS[$i]}): $reason: requeue report acknowledged; never mirrored"
  else
    REPORT_FAILED=1; CURSOR=0; save_cursor
    if (( rc == 4 )); then
      KILL_STOP=1
      log "the site refused the requeue (kill switch: $(killed)); nothing more pushed"
    else
      log "receipt ${SEQ[$i]} (${PATHS[$i]}): $reason: requeue report failed; never mirrored, retry next pass"
      echo "::warning title=Accept mirror requeue::receipt ${SEQ[$i]} requeue report failed; retry next pass"
    fi
  fi
}
# Same lint/length rules as the checker, staged from the exact commit-tree parent.
# Already-present identical bytes are recovered via the existing mirrored path.
recheck_on_live() {
  local i reason winner rc=0
  local -A held=()
  local -a candidates=()
  for i in "${HELD[@]}" "${ALREADY[@]}"; do held[$i]=1; done
  for (( i=0; i<${#SEQ[@]}; i++ )); do
    [[ -z ${held[$i]:-} && ${MB[${PATHS[$i]}]:-} != "${BLOB[$i]}" ]] || continue
    candidates+=("$i")
  done
  (( ${#candidates[@]} )) || return 0
  for i in "${candidates[@]}"; do printf '%s\t%s\t%s\t%s\n' "$i" "${PATHS[$i]}" "${BLOB[$i]}" "${SEQ[$i]}"; done |
    jq -Rn '[inputs | split("\t") | {index: (.[0] | tonumber), path: .[1], blob: .[2], seq: (.[3] | tonumber)}]' > "$BC/mirror.recheck-input.json" || return 1
  timeout -k 5 180 python3 -I "$ROOT/tools/landing_recheck.py" "$WS" "$LIVE" "$BC/mirror.recheck-input.json" \
    > "$BC/mirror.recheck.json" 2> "$BC/mirror.recheck.err" || rc=$?
  if (( rc )) || ! jq -es --slurpfile input "$BC/mirror.recheck-input.json" '
      length == 1 and (.[0] | type == "array" and (map(.index) == ($input[0] | map(.index))) and
      all(.[]; has("held_by") and (.held_by == null or
        (.held_by as $winner | .reason == null and .index != $winner and
          any($input[0][]; .index == $winner)))) and
      all(.[]; .reason == null or (.reason | type == "string" and startswith("already_proved:") and
        length <= 240 and (test("[\u0000-\u001f\u007f]") | not))))' "$BC/mirror.recheck.json" >/dev/null; then
    HELD+=("${candidates[@]}")
    for i in "${candidates[@]}"; do basis_hold "$i"; done
    log "already-proved recheck unavailable on ${LIVE:0:12}: left pending"
    return 0
  fi
  while IFS=$'\t' read -r i winner; do
    HELD+=("$i"); basis_hold "$i"
    log "receipt ${SEQ[$i]} (${PATHS[$i]}): batch already-proved conflict with receipt ${SEQ[$winner]} (${PATHS[$winner]}): left pending until a later exact-parent recheck"
  done < <(jq -r '.[] | select(.held_by != null) | [.index, .held_by] | @tsv' "$BC/mirror.recheck.json")
  while IFS=$'\t' read -r i reason; do
    HELD+=("$i")
    if [[ -n ${RECOVERY_UNKNOWN[$i]:-} ]]; then
      log "receipt ${SEQ[$i]}: $reason but landing history incomplete: left pending"; continue
    fi
    skip_note "${SEQ[$i]}" "${BLOB[$i]}" "$reason"
    report_already_proved "$i" "$reason" || return 1
    (( ! KILL_STOP && ! REPORT_FAILED )) || break
  done < <(jq -r '.[] | select(.reason != null) | [.index, .reason] | @tsv' "$BC/mirror.recheck.json")
}
# The signed env_commit must be an ancestor of LIVE, with identical watched tree entries. No blobs are read.
# Proven ancestral watched tree changes requeue unlanded rows; unresolved landings/ancestry stay pending.
declare -F catalogue_files > /dev/null || catalogue_files() {
  local id=${1##*/}; id=${id%.lean}
  while [[ $id =~ ^(.+)\.R[0-9]+(\.H[0-9]+)?$ ]]; do id=${BASH_REMATCH[1]}; done
  [[ -n $id ]] || return 1
  printf 'content/proposals/%s.json\ncontent/physics/problems/%s.json\n' "$id" "$id"
}
BASIS_RULES=(tools/lint.py tools/landing_recheck.py tools/prooflen.py data/twins.json data/catalog.json data/extra.json data/extra2.json data/extra3.json.gz
  data/placeholders.json data/cs_lean.json tools/check.sh tools/oma_guard.lean tools/oma_audit.lean tools/oma_stage.lean
  tools/step-disproofs-enabled tools/proof_checkout.py)
# Recovery never interprets absence/non-ancestry as a definitive negative. Only an ancestral watched tree diff
# enters the job's basis skip list; holds never expire.
BASIS_ENV_S=$(num "${ACCEPT_MIRROR_ENV_S:-}" 60 1 3600)
# Shared compare allowance, its kill grace, and one full env attempt; never shrink the old minimum.
BASIS_NETWORK_S=$((90 + 5 + BASIS_ENV_S))
(( BASIS_NETWORK_S >= 120 )) || BASIS_NETWORK_S=120
declare -A BASIS_CHECK=() BASIS_TREE=() BASIS_WATCHED=() BASIS_WATCH_ERROR=() BASIS_REASON=()
declare -A BASIS_MODULES=() BASIS_HELD_AT=()
# Scheduling only: $BC lasts for this job, never restored/saved across jobs. No row is skipped by this set.
declare -A BASIS_FAILED=() COMPARE_FAILED=()
if [[ -f $BC/mirror.basis-failed ]]; then
  while IFS= read -r e; do
    [[ ! $e =~ ^[0-9a-f]{40}$ ]] || BASIS_FAILED[$e]=1
  done < "$BC/mirror.basis-failed"
fi
if [[ -f $BC/mirror.compare-failed ]]; then
  while IFS= read -r e; do
    [[ ! $e =~ ^[0-9a-f]{40}$ ]] || COMPARE_FAILED[$e]=1
  done < "$BC/mirror.compare-failed"
fi
# Job-local results include failures: at most one request per (env, LIVE), even across
# rounds and script invocations. A new job starts with a fresh BC. No age-based skips.
COMPARE_REPO=${GITHUB_REPOSITORY:-}
if [[ -z $COMPARE_REPO && ${origin_url:-} =~ ^https://github\.com/([^/]+/[^/]+)$ ]]; then
  COMPARE_REPO=${BASH_REMATCH[1]%.git}
fi
COMPARE_API=${GITHUB_API_URL:-https://api.github.com}
COMPARE_DIR="$BC/mirror.compare/$COMPARE_REPO"
declare -A BASIS_COMPARE=()
COMPARE_STOP=0
compare_paused() {
  local until=0
  [[ ! -f $BC/mirror.api-until ]] || read -r until < "$BC/mirror.api-until"
  [[ $until =~ ^[0-9]{1,12}$ ]] || until=0
  (( COMPARE_STOP || $(date +%s) < until ))
}
compare_rate_limit() {  # HTTP status, curl headers; shared by all GitHub API reads
  [[ $1 == 403 || $1 == 429 ]] || return 0
  local until
  until=$(python3 -I - "$2" "$(date +%s)" <<'PYRATE'
import email.utils, math, pathlib, sys
now = int(sys.argv[2]); times = []; reset = None; exhausted = False
for line in pathlib.Path(sys.argv[1]).read_text(errors="replace").splitlines():
    key, sep, value = line.partition(":")
    if not sep: continue
    try:
        if key.lower() == "retry-after":
            value = value.strip()
            times.append(now + int(value) if value.isdecimal() else math.ceil(email.utils.parsedate_to_datetime(value).timestamp()))
        elif key.lower() == "x-ratelimit-reset": reset = int(value.strip())
        elif key.lower() == "x-ratelimit-remaining": exhausted = value.strip() == "0"
    except (ValueError, TypeError, OverflowError): pass
if exhausted and reset is not None: times.append(reset)
print(max([now + 1, *times]) if times else now + 60)
PYRATE
  ) || until=$(( $(date +%s) + 60 ))
  printf '%s\n' "$until" > "$BC/mirror.api-until" || return 2
  (( COMPARE_STOP )) || log "GitHub HTTP $1: API calls stopped; unproven envs held this pass, retry after epoch $until (job-local)"
  COMPARE_STOP=1
}
compare_proven() {  # cache only, never a request
  [[ ${BASIS_COMPARE[$1:$2]:-} == proven ]] ||
    [[ -f $COMPARE_DIR/$1:$2 && $(< "$COMPARE_DIR/$1:$2") == proven ]]
}
basis_advance() {  # Transfer proven ancestry only; watched-tree checks still run against the new LIVE.
  local old="" e
  local -a proven=()
  [[ ! -f $COMPARE_DIR/live ]] || read -r old < "$COMPARE_DIR/live"
  if [[ $old =~ ^[0-9a-f]{40}$ && $old != "$LIVE" ]]; then
    for e; do compare_proven "$e" "$old" && proven+=("$e"); done
    if (( ${#proven[@]} )) && basis_compare "$old"; then
      for e in "${proven[@]}"; do
        printf '%s\n' proven > "$COMPARE_DIR/$e:$LIVE.tmp" &&
          mv -f "$COMPARE_DIR/$e:$LIVE.tmp" "$COMPARE_DIR/$e:$LIVE" || return 1
        BASIS_COMPARE[$e:$LIVE]=proven
        compare_clear_failure "$e" || return 1
      done
    fi
  fi
  return 0
}
basis_clear_failure() {
  [[ -n ${BASIS_FAILED[$1]:-} ]] || return 0
  local e
  { for e in "${!BASIS_FAILED[@]}"; do [[ $e == "$1" ]] || printf '%s\n' "$e"; done; } > "$BC/mirror.basis-failed.tmp" &&
    mv "$BC/mirror.basis-failed.tmp" "$BC/mirror.basis-failed" || return 1
  unset 'BASIS_FAILED[$1]'
}
compare_clear_failure() {
  [[ -n ${COMPARE_FAILED[$1]:-} ]] || return 0
  local e
  { for e in "${!COMPARE_FAILED[@]}"; do [[ $e == "$1" ]] || printf '%s\n' "$e"; done; } > "$BC/mirror.compare-failed.tmp" &&
    mv "$BC/mirror.compare-failed.tmp" "$BC/mirror.compare-failed" || return 1
  unset 'COMPARE_FAILED[$1]'
}
basis_hold() {
  BASIS_HELD_AT[${SEQ[$1]}:${BLOB[$1]}]=${ACC[$1]:-}
}
basis_summary() {
  local now at age count=0 oldest=0
  now=$(date +%s)
  for at in "${BASIS_HELD_AT[@]}"; do
    # Unknown/invalid acceptance dates cannot establish a hold's age.
    [[ $at =~ ^[0-9]{1,12}$ ]] || continue
    (( 10#$at >= 946684800 && 10#$at <= now )) || continue
    age=$((now - 10#$at))
    (( age <= 86400 )) || count=$((count + 1))
    (( age <= oldest )) || oldest=$age
  done
  log "held_over_24h=$count oldest_held_h=$((oldest / 3600))"
}
BASIS_LEFT=$BASIS_NETWORK_S; BASIS_BUDGET_LIVE=""; BASIS_COMPARE_LEFT=90
unset GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_OBJECT_DIRECTORY
trap 'basis_summary' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
basis_cap() {  # requested seconds -> BASIS_CAP; keep a minute for the final site check/push
  BASIS_CAP=$1
  (( BASIS_CAP <= BASIS_LEFT )) || BASIS_CAP=$BASIS_LEFT
  local left
  if (( deadline > 0 )); then
    left=$(( deadline - $(date +%s) - 65 ))
    (( BASIS_CAP <= left )) || BASIS_CAP=$left
  fi
  (( BASIS_CAP >= 0 )) || BASIS_CAP=0
}
basis_charge() {
  BASIS_LEFT=$(( BASIS_LEFT - ($(date +%s) - $1) ))
  (( BASIS_LEFT > 0 )) || BASIS_LEFT=0
}
basis_tree() {
  if [[ -z ${BASIS_TREE[$1]:-} ]]; then
    GIT_NO_LAZY_FETCH=1 "${G[@]}" cat-file -e "$1^{tree}" 2>/dev/null || return 1
  fi
  basis_clear_failure "$1" || return 1
  BASIS_TREE[$1]=1
}
basis_budget() {
  if [[ $BASIS_BUDGET_LIVE != "$LIVE" ]]; then
    BASIS_LEFT=$BASIS_NETWORK_S; BASIS_COMPARE_LEFT=90; BASIS_BUDGET_LIVE=$LIVE
  fi
}
basis_compare() {  # $1 BASE=env, HEAD=LIVE; only a validated ahead/identical proves ancestry
  local e=$1 key=$1:$LIVE cached result=inconclusive code t0 spent cap out headers
  BASIS_COMPARE_RESULT=inconclusive
  [[ $e =~ ^[0-9a-f]{40}$ && $LIVE =~ ^[0-9a-f]{40}$ &&
     $COMPARE_REPO =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ && $COMPARE_REPO != *..* ]] || return 2
  if [[ -n ${BASIS_COMPARE[$key]:-} && ${BASIS_COMPARE[$key]} != rate_limited ]]; then
    BASIS_COMPARE_RESULT=${BASIS_COMPARE[$key]}
    [[ $BASIS_COMPARE_RESULT == proven ]] && compare_clear_failure "$e"; return
  fi
  mkdir -p "$COMPARE_DIR" || return 2
  cached="$COMPARE_DIR/$key"
  if [[ -f $cached && $(< "$cached") == rate_limited ]] && ! compare_paused; then
    rm -f "$cached"; unset 'BASIS_COMPARE[$key]'
  fi
  if [[ -f $cached ]]; then
    read -r result < "$cached" || result=inconclusive
    case $result in proven|behind|diverged|inconclusive|rate_limited) ;; *) result=inconclusive ;; esac
  else
    compare_paused && { BASIS_COMPARE_RESULT=rate_limited; return 2; }
    basis_budget
    # Ninety seconds for all compares, with a full env attempt still reserved. The
    # overall deadline applies to each call; cache hits require no network budget.
    cap=$BASIS_COMPARE_LEFT; (( cap <= 30 )) || cap=30
    (( cap <= BASIS_LEFT - BASIS_ENV_S )) || cap=$((BASIS_LEFT - BASIS_ENV_S))
    basis_cap "$cap"; (( BASIS_CAP > 0 )) || { BASIS_COMPARE_RESULT=budget; return 2; }
    # Mark attempted BEFORE curl: a killed process must not repeat a request on restart.
    printf '%s\n' inconclusive > "$cached.tmp" && mv -f "$cached.tmp" "$cached" || return 2
    out="$BC/mirror.compare-response"; headers="$out.headers"; : > "$headers"; t0=$(date +%s)
    # -q ignores curlrc (including retry/verbose settings). The token is read from
    # stdin, never argv or logs. No redirects: credentials stay on this API host.
    code=$(printf 'Authorization: Bearer %s\n' "${GH_TOKEN:-}" |
      timeout -k 5 "$BASIS_CAP" curl -q -s --max-time "$BASIS_CAP" --header @- \
        --header 'Accept: application/vnd.github+json' --dump-header "$headers" --output "$out" --write-out '%{http_code}' \
        "$COMPARE_API/repos/$COMPARE_REPO/compare/$e...$LIVE?per_page=1&page=2" 2>/dev/null) || code=000
    if [[ $code == 200 ]]; then
      result=$(jq -ers --arg env "$e" --arg live "$LIVE" '
        if length != 1 then error("response count") else .[0] end |
        if type != "object" then error("response type") else . end |
        .status as $s | .merge_base_commit.sha as $m | .behind_by as $b |
        if ($m | type) != "string" or ($b | type) != "number" then error("fields")
        elif ($m | test("^[0-9a-f]{40}$") | not) or $b < 0 or ($b | floor) != $b then error("fields")
        elif $s == "ahead" and $m == $env and $b == 0 and $env != $live then "proven"
        elif $s == "identical" and $m == $env and $b == 0 and $env == $live then "proven"
        elif $s == "behind" and $m == $live and $b > 0 and $env != $live then "behind"
        elif $s == "diverged" and $b > 0 and $env != $live then "diverged"
        else error("inconsistent comparison") end' "$out" 2>/dev/null) || result=inconclusive
    fi
    if [[ $code == 403 || $code == 429 ]]; then
      compare_rate_limit "$code" "$headers" || return 2
      result=rate_limited
    fi
    rm -f "$out" "$headers"
    spent=$(( $(date +%s) - t0 )); (( spent >= 0 )) || spent=0
    BASIS_LEFT=$((BASIS_LEFT - spent)); (( BASIS_LEFT >= 0 )) || BASIS_LEFT=0
    BASIS_COMPARE_LEFT=$((BASIS_COMPARE_LEFT - spent)); (( BASIS_COMPARE_LEFT >= 0 )) || BASIS_COMPARE_LEFT=0
    # Full-cap failures lower priority on later LIVEs/passes, never retry eligibility.
    # Budget skips and attempts shortened by budget/deadline cannot demote an env.
    if [[ $result != proven && $result != rate_limited && -z ${COMPARE_FAILED[$e]:-} ]] && (( BASIS_CAP >= 30 )); then
      printf '%s\n' "$e" >> "$BC/mirror.compare-failed" || return 2
      COMPARE_FAILED[$e]=1
    fi
    printf '%s\n' "$result" > "$cached.tmp" && mv -f "$cached.tmp" "$cached" || result=inconclusive
  fi
  BASIS_COMPARE[$key]=$result; BASIS_COMPARE_RESULT=$result
  [[ $result == proven ]] && compare_clear_failure "$e"
}
basis_recover() {
  local e=$1 t0 rc=0 lock
  basis_tree "$e" && return 0
  basis_cap "$BASIS_ENV_S"; (( BASIS_CAP > 0 )) || return 2
  t0=$(date +%s)
  # This workspace is owned by this serial mirror. timeout has reaped the fetch before lock recovery.
  lock=$("${G[@]}" rev-parse --git-path shallow.lock) || return 2
  [[ $lock == /* ]] || lock=$WS/$lock
  GIT_NO_LAZY_FETCH=1 timeout -k 5 "$BASIS_CAP" "${G[@]}" -c fetch.negotiationAlgorithm=noop \
    fetch -q --no-tags --depth=1 --filter=blob:none --no-write-fetch-head origin "$e" 2>/dev/null || rc=$?
  basis_charge "$t0"
  if (( rc == 0 )) && basis_tree "$e"; then return 0; fi
  rm -f -- "$lock"
  # A timeout on a shortened budget/deadline is no evidence of an unhealthy env.
  # Full timeouts and non-timeout failures move it behind untried envs.
  if (( BASIS_CAP >= BASIS_ENV_S || (rc != 124 && rc != 137) )) && [[ -z ${BASIS_FAILED[$e]:-} ]]; then
    BASIS_FAILED[$e]=1
    printf '%s\n' "$e" >> "$BC/mirror.basis-failed"
  fi
  return 2
}
basis_module() {
  local name=${1#*/} prefix LC_ALL=C
  BASIS_MODULE=""
  # check.sh copy_library only copies top-level .lean files.
  [[ $name != */* ]] || return 0
  case $1 in
    statements/*.lean) prefix=OMAStatements.S_ ;;
    reductions/*.lean) prefix=OMAReductions.R_ ;;
    *) return 0 ;;
  esac
  if [[ -n ${BASIS_MODULES[$1]+x} ]]; then BASIS_MODULE=${BASIS_MODULES[$1]}; return 0; fi
  name=${name%.lean}
  # Exact per-character normalization from tools/check.sh:107. Printable ASCII has a Bash fast path;
  # Python handles Unicode characters (an em dash is ONE underscore even under LC_ALL=C).
  if [[ $name == *[![:print:]]* ]]; then
    name=$(python3 -I -c 'import re, sys; print(re.sub(r"[^A-Za-z0-9]", "_", sys.argv[1]))' "$name") || return 1
  else name=${name//[^A-Za-z0-9]/_}; fi
  BASIS_MODULE=$prefix$name; BASIS_MODULES[$1]=$BASIS_MODULE
}
basis_on_live() {
  local i e why f chg pre p depth rc label key at tier order now reason changed
  local -a watched=()
  local -A finalized=() OLDEST=() CHANGED=() CHANGED_MODULE=() DIFF_ERROR=()
  for i in "${ALREADY[@]}" "${HELD[@]}"; do finalized[$i]=1; done
  basis_budget
  now=$(date +%s)
  for (( i = 0; i < ${#SEQ[@]}; i++ )); do
    [[ -z ${finalized[$i]:-} ]] || continue
    [[ ${PREREQS[$i]:-} != '!invalid' ]] || continue
    e=${SENV[$i]:-}; [[ $e =~ ^[0-9a-f]{40}$ ]] || continue
    at=${ACC[$i]:-}
    if [[ ! $at =~ ^[0-9]{1,12}$ ]] || (( 10#$at < 946684800 || 10#$at > now + 86400 )); then
      at=$now
    else at=$(( 10#$at )); fi
    if [[ -z ${OLDEST[$e]+x} ]] || (( at < OLDEST[$e] )); then OLDEST[$e]=$at; fi
  done
  order=$(for e in "${!OLDEST[@]}"; do
    tier=0; [[ -z ${BASIS_FAILED[$e]:-} && -z ${COMPARE_FAILED[$e]:-} ]] || tier=1
    printf '%s %s %s\n' "$tier" "${OLDEST[$e]}" "$e"
  done | sort -k1,1n -k2,2n -k3,3) || return 1
  if (( ${#OLDEST[@]} )); then basis_advance "${!OLDEST[@]}" || return 1; fi
  # Compare all distinct envs first; either full compare or tree failures lower priority.
  while read -r tier at e; do
    [[ -n $e ]] || continue
    basis_compare "$e" || :
    BASIS_CHECK[$e:$LIVE]=2; BASIS_REASON[$e]=compare_$BASIS_COMPARE_RESULT
  done <<< "$order"
  # Keep the previous transitive anchor until this page proves at least one env
  # against LIVE (a budget/rate-limit hold or a disjoint cursor page proves none).
  for e in "${!OLDEST[@]}"; do
    compare_proven "$e" "$LIVE" || continue
    printf '%s\n' "$LIVE" > "$COMPARE_DIR/live.tmp" &&
      mv -f "$COMPARE_DIR/live.tmp" "$COMPARE_DIR/live" || return 1
    break
  done
  while read -r tier at e; do
    [[ -n $e ]] || continue
    key=$e:$LIVE
    [[ ${BASIS_COMPARE[$key]:-} == proven ]] || continue
    if ! basis_tree "$e"; then
      basis_cap "$BASIS_ENV_S"
      if (( BASIS_CAP == 0 )); then BASIS_REASON[$e]=budget; continue; fi
      if ! basis_recover "$e"; then BASIS_REASON[$e]=tree_unavailable; continue; fi
    fi
    BASIS_CHECK[$key]=0
  done <<< "$order"
  # One diff per proven ancestral env/LIVE. Against a stale or unrelated LIVE, a difference
  # cannot establish that main changed after the check; leave those rows inconclusive.
  for e in "${!OLDEST[@]}"; do
    [[ ${BASIS_CHECK[$e:$LIVE]:-2} == 0 ]] || continue
    if GIT_NO_LAZY_FETCH=1 "${G[@]}" diff-tree -r --no-renames --no-commit-id --name-only -z "$e" "$LIVE" -- \
        content/proposals content/physics/problems statements reductions "${BASIS_RULES[@]}" tools/large_proofs.txt > "$BC/mirror.basis-diff" 2>/dev/null; then
      while IFS= read -r -d '' p; do
        [[ -n $p ]] || continue
        while :; do
          CHANGED[$e:$p]=1
          basis_module "$p" || { DIFF_ERROR[$e]=1; break; }
          [[ -z $BASIS_MODULE ]] || CHANGED_MODULE[$e:$BASIS_MODULE]=$p
          [[ $p == */* ]] || break
          p=${p%/*}
        done
      done < "$BC/mirror.basis-diff"
    else DIFF_ERROR[$e]=1; fi
  done
  for (( i = 0; i < ${#SEQ[@]}; i++ )); do
    [[ -z ${finalized[$i]:-} ]] || continue
    e=${SENV[$i]:-}; why=""; changed=0
    if [[ ! $e =~ ^[0-9a-f]{40}$ ]]; then why="the receipt has no signed env_commit of 40 hex"
    elif [[ ${PREREQS[$i]:-} == '!invalid' ]]; then why="malformed signed prereqs: expected safe statement/reduction paths and 40-hex blobs"
    else
        key=${SEQ[$i]}:${BLOB[$i]}
        watched=()
        if [[ -n ${BASIS_WATCHED[$key]+x} ]]; then
          while IFS= read -r p; do [[ -z $p ]] || watched+=("$p"); done <<< "${BASIS_WATCHED[$key]}"
          why=${BASIS_WATCH_ERROR[$key]:-}
        else
          # Capture helper output without a per-row/per-hop subshell. Helpers still fail closed.
          catalogue_files "${PATHS[$i]}" > "$BC/mirror.watch" 2>/dev/null || why="catalogue_files failed: the basis could not be read"
          f=$(< "$BC/mirror.watch")
          if [[ -z $why ]]; then
            [[ $f =~ [^[:space:]] ]] || why="catalogue_files failed (empty output): the basis could not be read"
          fi
          watched=()
          while IFS= read -r p; do [[ -n $p ]] && watched+=("$p"); done <<< "$f"
          p=${PATHS[$i]}; depth=0
          while [[ -z $why ]]; do
            rc=0; prerequisite_of "$p" > "$BC/mirror.watch" 2>/dev/null || rc=$?
            pre=$(< "$BC/mirror.watch")
            if (( rc )); then
              if (( rc != 1 )) || [[ $p != statements/* ]]; then why="prerequisite_of failed for $p: the basis could not be read"; fi
              break
            fi
            [[ -n $pre && $pre != "$p" ]] || { why="prerequisite_of failed for $p (empty or self-loop): the basis could not be read"; break; }
            (( depth < 32 )) || { why="the prerequisite chain exceeds 32 hops: the basis could not be read"; break; }
            watched+=("$pre"); p=$pre; depth=$(( depth + 1 ))
          done
          # The signed paths are already validated before signature verification.
          for pre in ${PREREQS[$i]:-}; do watched+=("$pre"); done
          watched+=("${BASIS_RULES[@]}")
          [[ ${PATHS[$i]} != proofs/* ]] || watched+=(tools/large_proofs.txt)
          printf -v f '%s\n' "${watched[@]}"
          BASIS_WATCHED[$key]=$f; BASIS_WATCH_ERROR[$key]=$why
        fi
        chg=""
        if [[ -z $why && -n ${DIFF_ERROR[$e]:-} ]]; then why="diff-tree failed: the basis could not be read"; fi
        for p in "${watched[@]}"; do
          [[ -z $why ]] || break
          if [[ -n ${CHANGED[$e:$p]:-} ]]; then chg+="$p "
          else
            basis_module "$p" || { why="module normalization failed: the basis could not be read"; break; }
            if [[ -n $BASIS_MODULE && -n ${CHANGED_MODULE[$e:$BASIS_MODULE]:-} ]]; then
              chg+="${CHANGED_MODULE[$e:$BASIS_MODULE]} "
            fi
          fi
        done
        if [[ -z $why && -n $chg && ${BASIS_CHECK[$e:$LIVE]:-2} == 0 ]]; then
          changed=1; why="changed on main since its check (env_commit ${e:0:12}): ${chg% }"
        elif [[ -z $why && ${BASIS_CHECK[$e:$LIVE]:-2} != 0 ]]; then
          reason=${BASIS_REASON[$e]:-compare_inconclusive}
          why="env_commit ${e:0:12} ancestry inconclusive ($reason)"
        fi
    fi
    if [[ -z $why ]]; then
      unset 'BASIS_HELD_AT[${SEQ[$i]}:${BLOB[$i]}]'
      continue
    fi
    HELD+=("$i"); basis_hold "$i"
    if (( changed )); then
      label="basis changed"
      log "receipt ${SEQ[$i]} (${PATHS[$i]}): basis_changed, $why: excluded from landing"
      if [[ -n ${RECOVERY_UNKNOWN[$i]:-} || ${MB[${PATHS[$i]}]:-} == "${BLOB[$i]}" ]]; then
        log "receipt ${SEQ[$i]}: basis changed but earlier landing unresolved: left pending"
      else
        skip_note "${SEQ[$i]}" "${BLOB[$i]}" "basis_changed"
        report_already_proved "$i" "basis changed: ${chg%% *}" || return 1
        (( ! KILL_STOP && ! REPORT_FAILED )) || return 0
      fi
    else
      label="basis unchecked"
      log "receipt ${SEQ[$i]} (${PATHS[$i]}): basis_unchecked, $why: never mirrored, left pending, retry on a later pass"
    fi
    echo "::warning title=Accept mirror held ($label)::receipt ${SEQ[$i]} (${PATHS[$i]}): $why (main ${LIVE:0:12})"
  done
}

# Hold dependents against ALL proposed additions at once, independent of row order.
# Removing held rows can only shrink the changes; rebuild both add/report lists before committing.
basis_batch() {
  local i p other key chg
  local -A added=() modules=() held=()
  local -a keep=()
  for i in "${ADD[@]}"; do
    p=${PATHS[$i]}; added[$p]=1
    basis_module "$p" || return 1
    [[ -z $BASIS_MODULE ]] || modules[$BASIS_MODULE]+="$p "
  done
  for i in "${ADD[@]}" "${ALREADY[@]}"; do
    [[ -z ${RECOVERED[$i]:-} ]] || continue
    key=${SEQ[$i]}:${BLOB[$i]}; chg=""
    while IFS= read -r p; do
      [[ -n $p ]] || continue
      if [[ $p != "${PATHS[$i]}" && -n ${added[$p]:-} ]]; then chg=$p; break; fi
      basis_module "$p" || return 1
      [[ -n $BASIS_MODULE ]] || continue
      for other in ${modules[$BASIS_MODULE]:-}; do
        [[ $other == "${PATHS[$i]}" ]] || { chg=$other; break; }
      done
      [[ -z $chg ]] || break
    done <<< "${BASIS_WATCHED[$key]}"
    [[ -n $chg ]] || continue
    held[$i]=1; HELD+=("$i"); basis_hold "$i"
    log "receipt ${SEQ[$i]} (${PATHS[$i]}): basis_batch_changed, pending batch addition $chg changes its watched basis: left pending, retry on a later pass"
    echo "::warning title=Accept mirror held (batch basis changed)::receipt ${SEQ[$i]} (${PATHS[$i]}): pending addition $chg"
  done
  for i in "${ADD[@]}"; do [[ -n ${held[$i]:-} ]] || keep+=("$i"); done
  ADD=("${keep[@]}"); keep=()
  for i in "${ALREADY[@]}"; do [[ -n ${held[$i]:-} ]] || keep+=("$i"); done
  ALREADY=("${keep[@]}")
}

message() {
  local i
  printf '[site] %d files (claim %s)\n\n' "${#ADD[@]}" "$MID"
  printf 'Mirror of files the checking server accepted with a signed receipt (credited by the site at acceptance; this\ncommit changes no credit).\n\n'
  for i in "${ADD[@]}"; do printf 'Mirrored: %s %s %s\n' "${SEQ[$i]}" "${PATHS[$i]}" "${SHA[$i]}"; done
  for i in "${ADD[@]}"; do [[ ${ENV[$i]} =~ ^[0-9a-f]{40}$ ]] || return 1; printf 'Land-audit: leanfast %s %s\n' "${PATHS[$i]}" "${ENV[$i]}"; done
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
  if [[ $subj =~ \(#([0-9]{1,10})\)$ ]] || [[ $subj =~ ^\[batch\]\  ]]; then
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
    if [[ -n ${PUSHED:-} ]]; then
      rc=0; recover_pushed || rc=$?
      if (( rc == 0 )); then
        # The landing already happened; later rule edits or expiry cannot requeue it.
        log "the push of ${PUSHED:0:12} is on main (its answer was lost)"; landed "$PUSHED"; return 0
      elif (( rc == 1 )); then
        PUSHED=""   # positively absent: preserve the bounded push retry
      else
        log "lost push history or blobs unconfirmed on ${LIVE:0:12}: left pending"
        MORE=0; DEFERRED=1; return 0
      fi
    fi
    # the switches on main as just fetched, before the plan, the conflicts' lookups and the reports (a lost push of
    # this round, above, is still found and reported first)
    rc=0; switches_ok || rc=$?; (( rc == 0 )) || return "$rc"
    # (the plan (main's ~156k-entry index read, the commit built) made once per commit of main: the waits below (the
    # merger's turn, the push gap) fetch again and reuse it while main has not moved; drop_done has taken out what was
    # reported or noted, so C and ADD still hold for LIVE)
    if [[ $planned != "$LIVE" ]]; then
      # Recovery obtains cadence history before basis checks consume the API budget.
      plan_on_live || die "cannot build the mirror commit"; planned=$LIVE
      (( ! KILL_STOP )) || return 4
      (( ! REPORT_FAILED )) || return 0
    fi
    # (a mirror_conflict: the site credited an accept for a path main has with other bytes. Left pending, the others
    # go on: one conflict never stops the fast path; not looked at again in this job (mirror.skip). Loud: a warning
    # annotation in the job's summary, with where main's bytes came from)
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
    (( ${#HELD[@]} == 0 )) || log "${#HELD[@]} file(s) excluded (basis hold or already-proved requeue); ${#ADD[@]} files to add"
    # (reported once; the conflicts and the held noted once: drop_done takes them out before the next attempt)
    # Preserve the original landing SHA for recovered rows, including deleted/replaced files.
    local landing_sha
    local -a recovered_indexes=()
    while read -r landing_sha; do
      [[ -n $landing_sha ]] || continue
      recovered_indexes=()
      for i in "${ALREADY[@]}"; do
        [[ ${RECOVERED[$i]:-$LIVE} != "$landing_sha" ]] || recovered_indexes+=("$i")
      done
      report_mirrored "$landing_sha" true "${recovered_indexes[@]}"
      (( ! REPORT_FAILED )) || break
    done < <(for i in "${ALREADY[@]}"; do echo "${RECOVERED[$i]:-$LIVE}"; done | sort -u)
    drop_done
    (( ! KILL_STOP )) || return 4
    (( ! REPORT_FAILED )) || { log "a report failed: nothing more pushed in this call"; return 0; }
    [[ -n $C ]] || { log "nothing to commit"; return 0; }
    if ! merger_history_ok; then
      log "bounded first-parent cadence history unavailable on ${LIVE:0:12}: left pending"
      MORE=0; DEFERRED=1; return 0
    fi
    # The merger's turn, then the push gap, as a [site] landing.
    if ! yield_capped; then
      w=$(GIT_NO_LAZY_FETCH=1 merger_yield_for "$LIVE")
      if (( w > 0 )); then yield_wait; (( waits % 6 == 1 )) && log "the merger's turn: waiting for its next opening"; sleep "$w"; continue; fi
    fi
    w=$(GIT_NO_LAZY_FETCH=1 gap_wait_for "$LIVE")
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
    if ! yield_capped && ! GIT_NO_LAZY_FETCH=1 merger_push_ok "$LIVE"; then
      yield_wait; log "the merger's opening passed before the push: not pushed"; continue
    fi
    w=$merger_push_s; (( w >= 10 )) || w=150
    time_left 0 || { log "the run's deadline: not pushed, left pending"; MORE=0; DEFERRED=1; return 0; }
    [[ $(GIT_NO_LAZY_FETCH=1 "${G[@]}" rev-parse "$C^") == "$LIVE" ]] || die "unexpected parent of the mirror commit"
    expiry_on_live || return 1
    (( ! KILL_STOP )) || return 4
    (( ! REPORT_FAILED )) || return 0
    if (( ${#HELD[@]} )); then
      drop_done; C=""; planned=""
      (( ${#SEQ[@]} )) || return 0
      continue   # rebuild the commit without expired rows; never push a stale plan
    fi
    out=$(timeout -k 5 "$w" "${G[@]}" push -q origin --force-with-lease="refs/heads/main:$LIVE" "$C:refs/heads/main" 2>&1); rc=$?
    if (( rc == 0 )) || [[ $(timeout 30 "${G[@]}" ls-remote --refs --heads origin refs/heads/main 2>/dev/null | cut -f1) == "$C" ]]; then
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
  local -a s=() p=() b=() h=() e=() se=() pr=() a=() t=() ac=() ex=(); local i; local -A al=() to=() unknown=()
  for i in "${ALREADY[@]}" "${CONFLICT[@]}" "${HELD[@]}"; do al[$i]=1; done
  (( ${#al[@]} )) || return 0
  for (( i = 0; i < ${#SEQ[@]}; i++ )); do
    [[ -n ${al[$i]:-} ]] && continue
    [[ -z ${RECOVERY_UNKNOWN[$i]:-} ]] || unknown[${#s[@]}]=1
    to[$i]=${#s[@]}; s+=("${SEQ[$i]}"); p+=("${PATHS[$i]}"); b+=("${BLOB[$i]}"); h+=("${SHA[$i]}"); e+=("${ENV[$i]}"); se+=("${SENV[$i]}"); pr+=("${PREREQS[$i]}"); t+=("${ACC[$i]}"); ac+=("${ACCEPTANCE[$i]}"); ex+=("${EXPIRES[$i]}")
  done
  for i in "${ADD[@]}"; do [[ -n ${to[$i]:-} ]] && a+=("${to[$i]}"); done
  SEQ=("${s[@]}"); PATHS=("${p[@]}"); BLOB=("${b[@]}"); SHA=("${h[@]}"); ENV=("${e[@]}"); SENV=("${se[@]}"); PREREQS=("${pr[@]}"); ACC=("${t[@]}"); ACCEPTANCE=("${ac[@]}"); EXPIRES=("${ex[@]}"); RECOVERED=(); RECOVERY_UNKNOWN=()
  for i in "${!unknown[@]}"; do RECOVERY_UNKNOWN[$i]=1; done
  ADD=("${a[@]}"); ALREADY=(); CONFLICT=(); HELD=()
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
  (( rc == 0 )) || exit "$rc"
  if (( REPORT_FAILED )); then log "a queue report failed or is unsupported: no more rounds now (exit 5; cursor reset for retry)"; exit 5; fi
  (( MORE )) || break
done
exit 0
