# shellcheck shell=bash disable=SC2034,SC2153,SC2154  # (sourced by tools/site_batch.sh under SITE_SPLIT: its globals)
# The site lane split: one claim of a site lane's run (batch-pr.yml, input lane) in a few jobs, so that the rented
# (self-hosted) runner holds no write access, no OIDC token, no cache of main's and nothing that can land a file. On
# only for a lane's run with the repository variables SITE_LANE_SPLIT=1 and RENTED_RUNNER_LABEL; otherwise batch-pr.yml's
# batch job runs as before (on ubuntu-latest, whatever the variables) and nothing here is read. tools/site_batch.sh,
# with SITE_SPLIT set, runs one part of one claim:
#   claim  (batch-pr.yml site_claim: GitHub-hosted; contents: read, id-token: write, actions: write) the site's index of
#          main, the checking server's room, the claim (noLocal), and every rule decided before the checks (landed
#          earlier, receipt numbers, on main already, the same path twice, filed early, the filing order with the
#          open-batch map; what is never sent to the checking server, r_presend: a file owed a check alone or with its
#          runner failures used up goes back for a hosted runner here), on a hosted runner. The claim (the site's answer,
#          as it was) and those decisions go to claim.json, whose sha256 is a job output: a later job cannot change a
#          job's outputs, so that digest anchors everything the others read of the claim. The claim id and every receipt
#          number are outputs too (and the receipts whose stored needsLocal must be kept): with those alone a hosted job
#          can always give the claim back (release), whatever became of claim.json. A file whose name has a character
#          other than [A-Za-z0-9_.-] goes back for a hosted runner at once (needsLocal): the split never lands one.
#          Nothing left for the checking server (every file decided or waiting): the claim is finished here (reported,
#          credited) and nothing else runs but the lane's restart. Else the job dispatches the work (rented-lane.yml, on
#          the branch rented-lane) with the digest, its own run id and a correlation id as the dispatch's inputs. A
#          failure after the claim and before claim.json (or the claim's report) is written: every file not decided goes
#          back, keeping its place (split_claim_exit), unless the receipt numbers are reused (exit 5: nothing reported).
#   work   (.github/workflows/rented-lane.yml: a workflow of its own, dispatched only (workflow_dispatch), run on the
#          protected branch rented-lane, so its runs never share main's cache scope; permissions: actions: read only, to
#          download claim.json from the claim's run; the environment rented-check, its secrets LEANFAST_SITELANE_KEY_ID
#          and LEANFAST_SITELANE_SECRET, its own key on the checking server; no cache restored or saved) claim.json
#          checked against the digest, then the claim's files on the checking server (tools/site_batch_remote.sh, land
#          mode, no waves), at most SPLIT_PART_MAX a batch, and result.json written: only the server's batch id for each
#          receipt it sent, its timing and a few log lines. No token, no call to the site, no landing, no credit: each
#          stops the run (split_forbidden).
#   renew  (site_renew: GitHub-hosted; id-token: write, actions: read) the claim's lease, by the claim id of the claim
#          job's outputs (never claim.json), every SITE_RENEW_SECONDS, until the jobs that finish the claim have ended
#          (SITE_SPLIT_WATCH, the jobs API: site-land and site-final), the claim holds nothing any more, or
#          SITE_SPLIT_RENEW_UNTIL.
#   land   (site_land: GitHub-hosted; contents: write, id-token: write, actions: write) claim.json checked against the
#          digest (unreadable, a link, or not the claim job's: the claim given back from the claim job's outputs,
#          split_release). Then the work run looked up through the API (split_work_run: the one run of rented-lane.yml
#          dispatched on rented-lane whose run-name carries this claim's correlation id), waited for, and its conclusion
#          taken from the API, never from anything the rented runner wrote. Then land's own budget (SITE_SPLIT_LAND_MIN
#          before SITE_DEADLINE; else every file back, keeping its place); the claim's lease renewed and only the files it
#          still holds kept (none: reported already, or lapsed: nothing to do, so a rerun never reports twice; a file of
#          this claim's own landing found on main, a push whose report was lost: reported landed and credited,
#          split_landed_here); then, only when the work run succeeded, result.json from its artifact, fetched by this job
#          into a directory of its own and read as untrusted data (split_fetch_result: one zip of bounded size holding
#          result.json alone, no link; split_batches: 256 KiB at most, checked before it is parsed; of it only batch ids),
#          and every outcome decided here (split_decide), from the checking server's results this job reads itself with
#          its own key (LEANFAST_KEY_ID; the server's read grant on the rented key's batches), by the very rules of a
#          claim checked whole (tools/site_batch_remote.sh r_presend, r_settle, r_verdict, r_hosted): landed, rejected,
#          back for a hosted runner, back with slow, runnerFault or slowPassed, or back keeping its place. The landing
#          commit is built here, from the claim's bytes, on main as fetched here, and its diff checked before the push
#          (split_diff_ok). Then the report and the credit, as before. A work run that failed, was cancelled, timed out,
#          was never found or found twice, or a result.json missing, too big or unreadable: every file not decided goes
#          back, keeping its place (split_box_back), with its stored needsLocal. Nothing of the rented runner's is ever
#          run here: this job runs main's tools from its own checkout.
#   release (site_final, and the claim job's "Give the claim back": GitHub-hosted; id-token: write) the claim id and
#          receipts of the claim job's outputs: every receipt the claim still holds back, keeping its place (its stored
#          needsLocal kept). Idempotent: a claim that holds nothing is left alone.
# What the rented runner says is never taken on its word: it names batch ids only, and a batch id counts only for a file
# the work job could have sent (r_settle), in a batch whose every job is such a file of this claim, under that very
# batch id, at its path and with its bytes, each once, 40 at most, and tried for no less than the lane's try timeout
# (split_batch_ok); a file with none goes back keeping its place. A file of the claim lands only when all of these hold
# (split_batch_ok, split_lookup, r_verdict, plan(), split_diff_ok):
#   - it is a receipt of the verified claim.json, at its path there, and that path matches LAND_RE;
#   - the batch named for it passes split_batch_ok, and its job there (id s<seq>, at that path) has ended, and the job's
#     content_sha256 (lts-api: the sha256 of the bytes it was sent), else its result's, is the sha256 of the claim's
#     bytes for that receipt (both, when both are there; none: not landable, back keeping its place);
#   - verdict accepted, parity "reviewed" with its checks, env_pinned, no sorry in a proof's or reduction's log
#     (r_parity, r_pinned), a new file (status A) or a proof replacing one on main that the server weighed against
#     main's very file (status M: r_replace_meta, replaces_main and its shortest-proof check; r_env_ok and r_ctx_rej as for a
#     rejection), its prerequisite not a file of this claim still off main, and its
#     env_commit a commit of main that contains the claim's START (r_env_ok);
#   - plan() at the live tip: unchanged since START, its prerequisites at env_commit, at the tip and at START the same
#     (r_ctx_same), the review flags, the order of the claim's own files;
#   - the commit pushed has main as fetched for its one parent, and its diff is exactly those files, added (a replacing
#     proof: modified), with the claim's blobs.
# A rejection (and a counted Lean timeout) holds only under r_verdict's rules: the env and the prerequisites this claim
# meant (r_ctx_rej). Whatever else the rented runner could have caused (a job cancelled or never started, an old or
# off-main oma_commit, a lease it let lapse, a result with no verdict, a context the claim did not mean, a try timeout of
# its choosing, a batch or a run that cannot be used) is never the author's: no week rule (block), no rejection, no
# runnerFault or slow flag; the file goes back keeping its place, and once SITE_SPLIT_BOX_RETURNS (3) earlier claims have
# held it, back for a hosted runner instead (split_box_back).
# Env: SITE_SPLIT_CLAIM (claim.json: written by claim, read by work and land), SITE_SPLIT_SHA256 (its digest, the claim
# job's output), SITE_SPLIT_RESULT (work: result.json, {v: 2, claim, batches: {"<receipt>": "<batch id>"}, timing,
# log}), SITE_SPLIT_OUT (claim, land: the job's outputs, "key=value" lines), SITE_SPLIT_CLAIM_ID, SITE_SPLIT_RECEIPTS and
# SITE_SPLIT_NEEDLOC (renew, land, release: the claim job's outputs claim, receipts and needloc), SITE_SPLIT_CORRELATION
# (land: the claim job's output correlation), SITE_SPLIT_WORKFLOW (rented-lane.yml) and SITE_SPLIT_WORK_REF
# (rented-lane), SITE_SPLIT_WORK_GRACE (900: seconds land waits for the work run past claim.json's deadline),
# SITE_SPLIT_FIND_SECONDS (900: for it to appear at all), SITE_SPLIT_LAND_MIN (900: land's own budget before
# SITE_DEADLINE), SITE_SPLIT_LOOKUP_SECONDS (900: all the lookups of the checking server's batches), SITE_SPLIT_RUN_ID
# and SITE_SPLIT_WATCH (renew: the run and the names of the jobs it waits for), SITE_SPLIT_RENEW_UNTIL (renew: epoch
# seconds), SITE_SPLIT_POLL_SECONDS (renew, land: 15 and 30), SITE_SPLIT_BOX_RETURNS (3).

# the paths the split may land (no quote, unlike tools/site_batch.sh SUB_RE: a hosted runner takes those)
LAND_RE='^(proofs|statements|reductions)/[A-Za-z0-9_.-]+\.lean$'
# a batch id of the checking server, as the land job takes one (a letter or a digit first: never an option or a path)
SPLIT_BID_RE='^[A-Za-z0-9][A-Za-z0-9_-]{0,79}$'
SPLIT_CLAIM_RE='^c[0-9]{15,24}$'
declare -ga SPLIT_OK=() SPLIT_GONE=() SPLIT_HERE=()   # (indexed: [i] is the file index; SPLIT_HERE: landed by this claim already)
# the work job's batches: at most this many files each (the rented runner's key, lts-sitelane-1, may hold 40 jobs open
# and send 150 files a minute; r_cap reads what its key has left, the capacity answer's key.room); the land job takes
# no batch with more
SPLIT_PART_MAX=40
SPLIT_BOX_MAX=${SITE_SPLIT_BOX_RETURNS:-3}; [[ $SPLIT_BOX_MAX =~ ^[0-9]{1,3}$ ]] || SPLIT_BOX_MAX=3; SPLIT_BOX_MAX=$(( 10#$SPLIT_BOX_MAX ))
declare -gA EARLY_LANDED=()
SPLIT_REL_BUDGET=${SITE_SPLIT_RELEASE_BUDGET:-780}; [[ $SPLIT_REL_BUDGET =~ ^[0-9]{1,5}$ ]] || SPLIT_REL_BUDGET=780; SPLIT_REL_BUDGET=$(( 10#$SPLIT_REL_BUDGET ))
SPLIT_WORK=""; SPLIT_WORK_RUN=""; SPLIT_NOTIME=""; SPLIT_NOREMOTE=""
# the land job's own budget: at least this many seconds before SITE_DEADLINE once the work run has ended, for the
# lookups, the landing, the report and the credit (else every file back, keeping its place)
SPLIT_SETTLE=${SITE_SPLIT_SETTLE:-600}; [[ $SPLIT_SETTLE =~ ^[0-9]{1,5}$ ]] || SPLIT_SETTLE=600; SPLIT_SETTLE=$(( 10#$SPLIT_SETTLE ))
land_min=${SITE_SPLIT_LAND_MIN:-900}; [[ $land_min =~ ^[0-9]{1,6}$ ]] || land_min=900; land_min=$(( 10#$land_min ))

split_sha() { sha256sum < "$1" | cut -c1-64; }
# split_out <key=value>...: the job's outputs (SITE_SPLIT_OUT)
split_out() { [[ -z ${SITE_SPLIT_OUT:-} ]] || printf '%s\n' "$@" >> "$SITE_SPLIT_OUT"; }
# split_forbidden <what>: SITE_SPLIT=work reached something only a trusted job may do: the run stops (also when this
# is called in a command substitution: TERM to the run itself), and no result.json is written (split_result)
split_forbidden() {
  log "error: SITE_SPLIT=work (the rented runner): $1: stopped; nothing is sent to the site, landed or reported from here"
  : > "$BC/split.forbidden" 2>/dev/null
  kill -TERM "$$" 2>/dev/null
  exit 1
}

# split_release <reason>: the claim given back from the claim job's outputs alone (SITE_SPLIT_CLAIM_ID,
# SITE_SPLIT_RECEIPTS, SITE_SPLIT_NEEDLOC, SITE_SPLIT_LANDED), never from claim.json. The site's renewal, with detail
# (each held receipt's path, git blob, stored needsLocal and the claims that held it), says what the claim still holds:
# a receipt a landing on main names (split_verified_landings: as "landed earlier" believes one) is reported landed (its
# credit owed: the site's sweep credits it); one the claim job found landed earlier (SITE_SPLIT_LANDED) and not found so
# is left held, never deferred; every other is deferred keeping its place (no try, no week, no flag), its stored
# needsLocal kept. Without receipts (the claim's answer lost) they come from the renewal. An older site (no detail):
# this claim's own landings only (split_claim_landings), left held, and the receipts read again with the same claim id.
# Idempotent: a claim that holds nothing (reported, released or lapsed) is left alone. 1: not given back (the claim
# then lapses): main's history unreadable, or the site's answers
split_release() {
  local why=$1 c=${SITE_SPLIT_CLAIM_ID:-} rs=${SITE_SPLIT_RECEIPTS:-} nl=" ${SITE_SPLIT_NEEDLOC:-} " ans held s out="" t det="" ver="" sha hasdet=""
  # (one budget for the whole give-back, SITE_SPLIT_RELEASE_BUDGET (780 s): main's history is read only while 300 s are
  # left for the report (split_main_since), so site-final's 15 minutes hold)
  REL_UNTIL=$(( $(date +%s) + ${SPLIT_REL_BUDGET:-780} ))
  [[ $c =~ $SPLIT_CLAIM_RE ]] || { log "release: no claim id from the claim job's outputs ('$c'): nothing given back"; return 1; }
  [[ -z $rs || $rs =~ ^[0-9]{1,12}( [0-9]{1,12}){0,999}$ ]] || { log "release: claim $c: the claim job's receipts are not readable ('$rs'): nothing given back"; return 1; }
  [[ $nl =~ ^[0-9\ ]*$ ]] || nl=" "
  ans=$(queue_api "$(jq -nc --arg c "$c" '{action: "renew", claim: $c, detail: true}')") || { log "release: claim $c: the site's renewal failed: nothing given back (the claim lapses)"; return 1; }
  held=$(jq -r '.held[]? | numbers' <<< "$ans" 2> /dev/null) || held=""
  if [[ -z $held ]]; then log "release: claim $c holds nothing any more (reported already, lapsed, or never acquired): nothing to give back"; return 0; fi
  # (the detail, entry by entry: any path the site accepts (SUB_RE, as lib/submitcore.ts PATH_RE). A site that sends it
  # (hasdet) is never treated as an older one; a held receipt without a readable entry is left held, never deferred)
  jq -e '.detail | type == "array"' <<< "$ans" > /dev/null 2>&1 && hasdet=1
  if [[ -n $hasdet ]]; then
    det=$(jq -c --arg re "$SUB_RE" '[.detail[] | objects | select((.seq | type == "number" and . >= 1 and . == floor and . < 1e12) and (.path | type == "string" and test($re))
      and (.gitBlob | type == "string" and test("^[0-9a-f]{40}$")) and (.claims | type == "array" and all(.[]; type == "string" and test("^c[0-9]{15,24}$")))
      and (.needsLocal | type == "boolean"))] | group_by(.seq) | map(select(length == 1) | .[0])' <<< "$ans" 2> /dev/null) || det="[]"
  fi
  if [[ -z $rs && -n $hasdet ]]; then
    rs=$(tr '\n' ' ' <<< "$held" | sed 's/ *$//'); nl=" $(jq -r '[.[] | select(.needsLocal) | .seq | floor | tostring] | join(" ")' <<< "$det") "
    log "release: claim $c: no receipts from the claim job (its answer lost): those the site says it holds ($rs)"
  elif [[ -z $rs ]]; then
    # (an older site: the claim holds files, so its id is registered, and the same claim again only reads what it holds
    # (lib/submitstore.ts claim): its receipts and their stored needsLocal)
    ans=$(queue_api "$(jq -nc --arg c "$c" '{action: "claim", claim: $c, n: 1}')") || { log "release: claim $c: its answer was lost, and reading it again failed: nothing given back (the claim lapses)"; return 1; }
    rs=$(jq -r '[.files[]?.seq | numbers | floor | tostring] | join(" ")' <<< "$ans" 2> /dev/null) || rs=""
    nl=" $(jq -r '[.files[]? | select(.needsLocal == true) | .seq | numbers | floor | tostring] | join(" ")' <<< "$ans" 2> /dev/null) "
    log "release: claim $c: its answer was lost: read again from the site (${rs:-none})"
  fi
  [[ $rs =~ ^[0-9]{1,12}( [0-9]{1,12}){0,999}$ && $nl =~ ^[0-9\ ]*$ ]] || { log "release: claim $c: no readable receipts: nothing given back (the claim lapses)"; return 1; }
  local landed
  if [[ -n $hasdet ]]; then
    if ! ver=$(split_verified_landings "$c" "$det"); then
      log "release: claim $c: main's history could not be read: nothing given back (a receipt already on main is never deferred; the claim lapses, and its next claim finds any landing)"
      return 1
    fi
    landed=""
  elif ! landed=$(split_claim_landings "$c"); then
    log "release: claim $c: main's history since the claim could not be read: nothing given back (a receipt this claim may have pushed is never deferred; the claim lapses, and its next claim finds any landing)"
    return 1
  fi
  # (and those the claim job found landed earlier, by another claim (the claim job's output landed=): never deferred)
  landed+=$'\n'"$(tr ' ' '\n' <<< "${SITE_SPLIT_LANDED:-}" | grep -E '^[0-9]{1,12}$')"
  t=$(date -u -d "@$(( $(date +%s) + 900 ))" +%Y-%m-%dT%H:%M:%SZ)
  for s in $rs; do
    grep -qxF -- "$s" <<< "$held" || continue
    sha=$(awk -v s="$s" '$1 == s { print $2; exit }' <<< "$ver")
    if [[ ! $sha =~ ^[0-9a-f]{40}$ && -n $hasdet ]] && { ! jq -e --argjson s "$s" 'any(.[]; .seq == $s)' <<< "$det" > /dev/null || grep -qxF -- "U $s" <<< "$ver"; }; then
      log "release: claim $c: receipt $s: whether it landed cannot be told (its record unreadable, or a claim that held it older than main's history read): left held"; continue
    fi
    if [[ $sha =~ ^[0-9a-f]{40}$ ]]; then
      out+=$(jq -nc --argjson s "$s" --arg c "$sha" '{seq: $s, outcome: "landed", sha: $c}')$'\n'
      log "release: claim $c: receipt $s is on main ($sha): reported landed"; continue
    fi
    if grep -qxF -- "$s" <<< "$landed"; then log "release: claim $c: receipt $s landed already: left held (reported landed by a rerun or the next claim)"; continue; fi
    out+=$(jq -nc --argjson s "$s" --arg r "$why" --arg t "$t" --arg n "$([[ $nl == *" $s "* ]] && echo 1)" \
      '{seq: $s, outcome: "defer", reason: $r, retryAt: $t} + (if $n == "" then {} else {needsLocal: true} end)')$'\n'
  done
  [[ -n $out ]] || { log "release: claim $c holds none of its receipts to give back"; return 0; }
  queue_api "$(jq -nc --arg c "$c" --argjson r "$(jq -sc '.' <<< "$out")" '{action: "report", claim: $c, results: $r}')" > /dev/null ||
    { log "release: claim $c: the report failed: nothing given back (the claim lapses)"; return 1; }
  REPORT_SENT=1
  log "release: claim $c: $(grep -c . <<< "$out") receipts reported ($why)"
}
# split_main_since <epoch> (release): main's first-parent history since then, fetched without blobs into a repository of
# this job's own ($BC/rel.git), three tries 5 and 10 s apart (each fetch cut at 120 s, its fallback at 60 s: under
# 10 minutes in all). 0: fetched; 2: nothing on main since then (git refuses a shallow-since that selects no commit:
# main's tip alone, older); 1: main could not be read
split_main_since() {
  local g="$BC/rel.git" since url=${SITE_SPLIT_MAIN_URL:-https://github.com/$REPO} tip try
  [[ -n ${BC:-} && $BC == /* ]] || return 1
  since=$(date -u -d "@$1" +%Y-%m-%dT%H:%M:%SZ 2> /dev/null) || return 1
  local w
  for try in 1 2 3; do
    rm -rf -- "$g"; git init -q --bare -- "$g" 2> /dev/null || return 1
    w=$(split_rel_left 120) || return 1
    timeout -k 5 "$w" git -C "$g" fetch -q --no-tags --filter=blob:none --shallow-since="$since" "$url" "+refs/heads/main:refs/heads/main" 2> /dev/null && return 0
    w=$(split_rel_left 60) || return 1
    if timeout -k 5 "$w" git -C "$g" fetch -q --no-tags --filter=blob:none --depth=1 "$url" "+refs/heads/main:refs/heads/main" 2> /dev/null &&
       tip=$(git -C "$g" log -1 --format=%ct refs/heads/main 2> /dev/null) && [[ $tip =~ ^[0-9]+$ ]] && (( tip < $1 )); then
      return 2
    fi
    (( try == 3 )) || sleep "$(( 5 * try ))"
  done
  return 1
}
# split_rel_left <seconds>: at most that, less what the give-back's budget (REL_UNTIL) keeps for its report (300 s); 1
# when under 10 s are left
split_rel_left() {
  local w=$1 r
  [[ ${REL_UNTIL:-0} -gt 0 ]] || { echo "$w"; return 0; }
  r=$(( REL_UNTIL - 300 - $(date +%s) )); (( r < w )) && w=$r
  (( w >= 10 )) || return 1
  echo "$w"
}
# split_claim_time <claim id>: its UTC time (the id is cYYYYMMDDHHMMSS...), epoch seconds
split_claim_time() {
  [[ $1 =~ ^c([0-9]{4})([0-9]{2})([0-9]{2})([0-9]{2})([0-9]{2})([0-9]{2}) ]] || return 1
  date -u -d "${BASH_REMATCH[1]}-${BASH_REMATCH[2]}-${BASH_REMATCH[3]}T${BASH_REMATCH[4]}:${BASH_REMATCH[5]}:${BASH_REMATCH[6]}Z" +%s 2> /dev/null
}
# split_site_commits: the fetched main's landings by the job's identity, "<commit> <claim it names>" a line: first-parent,
# not a merge (the oldest fetched shows no parent: the fetch's shallow edge), authored and committed by the job's identity,
# its subject "[site] N files (claim c...)" (as split_landed_here and "landed earlier" believe them), or the publisher's
# aggregated "[site] N files (claims c1 c2 ...)" of a turn (.github/publisher-lanes): one line for each claim it names
split_site_commits() {
  git -C "$BC/rel.git" log --first-parent --format='%H%x09%P%x09%an%x09%ae%x09%cn%x09%ce%x09%s' refs/heads/main 2> /dev/null |
    awk -F'\t' -v n="$BOT_NAME" -v e="$BOT_EMAIL" \
      'length($1) == 40 && $2 !~ / / && $3 == n && $4 == e && $5 == n && $6 == e && $7 ~ /^\[site\] [0-9]+ files \(claims? c[0-9]+( c[0-9]+)*\)$/ {
         cl = $7; sub(/^.*\(claims? /, "", cl); sub(/\)$/, "", cl)
         if ($7 ~ /\(claim c/ && cl ~ / /) next   # ("(claim" names one claim only)
         k = split(cl, all, " "); for (i = 1; i <= k; i++) print $1, all[i] }'
}
# split_claim_landings <claim> (release, an older site): the receipt numbers this claim's own landings on main name, one
# a line, from main's history since the claim (its id is its UTC time, cYYYYMMDDHHMMSS...; an hour's margin). 1: main
# could not be read
split_claim_landings() {
  local c=$1 t rc=0 h cl
  [[ $c =~ ^c([0-9]{4})([0-9]{2})([0-9]{2})([0-9]{2})([0-9]{2})([0-9]{2}) ]] || return 1
  t=$(date -u -d "${BASH_REMATCH[1]}-${BASH_REMATCH[2]}-${BASH_REMATCH[3]}T${BASH_REMATCH[4]}:${BASH_REMATCH[5]}:${BASH_REMATCH[6]}Z" +%s 2> /dev/null) || return 1
  split_main_since "$(( t - 3600 ))" || rc=$?
  (( rc != 2 )) || return 0
  (( rc == 0 )) || return 1
  split_site_commits | while read -r h cl; do
    [[ $cl == "$c" ]] || continue
    git -C "$BC/rel.git" log -1 --format=%B "$h" 2> /dev/null | awk '$1 == "Receipt:" && $2 ~ /^[0-9]+$/ && length($2) <= 12 { print $2 }'
  done | sort -u
}
# split_verified_landings <claim> <detail> (release): "<receipt> <commit>" for each held receipt a landing on main names,
# believed as "landed earlier" believes one: a landing commit (split_site_commits) with one parent (counted in the commit
# object itself: at the fetch's shallow edge %P shows none), naming a claim that held the receipt (the detail's claims),
# its Receipt: line this receipt at its path, and the receipt's bytes (its git blob) at that path in that commit. Main's
# history since the oldest of those claims (an hour's margin), ten days at most: "U <receipt>" for a receipt a claim held
# before that (or one whose time cannot be read): whether it landed cannot be told. Only the commits of those claims are
# read. 1: main could not be read
split_verified_landings() {
  local c=$1 det=$2 now cutoff oldest t h cl s p b cls rc=0 x
  local -A DP=() DB=() DC=() WANT=()
  now=$(date +%s); cutoff=$(( now - 864000 )); oldest=$now
  while IFS=$'\t' read -r s p b cls; do
    [[ $s =~ ^[0-9]{1,12}$ ]] || continue
    DP[$s]=$p; DB[$s]=$b; DC[$s]=" $cls "
    [[ -n ${cls// /} ]] || printf 'U %s\n' "$s"   # (no claim listed: when it could have landed is not known)
    for cl in $cls; do
      if ! t=$(split_claim_time "$cl") || (( t < cutoff )); then printf 'U %s\n' "$s"; continue; fi
      WANT[$cl]=1; (( t < oldest )) && oldest=$t
    done
  done < <(jq -r '.[] | [(.seq | floor | tostring), .path, .gitBlob, (.claims | join(" "))] | @tsv' <<< "$det")
  split_main_since "$(( oldest - 3600 ))" || rc=$?
  (( rc != 2 )) || return 0
  (( rc == 0 )) || return 1
  split_site_commits > "$BC/rel.commits" || return 1
  while read -r h cl; do
    [[ -n ${WANT[$cl]:-} ]] || continue
    # (the whole object read: a pipe cut short (SIGPIPE, with pipefail) would hide the count; a failed read is unknown)
    x=$(git -C "$BC/rel.git" cat-file commit "$h" 2> /dev/null | awk 'NF == 0 { b = 1 } !b && $1 == "parent" { n++ } END { print n + 0 }') || x=""
    [[ $x == 1 ]] || continue
    while read -r s p; do
      [[ -n ${DP[$s]:-} && ${DP[$s]} == "$p" && ${DC[$s]} == *" $cl "* ]] || continue
      # (round 12: that version there, and changed by this commit against its first parent: its landing)
      [[ $(git -C "$BC/rel.git" rev-parse -q --verify "$h:$p" 2> /dev/null) == "${DB[$s]}" &&
         $(git -C "$BC/rel.git" rev-parse -q --verify "$h^1:$p" 2> /dev/null) != "${DB[$s]}" ]] && printf '%s %s\n' "$s" "$h"
    done < <(git -C "$BC/rel.git" log -1 --format=%B "$h" 2> /dev/null | awk '$1 == "Receipt:" && $2 ~ /^[0-9]+$/ && length($2) <= 12 && NF >= 3 { print $2, $3 }')
  done < "$BC/rel.commits"
  return 0
}
# split_load_fail <why> (work, land): claim.json not usable. The work job stops; the land job gives the claim back from
# the claim job's outputs (split_release), and fails, so the run says so
split_load_fail() {
  log "SITE_SPLIT=$SPLIT: $1"
  [[ $SPLIT == land ]] || die "nothing done"
  split_release "the claim's record could not be read on the hosted runner: tried again" || true
  die "the claim was given back from the claim job's outputs; nothing landed"
}
# split_load (work, land): claim.json, checked against the claim job's digest (SITE_SPLIT_SHA256) before anything of it
# is read: CLAIM, SPLIT_START, MAIN_AT, SPLIT_AT, SPLIT_DEADLINE, SPLIT_ANS (the site's answer), SPLIT_LFBOX. A link is never read
split_load() {
  local f=${SITE_SPLIT_CLAIM:-} want=${SITE_SPLIT_SHA256:-} got
  [[ -n $f && -f $f && ! -L $f && -r $f ]] || split_load_fail "claim.json (SITE_SPLIT_CLAIM) cannot be read, or is a link"
  [[ $want =~ ^[0-9a-f]{64}$ ]] || split_load_fail "no digest of claim.json (SITE_SPLIT_SHA256)"
  got=$(split_sha "$f") || split_load_fail "claim.json cannot be read"
  [[ $got == "$want" ]] || split_load_fail "claim.json is not the claim job's (sha256 $got, the claim job's $want)"
  jq -e '.v == 1 and (.claim | type == "string" and test("^c[0-9]{15,24}$")) and (.start | type == "string" and test("^[0-9a-f]{40}$"))
         and (.main | type == "string") and (.claimedAt | type == "number") and (.deadline | type == "number")
         and (.answer.files | type == "array") and (.state | type == "array") and ((.state | length) == (.answer.files | length))' "$f" > /dev/null 2>&1 ||
    split_load_fail "claim.json is not readable"
  CLAIM=$(jq -r '.claim' "$f"); SPLIT_START=$(jq -r '.start' "$f"); MAIN_AT=$(jq -r '.main' "$f")
  SPLIT_AT=$(jq -r '.claimedAt | floor' "$f"); SPLIT_DEADLINE=$(jq -r '.deadline | floor' "$f")
  SPLIT_ANS=$(jq -c '.answer' "$f")
  # (lfBox: the checking server the claim job chose among LEANFAST_URLS, tools/leanfast_boxes.sh; none: LEANFAST_URL)
  SPLIT_LFBOX=$(jq -r '.lfBox // "" | strings' "$f" 2> /dev/null) && [[ -z $SPLIT_LFBOX || $SPLIT_LFBOX =~ ^[0-9a-f]{16}$ ]] ||
    split_load_fail "claim.json's checking server (lfBox) is not readable"
  [[ $SPLIT_AT =~ ^[0-9]+$ && $SPLIT_DEADLINE =~ ^[0-9]+$ ]] || split_load_fail "claim.json's times are not readable"
  # (land: the claim job's outputs name this very claim; else they would release another)
  [[ $SPLIT != land || ${SITE_SPLIT_CLAIM_ID:-} == "$CLAIM" ]] || split_load_fail "claim.json is claim $CLAIM, the claim job's outputs ${SITE_SPLIT_CLAIM_ID:-none}"
}

# split_restore (work, land): the claim job's decisions, back from claim.json (index for index with the claim's files)
split_restore() {
  local i=0 v r t w s k l n p
  jq -r '.state[] | [.verdict, .reason, .retry, .wait, .status, .kind, .landedAt, .needLoc, (.reported // "")] | map(tostring | gsub("[\u001f\n\r]"; " ")) | join("\u001f")' \
    "$SITE_SPLIT_CLAIM" > "$BC/split.state" 2> /dev/null || die "claim.json: the claim job's decisions cannot be read"
  while IFS=$'\x1f' read -r v r t w s k l n p; do
    case $v in "" | rejected | defer) ;; accepted) [[ $l =~ ^[0-9a-f]{40}$ ]] || die "claim.json: file $i accepted without its landing" ;;
      *) die "claim.json: file $i: verdict '$v'" ;; esac
    [[ ( -z $t || $t =~ ^[0-9]{1,12}$ ) && ( -z $w || $w == 1 ) && $s =~ ^[AMU]$ && ( -z $k || $k =~ ^(statements|reductions|proofs)$ ) &&
       ( -z $l || $l =~ ^[0-9a-f]{40}$ ) && ( -z $n || $n == 1 ) && ( -z $p || $p == 1 ) ]] || die "claim.json: the claim job's decision for file $i is not readable"
    (( i < N )) || die "claim.json: more decisions than files"
    VERDICT[$i]=$v; REASON[$i]=$r; STATUS[$i]=$s; KIND[$i]=$k
    [[ -z $t ]] || RETRY[$i]=$t
    [[ -z $w ]] || WAIT[$i]=1
    [[ -z $l ]] || LANDED_AT[$i]=$l
    [[ -z $n ]] || NEEDLOC[$i]=1
    [[ -z $p ]] || REPORTED[$i]=1
    i=$(( i + 1 ))
  done < "$BC/split.state"
  (( i == N )) || die "claim.json: $i decisions for $N files"
}

# split_box_back <index> <reason> (land): what the rented runner could have caused, never the author's: back keeping
# its place (no try, no week, no flag); once SITE_SPLIT_BOX_RETURNS earlier claims have held the receipt (the site's
# "claims", this one aside), back for a hosted runner instead (needsLocal), so a runner that keeps failing a file never
# keeps it from landing
split_box_back() {
  local i=$1 why=$2 c n=0
  [[ -z ${VERDICT[$i]} ]] || return 0
  for c in ${CLAIMS[$i]:-}; do [[ $c == "$CLAIM" ]] || n=$(( n + 1 )); done
  if (( SPLIT_BOX_MAX > 0 && n >= SPLIT_BOX_MAX )); then needs_hosted "$i" "$why (held by $n claims before: not left to the rented runner again)"
  else keep_place "$i" "$why"; fi
}

# split_left (claim): 0 when a file is left for the checking server. First, a file whose name the split never lands
# (LAND_RE) goes back for a hosted runner; then what is never sent (r_presend: the site gives no counts, a file owed a
# check alone, its runner failures used up), back for a hosted runner here (r_hosted), so the land job, which decides by
# the same rules, finds them decided
split_left() {
  local i left=1
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && -z ${LANDED_AT[$i]:-} ]] || continue
    # (a receipt already kept (the site's "refused": its push refused before) runs on the site's backstop clock
    # (KEEP_MAX_HOURS from its first keep, lib/submitstore.ts overKept), which any deferral can reach: never left where
    # a rented runner could delay it; a hosted runner checks it. Also one waiting on the filing order (WAIT))
    if [[ ${REFUSED[$i]:-0} =~ ^[1-9][0-9]*$ ]]; then unset 'WAIT[i]'; needs_hosted "$i" "kept before (its backstop clock runs): checked on a hosted runner"; continue; fi
    [[ -z ${WAIT[$i]:-} ]] || continue
    if [[ ! ${PATHS[$i]} =~ $LAND_RE ]]; then needs_hosted "$i" "its name has a character the site lane split does not land"; continue; fi
  done
  defer_dependents
  if (( REMOTE )); then r_params; r_presend || true; r_hosted; fi
  # (to a fixed point: a file deferred for its prerequisite may be a sibling's, and the other way round)
  local sig="" k
  for (( k = 0; k <= N; k++ )); do
    split_siblings; defer_dependents
    [[ "${VERDICT[*]}|${NEEDLOC[*]}|${!NEEDLOC[*]}" != "$sig" ]] || break
    sig="${VERDICT[*]}|${NEEDLOC[*]}|${!NEEDLOC[*]}"
  done
  for (( i = 0; i < N; i++ )); do [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} ]] && left=0; done
  return $left
}
# split_must <index> (claim): a file that must not stay held behind the rented work: deferred here and back for a runner
# with Lean (needs_lean: needs_hosted, or a stored mark kept), or kept before (its backstop clock runs), whatever the
# reason it was deferred for
split_must() {
  [[ ${VERDICT[$1]} == defer && -z ${LANDED_AT[$1]:-} ]] || return 1
  needs_lean "$1" || [[ ${REFUSED[$1]:-0} =~ ^[1-9][0-9]*$ ]]
}
# split_siblings (claim): a file back for a hosted runner takes its submission's other files with it (also one waiting
# on the filing order). The site claims a submission whole, and a claim without Lean (noLocal) leaves out a submission
# with a marked file: a sibling left to the rented work would keep the marked file held under this claim, and its
# submission from the hosted claim, until the land job (an hour or more). Not a file landed earlier (the land job
# reports and credits it)
split_siblings() {
  local i j pass moved
  for (( pass = 0; pass < N; pass++ )); do
    moved=0
    for (( i = 0; i < N; i++ )); do
      [[ -n ${SUBM[$i]:-} ]] && split_must "$i" || continue
      for (( j = 0; j < N; j++ )); do
        [[ $j != "$i" && ${SUBM[$j]:-} == "${SUBM[$i]}" && -z ${VERDICT[$j]} && -z ${LANDED_AT[$j]:-} ]] || continue
        unset 'WAIT[j]'
        needs_hosted "$j" "its submission's ${PATHS[$i]} goes to a hosted runner"; moved=1
      done
    done
    (( moved )) || break
  done
}
# split_claim (claim): claim.json handed over (and the run ends), or, with nothing for the checking server, the claim
# finished in this job (the outputs say so: no work run, no land but the lane's restart)
split_claim() {
  local i ld=""
  if split_left; then
    if split_report_decided; then split_handoff; exit 0; fi
    # (a file back for a hosted runner the site did not take back: never held behind the rented work. Nothing goes to
    # the rented runner; every file not decided back too, keeping its place, all reported below (the claim job's report;
    # if that fails too, its give-back, split_release))
    log "claim $CLAIM: the site did not take the files back for a hosted runner: nothing sent to the rented runner"
    for (( i = 0; i < N; i++ )); do
      [[ -n ${VERDICT[$i]} || -n ${LANDED_AT[$i]:-} ]] || { unset 'WAIT[i]'; keep_place "$i" "not sent to the rented runner this time (the site's report failed): tried again"; }
    done
  fi; for (( i = 0; i < N; i++ )); do [[ -z ${LANDED_AT[$i]:-} ]] || ld+="${ld:+ }${SEQ[$i]}"; done
  split_out claimed=1 work=0 "claim=$CLAIM" "landed=$ld"
  log "claim $CLAIM: nothing for the checking server: finished here"
}
# split_report_decided (claim, before the handoff): what the claim job decided already, rejected or deferred (a file
# back for a hosted runner among them: a receipt kept before must not wait behind the rented work), reported now (a
# second try after 10 s); only rows the site acknowledged are marked reported (claim.json says so, the land job leaves
# them). 1: a file back for a hosted runner is still held (not acknowledged): then nothing is handed over (split_claim)
split_report_decided() {
  local r ans s k try
  split_early_landed
  for try in 1 2; do
    r=$(results decided); [[ $r != "[]" ]] || break
    if ans=$(queue_api "$(jq -nc --arg c "$CLAIM" --argjson r "$r" '{action: "report", claim: $c, results: $r}')"); then
      while read -r s; do for (( k = 0; k < N; k++ )); do [[ ${SEQ[$k]} == "$s" ]] && REPORTED[$k]=1; done; done < <(
        jq -r --argjson sent "$r" '[$sent[].seq] as $q | .results[]? | select(.ok == true) | .seq | select(. as $s | $q | index($s))' <<< "$ans" 2>/dev/null)
      log "claim: reported $(jq length <<< "$r") files decided here, before the handoff"
      # (each one, and how many per reason: the rented run only gets what is left; 9 Dec run 48278015010 reported 46 of
      # 49 with no file named)
      # (paths and reasons with control characters made spaces, and cut: a path the site sent need not be a valid one)
      split_dseq=" $(jq -r '.[].seq' <<< "$r" 2>/dev/null | tr '\n' ' ') "
      for (( k = 0; k < N; k++ )); do
        [[ $split_dseq == *" ${SEQ[$k]} "* ]] || continue
        split_lp=${PATHS[$k]:-?}; split_lp=${split_lp//[[:cntrl:]]/ }; split_lr=${REASON[$k]:-}; split_lr=${split_lr//[[:cntrl:]]/ }
        log "claim: decided here: ${SEQ[$k]} ${split_lp:0:200}: ${VERDICT[$k]}${LANDED_AT[$k]:+ landed ${LANDED_AT[$k]:0:10}}: ${split_lr:0:160}"
      done
      jq -r '.[] | "\(.outcome): \(.reason // "" | tostring | gsub("[[:cntrl:]]"; " ") | gsub("\\(#[0-9]+\\)"; "(#N)") | .[0:100])"' <<< "$r" 2>/dev/null |
        sort | uniq -c | sort -rn | while read -r c rest; do log "claim: decided here, by reason: $c x $rest"; done || true
    else log "claim: the report of what was decided here failed (try $try)"; fi
    split_held_back || return 0
    (( try == 2 )) || sleep "${SITE_SPLIT_REPORT_PAUSE:-10}"
  done
  ! split_held_back
}
# split_held_back: 0 when a file that must not stay held (split_must), or any file of its submission (the site claims it
# whole: one landed earlier too), is not reported yet
split_held_back() {
  local i subs=" "
  for (( i = 0; i < N; i++ )); do
    split_must "$i" || continue
    [[ -z ${REPORTED[$i]:-} ]] && return 0
    subs+="${SUBM[$i]:-} "
  done
  for (( i = 0; i < N; i++ )); do
    [[ -n ${SUBM[$i]:-} && $subs == *" ${SUBM[$i]} "* && -z ${REPORTED[$i]:-} ]] && return 0
  done
  return 1
}
# split_early_landed (claim, before the early report): a file landed earlier (its landing on main checked: path, bytes,
# a claim that held it) in the submission of a file that must not stay held is reported landed with it, so the site
# releases the whole submission (its credit owed: the site's sweep credits it; the land job no longer holds it)
split_early_landed() {
  local i j
  for (( i = 0; i < N; i++ )); do
    [[ -n ${SUBM[$i]:-} ]] && split_must "$i" || continue
    for (( j = 0; j < N; j++ )); do
      [[ ${SUBM[$j]:-} == "${SUBM[$i]}" && -n ${LANDED_AT[$j]:-} ]] && EARLY_LANDED[$j]=1
    done
  done
  return 0
}
split_handoff() {
  local f=${SITE_SPLIT_CLAIM:-} i sha rs="" nl=""
  [[ -n $f ]] || die "SITE_SPLIT=claim: no SITE_SPLIT_CLAIM"
  : > "$BC/split.state.l" || die "cannot write $BC/split.state.l"
  for (( i = 0; i < N; i++ )); do
    jq -nc --arg v "${VERDICT[$i]}" --arg r "${REASON[$i]}" --arg t "${RETRY[$i]:-}" --arg w "${WAIT[$i]:-}" --arg s "${STATUS[$i]}" \
      --arg k "${KIND[$i]}" --arg l "${LANDED_AT[$i]:-}" --arg n "${NEEDLOC[$i]:-}" --arg p "${REPORTED[$i]:-}" \
      '{verdict: $v, reason: $r, retry: $t, wait: $w, status: $s, kind: $k, landedAt: $l, needLoc: $n, reported: $p}' >> "$BC/split.state.l" || die "cannot write the claim's state"
    rs+="${rs:+ }${SEQ[$i]}"
    if needs_lean "$i"; then nl+="${nl:+ }${SEQ[$i]}"; fi
  done
  printf '%s' "$ans" > "$BC/split.answer.json" || die "cannot write the claim"
  jq -n --arg c "$CLAIM" --arg s "$START" --arg m "${MAIN_AT:-}" --argjson at "$SPLIT_AT" --argjson d "$deadline" \
    --slurpfile a "$BC/split.answer.json" --slurpfile st "$BC/split.state.l" --arg box "${LF_BOX_ID:-}" \
    '{v: 1, claim: $c, start: $s, main: $m, claimedAt: $at, deadline: $d, answer: $a[0], state: $st}
     + (if $box == "" then {} else {lfBox: $box} end)' > "$f.tmp" &&
    mv -f "$f.tmp" "$f" || die "cannot write $f"
  sha=$(split_sha "$f") && [[ $sha =~ ^[0-9a-f]{64}$ ]] || die "cannot read $f back"
  # (the claim id and its receipts too: a hosted job can give the claim back with these alone, split_release)
  local ld=""; for (( i = 0; i < N; i++ )); do [[ -z ${LANDED_AT[$i]:-} ]] || ld+="${ld:+ }${SEQ[$i]}"; done
  split_out claimed=1 work=1 "claim=$CLAIM" "sha256=$sha" "claimed_at=$SPLIT_AT" "receipts=$rs" "needloc=$nl" "landed=$ld" || die "cannot write the job's outputs"
  SPLIT_HANDED=1
  log "claim $CLAIM: $N files handed to the checks on the rented runner (claim.json, sha256 $sha)"
}
# split_claim_trap (the claim job's EXIT trap, from the claim on): the renewal stopped, the server's batches cancelled,
# then split_claim_exit with the run's exit status
split_claim_trap() { local rc=$?; renewal_stop; r_exit; split_claim_exit "$rc"; }
# split_claim_exit <exit status> (the claim job's EXIT trap): claimed, and neither handed over nor reported: the files
# not decided go back, keeping their place (receipt numbers reused, exit 5: nothing, as without the split)
split_claim_exit() {
  local rc=$1 i r
  [[ -n ${SPLIT_TAKEN:-} && -z ${SPLIT_HANDED:-} && -z ${REPORT_SENT:-} ]] || return 0
  (( rc != 5 )) || return 0
  # (stopped before main's landings of its receipts were known ("landed earlier"): one may be on main already, so
  # nothing is deferred from here; the job's give-back step (split_release) checks main and gives the claim back)
  if [[ -z ${SPLIT_SCANNED:-} ]]; then
    log "the claim job stopped (exit $rc) before its landings on main were known: left to the job's give-back"; return 0
  fi
  log "the claim job stopped (exit $rc) before the claim was handed over or reported: its files go back, keeping their place"
  for (( i = 0; i < N; i++ )); do
    [[ -n ${VERDICT[$i]} ]] || keep_place "$i" "the claim's job stopped before its checks: tried again"
  done
  r=$(results) && [[ $r != "[]" ]] || return 0
  queue_api "$(jq -nc --arg c "$CLAIM" --argjson r "$r" '{action: "report", claim: $c, results: $r}')" > /dev/null ||
    log "the files could not be given back (the claim lapses)"
}

# split_result (work): result.json, data only: for each receipt the work job sent, the server's batch id; the timing
# and a few log lines, for the record. Nothing else: the land job decides every outcome from the server's own results
split_result() {
  local f=${SITE_SPLIT_RESULT:-} i
  [[ -n $f ]] || die "SITE_SPLIT=work: no SITE_SPLIT_RESULT"
  [[ ! -e $BC/split.forbidden ]] || die "SITE_SPLIT=work: stopped earlier: no result.json"
  : > "$BC/split.batches" || die "cannot write $BC/split.batches"
  for (( i = 0; i < N; i++ )); do
    [[ ${RBAT[$i]:-} =~ $SPLIT_BID_RE ]] && printf '%s\t%s\n' "${SEQ[$i]}" "${RBAT[$i]}" >> "$BC/split.batches"
  done
  jq -Rn --arg c "$CLAIM" --argjson t0 "${SPLIT_T0:-0}" --argjson t1 "$(date +%s)" --argjson r "${r_round:-0}" \
    '[inputs | split("\t")] | {v: 2, claim: $c, batches: (map({key: .[0], value: .[1]}) | from_entries),
     timing: {started: $t0, ended: $t1, rounds: $r}, log: (group_by(.[1]) | map("batch \(.[0][1]): \(length) files"))}' \
    < "$BC/split.batches" > "$f.tmp" && mv -f "$f.tmp" "$f" || die "cannot write $f"
  log "result.json: $(grep -c . "$BC/split.batches") receipts sent to the checking server"
}

# split_gh <path>: one GET of GitHub's API (the land job's token), cut at 60 s; its JSON on stdout
split_gh() { timeout -k 5 60 gh api "$1" 2> /dev/null; }
# split_work_run (land, before its budget is counted): the work run, looked up through GitHub's API, never from anything
# the rented runner wrote: runs of SITE_SPLIT_WORKFLOW (rented-lane.yml) since the claim, of this repository, whose
# run-name is "rented-lane <correlation id>" (the claim job's output: "<its run id>-<attempt>-<claim>"), dispatched
# (workflow_dispatch) on SITE_SPLIT_WORK_REF (rented-lane), at that workflow's path. Exactly one such run (none, or a
# run of that name that is not all of these, or two: not usable), waited for until it has completed, at most until
# claim.json's deadline and SITE_SPLIT_WORK_GRACE (it sends nothing past that deadline), and SITE_SPLIT_LAND_MIN before
# SITE_DEADLINE; a run still going then is cancelled (best effort) and not used. SPLIT_WORK: its conclusion as the API
# gives it (success, failure, cancelled, ...), or none (not found), ambiguous, timed_out, unreadable; SPLIT_WORK_RUN its
# id. Each poll every SITE_SPLIT_POLL_SECONDS (30)
split_work_run() {
  local corr=${SITE_SPLIT_CORRELATION:-} wf=${SITE_SPLIT_WORKFLOW:-rented-lane.yml} ref=${SITE_SPLIT_WORK_REF:-rented-lane}
  local grace=${SITE_SPLIT_WORK_GRACE:-900} find=${SITE_SPLIT_FIND_SECONDS:-900} poll=${SITE_SPLIT_POLL_SECONDS:-30} until find_by since runs sel n id st now
  SPLIT_WORK=none; SPLIT_WORK_RUN=""
  [[ $grace =~ ^[0-9]{1,6}$ ]] || grace=900; [[ $find =~ ^[0-9]{1,6}$ ]] || find=900; [[ $poll =~ ^[1-9][0-9]{0,3}$ ]] || poll=30
  if [[ ! $corr =~ ^[0-9]{1,20}-[0-9]{1,4}-c[0-9]{15,24}$ || ${corr##*-} != "$CLAIM" ]]; then
    log "the work run: no correlation id of this claim from the claim job's outputs ('$corr'): not looked for"; return 0
  fi
  if [[ ! $wf =~ ^[a-z0-9_-]{1,64}\.ya?ml$ || ! $ref =~ ^[A-Za-z0-9][A-Za-z0-9_.-]{0,99}$ ]]; then log "the work run: SITE_SPLIT_WORKFLOW or SITE_SPLIT_WORK_REF unusable"; return 0; fi
  until=$(( SPLIT_DEADLINE + 10#$grace )); (( deadline == 0 || deadline - land_min >= until )) || until=$(( deadline - land_min ))
  # (the find window from the later of the claim and this lookup's start: the claim job may take half an hour after its
  # claim, and GitHub lists a run dispatched a moment ago only seconds later)
  find_by=$(( $(date +%s) > SPLIT_AT ? $(date +%s) + 10#$find : SPLIT_AT + 10#$find )); (( find_by <= until )) || find_by=$until
  since=$(date -u -d "@$(( SPLIT_AT - 600 ))" +%Y-%m-%dT%H:%M:%SZ)
  while :; do
    now=$(date +%s)
    # (once found, the run is read by its id (a page of 100 runs could have lost it to newer ones); until then the runs
    # created since the claim, at most 100: two of this claim's name on it, or one that is not the dispatched one, and
    # none is used)
    if [[ -n $SPLIT_WORK_RUN ]] && runs=$(split_gh "repos/$REPO/actions/runs/$SPLIT_WORK_RUN") && runs=$(jq -c '{workflow_runs: [.]}' <<< "$runs" 2> /dev/null); then :
    elif [[ -z $SPLIT_WORK_RUN ]] && runs=$(split_gh "repos/$REPO/actions/workflows/$wf/runs?event=workflow_dispatch&branch=$ref&created=%3E%3D$since&per_page=100"); then :
    else runs=""; fi
    if [[ -n $runs ]]; then
      # (every run whose run-name is this claim's: each must be the dispatched run on the branch, of this workflow and
      # repository; anything else of that name, or two, and none is used)
      sel=$(jq -c --arg t "rented-lane $corr" --arg r "$ref" --arg p ".github/workflows/$wf" --arg repo "$REPO" '
        [.workflow_runs[]? | select(.display_title == $t)]
        | {n: length, ok: [.[] | select(.head_branch == $r and .event == "workflow_dispatch" and (.path == $p or .path == ($p + "@refs/heads/" + $r))
                                        and .repository.full_name == $repo and .head_repository.full_name == $repo
                                        and (.id | type == "number"))]}
        | {n, k: (.ok | length), id: (.ok[0].id // null), status: (.ok[0].status // ""), conclusion: (.ok[0].conclusion // "")}' <<< "$runs" 2> /dev/null) || sel=""
      n=$(jq -r '.n' <<< "$sel" 2> /dev/null)
      if [[ ! $n =~ ^[0-9]+$ ]]; then log "the work run: the API's answer is not readable"
      elif (( n > 1 )) || [[ $(jq -r '.k' <<< "$sel") != "$n" ]]; then
        SPLIT_WORK=ambiguous; log "the work run: $n runs named for this claim, not each the one dispatched on $ref: none used"; return 0
      elif (( n == 1 )); then
        id=$(jq -r '.id' <<< "$sel"); st=$(jq -r '.status' <<< "$sel")
        [[ $id =~ ^[0-9]{1,20}$ ]] || { SPLIT_WORK=unreadable; log "the work run: its id is not readable"; return 0; }
        SPLIT_WORK_RUN=$id
        if [[ $st == completed ]]; then
          # (read by its id: a last look at the runs listed since the claim, so a second run of this claim's name made
          # meanwhile still makes it ambiguous; a list that cannot be read changes nothing)
          if runs=$(split_gh "repos/$REPO/actions/workflows/$wf/runs?event=workflow_dispatch&branch=$ref&created=%3E%3D$since&per_page=100") &&
             n=$(jq -r --arg t "rented-lane $corr" '[.workflow_runs[]? | select(.display_title == $t)] | length' <<< "$runs" 2> /dev/null) &&
             [[ $n =~ ^[0-9]+$ ]] && (( n > 1 )); then
            SPLIT_WORK=ambiguous; log "the work run: $n runs named for this claim: none used"; return 0
          fi
          SPLIT_WORK=$(jq -r '.conclusion | strings | select(test("^[a-z_]{1,32}$"))' <<< "$sel"); SPLIT_WORK=${SPLIT_WORK:-unreadable}
          log "the work run $id ($wf on $ref): $SPLIT_WORK"; return 0
        fi
      elif (( now >= find_by )); then log "the work run: none found for this claim by $(date -u -d "@$find_by" +%H:%M:%S): not used"; return 0
      fi
    else log "the work run: the runs of $wf could not be listed: again in ${poll}s"; fi
    if (( now + poll > until )); then
      if [[ -n $SPLIT_WORK_RUN ]]; then
        SPLIT_WORK=timed_out; log "the work run $SPLIT_WORK_RUN has not ended in its time: cancelled, not used"
        timeout -k 5 60 gh api -X POST "repos/$REPO/actions/runs/$SPLIT_WORK_RUN/cancel" > /dev/null 2>&1 || log "the work run $SPLIT_WORK_RUN could not be cancelled"
      else log "the work run: none found for this claim in its time: not used"; fi
      return 0
    fi
    sleep "$poll"
  done
}
# split_fetch_result (land, after the work run succeeded): its artifact site-result, fetched by this job (GitHub's API,
# its own token) into a directory of its own: exactly one such artifact, unexpired, a zip of at most SPLIT_ZIP_MAX bytes
# (counted as it arrives), holding exactly one member, result.json, a file (no link), of at most SPLIT_RESULT_MAX bytes,
# extracted to a file of this job's naming; never unpacked as a tree. Prints that file's path; 1 when not usable
SPLIT_ZIP_MAX=$(( 262144 + 65536 ))
split_fetch_result() {
  local d="$BC/split.result" arts aid sz names info m
  [[ $SPLIT_WORK_RUN =~ ^[0-9]{1,20}$ && -n $BC && $BC == /* ]] || return 1
  rm -rf -- "$d"; mkdir -p -- "$d" || return 1
  arts=$(split_gh "repos/$REPO/actions/runs/$SPLIT_WORK_RUN/artifacts?per_page=100") || { log "the work run's artifacts could not be listed"; return 1; }
  aid=$(jq -r '[.artifacts[]? | select(.name == "site-result" and .expired != true)] | if length == 1 and (.[0].id | type == "number") then "\(.[0].id) \(.[0].size_in_bytes // -1)" else "" end' <<< "$arts" 2> /dev/null) || aid=""
  read -r aid sz <<< "$aid"
  [[ $aid =~ ^[0-9]{1,20}$ ]] || { log "the work run has not exactly one artifact site-result: not read"; return 1; }
  if [[ ! $sz =~ ^[0-9]{1,12}$ ]] || (( sz > SPLIT_ZIP_MAX )); then log "the work run's artifact is over $SPLIT_ZIP_MAX bytes (${sz}): not read"; return 1; fi
  timeout -k 5 60 gh api "repos/$REPO/actions/artifacts/$aid/zip" 2> /dev/null | head -c $(( SPLIT_ZIP_MAX + 1 )) > "$d/a.zip"
  sz=$(stat -c %s -- "$d/a.zip" 2> /dev/null) || sz=""
  if [[ ! $sz =~ ^[0-9]{1,12}$ ]] || (( sz == 0 || sz > SPLIT_ZIP_MAX )); then log "the work run's artifact could not be fetched, or is over $SPLIT_ZIP_MAX bytes: not read"; return 1; fi
  names=$(unzip -Z1 "$d/a.zip" 2> /dev/null) || names=""
  [[ $names == result.json ]] || { log "the work run's artifact holds other than result.json alone ($(head -c 200 <<< "$names" | tr '\n' ' ')): not read"; return 1; }
  # (zipinfo's line for it: its mode first (a link: l), its size fourth)
  info=$(unzip -Z "$d/a.zip" result.json 2> /dev/null | tail -1) || info=""
  read -r m _ _ sz _ <<< "$info"
  if [[ ${m:0:1} == l || ! $sz =~ ^[0-9]{1,12}$ ]] || (( sz > SPLIT_RESULT_MAX )); then log "the work run's result.json is a link, or over $SPLIT_RESULT_MAX bytes: not read"; return 1; fi
  unzip -p "$d/a.zip" result.json 2> /dev/null | head -c $(( SPLIT_RESULT_MAX + 1 )) > "$d/result.json" || return 1
  printf '%s\n' "$d/result.json"
}

# split_batches <result.json> (land): the rented runner's result.json, read as untrusted data: at most SPLIT_RESULT_MAX
# bytes (checked before it is parsed), this claim's, v 2; of it only the receipts' batch ids ("<receipt>": an id of
# SPLIT_BID_RE) to $BC/split.batches, and its timing (whole numbers) and log lines (printable, 50 at most, 300
# characters each) to this job's log. Anything else in it is ignored; a receipt with no such batch id goes back keeping
# its place (split_gate). 1: not usable at all
SPLIT_RESULT_MAX=262144
split_batches() {
  local rf=$1 sz t line
  : > "$BC/split.batches" || return 1
  [[ -n $rf && -f $rf && ! -L $rf && -r $rf ]] || { log "no result.json from the work run"; return 1; }
  sz=$(stat -c %s -- "$rf" 2> /dev/null) || sz=""
  if [[ ! $sz =~ ^[0-9]{1,12}$ ]] || (( sz > SPLIT_RESULT_MAX )); then log "result.json is over $SPLIT_RESULT_MAX bytes (${sz:-?}): not read"; return 1; fi
  jq -e --arg c "$CLAIM" 'type == "object" and .v == 2 and .claim == $c' "$rf" > /dev/null 2>&1 || { log "result.json is not readable, or not this claim's"; return 1; }
  jq -r '.batches | objects | to_entries[] | select((.key | test("^(0|[1-9][0-9]{0,11})$")) and (.value | type == "string" and test("^[A-Za-z0-9][A-Za-z0-9_-]{0,79}$")))
         | "\(.key)\t\(.value)"' "$rf" > "$BC/split.batches" 2> /dev/null || { log "result.json's batch ids are not readable"; return 1; }
  t=$(jq -r '[.timing | objects | to_entries[:16][] | select((.key | test("^[a-z_]{1,32}$")) and (.value | type == "number" and . >= 0 and . < 1e12 and . == floor))
             | "\(.key)=\(.value)"] | join(" ")' "$rf" 2> /dev/null) || t=""
  [[ -z $t ]] || log "the rented runner's timing: $t"
  while IFS= read -r line; do [[ -z $line ]] || log "the rented runner: $line"; done < <(jq -r '.log | arrays | .[:50][] | strings | gsub("[^ -~]"; "") | .[:300]' "$rf" 2> /dev/null)
  return 0
}
# split_landed_here <index> (land, a file the claim still holds): 0 when this claim's own landing of it is on main (a
# land job that pushed and then could not report: its rerun), LANDED_AT set to it. Only a "[site] N files (claim
# <this claim>)" (or the publisher's "(claims ... <this claim> ...)") commit on main's first-parent line since START, with one parent, authored and committed by the job's
# identity, whose Receipt: line names this receipt at its path, and that holds the claim's blob there, changed against
# its first parent
split_landed_here() {
  local i=$1 c
  while read -r c; do
    [[ $c =~ ^[0-9a-f]{40}$ ]] || continue
    "${G[@]}" log -1 --format=%B "$c" 2> /dev/null | awk -v s="${SEQ[$i]}" -v p="${PATHS[$i]}" '$1 == "Receipt:" && $2 == s && $3 == p { f = 1 } END { exit !f }' || continue
    [[ $("${G[@]}" rev-parse -q --verify "$c:${PATHS[$i]}" 2> /dev/null) == "${BLOB[$i]}" ]] || continue
    # (round 12: and changed by that commit against its first parent: its landing, not a commit that still holds it)
    [[ $("${G[@]}" rev-parse -q --verify "$c^1:${PATHS[$i]}" 2> /dev/null) != "${BLOB[$i]}" ]] || continue
    LANDED_AT[$i]=$c; VERDICT[$i]=accepted; REASON[$i]=""; SPLIT_HERE[$i]=1
    log "${PATHS[$i]} (receipt ${SEQ[$i]}): landed by this claim already ($c): reported landed"
    return 0
  done < <("${G[@]}" log --first-parent --format='%H%x09%P%x09%an%x09%ae%x09%cn%x09%ce%x09%s' "$SPLIT_START..refs/batch/main" -- 2> /dev/null |
    awk -F'\t' -v n="$BOT_NAME" -v e="$BOT_EMAIL" -v s="[site] " -v t=" files (claim $CLAIM)" -v cl="$CLAIM" \
      '$2 ~ /^[0-9a-f]+$/ && length($2) == 40 && $3 == n && $4 == e && $5 == n && $6 == e {
         if (index($7, s) == 1 && substr($7, length($7) - length(t) + 1) == t) { print $1; next }
         # (the publisher'"'"'s aggregated [site] commit of a turn, .github/publisher-lanes: "(claims c1 c2 ...)" naming this claim)
         if ($7 ~ /^\[site\] [0-9]+ files \(claims c[0-9]+( c[0-9]+)*\)$/) { x = $7; sub(/^.*\(claims /, "", x); sub(/\)$/, "", x)
           k = split(x, a, " "); for (j = 1; j <= k; j++) if (a[j] == cl) { print $1; break } } }')
  return 1
}
# split_gate (land): only the files the claim still holds; those this claim landed already (split_landed_here) reported
# landed; the rest decided here (split_decide), from the checking server's results this job reads itself; what is left
# back, keeping its place (split_box_back)
split_gate() {
  local i rans held rf="" usable=0
  rans=$(queue_api "$(jq -nc --arg c "$CLAIM" '{action: "renew", claim: $c}')") ||
    die "the site's renewal failed: nothing landed or reported (a rerun of this job tries again; else site-final gives the claim back)"
  held=$(jq -r '.held[]? | numbers' <<< "$rans" 2> /dev/null) || held=""
  if [[ -z $held ]]; then log "the claim $CLAIM holds nothing any more (reported already, or its lease lapsed): nothing to land or report"; exit 0; fi
  for (( i = 0; i < N; i++ )); do
    grep -qxF -- "${SEQ[$i]}" <<< "$held" && continue
    SPLIT_GONE[$i]=1; REPORTED[$i]=1   # (not this claim's any more: neither landed, reported nor credited)
  done
  timeout -k 5 120 "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" 2> /dev/null || log "main could not be fetched: this claim's earlier landing not looked for"
  for (( i = 0; i < N; i++ )); do
    [[ -z ${SPLIT_GONE[$i]:-} && -z ${LANDED_AT[$i]:-} ]] || continue
    split_landed_here "$i" || true
  done
  if [[ -n $SPLIT_NOREMOTE ]]; then log "the checking server is not set up for this job (SITE_REMOTE_WAVES, LEANFAST_*): nothing looked up"
  elif [[ -n $SPLIT_NOTIME ]]; then log "no time left to land (SITE_SPLIT_LAND_MIN before SITE_DEADLINE): nothing looked up"
  elif [[ $SPLIT_WORK != success ]]; then log "the work run ended ${SPLIT_WORK:-without a result}: result.json not read"
  elif rf=$(split_fetch_result) && split_batches "$rf"; then usable=1; fi
  if (( usable )); then split_decide
  else log "every file of the claim not decided goes back, keeping its place"; fi
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} && -z ${SPLIT_GONE[$i]:-} ]] || continue
    split_box_back "$i" "not decided by the checks on the rented runner: tried again"
  done
  log "land: $(for (( i = 0; i < N; i++ )); do [[ -n ${SPLIT_GONE[$i]:-} ]] && echo gone || echo "${VERDICT[$i]:-waits}"; done | sort | uniq -c | tr '\n' ' ')"
}
# split_progress (land, after the landing and the report): progress=1, the job's output, when a file of a batch this job
# looked up itself was landed by this job or rejected by the server: the lane starts its next run only then (or after a
# claim with nothing for the checking server). A cancel, an old commit, a missing verdict (the box's possible doing), an
# accept handed back by the landing's own rules (plan), and junk from a "successful" work run: no progress
split_progress() {
  local i
  for (( i = 0; i < N; i++ )); do
    [[ -n ${RBAT[$i]:-} && -z ${SPLIT_HERE[$i]:-} ]] || continue
    if [[ -n ${LANDED_AT[$i]:-} || ${VERDICT[$i]:-} == rejected ]]; then split_out progress=1; return 0; fi
  done
}
# split_decide (land): every outcome, as tools/site_batch_remote.sh decides it for a claim checked whole, from its own
# rules: what is never sent (r_presend), what could be sent (r_settle: so a batch named for any other file is not
# read), each such file's job looked up by this job (split_batch_ok, split_lookup, r_verdict), the dependents (r_settle)
# and what goes back for a hosted runner (r_hosted). Every lookup within SITE_SPLIT_LOOKUP_SECONDS (900) of the first,
# and before SITE_DEADLINE less SITE_SPLIT_LAND_MIN / 2; past it, the files not looked up go back keeping their place
split_decide() {
  local i b lk
  r_params
  r_presend || return 0
  r_settle
  lk=${SITE_SPLIT_LOOKUP_SECONDS:-900}; [[ $lk =~ ^[0-9]{1,6}$ ]] || lk=900
  SPLIT_LK_UNTIL=$(( $(date +%s) + 10#$lk )); (( deadline == 0 || deadline - land_min / 2 >= SPLIT_LK_UNTIL )) || SPLIT_LK_UNTIL=$(( deadline - land_min / 2 ))
  # (the files the work job could have sent: "s<seq>\t<path>\t<sha256>" lines, $BC/lk.want; a file the claim no longer
  # holds too, as a batch-mate: it was sent, its outcome is just not this job's to decide)
  rm -f "$BC"/lk.*; : > "$BC/lk.want"
  # (and the files this claim landed already, a rerun after a push whose report was lost: still batch-mates of the rest)
  for (( i = 0; i < N; i++ )); do
    [[ -n ${SPLIT_HERE[$i]:-} ]] || continue
    r_sendable "$i" || continue
    printf 's%s\t%s\t%s\n' "${SEQ[$i]}" "${PATHS[$i]}" "$(split_sha "$BC/rf/$i.lean")" >> "$BC/lk.want"
  done
  for i in "${R_TODO[@]}"; do
    [[ -z ${SPLIT_HERE[$i]:-} ]] || continue
    r_sendable "$i" || continue
    printf 's%s\t%s\t%s\n' "${SEQ[$i]}" "${PATHS[$i]}" "$(split_sha "$BC/rf/$i.lean")" >> "$BC/lk.want"
  done
  for i in "${R_TODO[@]}"; do
    [[ -z ${SPLIT_GONE[$i]:-} && -n ${RFILE[$i]:-} ]] || continue
    b=$(awk -F '\t' -v s="${SEQ[$i]}" '($1 "") == (s "") { print $2; exit }' "$BC/split.batches")
    if [[ ! $b =~ $SPLIT_BID_RE ]]; then log "${PATHS[$i]} (receipt ${SEQ[$i]}): no batch of the checking server named for it: not decided"; continue; fi
    split_batch_ok "$b" || { log "${PATHS[$i]} (receipt ${SEQ[$i]}): batch $b is not usable: not decided"; continue; }
    split_lookup "$i" "$b" || true
  done
  r_settle
  r_hosted
}
# split_batch_ok <batch> (land): 0 when the batch, read once by this job with its own key (GET /v1/batches/<batch>,
# cut at 40 s; within the lookups' budget), is one the work job could have made for this claim: every job in it is a
# file of this claim the work job could have sent ($BC/lk.want: no other file, no batch-mate of the rented runner's
# own), by its id s<seq>, at its path, with the sha256 of the claim's bytes (the job's content_sha256 and its result's,
# each when there; at least one), each receipt once, SPLIT_PART_MAX jobs at most, and its try timeout, when the server
# always names it (try_timeout_s, a whole number; a batch without one is not used), no less than the lane's (r_try). A file's job is used only from the batch result.json names
# for it (split_lookup). Decided once per batch, a failure included ($BC/lk.<batch>.ok, .bad)
split_batch_ok() {
  local b=$1 f="$BC/lk.$1.json" out why
  [[ ! -e $BC/lk.$b.bad ]] || return 1
  [[ ! -e $BC/lk.$b.ok ]] || return 0
  [[ -s $BC/lk.want ]] || { : > "$BC/lk.$b.bad"; return 1; }
  if (( $(date +%s) >= SPLIT_LK_UNTIL )); then log "batch $b: no time left for its lookup"; : > "$BC/lk.$b.bad"; return 1; fi
  # (at most 40 s, and never past the lookups' budget)
  local lt=$(( SPLIT_LK_UNTIL - $(date +%s) )); (( lt > 40 )) && lt=40; (( lt >= 1 )) || lt=1
  out=$(timeout -k 2 "$lt" "${LF[@]}" status "$b" 2> /dev/null) || out=""
  if [[ $(jq -r '.status // 0' <<< "$out" 2> /dev/null) != 200 ]]; then log "the checking server did not give batch $b"; : > "$BC/lk.$b.bad"; return 1; fi
  printf '%s\n' "$out" > "$f" || { : > "$BC/lk.$b.bad"; return 1; }
  why=$(jq -r --argjson max "$SPLIT_PART_MAX" --argjson try "${r_try:-1800}" \
    --argjson w "$(jq -Rn '[inputs | split("\t") | {key: .[0], value: {path: .[1], sha: .[2]}}] | from_entries' < "$BC/lk.want")" '
    .body as $b | ($b.jobs) as $j
    | if ($j | type) != "array" or ($j | length) == 0 then "it has no jobs"
      elif ($j | length) > $max then "it has \($j | length) jobs, over \($max)"
      elif any($j[]; (.id | type) != "string" or $w[.id] == null) then "a job in it is not one of this claim'"'"'s files"
      elif ([$j[] | .id] | unique | length) != ($j | length) then "a receipt is in it more than once"
      elif any($j[]; .path != $w[.id].path) then "a job in it is at another path than its receipt'"'"'s"
      elif any($j[]; (.content_sha256 // null) as $t | ((.result | objects | .content_sha256) // null) as $r
                     | ($t == null and $r == null) or ($t != null and $t != $w[.id].sha) or ($r != null and $r != $w[.id].sha)) then
        "a job in it is about other bytes than the claim'"'"'s (or names no content_sha256)"
      elif ($b.try_timeout_s | type) != "number" or $b.try_timeout_s != ($b.try_timeout_s | floor) then "it names no try timeout (try_timeout_s)"
      elif $b.try_timeout_s < $try then "its try timeout, \($b.try_timeout_s) s, is under the lane'"'"'s \($try) s"
      else "" end' "$f" 2> /dev/null) || why="it is not readable"
  if [[ -n $why ]]; then log "batch $b: $why: none of its jobs used"; : > "$BC/lk.$b.bad"; return 1; fi
  : > "$BC/lk.$b.ok"
}
# split_lookup <index> <batch> (after split_batch_ok): the file's job in it (id s<seq>, exactly one, at its path),
# ended, mapped as tools/site_batch_remote.sh maps it (r_jobres, r_result, r_verdict); 1 when it decides nothing
split_lookup() {
  local i=$1 b=$2 f="$BC/lk.$2.json" out job st
  job=$(jq -c --arg id "s${SEQ[$i]}" '[.body.jobs[]? | select(.id == $id)] | if length == 1 then .[0] else empty end' "$f" 2> /dev/null) || job=""
  [[ -n $job ]] || { log "${PATHS[$i]} (receipt ${SEQ[$i]}): batch $b has no job for it: not decided"; return 1; }
  st=$(jq -r '.state // "" | strings' <<< "$job" 2> /dev/null) || st=""
  [[ $(jq -r '.path // "" | strings' <<< "$job") == "${PATHS[$i]}" && ( $st == "done" || $st == "failed" || $st == "cancelled" ) ]] ||
    { log "${PATHS[$i]} (receipt ${SEQ[$i]}): batch $b's job for it is not at its path, or has not ended ($st): not decided"; return 1; }
  out=$(jq -r "$R_JOBRES"' r_jobres' <<< "$job" 2> /dev/null) || out=""
  [[ -n $out ]] || return 1
  log "${PATHS[$i]} (receipt ${SEQ[$i]}): batch $b, looked up by this job (job $st)"
  RBASE[$i]=$START; RBAT[$i]=$b; RSTATE[$i]=sent; BYID[s${SEQ[$i]}]=$i
  r_result "$i" "$out"
  [[ ${VERDICT[$i]} != accepted ]] || SPLIT_OK[$i]=1
  return 0
}
# split_diff_ok <main> <commit> <index>...: the landing commit, before its push: one parent, main as fetched; its diff
# against it exactly the given files, each gated (SPLIT_OK), at a LAND_RE path, added (a proof replacing one on main:
# modified) as a regular file with the claim's blob; nothing else (every line of the diff exactly "<modes, ids, status>\t<path>": a path git quotes or splits is not
# one of them)
split_diff_ok() {
  local live=$1 c=$2 i want got par st; shift 2
  (( $# )) || { log "the landing commit: no file"; return 1; }
  par=$("${G[@]}" rev-list --parents -n 1 "$c" 2> /dev/null) && [[ $par == "$c $live" ]] ||
    { log "the landing commit: its parents are not main as fetched ($par)"; return 1; }
  for i; do
    [[ ${SPLIT_OK[$i]:-} == 1 && ${VERDICT[$i]} == accepted && ${PATHS[$i]} =~ $LAND_RE && ${BLOB[$i]} =~ ^[0-9a-f]{40}$ ]] ||
      { log "the landing commit: ${PATHS[$i]} (receipt ${SEQ[$i]}) was not gated"; return 1; }
  done
  # (a proof replacing one on main, STATUS M, accepted as such (r_replace_meta): modified, as a regular file with the claim's
  # blob; every other file added)
  want=$(for i; do
    st=A; [[ ${STATUS[$i]:-A} == M && ${PATHS[$i]} == proofs/* ]] && st=M
    printf '%s 100644 %s %s\n' "$st" "${BLOB[$i]}" "${PATHS[$i]}"; done | sort)
  got=$("${G[@]}" diff-tree -r --no-renames --no-abbrev --no-commit-id "$live" "$c" 2> /dev/null |
    awk -F'\t' 'NF != 2 { print "unreadable line"; next } { split($1, a, " "); print a[5], a[2], a[4], $2 }' | sort) || got=""
  [[ -n $got && $got == "$want" ]] || { log "the landing commit's diff is not the gated files: $(head -c 300 <<< "$got")"; return 1; }
}

# split_renew (renew): the claim's lease, by the claim job's output claim id (never claim.json), until the jobs that
# finish the claim have ended
split_renew() {
  local every until next now ans held poll c=${SITE_SPLIT_CLAIM_ID:-}
  [[ $c =~ $SPLIT_CLAIM_RE ]] || die "SITE_SPLIT=renew: no claim id from the claim job's outputs ('$c'): nothing renewed"
  every=${SITE_RENEW_SECONDS:-600}; [[ $every =~ ^[0-9]{1,6}$ ]] || every=600
  every=$(( 10#$every < 60 ? 60 : 10#$every > 1800 ? 1800 : 10#$every ))
  poll=${SITE_SPLIT_POLL_SECONDS:-15}; [[ $poll =~ ^[1-9][0-9]{0,3}$ ]] || poll=15
  until=${SITE_SPLIT_RENEW_UNTIL:-}; [[ $until =~ ^[0-9]{1,12}$ ]] || until=$(( $(date +%s) + 5 * 3600 ))
  next=$(date +%s)
  while :; do
    now=$(date +%s)
    if (( now >= until )); then log "split renew: claim $c: the time bound is reached: stops"; return 0; fi
    if split_jobs_done; then log "split renew: claim $c: the jobs that finish the claim have ended: stops"; return 0; fi
    if (( now >= next )); then
      next=$(( now + every ))
      if ans=$(queue_api "$(jq -nc --arg c "$c" '{action: "renew", claim: $c}')"); then
        held=$(jq -r '.held[]? | numbers' <<< "$ans" 2> /dev/null) || held=""
        if [[ -z $held ]]; then log "split renew: claim $c holds nothing any more: stops"; return 0; fi
        log "split renew: claim $c renewed ($(wc -l <<< "$held") receipts held)"
      else log "split renew: claim $c: the renewal failed: again in ${every}s"; fi
    fi
    now=$(date +%s); (( next - now < poll )) && poll=$(( next - now < 1 ? 1 : next - now ))
    sleep "$poll"; poll=${SITE_SPLIT_POLL_SECONDS:-15}; [[ $poll =~ ^[1-9][0-9]{0,3}$ ]] || poll=15
  done
}
# split_jobs_done: 0 once the jobs API (run SITE_SPLIT_RUN_ID) lists EVERY job named in SITE_SPLIT_WATCH ("site-land
# site-final") and shows each completed (site-final skipped after a land that succeeded is completed too; one not listed
# yet, site-final while site-land runs or before GitHub has evaluated its condition, keeps the lease renewed: the
# release it may still make must find the claim held)
split_jobs_done() {
  local js r=${SITE_SPLIT_RUN_ID:-} w=${SITE_SPLIT_WATCH:-site-land site-final}
  [[ $r =~ ^[0-9]{1,20}$ && $w =~ ^[A-Za-z0-9_-]{1,64}(\ [A-Za-z0-9_-]{1,64}){0,7}$ ]] || return 1
  js=$(split_gh "repos/$REPO/actions/runs/$r/jobs?per_page=100") || return 1
  jq -e --arg w "$w" '($w | split(" ")) as $n | [.jobs[]? | select(.name as $x | $n | index($x))] as $l
    | (($n - [$l[] | .name]) | length) == 0 and all($l[]; .status == "completed")' <<< "$js" > /dev/null 2>&1
}
