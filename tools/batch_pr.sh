#!/usr/bin/env bash
# Batch pull requests (#164313, CydeWeys's follow-up): anyone may send many files in ONE pull request titled
# "[batch] ...", instead of one pull request per file. The regular pipeline skips such pull requests (check-proof.yml,
# verdict_one.sh, backlog_pass.sh, sweep_dead.py); this job (.github/workflows/batch-pr.yml) takes them:
#   - each file is checked on its own with the batch checker's own check (tools/batch_check.sh commit: the one-file
#     rules, the shortest-proof rule, the trusted lint and the Lean check in the sandbox), as a commit of main plus that
#     one file;
#   - statements first, then reductions, then proofs, each phase on top of main plus the files of the batch already
#     accepted, so a proof may travel with its own statement or reduction;
#   - every accepted file lands in ONE commit on main, with the pull request's head as second parent (GitHub marks the
#     pull request merged); a file whose prerequisite changed on main meanwhile, or that someone else landed first, is
#     left out;
#   - each landed file is credited as if it had been filed alone (tools/credit.sh, one file at a time), under its own
#     link. A proof or reduction whose statement (or reduction) came in the same batch is HELD: credited only once the
#     batch is HOLD_HOURS old (48) and its statement is not flagged in content/open_review.json or
#     content/community_review.json on main, so an easy statement and its own proof earn nothing until the statement
#     has stood review (CydeWeys, part 2). The scheduled sweep sends held credit when it becomes due;
#   - one comment lists every file with its verdict. Rejected files are not merged; they may be sent again.
# Usage: batch_pr.sh <pull request number> | --queue (every open [batch] pull request, oldest first, at most
# BATCH_QUEUE_MAX = 3) | --sweep (held credit of recent batches that became due) | --loop (open batches as they come,
# the site's queue (tools/site_batch.sh, while the site is live) and the sweeps, for BATCH_LOOP_MINUTES).
# Needs: REPO GH_TOKEN, WS (a sparse checkout of main with tools data reductions statements and full history, which this
# job moves), BC (work dir), and for the Lean check OMA_FC ELAN_HOME (as the batch checker). Optional: LANES (checks run
# at once, 2), BATCH_MAX (files, 200), HOLD_HOURS (48), DRY_RUN=1 (check and report only), CREDIT_ONLY=1 (send the
# credit of a batch already on main again; the site records each file under its own link, so sending again is safe),
# CHECK (the checker, default this checkout's tools/batch_check.sh), BATCH_PR_DEADLINE and BATCH_ALONE_SECONDS (below).
# SITE_NO_LOCAL_LEAN=1 (a runner that must never run a submission's Lean: batch-pr.yml sets it on every runner that is
# not GitHub-hosted): a batch's files are checked here with Lean (CHECK), so no batch is checked: a pull request's run
# and --queue refuse (exit 9), the loop skips the batches (its site claims, tools/site_batch.sh, go to the checking
# server, and the sweeps run); credit (CREDIT_ONLY, --sweep) and a batch already checked (the loop's group) are not checks.
# OMA_NO_LOCAL_CHECKS=1 (the runner's own hard switch, from its .env or service environment: no workflow sets it) implies
# it, whatever SITE_NO_LOCAL_LEAN says.
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
source "$ROOT/tools/batch_lib.sh" || { echo "cannot load tools/batch_lib.sh" >&2; exit 1; }
# The final reservation of every path a push lands (Julian's P1, 19 Dec 13:36Z: the filing order's accepted-hold check
# below is read once, hours before the push; a receipt credited at acceptance after it must stop the push): taken right
# before every push, while .github/path-reserve is on on the main pushed onto (tools/path_reserve.sh). Not reserved:
# not pushed, held (left open, tried again later, when the filing order rejects the file the receipt holds).
if ! { [[ -r $ROOT/tools/path_reserve.sh ]] && source "$ROOT/tools/path_reserve.sh"; }; then
  # (tools/path_reserve.sh not there, a partial copy: the switch is still read on main; on, nothing is pushed: held)
  path_reserve_on_commit() { local m; m=$(git -C "$1" show "$2:.github/path-reserve" 2>/dev/null) || return 1; [[ $m =~ ^on($|[[:space:]]) ]]; }
  path_reserve() { : > "$2"; echo "path reserve: tools/path_reserve.sh is missing: held" >&2; return 2; }
fi
# reserve_before_push <repository> <main pushed onto> <holder> <file of paths, one a line>: 0 reserved (or the switch
# off), 1 a path held by a receipt credited at acceptance (logged; RESERVE_LOST: those paths), 2 no answer (held)
reserve_before_push() {
  local repo=$1 main=$2 holder=$3 list=$4 lostf paths=() rc=0 p by
  RESERVE_LOST=""
  path_reserve_on_commit "$repo" "$main" || return 0
  mapfile -t paths < <(grep -v '^$' "$list" | sort -u)
  (( ${#paths[@]} )) || return 0
  lostf=$(mktemp "${TMPDIR:-/tmp}/batch-reserve.XXXXXX") || return 2
  while (( ${#paths[@]} )); do
    rc=0; path_reserve "$holder" "$lostf" "${paths[@]:0:200}" || rc=$?
    (( rc == 2 )) && break
    [[ ! -s $lostf ]] || RESERVE_LOST+=$(cat "$lostf")$'\n'
    paths=("${paths[@]:200}")
  done
  rm -f -- "$lostf"
  (( rc == 2 )) && { echo "$(date -u +%H:%M:%S) $holder: the paths could not be reserved (no answer from the site): not pushed" >&2; return 2; }
  if [[ -n $RESERVE_LOST ]]; then
    while IFS=$'\t' read -r p by; do
      [[ -n $p ]] && echo "$(date -u +%H:%M:%S) $holder: $p is reserved by the site's $by (credited at acceptance): not pushed, held" >&2
    done <<< "$RESERVE_LOST"
    return 1
  fi
  return 0
}
REPO="${REPO:?}"; WS="${WS:?}"; BC="${BC:?}"
LANES="${LANES:-2}"; BATCH_MAX="${BATCH_MAX:-200}"; DRY_RUN="${DRY_RUN:-0}"; CREDIT_ONLY="${CREDIT_ONLY:-0}"
HOLD_HOURS="${HOLD_HOURS:-48}"; SWEEP="${SWEEP:-0}"
NOLOCAL=0; [[ ${SITE_NO_LOCAL_LEAN:-0} == 0 ]] || NOLOCAL=1   # (anything but 0 or unset: on, fail closed)
nl_src=""; [[ ${OMA_NO_LOCAL_CHECKS:-0} == 0 ]] || { NOLOCAL=1; SITE_NO_LOCAL_LEAN=1; export SITE_NO_LOCAL_LEAN; nl_src=" (OMA_NO_LOCAL_CHECKS=1)"; }
nolocal_msg="SITE_NO_LOCAL_LEAN=1$nl_src: [batch] pull requests are checked with Lean on the runner (tools/batch_check.sh), which this runner must never do: they need a hosted runner"
case "${1:-}" in
  --queue)  # every open [batch] pull request, oldest first (one search call), each in its own run of this script
    (( ! NOLOCAL )) || { echo "$nolocal_msg: nothing checked" >&2; exit 9; }
    timeout 60 gh api -X GET search/issues -f q="repo:$REPO is:pr is:open base:main in:title \"[batch]\"" -f sort=created \
      -f order=asc -f per_page=30 --jq '.items[] | select(.title | test("^\\s*\\[batch\\]"; "i")) | .number' > "$BC.queue" 2>/dev/null ||
      { echo "cannot list open batches" >&2; exit 1; }
    head -n "${BATCH_QUEUE_MAX:-3}" "$BC.queue" | while read -r n; do BC="$BC.$n" bash "$0" "$n" || true; done
    exit 0 ;;
  --loop)  # batches as they come (tools/oma.sh sends them by itself): every open batch, oldest first, for
           # BATCH_LOOP_MINUTES, then the workflow starts itself again; the held credit that became due every
           # BATCH_SWEEP_MINUTES (that became due in the last day). A batch left open (a fault, a push GitHub refused, an updated head) is tried again after
           # BATCH_RETRY_MINUTES. Landings are at least BATCH_PUSH_GAP seconds apart, across jobs too (the last batch
           # commit on main): every push to main costs GitHub work on every open pull request. With BATCH_SHARDS jobs at
           # once, this one takes the batches whose number modulo BATCH_SHARDS is BATCH_SHARD; shard 0 also sweeps.
           # A pass (the queue and the map read once, one batch per author) ends after BATCH_PASS_MINUTES (45) once it
           # has taken a batch: the queue and the map are read again and every author gets another turn (a pass over
           # the whole queue takes longer than a run, so otherwise an author got one batch per run).
    end=$(( $(date +%s) + ${BATCH_LOOP_SECONDS:-$(( ${BATCH_LOOP_MINUTES:-200} * 60 ))} ))
    pass_len=${BATCH_PASS_SECONDS:-$(( ${BATCH_PASS_MINUTES:-45} * 60 ))}
    [[ $pass_len =~ ^[0-9]+$ ]] || pass_len=2700; pass_len=$(( 10#$pass_len ))   # (decimal: 0800 is no octal)
    export BATCH_PUSH_GAP="${BATCH_PUSH_GAP:-150}" BATCH_PUSH_STAMP="$BC.last-push" BATCH_MOVED_DIR="$BC.moved"
    # the sweep (credit still owed, see --sweep) at the start and then every BATCH_SWEEP_MINUTES, in shard 0
    last_sweep=0
    maybe_sweep() {
      (( shard == 0 && $(date +%s) < end && $(date +%s) - last_sweep >= ${BATCH_SWEEP_MINUTES:-120} * 60 )) || return 0
      last_sweep=$(date +%s)
      # the site's index of main, full loads included (tools/site_batch.sh --main-sync), in the BACKGROUND: never waited
      # for, so a full load (up to SITE_MAIN_SYNC_FULL_SECONDS) or a stalled fetch never holds a claim; its own lock (one
      # at a time: a run still going leaves the next to it), its own git dir ($WS/.git/oma-main-sync: no lock of the
      # checkout's taken or left), its own budget, within the loop. Started BEFORE the credit sweeps below, which can take
      # an hour: the first load of a job (and the queue's purge after it) never waits for them
      if [[ -f $ROOT/tools/site_batch.sh ]]; then
        BC="$BC.site-main" SITE_DEADLINE=$end bash "$ROOT/tools/site_batch.sh" --main-sync < /dev/null &
      fi
      SWEEP_DEADLINE=$end bash "$0" --sweep || true
      [[ ! -f $ROOT/tools/site_batch.sh ]] || BC="$BC.site-sweep" bash "$ROOT/tools/site_batch.sh" --sweep || true   # the site's receipts (nothing unless live)
    }
    declare -A tried=()
    # Checked batches land together: one push for up to BATCH_GROUP_MAX of them, at the latest BATCH_GROUP_WAIT seconds
    # after the first was checked, and at the end of every pass.
    group=(); group_since=0
    land_group() {
      (( ${#group[@]} )) || return 0
      bash "$0" --land-group "${group[@]}" || true
      group=(); group_since=0
    }
    # the site's queue (submissions received by the site, tools/site_batch.sh): one claim per pass in every shard
    # (claims never overlap); a quick no when the site is not live. The first pass of a run claims once more right after
    # its map is built, before its batches (a pass can take BATCH_PASS_MINUTES and more): the site's queue does not wait
    # the whole first pass of every run.
    site_pass() {
      # (a claim where no file reached a check, every one decided or deferred by filing order first, exits 6: claimed
      # again at once, up to SITE_CLAIMS_PER_PASS claims, so submissions deferred at the head do not take every claim)
      # (SITE_CLAIMS_PER_PASS=0: this run takes no site claim at all, the site paused; before, the first claim of a pass
      # was taken whatever the value, which only capped the claims taken again at once)
      (( ${SITE_CLAIMS_PER_PASS:-6} > 0 )) || return 0
      local k=0 smax
      while (( $(date +%s) < end )) && [[ -f $ROOT/tools/site_batch.sh ]]; do
        k=$(( k + 1 ))
        # (its deadline: the loop's end plus SITE_DEADLINE_AFTER_LOOP, 70 minutes, which batch-pr.yml's 280-minute step
        # leaves after its 200-minute loop, less 10 to report: site_batch.sh starts no check it cannot finish by then)
        # (its map of the open batches: a short budget, SITE_PASS_MAP_SECONDS / SITE_PASS_MAP_DIFF_SECONDS (60 / 60): this
        # pass's own map has just read the heads it could, kept in $WS; the ~2,400-3,900 left unread would otherwise be
        # fetched and read again for up to 240 + 600 s in every claim, up to SITE_CLAIMS_PER_PASS claims, while no batch
        # lands. A batch still unread holds the receipts it may hold, as before (tools/site_batch.sh: .missing). The
        # site's lanes, tools/site_lane.sh, keep the full budget)
        # (files per claim: SITE_BATCH_MAX, or, with SITE_BATCH_MAX_LANES set (batch-pr.yml), that many while
        # .github/publisher-lanes on main says use and SITE_BATCH_MAX_OFF otherwise: decided at every claim, on main as
        # this loop last fetched it)
        smax=${SITE_BATCH_MAX:-}
        if [[ ${SITE_BATCH_MAX_LANES:-} =~ ^[1-9][0-9]{0,3}$ ]]; then
          smax=${SITE_BATCH_MAX_OFF:-10}
          # (2, a switch this job cannot read after it started under use: sized as under use; the landing stops itself)
          publisher_lanes_on "$(git -C "$WS" rev-parse -q --verify refs/batch/main 2>/dev/null)"; (( $? == 1 )) || smax=$SITE_BATCH_MAX_LANES
        fi
        rm -rf "$BC.site"; BC="$BC.site" SITE_BATCH_MAX=$smax SITE_DEADLINE=$(( end + ${SITE_DEADLINE_AFTER_LOOP:-4200} )) \
          BATCH_MAP_SECONDS=${SITE_PASS_MAP_SECONDS:-60} BATCH_MAP_DIFF_SECONDS=${SITE_PASS_MAP_DIFF_SECONDS:-60} \
          bash "$ROOT/tools/site_batch.sh" 2> "$BC.site.log"; src=$?
        grep -qxE '[0-9]{2}:[0-9]{2}:[0-9]{2} claim c[0-9]+: [0-9]+ files, [1-9][0-9]* landed' "$BC.site.log" 2>/dev/null && did=1   # (its own line)
        cat "$BC.site.log" >&2
        # receipt numbers reused (the site's database restored, docs/site-submissions.md): every claim stops there until
        # it is put right, so say it where the owner sees it (an annotation on the run), not only in the log
        (( src != 5 )) || echo "::error title=Site queue halted::site_batch.sh: $(grep -m1 'receipt numbers are reused' "$BC.site.log" | cut -c1-300)"
        (( src != 9 )) || echo "::error title=Site queue not taken::site_batch.sh: $(grep -m1 'SITE_NO_LOCAL_LEAN=1' "$BC.site.log" | cut -c1-300)"
        (( src == 6 && k < ${SITE_CLAIMS_PER_PASS:-6} )) || break
      done
    }
    # Blockers first: the open batches the site's queued receipts wait behind (their filing-order deferral; the site's
    # queue, POST /api/queue {action: "blockers"}, OIDC as the site's claims; ranked by how many authors and receipts wait
    # on each) go first in every pass, at most BATCH_BLOCKERS_PER_PASS (4) of them, each under the same one batch per
    # author per pass, and each first only once per run unless the site could not be read for it (exit 4); after that,
    # and past the cap, each keeps its place in the order as before. 9 Dec: 502 open batches held 1,345 site receipts,
    # the ones holding the most opened 2 Dec and never checked (~900 older batches ahead of them). Unreadable view, or
    # BATCH_BLOCKERS_FIRST=0: the order as before. $1 the open batches (unchanged: the site's lane and the map read it),
    # $2 the order to take them in (the blockers, then every open batch as before); BLOCKERS: how many lines of $2 are
    # blockers.
    declare -A blk_done=(); BLOCKERS=0
    blockers_view() {  # $1 out: the site's answer (the token reaches jq in its environment, never in an argument)
      local tok
      [[ -n ${ACTIONS_ID_TOKEN_REQUEST_URL:-} && -n ${ACTIONS_ID_TOKEN_REQUEST_TOKEN:-} ]] || return 1
      tok=$(curl -sS -m 20 -H "Authorization: bearer $ACTIONS_ID_TOKEN_REQUEST_TOKEN" "$ACTIONS_ID_TOKEN_REQUEST_URL&audience=lefttosolve.com" | jq -er '.value') || return 1
      OIDC=$tok jq -nc '{oidc: env.OIDC, action: "blockers"}' |
        curl -sS -m 30 --fail -X POST -H 'Content-Type: application/json' --data-binary @- "${OMA_SITE:-https://lefttosolve.com}/api/queue" -o "$1" 2>/dev/null
    }
    blockers_order() {
      local b="$BC.blockers" n
      BLOCKERS=0; : > "$b"
      # (BATCH_BLOCKERS_FILE: the view from a file, for tests, as BATCH_ORDER_FILE)
      if [[ ${BATCH_BLOCKERS_FIRST:-1} == 1 ]] && { if [[ -n ${BATCH_BLOCKERS_FILE:-} ]]; then cp -f "$BATCH_BLOCKERS_FILE" "$b.json"
         else blockers_view "$b.json"; fi; }; then
        jq -r '.blockers[]? | select((.pr | type) == "number" and (.files | type) == "number") | "\(.pr)\t\(.files)"' "$b.json" \
          > "$b" 2>/dev/null || : > "$b"
      fi
      # first only once per run: a blocker already taken in this run (left open: a fault, a push refused) goes back to the
      # order as before, so one that fails every time does not take every pass's first turn. Never first: a batch this
      # pass's map found cannot land ($BC.open-paths.nohead: no head on GitHub, or one unrelated to main): its check
      # fails at once and frees no receipt (the site's claims no longer hold receipts behind it either, tools/site_batch.sh
      # dead_batches); it keeps its place in the order below
      local -A dead=()
      if [[ -f $BC.open-paths.nohead ]]; then
        while read -r n _; do [[ $n =~ ^[1-9][0-9]*$ ]] && dead[$n]=1; done < "$BC.open-paths.nohead"
      fi
      while IFS=$'\t' read -r n _; do [[ $n =~ ^[1-9][0-9]*$ && -z ${blk_done[$n]:-} && -z ${dead[$n]:-} ]] && printf '%s\n' "$n"; done < "$b" > "$b.new"
      (( ${#dead[@]} )) && n=$(awk -F'\t' 'FILENAME == ARGV[1] { d[$1] = 1; next } ($1 in d)' "$BC.open-paths.nohead" "$b" | wc -l) && (( n )) &&
        echo "$(date -u +%H:%M:%S) blockers: $n listed by the site cannot land (no head, or unrelated to main): not taken first" >&2
      mv -f "$b.new" "$b"
      awk -F'\t' 'FILENAME == ARGV[1] { if ($1 ~ /^[1-9][0-9]*$/ && !($1 in r)) r[$1] = FNR; next }
        { split($0, f, /[ \t]+/); if (f[1] in r) print r[f[1]] "\t" $0 }' "$b" "$1" | sort -t$'\t' -k1,1n | cut -f2- > "$2"
      BLOCKERS=$(wc -l < "$2")
      cat "$1" >> "$2"   # (then every open batch, as before: a blocker taken above is skipped there, tried just now)
      (( BLOCKERS )) && echo "$(date -u +%H:%M:%S) blockers first: $BLOCKERS open batches hold site receipts ($(wc -l < "$b") listed by the site; at most ${BATCH_BLOCKERS_PER_PASS:-4} a pass)" >&2
      return 0
    }
    first_pass=1
    shards=${BATCH_SHARDS:-1} shard=${BATCH_SHARD:-0}
    [[ $shards =~ ^[1-9][0-9]*$ && $shard =~ ^[0-9]+$ ]] && (( shard < shards )) || { echo "bad BATCH_SHARD/BATCH_SHARDS" >&2; exit 2; }
    # The site's main observed (tools/site_batch.sh --main-observe: one ls-remote of main, then a confirmation of the
    # site's commit, or a short delta when main moved; no clone) every BATCH_MAIN_OBSERVE_SECONDS (300; 0: never), in
    # shard 0, in the BACKGROUND for the whole loop, whatever its claims, sweeps and fetches are doing or waiting for.
    # (300, not 600: 600 s plus up to ~15 min between shard 0's loops could come close to the 30 minutes; 300 keeps the
    # worst case well under them, for one ls-remote of main each time.)
    # 19 Dec: GitHub's 429s stalled the claims' fetches from 21:30Z, nothing observed main for hours, and the PR ledger
    # read UNKNOWN (docs/pr-ledger-put.md section 7: the site's main is usable only if observed within 30 minutes). The
    # first one BATCH_MAIN_OBSERVE_FIRST_SECONDS (60) after the start (or the interval, if shorter): the loops follow
    # each other with a gap, and --main-sync at the start (maybe_sweep) needs a fetch; each one bounded
    # (SITE_MAIN_OBSERVE_SECONDS, 180, never past the loop's end; 400 s at most whatever it does); none begun after the
    # loop's end, nor once the loop itself has ended (it may end before its time: no new pass). One at a time.
    obs_every=${BATCH_MAIN_OBSERVE_SECONDS:-300}; [[ $obs_every =~ ^[0-9]{1,6}$ ]] || obs_every=300; obs_every=$(( 10#$obs_every ))
    obs_first=${BATCH_MAIN_OBSERVE_FIRST_SECONDS:-60}; [[ $obs_first =~ ^[0-9]{1,6}$ ]] || obs_first=60; obs_first=$(( 10#$obs_first ))
    (( obs_first <= obs_every )) || obs_first=$obs_every
    # When the loop exits (its end, or before it), the observer goes with it, with its sleep or the observation it runs
    # (TERM: timeout passes it to the observation's whole process group): left running, it kept the loop's output pipe
    # (batch-pr.yml's `| tee`) open 300-400 s after the loop.
    if (( shard == 0 && obs_every > 0 )) && [[ -f $ROOT/tools/site_batch.sh ]]; then
      (
        lp=$$ op=""   # (the loop's own process: gone, no more observations; op: the sleep or the observation now)
        trap '[[ -z $op ]] || kill -TERM "$op" 2> /dev/null; exit 0' TERM
        w=$obs_first
        while :; do
          s=$(( end - $(date +%s) )); (( s > 0 )) || exit 0
          (( s <= w )) || s=$w
          w=$obs_every
          command sleep "$s" & op=$!; wait "$op"; op=""
          (( $(date +%s) < end )) && kill -0 "$lp" 2> /dev/null || exit 0
          BC="$BC.site-observe" SITE_DEADLINE=$end timeout -k 10 400 bash "$ROOT/tools/site_batch.sh" --main-observe < /dev/null & op=$!
          wait "$op" || true; op=""
        done
      ) & obs_pid=$!
      trap 'kill -TERM "$obs_pid" 2> /dev/null || true' EXIT
    fi
    # BATCH_SWEEP_ALONE=1 (with 2 shards or more): shard 0 only sweeps (and keeps the map and the site lanes going), and
    # the batches are shared by the other shards, number modulo (BATCH_SHARDS - 1). 10 Dec: shard 0's credit sweeps ran
    # 2.5-3.3 hours of each 200-minute loop (133, 93 and 108 batches credited again, the site often answering 503), so it
    # checked no [batch] at all in any of 3 runs and its sixth of the open batches was never checked.
    takes() { (( $1 % shards == shard )); }
    sweep_only=0
    if [[ ${BATCH_SWEEP_ALONE:-0} == 1 ]] && (( shards > 1 )); then
      takes() { (( shard > 0 && $1 % (shards - 1) == shard - 1 )); }
      (( shard > 0 )) || sweep_only=1
      (( shard > 0 )) || echo "$(date -u +%H:%M:%S) shard 0: credit sweeps only (BATCH_SWEEP_ALONE=1); the batches go to shards 1-$(( shards - 1 ))" >&2
    fi
    # SITE_CLAIM_SHARDS (batch-pr.yml: the variable SHARD_SITE_SHARDS, default "0"): the shards that take site claims,
    # a comma list, or "all" (as before). 12 Dec: shards 1-5 spent 31.8% of their loop time in site claims for ~4.7
    # proofs per shard-hour, while the 4 site lanes took the site's queue; shard 0 (sweeping alone, no batch of its own)
    # still claims, so the files only a runner with Lean may check (needsLocal) keep draining.
    # (spaces or commas between the numbers; "all" or "none" in any case; any other value: a warning, and every shard
    # claims, as before, so a typo never stops the site's claims on every shard)
    site_shards=${SITE_CLAIM_SHARDS:-all}; site_shards=${site_shards,,}; site_shards=$(tr -s ' ,\t' ',,,' <<< "$site_shards")
    site_shards=${site_shards#,}; site_shards=${site_shards%,}
    if [[ ! $site_shards =~ ^(all|none|[0-9]+(,[0-9]+)*)$ ]]; then
      echo "$(date -u +%H:%M:%S) SITE_CLAIM_SHARDS='${SITE_CLAIM_SHARDS:-}' is not a list of shards: every shard claims" >&2
      site_shards=all
    fi
    if [[ $site_shards != all && ,$site_shards, != *",$shard,"* ]]; then
      SITE_CLAIMS_PER_PASS=0
      echo "$(date -u +%H:%M:%S) shard $shard: no site claims (SITE_CLAIM_SHARDS=$site_shards); its time goes to the batches" >&2
    fi
    # The open-batch map (build_open_paths) is built every pass, as before (with one listing of the heads, no longer 32,
    # tools/batch_lib.sh); a build that fails keeps the last good one, cut to the batches still on this pass's list, and
    # never handed to the site's claims (BATCH_OPEN_PATHS_AT=0). No pass starts with under BATCH_PASS_MIN_LEFT (900)
    # seconds left. 13 Dec (run 49097179624): 3 of 4 builds in shard 3 ended "main could not be fetched" and the pass
    # went on with no map at all; the last pass of shards 2 and 3 started 3-4 minutes before the loop's end and built
    # its map for ~55 minutes after it, checking nothing, while the other shards and the next loop waited. (A map is not
    # reused by age: batches opened since it was built are not in it, so between two of them the first filer would lose
    # its precedence; a kept map after a failed build only adds checks against batches still open.)
    map_ok_at=0
    pass_min_left=${BATCH_PASS_MIN_LEFT:-900}; [[ $pass_min_left =~ ^[0-9]{1,6}$ ]] || pass_min_left=900; pass_min_left=$(( 10#$pass_min_left ))
    keep_last_map() {  # the last good map, less the batches no longer on this pass's list ($BC.queue)
      local x
      awk -F'\t' 'FILENAME == ARGV[1] { split($0, f, /[ \t]+/); if (f[1] ~ /^[1-9][0-9]*$/) open[f[1]] = 1; next }
        ($2 in open)' "$BC.queue" "$BC.open-paths.good" > "$BC.open-paths" || return 1
      for x in .missing .nohead; do
        awk 'FILENAME == ARGV[1] { split($0, f, /[ \t]+/); open[f[1]] = 1; next } ($1 in open)' \
          "$BC.queue" "$BC.open-paths.good$x" > "$BC.open-paths$x" || return 1
      done
      # (its batches whose heads came from the shared heads: checked again before they turn a file away, as when built)
      rm -f "$BC.open-paths.tagged" "$BC.open-paths.recheck" "$BC.open-paths.recheck.ls"
      [[ ! -f $BC.open-paths.good.tagged ]] || cp -f "$BC.open-paths.good.tagged" "$BC.open-paths.tagged" || return 1
      : > "$BC.open-paths.partial"   # (the batches opened since are not in it)
    }
    while (( $(date +%s) < end )); do
      if (( ! first_pass && end - $(date +%s) < pass_min_left )); then
        echo "$(date -u +%H:%M:%S) under ${pass_min_left}s of the loop left: no new pass" >&2; break
      fi
      maybe_sweep
      pass_start=$(date +%s)
      # (the list is handed to the site's lane of this pass with its start time, tools/site_batch.sh: GitHub's search
      # limits refuse 6 shards listing twice at once; and the list is the one every job shares, tools/batch_lib.sh
      # shared_open_batches: 8 jobs each listing ~8,000 batches were refused from 7 Dec)
      unset SITE_OPEN_QUEUE SITE_OPEN_QUEUE_AT
      if shared_open_batches "$BC.queue"; then export SITE_OPEN_QUEUE="$BC.queue" SITE_OPEN_QUEUE_AT=$OPEN_LIST_AT
      else echo "the open batches could not all be listed: none this pass" >&2; fi
      # every open batch's files (one git fetch), for the filing order between batches: an earlier batch from someone
      # else with the same file goes first. Unreadable: the batches of this pass wait (BATCH_OPEN_PATHS=unavailable).
      export BATCH_OPEN_PATHS="$BC.open-paths" BATCH_OPEN_PATHS_AT=0
      if build_open_paths "$BC.queue" "$BC.open-paths"; then
        # (when it was built, from this pass's list $SITE_OPEN_QUEUE: this pass's site claims use it as it is when it is
        # whole, tools/site_batch.sh, instead of building it again)
        BATCH_OPEN_PATHS_AT=$(date +%s)
        # (kept for a later pass whose build fails; not from an empty list: shared_open_batches leaves the list empty
        # when it could not be read, and an empty map would replace the last good one)
        if [[ -s $BC.queue ]]; then
          map_ok_at=$BATCH_OPEN_PATHS_AT
          for x in "" .missing .nohead; do cp -f "$BC.open-paths$x" "$BC.open-paths.good$x" || map_ok_at=0; done
          rm -f "$BC.open-paths.good.tagged"   # (tools/batch_lib.sh open_blocker_first)
          [[ ! -f $BC.open-paths.tagged ]] || cp -f "$BC.open-paths.tagged" "$BC.open-paths.good.tagged" || map_ok_at=0
        fi
      elif (( map_ok_at > 0 )) && keep_last_map; then
        echo "the open batches could not be read this pass: the map from $(date -u -d "@$map_ok_at" +%H:%M:%S) kept (its batches still open)" >&2
      else
        BATCH_OPEN_PATHS=unavailable; echo "the open batches could not be read this pass: the filing order between batches is not checked" >&2
      fi
      if (( sweep_only )); then cp -f "$BC.queue" "$BC.order"; BLOCKERS=0   # (it takes no batch: no blockers asked for)
      else blockers_order "$BC.queue" "$BC.order"; fi
      did=0; declare -A this_pass=(); li=0; blk_taken=0; ord_taken=0
      # Leave the blocker prefix and the filing-order map intact. Rank only
      # the normal work of this shard after a complete, fresh map. The dead batches (the map's .nohead: no head, cannot
      # land, never blockers) are set aside and keep their places (tools/batch_lib.sh order_live, order_put_back): the
      # map always has some, and the ranking needs every other row's head.
      if (( ! NOLOCAL && ! sweep_only && BATCH_OPEN_PATHS_AT > 0 )) &&
         [[ ! -e $BC.open-paths.partial &&
            -f $BC.open-paths.missing && ! -s $BC.open-paths.missing &&
            -f $BC.open-paths.nohead &&
            -s $BC.open-paths.heads && -f $ROOT/tools/batch_routes.py ]]; then
        if order_live "$BC.order" "$BC.open-paths.nohead" > "$BC.order.live" &&
           python3 -IB "$ROOT/tools/batch_routes.py" priority "$BC.order.live" "$BC.open-paths.heads" \
            "$BLOCKERS" "$shards" "$shard" "${BATCH_SWEEP_ALONE:-0}" > "$BC.priority.tmp" &&
           order_put_back "$BC.order" "$BC.open-paths.nohead" "$BC.priority.tmp" > "$BC.priority.all"; then
          mv -f "$BC.priority.all" "$BC.order" || echo "keeping original batch order" >&2
        fi
        rm -f "$BC.order.live" "$BC.priority.tmp" "$BC.priority.all"
      fi
      blk_cap=${BATCH_BLOCKERS_PER_PASS:-4}; [[ $blk_cap =~ ^[0-9]{1,4}$ ]] || blk_cap=4; blk_cap=$(( 10#$blk_cap ))
      blk_share=${BATCH_BLOCKERS_SHARE:-50}; [[ $blk_share =~ ^[0-9]{1,2}$|^100$ ]] || blk_share=50; blk_share=$(( 10#$blk_share ))
      # (the first pass's extra claim, before its batches; shard 0 sweeping alone takes no batch, so its pass's own
      # claim below is enough)
      if (( first_pass )); then first_pass=0; (( sweep_only )) || site_pass; pass_start=$(date +%s); fi   # (the batches still get their pass)
      if (( NOLOCAL )); then echo "$(date -u +%H:%M:%S) $nolocal_msg: no batch checked in this pass" >&2; fi
      (( NOLOCAL )) || while read -r n author _opened; do
        li=$(( li + 1 )); isblk=$(( li <= BLOCKERS ))
        [[ $n =~ ^[1-9][0-9]*$ ]] && takes "$n" || continue
        (( ! isblk || blk_taken < blk_cap )) || continue   # (past the cap: in its place below, as before)
        # (time kept for the order as before: a blocker goes first only in the first BATCH_BLOCKERS_SHARE percent (50)
        # of the pass, so slow blockers never take a whole pass; after that each keeps its place below)
        (( ! isblk || ($(date +%s) - pass_start) * 100 < pass_len * blk_share )) || continue
        (( $(date +%s) - ${tried[$n]:-0} >= ${BATCH_RETRY_MINUTES:-20} * 60 )) || continue
        # one batch per author per pass: many batches from one author cannot hold up everyone else's (blockers too)
        [[ -z ${author:-} || -z ${this_pass[${author,,}]:-} ]] || continue
        [[ -z ${author:-} ]] || this_pass[${author,,}]=1
        (( $(date +%s) < end )) || break
        # the pass is over (BATCH_PASS_MINUTES, once a batch was taken): the group lands, the queue is read again
        # (and not before one batch in the order as before was taken: blockers that ran past the whole pass do not end it)
        if (( did && ord_taken && $(date +%s) - pass_start >= pass_len )); then
          echo "$(date -u +%H:%M:%S) pass ended after $(( $(date +%s) - pass_start ))s: the open batches are read again" >&2; break
        fi
        maybe_sweep   # between batches too: a busy shard 0 still sweeps
        tried[$n]=$(date +%s); did=1; if (( isblk )); then blk_taken=$(( blk_taken + 1 )); else ord_taken=$(( ord_taken + 1 )); fi
        # (its deadline: the loop's end plus BATCH_DEADLINE_AFTER_LOOP, 70 minutes, as the site's claims: batch-pr.yml's
        # 280-minute step leaves 80 after the 200-minute loop. Dec 6: one batch of 16 slow proofs, each checked again
        # alone, ran into the step's limit; the job was killed unreported and the next run waited for it)
        rm -rf "$BC.$n"; rc=0
        after=${BATCH_DEADLINE_AFTER_LOOP:-4200}; [[ $after =~ ^[0-9]{1,6}$ ]] || after=4200
        BC="$BC.$n" BATCH_DEFER=1 BATCH_PR_DEADLINE=$(( end + 10#$after )) bash "$0" "$n" || rc=$?
        (( rc == 4 )) || blk_done[$n]=1   # (first once per run, unless the site could not be read: exit 4)
        if (( rc == 10 )); then group+=("$n"); (( group_since )) || group_since=$(date +%s); fi   # checked: lands with the group
        if (( ${#group[@]} >= ${BATCH_GROUP_MAX:-8} )) || { (( ${#group[@]} )) && (( $(date +%s) - group_since >= ${BATCH_GROUP_WAIT:-300} )); }; then
          land_group
        fi
      done < "$BC.order"
      land_group
      site_pass
      (( did )) || sleep "${BATCH_IDLE_SLEEP:-120}"
    done
    land_group
    exit 0 ;;
  --land-group)  # batches the loop checked (their saved state in $BC.<n>) land in ONE push: each one's commit (the head
                 # as second parent, as alone) on top of the one before; then each is credited and reported as alone
    shift; (( $# )) || exit 0
    members=(); merged=0; attempts=0; gap_waits=0; yield_waits=0; land_yield_t0=0; nothing=0; plan_base=""; tip=""; plans=0; lost=0; lanes=0
    held=" "   # (members whose path the site reserved for a receipt credited at acceptance: not in this push, left open)
    tried=()   # (each push tried: its tip; its members and records kept in $BC.tried.<k>: a push whose answer was lost is
               # found on main later, and what it pushed is what is credited, whatever was planned since)
    chainf="$BC.group.paths"
    : > "$BC.group.log"; rm -rf -- "$BC".tried.[0-9]*
    # Planned first, then the merger's turn (9 Dec, #165: groups planned only once a turn came, one process per member,
    # outlasted the merger's opening (BATCH_MERGER_OPEN, 45 s) and were refused or waited for the next one, 7-60 min
    # from checked to landed). The plan is kept while the group waits: main moved meanwhile, its chain is made again on
    # the new main in seconds (group_rebase) when main's change since the plan touches none of what the plan read (the
    # landed files and their prerequisites, and the review files); else it is planned again.
    while (( attempts < 20 )); do
      attempts=$(( attempts + 1 ))
      merger_t0=$(date +%s); git -C "$WS" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" || { sleep 5; continue; }
      live=$(git -C "$WS" rev-parse refs/batch/main)
      # a push GitHub took without answering: that attempt's chain is on main already
      late=0; group_took_late "$live" || late=$?
      (( late == 0 )) && { merged=1; break; }
      # on main, its records lost: left for a later pass (files on main then). r7: said where the owner sees it; r8:
      # each member's [batch] commit on main names the report it owes (Unlanded:), which the sweep posts
      (( late == 2 )) && { members=(); lost=1; echo "::warning title=Batch group records lost::a group push of #${*// / #} is on main but its records are lost: the sweep reports the landed members from their landings"; break; }
      # (.github/publisher-lanes on main, read again at every attempt (after the look for a push of its own that landed):
      # once the lanes go through the publisher, every member goes to it as its own row, below, and this group never
      # pushes again, however long it has waited)
      plo=0; publisher_lanes_on "$live" || plo=$?
      if (( plo == 0 )); then lanes=1; break; fi
      # (round 10: a switch this job cannot read after it started under use: never pushed on it; left for a later pass)
      if (( plo == 2 )); then echo "$(date -u +%H:%M:%S) the lanes' switch on main could not be read: the group is left for a later pass" >&2; break; fi
      if [[ -n $plan_base && $plan_base != "$live" ]]; then
        if group_rebase "$plan_base" "$live"; then plan_base=$live
        else echo "$(date -u +%H:%M:%S) main moved since the plan, touching what it read: planned again" >&2; plan_base=""; members=(); fi
      fi
      if [[ -z $plan_base ]]; then
        # (planned at most BATCH_GROUP_PLANS (5) times: main touching what each plan read, or members changing, every
        # time: left for a later pass, as a refused push)
        plans=$(( plans + 1 ))
        maxp=${BATCH_GROUP_PLANS:-5}; [[ $maxp =~ ^[0-9]{1,2}$ ]] && (( 10#$maxp > 0 )) || maxp=5
        if (( plans > 10#$maxp )); then echo "$(date -u +%H:%M:%S) the group planned $(( plans - 1 )) times: left for a later pass" >&2; break; fi
        tip=$live; members=(); : > "$chainf"
        for n in "$@"; do
          [[ $held != *" $n "* ]] || continue
          out=$(BATCH_LAND_ONE="$live $tip $chainf" BC="$BC.$n" bash "$0" "$n" 2>> "$BC.group.log") || { echo "#$n: not planned" >&2; continue; }
          if [[ $out =~ ^[0-9a-f]{40}$ ]]; then tip=$out; members+=("$n:$out"); else echo "#$n: nothing lands (${out:0:80})" >&2; fi
        done
        (( ${#members[@]} )) || { nothing=1; break; }   # nothing of the group lands (no chain: every reason is the member's own)
        plan_base=$live; (( plans > 1 )) || attempts=$(( attempts - 1 )); continue   # (planned: main again, then the merger's turn)
      fi
      w=$(merger_yield_for "$live")   # (the merger's turn: tools/batch_lib.sh; waits of their own, not counted as attempts)
      if (( w > 0 && ${yield_waits:-0} < 90 )) && land_yield_capped; then   # (capped per landing: tools/batch_lib.sh)
        land_yield_stamp
        (( ${yield_waits:-0} % 6 )) || echo "$(date -u +%H:%M:%S) the merger's turn: the group (planned) waits for its next" >&2
        yield_waits=$(( ${yield_waits:-0} + 1 )); attempts=$(( attempts - 1 )); sleep "$w"; continue
      fi
      w=$(gap_wait_for "$live")
      if (( w > 0 && gap_waits < 40 )); then
        echo "$(date -u +%H:%M:%S) push gap: the group lands in ${w}s" >&2; gap_waits=$(( gap_waits + 1 )); attempts=$(( attempts - 1 )); sleep "$w"; continue
      fi
      # (every member still open, on main, at its checked head, read again right before the push: else planned again)
      os=0; group_open_same || os=$?
      if (( os == 1 )); then echo "$(date -u +%H:%M:%S) a member was closed, moved or retargeted since the plan: planned again" >&2; plan_base=""; members=(); continue; fi
      if (( os )); then echo "$(date -u +%H:%M:%S) a member could not be read: the plan kept, read again" >&2; sleep $(( 5 + 5 * (attempts % 4) )); continue; fi
      auth=()
      [[ -n ${GH_TOKEN:-} ]] && auth=(-c "http.https://github.com/.extraheader=AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)")
      merger_push_s=150
      if (( ${yield_waits:-0} < 90 )) && land_yield_capped && ! merger_push_ok "$live"; then   # (the merger's turn, again right before the push)
        land_yield_stamp; yield_waits=$(( ${yield_waits:-0} + 1 ))
        echo "$(date -u +%H:%M:%S) the merger's turn: its opening passed: not pushed, the plan kept" >&2
        attempts=$(( attempts - 1 )); continue
      fi
      # (the final reservation of every path of the chain, right before the push: a member with a path the site reserved
      # for a receipt credited at acceptance leaves the group, left open; no answer: not pushed, again after a pause)
      rr=0; reserve_before_push "$WS" "$live" "batch-group:${members[0]%%:*}+${#members[@]}" "$chainf" || rr=$?
      if (( rr == 2 )); then sleep $(( 5 + 5 * (attempts % 4) )); continue; fi
      if (( rr == 1 )); then
        for m in "${members[@]}"; do
          while IFS=$'\t' read -r p _; do
            [[ -n $p ]] && grep -qxF -- "$p" "$BC.${m%%:*}/land.paths" 2>/dev/null && { held+="${m%%:*} "; break; }
          done <<< "$RESERVE_LOST"
        done
        echo "$(date -u +%H:%M:%S) members held by the site's reservation:$held: planned again without them" >&2
        plan_base=""; members=(); continue
      fi
      if out=$(timeout -k 5 "$merger_push_s" git -C "$WS" "${auth[@]}" push -q origin "$tip:refs/heads/main" 2>&1) ||
         [[ $(timeout 15 git -C "$WS" ls-remote --refs --heads origin refs/heads/main 2>/dev/null | cut -f1) == "$tip" ]]; then
        merged=1; break
      fi
      echo "$(date -u +%H:%M:%S) group push $attempts refused: $(printf '%s' "$out" | grep -E 'rejected|error|remote:' | head -2 | tr '\n' ' ' | cut -c1-200)" >&2
      if printf '%s' "$out" | grep -qiE 'fetch first|non-fast-forward|cannot lock ref|incorrect old value|failed to update ref'; then
        sleep $(( 1 + RANDOM % 3 ))   # another push landed first: again at once on the new main
      else
        sleep $(( 5 + 5 * (attempts % 4) ))   # GitHub failing: a little longer
      fi
    done
    # Through the publisher (.github/publisher-lanes): no chain, no push. Each member is planned on main and offered as
    # its own [batch] row (BATCH_LANE_ONE, at once, in parallel), and waits for its own decision; the publisher orders
    # members filing the same path by their filing time (the later one fails its inputs and is returned whole, then
    # planned again on the new main without that path: the retry path). A member it merged lands as one landed in the
    # group's push; one not merged is left open (PUSH_FAILED), or closed/moved/nothing-left as its run found.
    if (( lanes )); then
      echo "$(date -u +%H:%M:%S) publisher lanes: ${#@} batches offered, each as its own row" >&2
      for n in "$@"; do
        rm -f "$BC.$n.lane.out"
        ( o=$(BATCH_LANE_ONE=1 BC="$BC.$n" bash "$0" "$n" 2> "$BC.$n.lane.log") || o=none; printf '%s\n' "$o" > "$BC.$n.lane.out" ) &
      done
      wait
      members=(); nothing=1
      for n in "$@"; do
        cat "$BC.$n.lane.log" >&2 2>/dev/null
        c=$(tail -1 "$BC.$n.lane.out" 2>/dev/null)
        [[ $c =~ ^[0-9a-f]{40}$ ]] && members+=("$n:$c")
      done
      (( ${#members[@]} )) && merged=1
    fi
    # (a last look for a push whose answer was lost, after the last attempt)
    if (( ! merged && ! lost && ${#tried[@]} )) && git -C "$WS" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main"; then
      late=0; group_took_late "$(git -C "$WS" rev-parse refs/batch/main)" || late=$?
      if (( late == 0 )); then merged=1; nothing=0; elif (( late == 2 )); then members=(); nothing=0; fi
    fi
    (( merged )) && [[ -n ${BATCH_PUSH_STAMP:-} ]] && date +%s > "$BATCH_PUSH_STAMP"
    echo "$(date -u +%H:%M:%S) group of ${#@}: ${#members[@]} landed in one push (merged=$merged)" >&2
    for n in "$@"; do
      d="$BC.$n"; c=""
      for m in "${members[@]}"; do [[ ${m%%:*} == "$n" ]] && c=${m#*:}; done
      if [[ -s $d/land.try.sh ]]; then cp "$d/land.try.sh" "$d/land.sh"; else : > "$d/land.sh"; fi
      if (( merged )) && [[ -n $c ]]; then echo "MERGED=$c" >> "$d/land.sh"
      elif grep -qx 'HEAD_MOVED=1' "$d/land.sh"; then :   # left open: its head moved, or it was closed
      elif (( nothing )) && grep -qx 'NOTHING_LEFT=1' "$d/land.sh"; then :   # nothing of it can land: reported, closed
      elif [[ $held == *" $n "* ]]; then printf 'PUSH_FAILED=1\nRESERVE_HELD=1\n' >> "$d/land.sh"   # (the site's reservation: left open)
      else echo "PUSH_FAILED=1" >> "$d/land.sh"; fi   # not landed (the push failed): left open, tried again later
      # (r7: a resume that stopped before its report (it writes resume.done after it) is said where the owner sees it;
      # a landed member's report is then posted by the sweep from its landing)
      rm -f "$d/resume.done"; rrc=0
      BC="$d" BATCH_RESUME=1 bash "$0" "$n" || rrc=$?
      [[ -f $d/resume.done ]] || echo "::warning title=Batch report not finished::#$n: its resume stopped before its report (exit $rrc)$( [[ -n $c ]] && echo ": it landed in $c, the sweep posts its report from its landing")"
    done
    exit 0 ;;
  --sweep)  # credit still owed: every batch of the last week (HOLD_HOURS + 7 days) without its "paid" marker
            # (a tag, refs/tags/batch-credit/paid/<PR>: the workflow's token may push tags, not other refs; no
            # workflow runs on them) written once all its credit went through. A batch marked
            # refs/tags/batch-credit/ok/<PR>/<due> (credited at merge but for held files) is visited once that time has come,
            # for the held files only.
    now=$(date +%s)
    sweep_calls=${BATCH_SWEEP_CALLS:-400}; [[ $sweep_calls =~ ^[1-9][0-9]{0,4}$ ]] || sweep_calls=400
    sweep_secs=${BATCH_SWEEP_SECONDS:-3600}; [[ $sweep_secs =~ ^[1-9][0-9]{0,5}$ ]] || sweep_secs=3600
    child_secs=${BATCH_SWEEP_CHILD_SECONDS:-300}; [[ $child_secs =~ ^[1-9][0-9]{0,4}$ ]] || child_secs=300
    sweep_until=${SWEEP_DEADLINE:-$(( now + sweep_secs ))}; [[ $sweep_until =~ ^[0-9]{1,12}$ ]] || sweep_until=$(( now + sweep_secs ))
    # (r11: the fetch of main ends by the sweep's deadline too, 300 s at most: r10's had no limit)
    fetch_secs=$(( sweep_until - now - 5 )); (( fetch_secs <= 300 )) || fetch_secs=300
    (( fetch_secs >= 5 )) && timeout -k 10 "$fetch_secs" git -C "$WS" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" ||
      { echo "cannot fetch main (by the sweep's deadline)" >&2; exit 1; }
    # (r8: ONE GitHub budget for the whole sweep, the credit children included (tools/batch_lib.sh gh_budget_install):
    # BATCH_SWEEP_CALLS (400) gh calls, the deadline (SWEEP_DEADLINE, else BATCH_SWEEP_SECONDS (3600) from now), checked
    # before every call, and a shared cooldown after an HTTP 403 or 429)
    gh_budget_install "$(git -C "$WS" rev-parse --absolute-git-dir)/batch-sweep-gh" || { echo "cannot set the sweep's GitHub budget" >&2; exit 1; }
    export GH_BUDGET_CAP=$sweep_calls GH_BUDGET_UNTIL=$sweep_until
    # (r8: the landing reports still owed (tools/batch_lib.sh notify_sweep) go first, within their own share of the
    # budget: the credit below can take every call that is left, never theirs)
    (( DRY_RUN )) || notify_sweep
    # (r12, Codex 4: every git read of the sweep from here on ends by its deadline, and none starts with under 5 s left
    # (tools/batch_lib.sh capped): r11's listings of main's last week and its [land] files had no limit, and started
    # after the deadline too. A read cut short settles or credits less now; the next sweep reads it again)
    sweep_git() { capped "$sweep_until" 300 git -C "$WS" "$@"; }
    # (r13, Codex r12 P2-2: the publisher-history reads of the window's commits (publisher_landings_load: their messages
    # and the store's question) end by the same deadline; one cut short is unknown: settled by the next sweep)
    PUB_READ_UNTIL=$sweep_until
    # (r9: the credit markers are listed after the reports: a slow or failed listing holds up the credit only)
    if (( $(date +%s) + 10 > sweep_until )); then echo "the sweep's deadline: the credit waits for the next sweep" >&2; exit 0; fi
    markers=$(capped "$sweep_until" 60 git -C "$WS" ls-remote origin 'refs/tags/batch-credit/*') || { echo "cannot read the credit markers" >&2; exit 1; }
    # (through the publisher: a batch whose credit all went through ("paid") has every file settled in the decision
    # store too, whatever happened to the run that credited it (a crash between the credit and its settle, a store not
    # reachable then, a landing not confirmed yet): one settle-items call for the window's paid batches, every sweep,
    # until the store answers settled. Which landings are the publisher's (round 7): a commit without the publisher's
    # Published-by line is a lane's own, decided locally with no store call (main's behaviour); the store is asked ONCE
    # for every line-carrying [batch] commit of the window (publisher_landings_load). The answers are kept in a file the
    # CREDIT_ONLY children below read (PUBLISHER_LANDINGS_FILE), so they ask nothing again. A line-carrying commit whose
    # owner is unknown (no secret, the store not readable, not 035 rev >= 7) settles nothing now (the next sweep)
    export PUBLISHER_LANDINGS_FILE="$BC.landings"; : > "$PUBLISHER_LANDINGS_FILE"
    sweep_git log --first-parent --since="$(( HOLD_HOURS + 168 )) hours ago" --format='%H %s' refs/batch/main |
      sed -nE 's/^([0-9a-f]{40}) \[batch\] [0-9]+ files from @[^ ]+ \(#([1-9][0-9]*)\)$/\1 \2/p' > "$BC.sweep-batches"
    # (.github/landing-batch: a [land] commit (one parent, the bot's, "[land] N files (" its subject) lands [batch] rows
    # too, one "File: ... @<author> pr#<PR>" line per file; each such pull request of it, once, marked L: its markers are
    # the landing's own, paid/<PR>@<S> (a pull request may land files in several S: paying one never settles another)
    sweep_git log --first-parent --since="$(( HOLD_HOURS + 168 )) hours ago" --format='%x01%H %P %ae %ce%n%B' -E \
        --grep='^\[land\] [0-9]+ files \(' refs/batch/main | land_sweep_awk '{ print c, n, "L" }' >> "$BC.sweep-batches"
    jr=0; mapfile -t cs < <(cut -d' ' -f1 "$BC.sweep-batches")
    (( ${#cs[@]} == 0 )) || publisher_landings_load "${cs[@]}" || jr=1
    if (( jr )); then
      echo "whose landings some of the window's batches are could not be read (the decision store): those are settled by the next sweep" >&2
      export PUBLISHER_STORE=down   # (its CREDIT_ONLY children ask nothing either: the next sweep)
    fi
    while read -r c n l; do
      key=$n; [[ $l == L ]] && key="$n@$c"
      [[ $n =~ ^[1-9][0-9]*$ ]] && grep -qE "[[:space:]]refs/tags/batch-credit/paid/$key\$" <<< "$markers" || continue
      [[ ${PUB_LANDING[$c]:-1} == 0 ]] || continue
      # (r4: a [land] commit whose first parent is not readable here (status 2) settles nothing now: never its whole diff)
      lr=0; lf=$(capped "$sweep_until" 120 land_files_of "$WS" "$c" "$n") || lr=$?
      case $lr in
        0) cut -f2 <<< "$lf" ;;   # (a [land] commit: its File: lines for that PR)
        1) [[ $l == L ]] || sweep_git diff --name-only --no-renames "$c^1" "$c" ;;
        *) echo "the [land] commit ${c:0:12} cannot be read here: #$n's store credit is settled by the next sweep" >&2 ;;
      esac | sed "s/^/$c $n /"   # (round 12: by the batch's row, its PR)
    done < "$BC.sweep-batches" > "$BC.sweep-settle"
    if [[ -s $BC.sweep-settle ]]; then
      # (r14, Codex/Neon r13 P2-2: the settle ends by the sweep's deadline too (pub_capped: PUB_READ_UNTIL, 120 s at
      # most, none started with under 5 s left): r13's had only the CLI's own limits and ran on past it. One cut short
      # or not started is unknown: nothing counted settled, the next sweep settles again)
      ans=$(pub_capped lane_cli settle-items batch - < "$BC.sweep-settle" 2>/dev/null) || ans=""
      ok=$(settle_answers_ok <<< "$ans")
      for c in $(cut -d' ' -f1,2 "$BC.sweep-settle" | sort -u | tr ' ' ':'); do
        grep -qxF "${c/:/ }" <<< "$ok" || echo "the store's credit of the paid batch landed in ${c:0:12} is not settled (not reachable, or not confirmed yet): the next sweep" >&2
      done
    fi
    rm -f "$BC.sweep-settle" "$BC.sweep-batches"
    # (a [batch] commit: "<PR> -", its markers the pull request's, paid/<PR>; a [land] commit (.github/landing-batch,
    # by its File: lines): "<PR> <S>", every landing of the pull request on its own, its markers paid/<PR>@<S> and
    # ok/<PR>@<S>/<due>, its child told the landing (LAND_COMMIT): a pull request whose files landed in S1 and S2 (a new
    # head) has both credited, and paying S2 never settles S1)
    { sweep_git log --first-parent --since="$(( HOLD_HOURS + 168 )) hours ago" --format='%s' refs/batch/main |
        sed -nE 's/^\[batch\] [0-9]+ files from @[^ ]+ \(#([1-9][0-9]*)\)$/\1 -/p'
      sweep_git log --first-parent --since="$(( HOLD_HOURS + 168 )) hours ago" --format='%x01%H %P %ae %ce%n%B' -E \
          --grep='^\[land\] [0-9]+ files \(' refs/batch/main | land_sweep_awk '{ print n, c }'
    } |
      while read -r n s; do
        [[ $n =~ ^[1-9][0-9]*$ ]] || continue
        key=$n; [[ $s == - ]] || key="$n@$s"
        grep -qE "[[:space:]]refs/tags/batch-credit/paid/$key\$" <<< "$markers" && continue
        # ok/<key>/<due>: credited at merge but for held files, the earliest due then (the latest marker counts)
        due=$(sed -nE "s#.*[[:space:]]refs/tags/batch-credit/ok/$key/([0-9]+)\$#\1#p" <<< "$markers" | sort -n | tail -1)
        ok=0; [[ -n $due ]] && ok=1
        (( ok && due > now )) && continue   # nothing of it is due yet
        printf '%s %s %s\n' "$n" "$s" "$ok"
      done | sort -u -k1,1n -k2,2 |
      while read -r n s ok; do
        (( $(date +%s) < ${SWEEP_DEADLINE:-9999999999} )) || break   # the loop's end
        # (r8: the sweep's GitHub budget, its cooldown included: the rest of the credit waits for the next sweep)
        if gh_budget_blocked; then echo "the sweep's GitHub budget is spent, or GitHub throttles it: the credit of #$n and the rest wait for the next sweep" >&2; break; fi
        # (r4: a [batch] commit's child looks for [batch] commits only (BATCH_ONLY): an unpaid legacy [batch] of an
        # older head is never stood in for by a [land] landing, which has its own child and markers)
        # (r9: each child ends by the sweep's deadline, its git and raw reads included, and its credit.sh reads end by it
        # (CREDIT_DEADLINE); none started with under 30 s left. r10 (Codex/Neon 4): each child has BATCH_SWEEP_CHILD_SECONDS
        # (300) at most, not the whole budget (its fetch of the head included), its gh calls and credit.sh reads end by
        # its own deadline (GH_BUDGET_UNTIL, CREDIT_DEADLINE), and it runs in a session of its own that is stopped WHOLE
        # at that time (sweep_child: tools/credit_retries.py run_session; GNU timeout's own process groups, and a
        # descendant that started a session of its own, included: timeout's process group missed them))
        left=$(( GH_BUDGET_UNTIL - $(date +%s) ))
        if (( left < 30 )); then echo "the sweep's deadline: the credit of #$n and the rest wait for the next sweep" >&2; break; fi
        (( left <= child_secs )) || left=$child_secs
        cu=$(( $(date +%s) + left ))
        if [[ $s == - ]]; then BC="$BC.$n" BATCH_ONLY=1 CREDIT_ONLY=1 SWEEP=1 SWEEP_SKIP_NONHELD=$ok CREDIT_DEADLINE=$cu GH_BUDGET_UNTIL=$cu \
            sweep_child "$left" bash "$0" "$n" || true
        else BC="$BC.$n.$s" LAND_COMMIT=$s CREDIT_ONLY=1 SWEEP=1 SWEEP_SKIP_NONHELD=$ok CREDIT_DEADLINE=$cu GH_BUDGET_UNTIL=$cu \
            sweep_child "$left" bash "$0" "$n" || true; fi
      done
    exit 0 ;;
esac
PR="${1:?pull request number, --queue or --sweep}"
[[ $PR =~ ^[1-9][0-9]*$ ]] || { echo "bad pull request number" >&2; exit 2; }
CHECK="${CHECK:-$ROOT/tools/batch_check.sh}"
G=(git -C "$WS")
mkdir -p "$BC" || exit 1
log() { echo "$(date -u +%H:%M:%S) $*" >&2; }
die() { log "$1"; exit "${2:-1}"; }
SUB_RE="^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$"
# In the loop a batch is checked and its state saved (BATCH_DEFER: exit 10), planned onto its group's chain
# (BATCH_LAND_ONE="<main> <parent> <paths file>": prints its commit), then credited and reported (BATCH_RESUME).
# Under .github/publisher-lanes (tools/batch_lib.sh publisher_lanes_on) a group's member is offered to the publisher as
# its own row instead (BATCH_LANE_ONE=1: prints the commit the publisher merged it in, or none).
DEFER=${BATCH_DEFER:-0}; LAND_ONE=${BATCH_LAND_ONE:-}; RESUME=${BATCH_RESUME:-0}; LANE_ONE=${BATCH_LANE_ONE:-0}
SAVED=0; [[ -z $LAND_ONE && $RESUME == 0 && $LANE_ONE == 0 ]] || SAVED=1
# (no batch is checked without Lean here: refused before anything is read, reported or commented)
(( ! NOLOCAL || SAVED || CREDIT_ONLY == 1 )) || die "#$PR: $nolocal_msg: nothing checked" 9

# --- who and what ----------------------------------------------------------------------------------------------------
source "$ROOT/tools/gh_get.sh" || die "cannot load gh_get.sh"
if (( SAVED )); then
  source "$BC/state.sh" || die "no saved checks for #$PR"
else
gh_get "repos/$REPO/pulls/$PR" "$BC/pr.json" '
  type == "object" and (.state | type == "string") and (.title | type == "string") and
  (.user.login | type == "string") and (.base.ref | type == "string") and
  (.head.sha | type == "string" and test("^[0-9a-f]{40}$"))' || die "cannot read pull request #$PR"
STATE=$(jq -r .state "$BC/pr.json"); BASE=$(jq -r .base.ref "$BC/pr.json"); HEAD_SHA=$(jq -r .head.sha "$BC/pr.json")
AUTHOR=$(jq -r .user.login "$BC/pr.json"); TITLE=$(jq -r .title "$BC/pr.json")
[[ $BASE == main && ( $STATE == open || $CREDIT_ONLY == 1 ) ]] || die "#$PR is not an open pull request into main" 3
[[ $TITLE =~ ^[[:space:]]*\[[Bb][Aa][Tt][Cc][Hh]\] ]] || die "#$PR is not titled [batch] ..." 3
# This route builds synthetic commits for individual files, also used by the
# site under unrelated sequence numbers. Check only the real PR and head here,
# before any file is prepared. Never reuse a receipt for a synthetic commit.
if (( ! CREDIT_ONLY )) && [[ ${BATCH_HF_HOLD:-} == *"|$PR@$HEAD_SHA|"* ]]; then
  die "#$PR: HF review pending" 75
fi
if (( ! CREDIT_ONLY )) && [[ -s $ROOT/tools/hf_scope.txt ]]; then
  scope=$(<"$ROOT/tools/hf_scope.txt") || die "cannot read HF scope"
  if [[ " $scope " == *" $PR "* ]]; then
    head=$(jq -er --arg pr "$PR" '.cases[$pr].head | select(type == "string" and test("^[a-f0-9]{40}$"))'       "$ROOT/tools/hf_campaign.json") || die "#$PR: HF scope unresolved" 75
    [[ $head != "$HEAD_SHA" ]] || die "#$PR: HF review pending" 75
  fi
fi

# --- the files -------------------------------------------------------------------------------------------------------
"${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" "+refs/pull/$PR/head:refs/batch/head" ||
  die "cannot fetch main and the pull request's head"
[[ $("${G[@]}" rev-parse refs/batch/head) == "$HEAD_SHA" ]] || die "the pull request's head moved while it was read" 3
START=$("${G[@]}" rev-parse refs/batch/main)
MB=$("${G[@]}" merge-base "$START" "$HEAD_SHA") || die "the pull request shares no history with main"
declare -a PATHS=() STATUS=() KIND=() VERDICT=() REASON=() BLOB=()
# (r7: the head's whole inventory, read into a file and its status checked: a diff cut short (a lazy fetch that failed,
# a killed git) listed fewer files, and the head could be landed and sealed on part of its files, the rest never
# reported. An incomplete inventory stops here: nothing checked, landed, sealed or reported; tried again later.)
"${G[@]}" diff --name-status --no-renames -z "$MB" "$HEAD_SHA" > "$BC/inventory.z" ||
  die "#$PR: the list of the pull request's files could not be read whole: nothing checked or landed, tried again later"
if [[ -s $BC/inventory.z && $(tail -c 1 "$BC/inventory.z" | od -An -tx1 | tr -d ' \n') != 00 ]]; then
  die "#$PR: the list of the pull request's files is cut short: nothing checked or landed, tried again later"
fi
while IFS= read -r -d '' st && IFS= read -r -d '' path; do
  PATHS+=("$path"); STATUS+=("$st"); BLOB+=(""); KIND+=(""); VERDICT+=(""); REASON+=("")
done < "$BC/inventory.z"
(( $(tr -cd '\0' < "$BC/inventory.z" | wc -c) == 2 * ${#PATHS[@]} )) ||
  die "#$PR: the list of the pull request's files could not be read whole: nothing checked or landed, tried again later"
N=${#PATHS[@]}
(( N > 0 || CREDIT_ONLY )) || die "#$PR changes no file" 3   # a credit-only run reads the batch commit on main instead
if (( N > BATCH_MAX )); then
  TOO_MANY=1
else
  TOO_MANY=0
  for (( i = 0; i < N; i++ )); do
    p=${PATHS[$i]} s=${STATUS[$i]}
    if [[ $p =~ $SUB_RE ]] && { [[ $s == A ]] || [[ $s == M && $p == proofs/* ]]; }; then
      KIND[$i]=${p%%/*}
      BLOB[$i]=$("${G[@]}" rev-parse "$HEAD_SHA:$p") || { VERDICT[$i]=rejected; REASON[$i]="could not read the file"; }
    else
      VERDICT[$i]=rejected
      REASON[$i]="not a submission: only new files under proofs/, reductions/ or statements/ (letters, digits, _ . - only), or a shorter version of a proof on main"
    fi
  done
fi

# --- filing order (as the merger: the oldest open pull request for a problem goes first) ------------------------------
# A file of this batch whose problem an EARLIER open pull request from another author is waiting with (not rejected)
# is not merged from this batch: single pull requests from the site's list of open pull requests (the merger publishes
# it every 15 minutes; /api/pending?view=earliest), other batches from the loop's map (BATCH_OPEN_PATHS). If either
# cannot be read, nothing is checked now: the batch is tried again later. (Otherwise a copy of someone's open pull
# request sent in a batch would land first and take its credit.)
if (( ! TOO_MANY && ! CREDIT_ONLY )); then
  # the open batches: the loop's map, or built here (a maintainer's run of one batch)
  if [[ -z ${BATCH_OPEN_PATHS:-} ]]; then
    if list_open_batches "$BC/open-queue" && build_open_paths "$BC/open-queue" "$BC/open-paths"; then BATCH_OPEN_PATHS="$BC/open-paths"
    else BATCH_OPEN_PATHS=unavailable; fi
  fi
  # the batches' map is time-boxed: without it (or for the batches it does not cover) the order between batches is not
  # checked this time (logged); the order with single pull requests below always is
  if [[ $BATCH_OPEN_PATHS == unavailable || ! -r $BATCH_OPEN_PATHS ]]; then
    log "#$PR: the open batches could not be read: filing order between batches not checked"; BATCH_OPEN_PATHS=""
  fi
  # the single pull requests: the site's list, taken after this batch was opened (a pull request opened before the batch
  # is then on it); older, and the batch waits for the next one (the merger publishes it every 15 minutes)
  : > "$BC/earliest.tsv"
  # The list is published when the merger's listing ends, which takes minutes: it must be ORDER_MARGIN (30 min) newer
  # than the batch, so that its listing began after the batch was opened.
  t=$(jq -r '.created_at // empty' "$BC/pr.json"); [[ -n $t ]] && opened=$(date -u -d "$t" +%s 2>/dev/null) || die "cannot read when #$PR was opened" 4
  by_q=$(jq -rn --arg a "$AUTHOR" '$a | @uri')
  ask_site() {  # $1: paths, comma-joined and encoded
    local json as_of t
    if [[ -n ${BATCH_ORDER_FILE:-} ]]; then json=$(cat "$BATCH_ORDER_FILE") || die "cannot read BATCH_ORDER_FILE" 4
    else
      json=$(curl -sS -m 30 --fail "${OMA_SITE:-https://lefttosolve.com}/api/pending?view=earliest&paths=$1&by=$by_q") ||
        die "cannot read the site's list of open pull requests (filing order): tried again later" 4
    fi
    t=$(jq -r '.asOf // empty' <<< "$json"); [[ -n $t ]] && as_of=$(date -u -d "$t" +%s 2>/dev/null) ||
      die "the site's list of open pull requests has no time (filing order): tried again later" 4
    # listedFrom (when the merger says when its listing began): every pull request opened before then is listed
    t=$(jq -r '.listedFrom // empty' <<< "$json")
    if [[ -n $t ]] && from=$(date -u -d "$t" +%s 2>/dev/null) && (( from <= as_of )); then   # (never later than the list)
      (( from > opened )) || die "the site's list of open pull requests began before #$PR was opened: tried again later" 4   # (seconds: strictly after)
    else
      (( as_of >= opened + ${ORDER_MARGIN:-1800} )) || die "the site's list of open pull requests is not yet newer than #$PR: tried again later" 4
    fi
    jq -r '.earliest | to_entries[] | [.key, (.value.pr | tostring), .value.by] | @tsv' <<< "$json" >> "$BC/earliest.tsv" ||
      die "the site's list of open pull requests is unreadable (filing order): tried again later" 4
    # submissions received by the site and still in its queue (phase 2): an earlier receipt from another author goes
    # first. A site without the queue (404) has none.
    if [[ -n ${BATCH_RECEIPTS_FILE:-} ]]; then cp "$BATCH_RECEIPTS_FILE" "$BC/receipts.json" || die "cannot read BATCH_RECEIPTS_FILE" 4
    else
      code=$(curl -sS -m 30 -o "$BC/receipts.json" -w '%{http_code}' "${OMA_SITE:-https://lefttosolve.com}/api/queue?view=earliest&paths=$1&by=$by_q" 2>/dev/null) || code=000
      [[ $code == 404 ]] && echo '{"earliest": {}}' > "$BC/receipts.json"
      [[ $code == 200 || $code == 404 ]] || die "cannot read the site's queue (filing order): tried again later" 4
    fi
    # (a site that is not live has no queue that lands anything: its receipts hold nothing back, whatever it lists.) The
    # fifth column: "accepted" for a receipt credited at the checking server's acceptance (final, not on main yet)
    jq -r 'if .live == false then empty else ((.earliest // {}) | to_entries[] | [.key, (.value.seq | tostring), .value.handle, .value.receivedAt,
      (if .value.accepted == true then "accepted" else "" end)] | @tsv) end' "$BC/receipts.json" >> "$BC/receipts.tsv" ||
      die "the site's queue is unreadable (filing order): tried again later" 4
  }
  : > "$BC/receipts.tsv"
  q=""; nq=0
  for (( i = 0; i < N; i++ )); do   # queries of at most ~6,000 characters (Cloudflare refuses URLs over 16 KB)
    [[ -n ${KIND[$i]} && -z ${VERDICT[$i]} ]] || continue
    enc=$(jq -rn --arg p "${PATHS[$i]}" '$p | @uri')
    if (( nq > 0 && ( ${#q} + ${#enc} > 6000 || nq >= 200 ) )); then ask_site "$q"; q=""; nq=0; fi
    q="${q:+$q,}$enc"; nq=$(( nq + 1 ))
  done
  (( nq == 0 )) || ask_site "$q"
  me=${AUTHOR,,}
  for (( i = 0; i < N; i++ )); do
    [[ -n ${KIND[$i]} && -z ${VERDICT[$i]} ]] || continue
    p=${PATHS[$i]}; e_pr=""; b_pr=""
    read -r e_pr e_by < <(awk -F'\t' -v p="$p" '$1 == p { print $2, $3; exit }' "$BC/earliest.tsv") || true
    if [[ $e_pr =~ ^[0-9]+$ ]] && (( e_pr < PR )); then
      VERDICT[$i]=rejected; REASON[$i]="an earlier open pull request from another author (#$e_pr) is waiting with this problem: it goes first. Send this file again if that one is not merged"
      continue
    fi
    # (r3 review P1-c: a receipt credited at the checking server's acceptance is a final barrier on its path, whatever
    # its author or time: the PR author's own one too, so the path is never credited twice, once per receipt and once
    # per pull request)
    r_seq=$(awk -F'\t' -v p="$p" '$1 == p && $5 == "accepted" { print $2; exit }' "$BC/receipts.tsv") || r_seq=""
    if [[ $r_seq =~ ^[0-9]+$ ]]; then
      VERDICT[$i]=rejected; REASON[$i]="already accepted and credited by the site (receipt $r_seq): this file is final there and reaches main shortly"
      unset r_seq; continue
    fi
    read -r r_seq r_at < <(awk -F'\t' -v p="$p" -v me="$me" '$1 == p && tolower($3) != me { print $2, $4; exit }' "$BC/receipts.tsv") || true
    if [[ ${r_seq:-} =~ ^[0-9]+$ ]] && r_t=$(date -u -d "$r_at" +%s 2>/dev/null) && (( r_t < opened )); then
      VERDICT[$i]=rejected; REASON[$i]="an earlier submission received by the site (receipt $r_seq) has this file: it goes first. Send this file again if that one is not merged"
      unset r_seq r_at; continue
    fi
    unset r_seq r_at
    b_pr=""
    [[ -z $BATCH_OPEN_PATHS ]] || b_pr=$(awk -F'\t' -v p="$p" -v pr="$PR" -v me="$me" '$1 == p && $2 + 0 < pr + 0 && tolower($3) != me { print $2 }' "$BATCH_OPEN_PATHS") ||
      die "cannot read the open batches (filing order): tried again later" 4
    if [[ -n $b_pr ]]; then
      # (the first of them that has the file still: one whose head the map took from the shared heads is read again
      # first, tools/batch_lib.sh open_blocker_first; none: the file goes on; unreadable: the batch is tried again later,
      # neither turned away nor closed on a head not read)
      b_pr=$(open_blocker_first "$BATCH_OPEN_PATHS" "$p" $b_pr); ob_rc=$?
      (( ob_rc != 2 )) || die "#$PR: whether the earlier open batch #$b_pr still has $p could not be read again (filing order): tried again later" 4
    fi
    if [[ $b_pr =~ ^[0-9]+$ ]]; then
      VERDICT[$i]=rejected; REASON[$i]="an earlier open batch from another author (#$b_pr) has this file: it goes first. Send this file again if that one does not merge it"
    fi
  done
fi
fi   # (not SAVED)

# --- checks, one phase per kind --------------------------------------------------------------------------------------
# A commit of $1 plus the files whose indexes follow (their blobs at the paths they have in the pull request).
with_files() {
  local base=$1; shift
  local idx tree
  idx=$(mktemp "$BC/index.XXXXXX") || return 1
  GIT_INDEX_FILE=$idx "${G[@]}" read-tree "$base" || { rm -f "$idx"; return 1; }
  for i in "$@"; do
    GIT_INDEX_FILE=$idx "${G[@]}" update-index --add --cacheinfo "100644,${BLOB[$i]},${PATHS[$i]}" || { rm -f "$idx"; return 1; }
  done
  tree=$(GIT_INDEX_FILE=$idx "${G[@]}" write-tree) || { rm -f "$idx"; return 1; }
  rm -f "$idx"
  printf '%s\n' "$tree"
}
check_one() {  # $1 index, $2 phase tip, $3 "alone" (the runner runs it alone: CHECK_MEM_ALONE); writes $BC/v.<index>.json
  local i=$1 tip=$2 tree commit out mem=${CHECK_MEM:-}
  (( ! NOLOCAL )) || die "#$PR: $nolocal_msg: stopped before a check" 9   # (never reached: refused above)
  [[ ${3:-} == alone ]] && mem=$(alone_mem)
  rm -f "$BC/check.$i.log"   # (log_times: this check's line or none)
  tree=$(with_files "$tip" "$i") &&
    commit=$("${G[@]}" -c user.name=batch -c user.email=batch@localhost commit-tree "$tree" -p "$tip" \
      -m "batch #$PR: ${PATHS[$i]}") || { echo '{"verdict":"fault","reason":"could not build the check commit"}' > "$BC/v.$i.json"; return; }
  out=$(BC="$BC" WS="$WS" CHECK_MEM="$mem" bash "$CHECK" commit "$BC/w.$i" "$PR" "$commit" 2> "$BC/check.$i.log" | tail -n 1)
  [[ -n $out ]] || out='{"verdict":"fault","reason":"the checker printed no verdict"}'
  printf '%s\n' "$out" > "$BC/v.$i.json"
  rm -rf "$BC/w.$i"
}
# What a file's check cost, next to its verdict (as tools/site_batch.sh): the checker's `check times:` line, when the
# file was compiled; a file checked again alone has two, the first check's and the second's.
log_times() {  # $1 index
  local t; t=$(grep -a '^check times: ' "$BC/check.$1.log" 2>/dev/null | tail -n 1)
  [[ -z $t ]] || log "${PATHS[$1]} times: ${t#check times: }"
  # (no verdict: the end of its sandbox's log, tools/batch_check.sh check_tail)
  t=$(grep -a '^check tail: ' "$BC/check.$1.log" 2>/dev/null | tail -n 1)
  [[ -z $t ]] || log "${PATHS[$1]} tail: ${t#check tail: }"
}
# BATCH_PR_DEADLINE (epoch seconds; the loop passes its end plus BATCH_DEADLINE_AFTER_LOOP): no check is started that
# could not end before it (BATCH_CHECK_MAX, 3600 s: tools/batch_check.sh's 3400 s limit and the rest), so the job
# reports before the step's limit and the next run does not wait for it. A file not checked for that reason is a fault
# ("not checked: ..."): the accepted files land as with any fault, and the others may be sent again. With nothing
# accepted: a batch whose checks began less than BATCH_FULL_WINDOW (7200 s) before the deadline is left open, with no
# comment, and checked again in a later run, which may give it more time; one that had that long, started checks and
# still has none accepted is reported and closed (its checks need more than a run allows: sent again in smaller
# batches, the slow files on their own), so it does not take a shard's run again and again; never when its head moved
# or could not be read, or a file was deferred. Unset or 0: no deadline (a batch started by hand).
deadline=${BATCH_PR_DEADLINE:-0}; [[ $deadline =~ ^[0-9]{1,12}$ ]] || deadline=0
check_max=${BATCH_CHECK_MAX:-3600}; [[ $check_max =~ ^[0-9]{1,6}$ ]] || check_max=3600
full_window=${BATCH_FULL_WINDOW:-7200}; [[ $full_window =~ ^[0-9]{1,6}$ ]] || full_window=7200
deadline=$(( 10#$deadline )); check_max=$(( 10#$check_max )); full_window=$(( 10#$full_window ))   # (08 is 8, not octal)
time_left() { (( deadline == 0 || $(date +%s) + $1 <= deadline )); }   # $1 seconds still to be had before it
# BATCH_ALONE_SECONDS (1800): what the checks again alone of one batch may take, all phases together. Each is one Lean
# check at a time on the runner (up to tools/batch_check.sh's limit), so a batch of many slow files held its job for
# hours (Dec 6: 16 proofs, 12-34 minutes each). Once used, a file that faulted or ran out of time keeps that first
# verdict (not merged: it may be sent again, alone or in a smaller batch).
alone_budget=${BATCH_ALONE_SECONDS:-1800}; [[ $alone_budget =~ ^[0-9]{1,6}$ ]] || alone_budget=1800
alone_budget=$(( 10#$alone_budget ))
alone_used=0; LATE=0; TOO_SLOW=0; started_any=0; declare -A NOT_STARTED=(); check_t0=$(date +%s)
TIP=$START
if (( ! TOO_MANY && ! CREDIT_ONLY && ! SAVED )); then
  for kind in statements reductions proofs; do
    todo=()
    for (( i = 0; i < N; i++ )); do [[ ${KIND[$i]} == "$kind" && -z ${VERDICT[$i]} ]] && todo+=("$i"); done
    (( ${#todo[@]} )) || continue
    # The checker reads main from $WS (its HEAD and its tools, data, reductions, statements): main plus this batch so far.
    "${G[@]}" checkout -q -f --detach "$TIP" || die "cannot check out $TIP in $WS"
    log "$kind: ${#todo[@]} files on $TIP"
    running=0
    for i in "${todo[@]}"; do
      if (( LATE )) || ! time_left "$check_max"; then   # it could not end before the deadline: not started
        LATE=1; NOT_STARTED[$i]=1
        echo '{"verdict":"fault","reason":"not checked: the run reached its time limit first; send it again"}' > "$BC/v.$i.json"
        continue
      fi
      started_any=1; check_one "$i" "$TIP" &
      running=$(( running + 1 ))
      if (( running >= LANES )); then wait -n; running=$(( running - 1 )); fi
    done
    wait
    # A fault, a timeout or a memory failure may come from the checks sharing the runner: once more, alone, within the
    # batch's BATCH_ALONE_SECONDS.
    for i in "${todo[@]}"; do
      [[ -z ${NOT_STARTED[$i]:-} ]] || continue
      jq -e '.verdict == "fault" or ((.reason // "") | test("timed? ?out|time limit|memory|resources|killed"; "i"))' \
        "$BC/v.$i.json" >/dev/null 2>&1 || continue
      why=""
      if (( alone_used >= alone_budget )); then why="this batch used its ${alone_budget}s for checks alone"
      elif (( LATE )) || ! time_left "$check_max"; then why="the run reached its time limit first"; LATE=1; fi
      if [[ -n $why ]]; then   # its first verdict stands (not merged: it may be sent again)
        log "${PATHS[$i]}: not checked again alone ($why)"
        # (the note first: the report keeps 300 characters of a reason)
        jq -c --arg w "$why" '.reason = ("not checked again alone (" + $w + "; send it again, on its own or in a smaller batch)"
            + (if (.reason // "") == "" then "" else ": " + (.reason | tostring) end))' \
          "$BC/v.$i.json" > "$BC/v.$i.json.n" 2>/dev/null && mv "$BC/v.$i.json.n" "$BC/v.$i.json" || rm -f "$BC/v.$i.json.n"
        continue
      fi
      log_times "$i"; log "${PATHS[$i]}: again, alone"; t0=$(date +%s); check_one "$i" "$TIP" alone
      dt=$(( $(date +%s) - t0 )); (( dt > 0 )) && alone_used=$(( alone_used + dt ))   # (a clock stepping back adds nothing)
    done
    accepted=()
    for i in "${todo[@]}"; do
      VERDICT[$i]=$(jq -r '.verdict // "fault"' "$BC/v.$i.json" 2>/dev/null || echo fault)
      REASON[$i]=$(jq -r '.reason // ""' "$BC/v.$i.json" 2>/dev/null | tr '\n' ' ' | cut -c1-300)
      [[ ${VERDICT[$i]} == accepted ]] && accepted+=("$i")
      log "${PATHS[$i]}: ${VERDICT[$i]} ${REASON[$i]}"; log_times "$i"
    done
    if (( ${#accepted[@]} )); then
      tree=$(with_files "$TIP" "${accepted[@]}") &&
        TIP=$("${G[@]}" -c user.name=batch -c user.email=batch@localhost commit-tree "$tree" -p "$TIP" -m "batch #$PR: $kind") ||
        die "cannot build the $kind phase"
    fi
  done
fi



accepted_any=0; for (( i = 0; i < N; i++ )); do [[ ${VERDICT[$i]:-} == accepted ]] && accepted_any=1; done
if (( LATE && ! accepted_any )); then
  deferred=0; for (( i = 0; i < N; i++ )); do [[ ${VERDICT[$i]:-} == defer ]] && deferred=1; done
  if (( ! started_any || deferred || deadline - check_t0 < full_window )); then   # (all of it checked again then)
    log "#$PR: the run reached its time limit before any file was accepted: left open, checked again in a later run (no comment)"
    exit 1
  fi
  TOO_SLOW=1   # it had a run's time: reported and closed below, if its head is still the one checked
fi

# --- land the accepted files -----------------------------------------------------------------------------------------
index_of() { local q=$1 j; for (( j = 0; j < N; j++ )); do [[ ${PATHS[$j]} == "$q" ]] && { echo "$j"; return 0; }; done; return 1; }
MERGED=""; PUSH_FAILED=0; HEAD_MOVED=0; NOTHING_LEFT=0; RESERVE_HELD=0; declare -a LANDED=() NEWPRE=()
LANE_UNDECIDED=0; LANDED_UNKNOWN=0   # (r7: an offer not decided or whose answer was lost; a landing whose files cannot be read)
# The pull request must still be open at the head that was checked (a contributor may update it meanwhile): read once
# before landing (and again after ten attempts), not on every attempt; main moves every minute or two here, and each
# attempt is kept short so it lands between other pushes.
head_still_checked() {
  local t
  for t in 1 2 3; do
    if gh_get "repos/$REPO/pulls/$PR" "$BC/pr.now.json" 'type == "object" and (.head.sha | type == "string")'; then
      jq -e --arg h "$HEAD_SHA" '.state == "open" and .head.sha == $h and .base.ref == "main"' "$BC/pr.now.json" >/dev/null && return 0
      HEAD_MOVED=1; return 1
    fi
    sleep 10
  done
  return 2   # unreadable: not landed without seeing the head
}
# Close at the head that was checked, as GitHub confirms it: 0 closed at that head; 1 its head moved first; 2 its head
# could not be read; 3 closed, but at a newer head (a push came between the read and the close): opened again; 4 not
# confirmed (refused, or the answer lost and the pull request not closed or not readable).
oom_close() {
  local hs
  head_still_checked; hs=$?; (( hs == 0 )) || return "$hs"
  if ! timeout 60 gh api -X PATCH "repos/$REPO/pulls/$PR" -f state=closed > "$BC/pr.closed.json" 2>/dev/null ||
     ! jq -e 'type == "object" and (.head.sha | type == "string")' "$BC/pr.closed.json" >/dev/null 2>&1; then
    gh_get "repos/$REPO/pulls/$PR" "$BC/pr.closed.json" 'type == "object" and (.head.sha | type == "string")' || return 4
  fi
  jq -e '.state == "closed"' "$BC/pr.closed.json" >/dev/null || return 4
  jq -e --arg h "$HEAD_SHA" '.head.sha == $h' "$BC/pr.closed.json" >/dev/null && return 0
  HEAD_MOVED=1
  timeout 60 gh api -X PATCH "repos/$REPO/pulls/$PR" -f state=open >/dev/null 2>&1 ||
    echo "::warning::#$PR was closed as a new revision arrived and could not be opened again: open it" >&2
  return 3
}
if (( TOO_SLOW )); then   # closed below: only at the head that was checked
  head_still_checked; hs=$?
  if (( hs )); then
    log "#$PR: no file accepted before the run's limit, and $( (( hs == 1 )) && echo "it changed while it was checked" || echo "its head could not be read"): left open, checked again in a later run (no comment)"
    exit 1
  fi
  log "#$PR: no file accepted in $(( $(date +%s) - check_t0 ))s of checks before the run's limit: reported and closed"
fi
# Which accepted files land on main as fetched ($1), in phase order: a file lands only if its statement or reduction is
# on main unchanged since the checks, or lands with it in this batch (so leaving out a reduction leaves out the proofs
# of its steps too); with $2, a file listing what earlier batches of the same push land, those paths are left out.
declare -A LAND=(); FLAGS_UNKNOWN=0
plan_landing() {
  local live=$1 chain=${2:-/dev/null} changed kind i p pre j
  changed=$("${G[@]}" diff --name-only "$START" "$live")
  LANDED=(); NEWPRE=(); LAND=()
  for kind in statements reductions proofs; do
    for (( i = 0; i < N; i++ )); do
      [[ ${KIND[$i]} == "$kind" && ${VERDICT[$i]} == accepted ]] || continue
      p=${PATHS[$i]}
      if grep -qxF -- "$p" <<< "$changed"; then
        VERDICT[$i]=rejected; REASON[$i]="landed on main from another pull request while this batch was checked"; continue
      fi
      if grep -qxF -- "$p" "$chain" 2>/dev/null; then
        VERDICT[$i]=rejected; REASON[$i]="another batch landing in the same push has this file"; continue
      fi
      # As the merger: a new proof of a statement flagged in review is not merged while the flag stands. Flags that
      # cannot be read: nothing of this batch lands now (FLAGS_UNKNOWN), it is tried again.
      if [[ $p == proofs/* && ${STATUS[$i]} == A ]]; then
        flagged_on "$live" "$(basename "$p" .lean)"; fr=$?
        if (( fr == 2 )); then FLAGS_UNKNOWN=1; LANDED=(); return 0; fi
        if (( fr == 0 )); then
          VERDICT[$i]=rejected; REASON[$i]="its statement is flagged in review (content/open_review.json or community_review.json): send it again once the flag is resolved"; continue
        fi
      fi
      if pre=$(prerequisite_of "$p"); then
        if [[ -n ${LAND[$pre]:-} ]]; then NEWPRE[$i]=1
        elif j=$(index_of "$pre"); then
          VERDICT[$i]=rejected; REASON[$i]="its prerequisite $pre in this batch was not merged"; continue
        # (from the trees: in the blob-less clone `cat-file -e` fetches the blob, and a failed fetch is not "no such file")
        elif "${G[@]}" rev-parse -q --verify "$START:$pre" > /dev/null 2>&1; then
          if grep -qxF -- "$pre" <<< "$changed" || ! "${G[@]}" rev-parse -q --verify "$live:$pre" > /dev/null 2>&1; then
            VERDICT[$i]=rejected; REASON[$i]="$pre changed on main while this batch was checked: send this file again"; continue
          fi
        fi   # no such file: a statement of the imported catalogue (FormalConjectures), which the lint checked
      fi
      LANDED+=("$i"); LAND[$p]=1
    done
  done
}
batch_commit() {  # $1 parent: the commit of the landed files on it, the pull request's head as second parent
  local tree msg un i
  local -A landed_now=()
  tree=$(with_files "$1" "${LANDED[@]}") || return 1
  for i in "${LANDED[@]}"; do landed_now[$i]=1; done
  # (r8: the report this landing owes is named by the landing itself, so it exists the moment the landing does: its
  # "Unlanded: #<PR> <head> <count> <sha256>" line, the head's files NOT in it (tools/batch_lib.sh report_py digest);
  # the report sweep derives the files from the head and the landing and checks them against it. Through the
  # publisher this message is the row's, and its [land] commit copies the line (tools/writer_publish.py land_message).
  # r9: "Unlanded: #<PR> <head> <count> <sha256> <merge base>": the merge base the head's files were listed from (MB),
  # so the sweep lists the same files even after a commit of the head landed on main in between.)
  un=$(for (( i = 0; i < N; i++ )); do [[ -n ${landed_now[$i]:-} ]] || printf '%s\0' "${PATHS[$i]}"; done |
       report_py digest) && [[ $un =~ ^[0-9]+\ [0-9a-f]{64}$ ]] || return 1
  msg=$(printf '[batch] %d files from @%s (#%s)\n\n' "${#LANDED[@]}" "$AUTHOR" "$PR"; for i in "${LANDED[@]}"; do printf '%s\n' "${PATHS[$i]}"; done
        printf '\nUnlanded: #%s %s %s%s\n' "$PR" "$HEAD_SHA" "$un" "$( [[ ${MB:-} =~ ^[0-9a-f]{40}$ ]] && printf ' %s' "$MB")")
  "${G[@]}" -c user.name="github-actions[bot]" -c user.email="41898282+github-actions[bot]@users.noreply.github.com" \
    commit-tree "$tree" -p "$1" -p "$HEAD_SHA" -m "$msg"
}
# --- through the publisher (.github/publisher-lanes "use <expiry>" on main; PB4) ---------------------------------------
# The landing commit is planned and built as below (plan_landing, batch_commit: on main as fetched, the pull request's
# head as second parent), then offered as ONE row of the decision store (tools/writer_admission.py offer-lane: lane
# batch, ref_key the pull request, head its checked head, filed when it was opened; request: the accepted files in phase
# order, parents [head], checked_base, and the commit and message as built here) and its decision waited for
# (BATCH_LANE_WAIT, 1200 s). merged <commit>: MERGED is that commit, and the comment, credit and holds below run
# unchanged on it. returned (a member failed the publisher's inputs at current main: the row comes back whole): planned
# again on the new main, BATCH_LANE_OFFERS (3) offers at most; then, or on a timeout or a refused offer, left open as
# after a refused push (PUSH_FAILED), tried again later. No push gap, no merger's turn: the publisher is the only writer.
lane_request() {  # $1 the main it was checked on (START: checked_base), $2 the commit built on main -> $BC/lane.request.json
  local i msg
  msg=$("${G[@]}" log -1 --format=%B "$2") || return 1
  # (mode: the review mode of tools/writer_admission.py, new or replace (a shorter proof of one on main), as the PR lane)
  for i in "${LANDED[@]}"; do
    jq -nc --arg p "${PATHS[$i]}" --arg b "${BLOB[$i]}" --arg m "$([[ ${STATUS[$i]} == M ]] && echo replace || echo new)" '{path: $p, blob: $b, mode: $m}'
  done |
    jq -sc --arg h "$HEAD_SHA" --arg base "$1" --arg c "$2" --arg m "$msg" --argjson pr "$PR" --arg a "$AUTHOR" \
      '{files: ., receipts: [], parents: [$h], checked_base: $base, commit: $c, message: $m, pr: $pr, author: $a, objects_ref: "refs/pull/\($pr)/head"}' > "$BC/lane.request.json"
}
# The main this landing fetches into: refs/batch/main, or, for a member of a group offered in parallel (BATCH_LANE_ONE),
# a ref of its own (refs/batch/lane/<PR>): members fetching into one ref at once raced on its lock, and one read the
# main another had just written (round 3)
LANE_MAIN_REF=refs/batch/main
lane_fetch_merged() {  # $1 the publisher's commit: fetched into this clone with its first parent (the credit, the holds
  local t                # and the comment below read both); 1 when it still cannot be read
  for t in 1 2 3; do
    if "${G[@]}" cat-file -e "$1^{commit}" 2>/dev/null && "${G[@]}" cat-file -e "$1^1^{commit}" 2>/dev/null; then return 0; fi
    # (r7: main first, then the commit itself when main does not hold it: before, a main fetched fine meant the
    # commit was never asked for, and a commit the publisher landed elsewhere (or that main has moved past) never came)
    "${G[@]}" fetch -q --no-tags --no-write-fetch-head origin "+refs/heads/main:$LANE_MAIN_REF" 2>/dev/null
    "${G[@]}" cat-file -e "$1^{commit}" 2>/dev/null && "${G[@]}" cat-file -e "$1^1^{commit}" 2>/dev/null && return 0
    "${G[@]}" fetch -q --no-tags --no-write-fetch-head origin "$1" 2>/dev/null || sleep $(( 3 * t ))
  done
  "${G[@]}" cat-file -e "$1^{commit}" 2>/dev/null && "${G[@]}" cat-file -e "$1^1^{commit}" 2>/dev/null
}
lane_landed_from() {  # $1 the publisher's commit: LANDED becomes exactly the files it adds or replaces (as CREDIT_ONLY)
  local st p i out r=0
  # (a [land] commit (.github/landing-batch) holds every row of the turn: only this pull request's files, by its File:
  # lines; any other commit: its change against its first parent, as before. r4: a [land] commit whose first parent
  # cannot be read here (status 2) is not read at all: nothing credited, the sweep)
  out=$(land_files_of "$WS" "$1" "$PR") || r=$?
  (( r != 2 )) || return 1
  (( r == 0 )) || out=$("${G[@]}" diff --name-status --no-renames "$1^1" "$1") || return 1
  LANDED=()
  while IFS=$'\t' read -r st p; do
    [[ -n $p ]] || continue
    i=$(index_of "$p") || { PATHS+=("$p"); STATUS+=("$st"); KIND+=("${p%%/*}"); VERDICT+=(accepted); REASON+=(""); i=$(( ${#PATHS[@]} - 1 )); N=${#PATHS[@]}; }
    # (r7: the status the landing gave the file, as CREDIT_ONLY: not the head's diff)
    VERDICT[$i]=accepted; STATUS[$i]=$st; REASON[$i]=""; LANDED+=("$i")
  done <<< "$out"
  for (( i = 0; i < N; i++ )); do   # (planned and accepted, but not in the stored row the publisher landed)
    if [[ ${VERDICT[$i]} == accepted ]] && ! printf '%s\n' "${LANDED[@]}" | grep -qx "$i"; then
      VERDICT[$i]=rejected; REASON[$i]="not in the row the publisher landed (an earlier offer of this head): send it again"
    fi
  done
}
lane_returned_file() {  # $1 the answer "returned <reason>[ <path>]": 0 when it names one of the landed files, which is
  # then not merged from this batch (its reason given), so the rest is offered again without it
  local why=${1#returned } p i
  [[ $why == *" "* ]] || return 1
  p=${why#* }; why=${why%% *}
  for i in "${LANDED[@]}"; do
    [[ ${PATHS[$i]} == "$p" ]] || continue
    VERDICT[$i]=rejected; REASON[$i]="the publisher could not land it on main as it is now ($why): send this file again"
    log "#$PR: $p returned by the publisher ($why): the rest is offered again without it"
    return 0
  done
  return 1
}
lane_land() {  # sets MERGED, or HEAD_MOVED / NOTHING_LEFT (the caller sets PUSH_FAILED when none of them is set);
  # LANE_OFF=1 when .github/publisher-lanes went off between two offers (every offer so far returned): not landed here
  local tries=0 max=${BATCH_LANE_OFFERS:-3} res at hs live c again=0 plo
  [[ $max =~ ^[1-9][0-9]?$ ]] || max=3
  at=$(jq -r '.created_at // empty' "$BC/pr.json" 2>/dev/null)   # (filed: when the pull request was opened)
  if [[ -n $at ]]; then at=$(date -u -d "$at" +%Y-%m-%dT%H:%M:%SZ 2>/dev/null) || at=""; fi
  [[ -n $at ]] || at=$(lane_iso "$(date +%s)")
  LANE_OFF=0
  while (( tries < 10#$max )); do
    (( again )) || tries=$(( tries + 1 )); again=0
    head_still_checked; hs=$?
    (( hs == 0 )) || return 0   # (closed or moved: HEAD_MOVED; unreadable: left open)
    "${G[@]}" fetch -q --no-tags --no-write-fetch-head origin "+refs/heads/main:$LANE_MAIN_REF" || { sleep 5; continue; }
    live=$("${G[@]}" rev-parse "$LANE_MAIN_REF")
    # (the switch again before every offer, on the main just fetched: once off, nothing more is offered; every row
    # offered before is decided (returned), so the landing pushes itself, or is left open in a group)
    plo=0; publisher_lanes_on "$live" || plo=$?
    # (round 10: unreadable in a job started under use: not offered, not pushed either; left open)
    if (( plo == 2 )); then log "#$PR: the lanes' switch on main could not be read: left open, tried again later"; return 0; fi
    if (( plo )); then LANE_OFF=1; log "#$PR: the lanes' switch went off: not offered again"; return 0; fi
    plan_landing "$live"
    if (( FLAGS_UNKNOWN )); then FLAGS_UNKNOWN=0; log "the review flags could not be read: again"; sleep 5; continue; fi
    (( ${#LANDED[@]} )) || { NOTHING_LEFT=1; return 0; }
    c=$(batch_commit "$live") || die "cannot commit the batch"
    # (checked_base: START, the main the files were checked on (the original checked environment), not the main the
    # landing was planned on now: the publisher compares prerequisites and the lint's inputs against what the check read)
    lane_request "$START" "$c" || die "cannot write the publisher's request"
    # (r8: an offer is a landing the publisher may make after this run stopped waiting: looked for after the run)
    : > "$BC/landing.tried"
    log "#$PR: ${#LANDED[@]} files offered to the publisher (lane batch, planned on ${live:0:12})"
    res=$(lane_offer_wait batch "$PR" "$HEAD_SHA" "$at" "$BC/lane.request.json" "${BATCH_LANE_WAIT:-1200}")
    case $res in
      "merged "*) MERGED=${res#merged }; log "#$PR: merged by the publisher in $MERGED"
        # (the publisher built that commit on its own clone: fetched here before the credit and holds read it)
        # (r7: a read that fails now no longer ends the run before its report: the report says the batch merged and
        # that its files follow; the credit is left to the sweep, and the sweep posts the full report from the landing)
        if ! lane_fetch_merged "$MERGED"; then
          echo "::warning::#$PR: merged by the publisher in $MERGED, but that commit could not be fetched: the credit sweep pays it, the report sweep lists its files" >&2
          LANDED_UNKNOWN=1; return 0
        fi
        # (what landed is what the stored row held, which an offer answered conflict may differ from this plan: the
        # credit, the holds and the report read the commit's own files)
        if ! lane_landed_from "$MERGED"; then
          echo "::warning::#$PR: the files of $MERGED could not be read: the credit sweep pays it, the report sweep lists them" >&2
          LANDED_UNKNOWN=1; return 0
        fi
        return 0 ;;
      returned*) log "#$PR: returned whole by the publisher (${res#returned }): planned again on main"
        lane_returned_file "$res" && again=1 ;;   # (one file named: offered again at once without it; this ends)
      # (r7: no decision yet, or an offer whose answer may be lost: the publisher may still land it, so the report
      # does not say "nothing was merged"; a late landing is found below, or reported by the sweep from the landing)
      timeout) LANE_UNDECIDED=1; log "#$PR: offered, not merged within ${BATCH_LANE_WAIT:-1200}s: left open (its row stays in the store)"; return 0 ;;
      "refused error") LANE_UNDECIDED=1; log "#$PR: the publisher's answer to the offer was lost: left open, tried again later"; return 0 ;;
      *) log "#$PR: the publisher took no row (${res#refused }): left open, tried again later"; return 0 ;;
    esac
  done
}
if (( DEFER && accepted_any && ! DRY_RUN && ! CREDIT_ONLY && ! SAVED )); then
  declare -p PATHS STATUS KIND VERDICT REASON BLOB N TOO_MANY START HEAD_SHA AUTHOR TITLE MB > "$BC/state.sh" || die "cannot save the checks"
  log "#$PR checked: it lands with the loop's next group"
  exit 10
fi
if [[ -n $LAND_ONE ]]; then   # one member of a group: its commit on the chain so far, for --land-group
  read -r L_LIVE L_PARENT L_CHAIN <<< "$LAND_ONE"
  rm -f "$BC/land.try.sh"
  C=""
  head_still_checked; hs=$?   # still open, at the head that was checked
  if (( hs == 2 )); then log "#$PR: could not be read"; echo none; exit 0; fi   # not landed this time: left open
  if (( hs == 1 )); then log "#$PR: closed, or its head moved since the checks"
  else
    plan_landing "$L_LIVE" "$L_CHAIN"
    if (( FLAGS_UNKNOWN )); then log "#$PR: the review flags could not be read: not landed this time"; echo none; exit 0; fi
    if (( ${#LANDED[@]} )); then
      : > "$BC/landing.tried"   # (r8: this head may land in the group's push: looked for after it)
      C=$(batch_commit "$L_PARENT") || die "cannot commit the batch"
      : > "$BC/land.paths"
      for i in "${LANDED[@]}"; do printf '%s\n' "${PATHS[$i]}" >> "$L_CHAIN"; printf '%s\n' "${PATHS[$i]}" >> "$BC/land.paths"; done
    else NOTHING_LEFT=1; fi
  fi
  # (r8: PATHS, STATUS, KIND and N too: lane_landed_from may add a file of the landing and sets each landed file's
  # STATUS from it; the resume (land.sh) must keep them, as it keeps the verdicts)
  { declare -p PATHS STATUS KIND VERDICT REASON LANDED NEWPRE; printf 'N=%s\nNOTHING_LEFT=%s\nHEAD_MOVED=%s\nLANE_UNDECIDED=%s\nLANDED_UNKNOWN=%s\n' "$N" "$NOTHING_LEFT" "$HEAD_MOVED" "$LANE_UNDECIDED" "$LANDED_UNKNOWN"; } > "$BC/land.try.sh"
  echo "${C:-none}"
  exit 0
fi
if (( LANE_ONE )); then   # one member of a group, through the publisher: its own row (--land-group under publisher-lanes)
  rm -f "$BC/land.try.sh"
  LANE_MAIN_REF="refs/batch/lane/$PR"   # (members run in parallel in one clone: a main ref each)
  lane_land
  "${G[@]}" update-ref -d "$LANE_MAIN_REF" 2>/dev/null || :
  # (r8: PATHS, STATUS, KIND and N too: lane_landed_from may add a file of the landing and sets each landed file's
  # STATUS from it; the resume (land.sh) must keep them, as it keeps the verdicts)
  { declare -p PATHS STATUS KIND VERDICT REASON LANDED NEWPRE; printf 'N=%s\nNOTHING_LEFT=%s\nHEAD_MOVED=%s\nLANE_UNDECIDED=%s\nLANDED_UNKNOWN=%s\n' "$N" "$NOTHING_LEFT" "$HEAD_MOVED" "$LANE_UNDECIDED" "$LANDED_UNKNOWN"; } > "$BC/land.try.sh"
  echo "${MERGED:-none}"
  exit 0
fi
if (( RESUME )); then
  source "$BC/land.sh" || { echo "::warning::#$PR: no landing record to resume from: the sweep reports a landing from the landing itself" >&2; die "no landing record for #$PR"; }
fi
if (( accepted_any && ! DRY_RUN && ! CREDIT_ONLY && ! SAVED )); then
  head_still_checked; hs=$?
  land_yield_t0=0   # (this landing's own cap on the merger's turn: tools/batch_lib.sh land_yield_capped)
  lanes_seen=0; LANES_USE=0; lane_rounds=0
  while :; do   # (twice at most: the lanes' switch going off between two offers brings the landing back here once)
  for (( try = 1; try <= 20 && hs == 0; try++ )); do
    # (r7: a push of this run whose answer was lost is looked for FIRST: once it landed, GitHub shows the pull request
    # merged (closed), and the head checks below took that for a moved or closed head: HEAD_MOVED, or PUSH_FAILED,
    # reported over a landing)
    if [[ -n ${C:-} ]] && "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" &&
       "${G[@]}" merge-base --is-ancestor "$C" refs/batch/main 2>/dev/null; then MERGED=$C; break; fi
    if (( try == 11 )); then head_still_checked || break; fi
    # The head again before every attempt, through git (fast here, unlike the API): a pull request updated meanwhile
    # is neither landed nor closed on the old verdicts.
    cur=$(timeout 20 "${G[@]}" ls-remote origin "refs/pull/$PR/head" 2>/dev/null | cut -f1)
    if [[ -z $cur ]]; then sleep 5; continue; fi
    if [[ $cur != "$HEAD_SHA" ]]; then HEAD_MOVED=1; break; fi
    merger_t0=$(date +%s); "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" || { sleep 5; continue; }
    LIVE=$("${G[@]}" rev-parse refs/batch/main)
    # (.github/publisher-lanes on main: the publisher lands it, lane_land below; read at every attempt, so a landing that
    # waited through the switch never pushes after it; a push of its own tried before and found on main now is landed)
    if [[ -n ${C:-} ]] && "${G[@]}" merge-base --is-ancestor "$C" "$LIVE" 2>/dev/null; then MERGED=$C; break; fi
    plo=0; publisher_lanes_on "$LIVE" || plo=$?
    if (( plo == 0 )); then LANES_USE=1; break; fi
    # (round 10: a switch this job cannot read after it started under use: never pushed on it; left open)
    if (( plo == 2 )); then log "#$PR: the lanes' switch on main could not be read: left open, tried again later"; break; fi
    # --loop: landings at least BATCH_PUSH_GAP apart, across jobs too (main's last batch commit), checked again before
    # every attempt (a waiting attempt is not counted)
    # the merger's turn (tools/batch_lib.sh merger_yield_for): waits of their own, in slices, not counted as tries
    gap_wait=$(merger_yield_for "$LIVE")
    if (( gap_wait > 0 && ${yield_waits:-0} < 90 )) && land_yield_capped; then   # (capped per landing: tools/batch_lib.sh)
      land_yield_stamp
      (( ${yield_waits:-0} % 6 )) || log "the merger's turn: waiting for its next group"
      yield_waits=$(( ${yield_waits:-0} + 1 )); try=$(( try - 1 )); sleep "$gap_wait"; continue
    fi
    gap_wait=$(gap_wait_for "$LIVE")
    if (( gap_wait > 0 && ${gap_waits:-0} < 40 )); then
      log "push gap: landing in ${gap_wait}s"; gap_waits=$(( ${gap_waits:-0} + 1 )); try=$(( try - 1 ))
      sleep "$gap_wait"; continue
    fi
    plan_landing "$LIVE"
    if (( FLAGS_UNKNOWN )); then
      FLAGS_UNKNOWN=0; log "the review flags could not be read: again"; sleep $(( 5 + 5 * (try % 4) )); continue
    fi
    (( ${#LANDED[@]} )) || { NOTHING_LEFT=1; break; }
    C=$(batch_commit "$LIVE") || die "cannot commit the batch"
    auth=()
    [[ -n ${GH_TOKEN:-} ]] && auth=(-c "http.https://github.com/.extraheader=AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)")
    merger_push_s=150
    if (( ${yield_waits:-0} < 90 )) && land_yield_capped && ! merger_push_ok "$LIVE"; then land_yield_stamp; yield_waits=$(( ${yield_waits:-0} + 1 )); log "the merger's turn: its opening passed while the landing was prepared: not pushed"; try=$(( try - 1 )); continue; fi
    # (the final reservation of the landed paths, right before the push: a path the site reserved for a receipt credited
    # at acceptance holds the batch (left open; the filing order turns that file away at the next run); no answer: again)
    for i in "${LANDED[@]}"; do printf '%s\n' "${PATHS[$i]}"; done > "$BC/land.paths"
    rr=0; reserve_before_push "$WS" "$LIVE" "batch:$PR" "$BC/land.paths" || rr=$?
    if (( rr == 1 )); then RESERVE_HELD=1; log "#$PR: a landed path is reserved by the site for a receipt credited at acceptance: not pushed, left open"; break; fi
    if (( rr == 2 )); then sleep $(( 5 + 5 * (try % 4) )); continue; fi
    if out=$(timeout -k 5 "$merger_push_s" "${G[@]}" "${auth[@]}" push -q origin "$C:refs/heads/main" 2>&1); then MERGED=$C; break; fi
    if [[ $(timeout 15 "${G[@]}" ls-remote --refs --heads origin refs/heads/main 2>/dev/null | cut -f1) == "$C" ]]; then MERGED=$C; break; fi
    log "push $try refused: $(printf '%s' "$out" | grep -E 'rejected|error|remote:' | head -2 | tr '\n' ' ' | cut -c1-200)"
    if printf '%s' "$out" | grep -qiE 'fetch first|non-fast-forward|cannot lock ref|incorrect old value|failed to update ref'; then
      sleep $(( 1 + RANDOM % 3 ))   # another push landed first: again at once on the new main
    else
      sleep $(( 5 + 5 * (try % 4) ))   # GitHub failing: a little longer
    fi
  done
  if (( LANES_USE )); then
    lane_land
    if (( LANE_OFF && lane_rounds == 0 )) && [[ -z $MERGED && $HEAD_MOVED != 1 && $NOTHING_LEFT != 1 ]]; then
      lane_rounds=1; LANES_USE=0; C=""; continue   # (pushed here, as before the switch)
    fi
  fi
  break
  done
  # Not merged for a reason outside the files (GitHub unreadable, push refused): left open for a retry.
  [[ -n $MERGED || $HEAD_MOVED == 1 || $NOTHING_LEFT == 1 ]] || PUSH_FAILED=1
  [[ -z $MERGED || -z ${BATCH_PUSH_STAMP:-} ]] || date +%s > "$BATCH_PUSH_STAMP"
fi
# r7: a landing this run did not see: a push of its own whose answer was lost, an offer the publisher merged after the
# run stopped waiting or whose answer was lost, a group push its members' resume did not find. Before the report says
# "nothing was merged" or "changed while it was checked", the head on main (one fetch, then local reads) is a landing.
# Only a head this run pushed or offered (r8: $BC/landing.tried, a local file) is looked for. HEAD_LANDED: 1 on main,
# but its landing cannot be read here (the report says so; the sweep reports it from the landing's Unlanded: line);
# 2 (r8) on main by another way, no landing of this batch (status 3): reported as such, never as "nothing was merged",
# and nothing is owed by a landing of it.
HEAD_LANDED=0
if [[ -z $MERGED ]] && (( ! CREDIT_ONLY && ! DRY_RUN && (PUSH_FAILED || HEAD_MOVED) )) && [[ -f $BC/landing.tried || -n ${C:-} ]] &&
   "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" 2>/dev/null; then
  if [[ -n ${C:-} ]] && "${G[@]}" merge-base --is-ancestor "$C" refs/batch/main 2>/dev/null; then
    MERGED=$C
  else
    nl=0; late=$(notify_landing "$WS" refs/batch/main "$PR" "$HEAD_SHA") || nl=$?
    if (( nl == 0 )); then
      MERGED=$(head -1 <<< "$late")
      lane_landed_from "$MERGED" || { LANDED_UNKNOWN=1; echo "::warning::#$PR: landed in $MERGED, but its files could not be read: the sweeps report and credit it" >&2; }
    elif (( nl == 2 )); then
      HEAD_LANDED=1; echo "::warning::#$PR: its head is on main, but its landing could not be read here: the report sweep lists its files" >&2
    elif (( nl == 3 )); then
      HEAD_LANDED=2; echo "::warning::#$PR: its head is on main, but not by a landing of this batch: reported as merged another way" >&2
    fi
  fi
  if [[ -n $MERGED ]] || (( HEAD_LANDED )); then
    log "#$PR: its head landed after all${MERGED:+ (in $MERGED)}: reported as landed"
    PUSH_FAILED=0; HEAD_MOVED=0; LANE_UNDECIDED=0
  fi
fi

# --- credit ----------------------------------------------------------------------------------------------------------
# Each landed file under its own link (the pull request's URL with "#<path>": the site keeps one solution or reduction
# per link, and batch-pr.yml may send such links, app/api/verdict). Recorded only when the site answers ok; a proof
# whose statement came in this batch is refused until the site's catalogue has the statement (CREDIT_ONLY run later).
declare -a CREDIT=()
[[ ${OMA_CREDIT_BATCH:-0} != 1 ]] || : > "$BC/credit-batch.jsonl"
credit_flush() {
  [[ ${OMA_CREDIT_BATCH:-0} == 1 && -s $BC/credit-batch.jsonl ]] || return 0
  : > "$BC/credit-results.jsonl" || return 0   # never accept an earlier run's answers if this invocation fails
  bash "$WS/tools/credit.sh" --batch "$BC/credit-batch.jsonl" "$BC/credit-results.jsonl" || true
  [[ -s $BC/credit-results.jsonl ]] || return 0
  local i state
  while IFS=$'\t' read -r i state; do
    [[ $i =~ ^[0-9]+$ ]] || continue
    CREDIT[$i]=$state
  done < <(jq -r '[.id, (if .state == "ok" then "ok" else (.body.error // "no answer") end)] | @tsv' "$BC/credit-results.jsonl")
}
credit_file() {  # $1 index, $2 merge commit; sets CREDIT[$1] to ok or the site's answer
  local i=$1 c=$2 d="$BC/credit.$1" st=added out=""
  mkdir -p "$d"; [[ ${STATUS[$i]} == M ]] && st=modified
  jq -n --arg f "${PATHS[$i]}" --arg s "$st" '[{filename: $f, status: $s}]' > "$d/files.json"
  jq --arg u "https://github.com/$REPO/pull/$PR#${PATHS[$i]}" '.html_url = $u' "$BC/pr.json" > "$d/pr.json"
  if [[ ${OMA_CREDIT_BATCH:-0} == 1 ]]; then
    CREDIT[$i]="no answer"
    rm -f "$d/prepared.json"
    if (cd "$d" && CREDIT_PREPARE="$d/prepared.json" CREDIT_FILES=files.json CREDIT_PR=pr.json MERGE_SHA="$c" \
        bash "$WS/tools/credit.sh" "$PR" > out.txt 2>&1) && [[ -s $d/prepared.json ]]; then
      jq -c --arg id "$i" '{id: $id, item: .}' "$d/prepared.json" >> "$BC/credit-batch.jsonl"
    fi
    return
  fi
  for t in 1 2 3; do
    (cd "$d" && CREDIT_FILES=files.json CREDIT_PR=pr.json MERGE_SHA="$c" bash "$WS/tools/credit.sh" "$PR" > out.txt 2>&1) || true
    out=$(tail -c 300 "$d/out.txt" | tr '\n' ' ')
    if grep -q '"ok":true' "$d/out.txt"; then CREDIT[$i]=ok; return; fi
    grep -qE '"error":"[a-z_]+"' "$d/out.txt" && break   # a refusal: retrying now changes nothing
    sleep $(( 5 * t ))
  done
  CREDIT[$i]=$(grep -oE '"error":"[a-z_]+"' "$d/out.txt" | head -1 | cut -d'"' -f4); CREDIT[$i]=${CREDIT[$i]:-no answer}
}
if (( CREDIT_ONLY )); then
  # The batch's own commit on main: its subject ends with (#PR), its second parent is the head.
  # (LAND_COMMIT: the sweep's child for one [land] landing of this pull request: that landing, checked as below, and
  # no other)
  if [[ -n ${LAND_COMMIT:-} ]]; then
    lr=1; lf=""
    [[ $LAND_COMMIT =~ ^[0-9a-f]{40}$ ]] && "${G[@]}" merge-base --is-ancestor "$LAND_COMMIT" refs/batch/main 2>/dev/null &&
      { lf=$(land_files_of "$WS" "$LAND_COMMIT" "$PR"); lr=$?; }
    # (r4: its first parent not readable here: nothing credited, settled or marked; the next sweep)
    (( lr != 2 )) || die "${LAND_COMMIT:0:12} (#$PR's [land] landing) cannot be read here: nothing credited, the next sweep" 3
    [[ $lr == 0 && -n $lf ]] && MERGED=$LAND_COMMIT
    [[ -n $MERGED ]] || die "${LAND_COMMIT:0:12} is no [land] commit of #$PR on main" 3
  fi
  [[ -n $MERGED ]] || MERGED=$("${G[@]}" log --first-parent --format='%H %P %s' refs/batch/main |
           awk -v h="$HEAD_SHA" -v pr="(#$PR)" '$3 == h && $4 == "[batch]" && $NF == pr {print $1; exit}')
  # (.github/landing-batch: the sole publisher's [land] commit S naming this pull request on a [batch] row's File: line
  # ("@<author> pr#<PR>": a PR row's "-" line is not this lane's) whose seal sealed THIS head (r6: the bot's [seal] on
  # main's first-parent history with HEAD_SHA as a parent other than its first, followed down its first-parent chain of
  # seals to S: seal_landings_of; before r6 the newest [land] commit naming #PR was taken once the head was anywhere in
  # main's history, so another head's landing could be credited for this one); its files are the ones those lines
  # name. land_files_of checks S itself: one parent, the bot's)
  if [[ -z $MERGED && ${BATCH_ONLY:-0} != 1 ]] && "${G[@]}" merge-base --is-ancestor "$HEAD_SHA" refs/batch/main 2>/dev/null; then
    # (r4: a [land] commit of this pull request whose first parent is not readable here stops the search: nothing
    # credited, never an older landing in its place; r6: so does a seal whose chain cannot be read)
    MERGED=$(seal_landings_of "$WS" refs/batch/main "$HEAD_SHA" | while read -r c; do
               [[ $c == unreadable ]] && { echo unreadable; break; }
               lr=0; lf=$(land_files_of "$WS" "$c" "$PR") || lr=$?
               (( lr == 2 )) && { echo unreadable; break; }
               [[ $lr == 0 && -n $lf ]] && { echo "$c"; break; }; done)
    [[ $MERGED != unreadable ]] || die "#$PR's [land] landing cannot be read here: nothing credited, the next sweep" 3
  fi
  [[ -n $MERGED ]] || die "no batch commit of #$PR on main" 3
  lr=0; lf=$(land_files_of "$WS" "$MERGED" "$PR") || lr=$?
  (( lr != 2 )) || die "${MERGED:0:12} (#$PR's [land] landing) cannot be read here: nothing credited, the next sweep" 3
  (( lr == 0 )) || lf=$("${G[@]}" diff --name-status --no-renames "$MERGED^1" "$MERGED") || die "cannot read the files of ${MERGED:0:12}" 3
  LANDED=()
  while IFS=$'\t' read -r st p; do
    [[ -n $p ]] || continue
    i=$(index_of "$p") || { PATHS+=("$p"); STATUS+=("$st"); KIND+=("${p%%/*}"); VERDICT+=(accepted); REASON+=(""); i=$(( ${#PATHS[@]} - 1 )); N=${#PATHS[@]}; }
    # (r6: the status the landing gave the file, not the pull request's current head's diff: a head that touches the
    # file again after it landed shows it M, while the landing added it)
    VERDICT[$i]=accepted; STATUS[$i]=$st; LANDED+=("$i")
  done <<< "$lf"
fi
flagged() { flagged_on refs/batch/main "$1"; }
# (r7: a landing whose files could not be read here is credited by the sweep, never from this run's plan)
if [[ -n $MERGED ]] && (( ! LANDED_UNKNOWN )); then
  # Held: a proof or reduction whose statement (or reduction) reached main less than HOLD_HOURS before it, in this same
  # batch or any other way (an earlier batch, a single pull request): credited once that statement is HOLD_HOURS old and
  # not flagged; the sweep (--sweep) sends it then. An easy statement and its own proof earn nothing until the statement
  # has stood review, however they were sent.
  hold_unread=0; merged_at=$("${G[@]}" log -1 --format=%ct "$MERGED" 2>/dev/null); now=$(date -u +%s)
  [[ $merged_at =~ ^[0-9]+$ ]] || { merged_at=$now; hold_unread=1; echo "::warning::#$PR: $MERGED could not be read: its credit is left to the sweep" >&2; }
  # statements and reductions added on main in the HOLD_HOURS before this batch (one pass over that history), and by it
  # (this batch's own first, then the history newest first: the first match is the latest addition; both reads checked,
  # a failure credits nothing and writes no marker, the sweep tries again)
  added_at="$BC/added-at.tsv"
  # (r7: a failed read no longer ends the run before its report: nothing is credited now (no marker: the credit sweep
  # sends it), and the report is posted)
  { "${G[@]}" diff --no-renames --name-only --diff-filter=A "$MERGED^1" "$MERGED" | awk -v t="$merged_at" '{ print $0 "\t" t }' > "$added_at"; } ||
    { hold_unread=1; echo "::warning::#$PR: this batch's own statements could not be read: its credit is left to the sweep" >&2; }
  { "${G[@]}" log --no-renames --first-parent --diff-merges=first-parent --diff-filter=A --name-only --format='@%ct' \
      --since="$(date -u -d "@$(( merged_at - HOLD_HOURS * 3600 ))" +%Y-%m-%dT%H:%M:%SZ)" "$MERGED^1" -- statements reductions |
      awk '/^@/ { t = substr($0, 2); next } NF { print $0 "\t" t }' >> "$added_at"; } ||
    { hold_unread=1; echo "::warning::#$PR: the recent statements on main could not be read: its credit is left to the sweep" >&2; }
  for i in "${LANDED[@]}"; do
    if (( hold_unread )); then CREDIT[$i]="pending: main could not be read here (sent by the sweep)"; continue; fi
    p=${PATHS[$i]}; held=0; root=""; due=0
    if [[ $p == proofs/* || $p == reductions/* ]]; then
      root=$(root_of "$(basename "$p" .lean)")
      pre=$(prerequisite_of "$p") || pre=""
      for cand in "$pre" "statements/$root.lean"; do
        [[ -n $cand ]] || continue
        t=$(awk -F'\t' -v p="$cand" '$1 == p { print $2; exit }' "$added_at")
        if [[ $t =~ ^[0-9]+$ ]] && (( t + HOLD_HOURS * 3600 >= merged_at )); then
          held=1; (( t + HOLD_HOURS * 3600 > due )) && due=$(( t + HOLD_HOURS * 3600 ))
        fi
      done
    fi
    if (( held )); then
      if (( now < due )); then CREDIT[$i]="held until $(date -u -d "@$due" +%Y-%m-%dT%H:%MZ)"; continue; fi
      flagged "$root"; fr=$?
      if (( fr == 0 )); then CREDIT[$i]="withheld: statements/$root.lean is flagged"; continue; fi
      if (( fr == 2 )); then CREDIT[$i]="held: the review flags could not be read, tried again later"; continue; fi
    elif (( SWEEP && ${SWEEP_SKIP_NONHELD:-0} )); then
      CREDIT[$i]="credited at merge"; continue
    fi
    if (( DRY_RUN )); then CREDIT[$i]="would be credited (dry run)"; continue; fi
    credit_file "$i" "$MERGED"
  done
  credit_flush
  # Markers for the sweep (refs outside branches and tags: no workflow and no recomputation on GitHub): "paid" once every
  # file's credit went through, "ok" when only held credit is left. Without one the sweep sends the batch's credit again.
  if (( ! DRY_RUN )); then
    paid=1; ok=1; next_due=0
    for i in "${LANDED[@]}"; do
      case ${CREDIT[$i]:-} in
        ok|"credited at merge") ;;
        "held until "*)   # its due time, for the sweep
          paid=0; d=$(date -u -d "${CREDIT[$i]#held until }" +%s 2>/dev/null) || d=$(( now + 7200 ))
          (( next_due == 0 || d < next_due )) && next_due=$d ;;
        held*|withheld*)  # flagged or unreadable flags: looked at again at the next sweep
          paid=0; d=$(( now + 7200 )); (( next_due == 0 || d < next_due )) && next_due=$d ;;
        *) paid=0; ok=0 ;;
      esac
    done
    # "paid", or "ok/<earliest due>" when only held credit is left (the sweep comes back then; a sweep visit that
    # leaves some held writes the next one)
    mark=""; (( paid )) && mark=paid; (( ! paid && ok )) && mark="ok"
    if [[ -n $mark ]]; then
      auth=()
      [[ -n ${GH_TOKEN:-} ]] && auth=(-c "http.https://github.com/.extraheader=AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)")
      # (a [land] landing's markers are its own: <PR>@<S>; a [batch] commit's the pull request's, as before)
      # (r4: status 2, a [land] commit not readable here, is never the PR-wide key; such a run stopped before this. A
      # PR-wide paid/<PR> for a [land] landing (only r2 under "use" wrote one, and it never ran so) is not read for it:
      # that landing would be credited again, the site's credit being idempotent per file and merge)
      lr=0; land_files_of "$WS" "$MERGED" "$PR" > /dev/null || lr=$?
      key=$PR; (( lr == 1 )) || key="$PR@$MERGED"
      ref="refs/tags/batch-credit/$mark/$key"; [[ $mark == ok ]] && ref="$ref/$next_due"
      # the tag points at an empty commit of its own: GitHub refuses the workflow's token a new ref to any commit that
      # carries workflow files (every commit of main does); the sweep reads only the tags' names
      empty=$("${G[@]}" hash-object -t tree -w /dev/null) &&
        mk=$("${G[@]}" -c user.name=batch -c user.email=batch@localhost commit-tree "$empty" -m "credit marker: #$PR $mark ($MERGED)") ||
        mk=""
      if [[ -z $mk ]] || ! out=$(timeout 60 "${G[@]}" "${auth[@]}" push -q origin "$mk:$ref" 2>&1); then
        log "#$PR: could not write its credit marker ($mark): $(printf '%s' "$out" | tail -2 | tr '\n' ' ' | cut -c1-200); the sweep sends its credit again"
      fi
    fi
    # (landed through the publisher: the store's credit of exactly the files credited now is settled (writer_admission.py
    # settle-items: by the commit and the paths; the row is acknowledged once all its files are), or unsettled credits
    # would fill the store's credit_stop and offers would answer full. Held or refused files stay unsettled until a sweep
    # credits them (CREDIT_ONLY runs settle too). Asked only when this run offered this head (its request is in $BC) or,
    # in a credit-only run, when the store says the landing is the publisher's (publisher_landing: a commit without the
    # publisher's Published-by line is a lane's own, nothing asked; one with it, the store's own record, confirmed or
    # staged; a sweep's child reads the answer its parent got for the whole window). Unknown (a line-carrying commit, no
    # secret or the store not readable) or not settled now ("none": the landing staged and not confirmed yet): logged;
    # the batch's paid marker makes every sweep settle it again until the store answers settled)
    pl=1
    if [[ -n ${MERGED:-} ]] && (( CREDIT_ONLY )); then publisher_landing "$MERGED"; pl=$?; fi
    (( pl != 2 )) || log "#$PR: the decision store could not be read: the sweep settles the store's credit of it"
    if [[ -n ${MERGED:-} ]] && { { [[ -s $BC/lane.request.json ]] &&
         jq -e --arg h "$HEAD_SHA" '.parents[0] == $h' "$BC/lane.request.json" > /dev/null 2>&1; } ||
         (( pl == 0 )); }; then
      settled=()
      for i in "${LANDED[@]}"; do
        case ${CREDIT[$i]:-} in ok|"credited at merge") settled+=("${PATHS[$i]}") ;; esac
      done
      if (( ${#settled[@]} )); then
        ans=$(for sp in "${settled[@]}"; do printf '%s %s %s\n' "$MERGED" "$PR" "$sp"; done | lane_cli settle-items batch - 2>/dev/null) || ans=""
        [[ -n $(settle_answers_ok <<< "$ans") ]] ||
          log "#$PR: the store's credit of its files is not settled (not reachable, or the landing not confirmed yet): the sweep settles it"
      fi
    fi
  fi
fi

# Out of memory at every turn: a batch whose faults are all the memory cap, its files checked again alone (CHECK_MEM_ALONE),
# fails the same way in every run (Dec 1-13: #174441, one proof, 90 reports of "out of memory (over 13G)"). The job keeps
# nothing between runs, so the count is in its own reports: each such report carries OOM_MARK for the head checked, and
# the BATCH_OOM_MAX-th (3) for the same head closes the batch. A new push is a new head: sent again, it counts from 0.
# (a file not checked again alone keeps "not checked again alone (...)" before its reason: not counted.)
OOM_ONLY=0; OOM_STOP=0; OOM_MARK="<!-- batch-oom head=$HEAD_SHA -->"
if (( ! CREDIT_ONLY && ! TOO_MANY && ! DRY_RUN && ! SWEEP && ! HEAD_MOVED && ! PUSH_FAILED && ! HEAD_LANDED )) && [[ -z $MERGED ]]; then
  for (( i = 0; i < N; i++ )); do
    case ${VERDICT[$i]:-} in
      accepted) OOM_ONLY=0; break ;;
      fault|defer) [[ ${REASON[$i]} == "checker produced no verdict: out of memory"* ]] || { OOM_ONLY=0; break; }; OOM_ONLY=1 ;;
    esac
  done
fi
if (( OOM_ONLY )); then
  oom_max=${BATCH_OOM_MAX:-3}; [[ $oom_max =~ ^[1-9][0-9]?$ ]] || oom_max=3
  # (only the reports of the account this job comments as, BATCH_BOT_LOGIN: no other account, bot or not, can add to the
  # count; each report once, by its receipt (<!-- batch-report ID -->, below): a report delivered twice after a lost
  # response is one. Unreadable: 0, the batch stays open as before)
  bot=${BATCH_BOT_LOGIN:-github-actions[bot]}
  seen=$(timeout 60 gh api --paginate "repos/$REPO/issues/$PR/comments" 2>/dev/null |
    jq -s --arg m "$OOM_MARK" --arg b "$bot" '[.[][] | select(.user.login == $b and ((.body // "") | contains($m)))
      | ((.body | capture("<!-- batch-report (?<r>[0-9a-f]+) -->").r) // "comment \(.id)")] | unique | length' 2>/dev/null) || seen=0
  [[ $seen =~ ^[0-9]+$ ]] || seen=0
  if (( seen + 1 >= 10#$oom_max )); then
    # Closed here, before the report, so the report says "closed" only once GitHub has closed it at the head that was
    # checked (as TOO_SLOW, the head is read first). A head pushed meanwhile is a new revision: left open, no comment,
    # checked in a later run, counting from 0. A push between that read and the close shows in the close's answer: the
    # pull request is opened again. A close GitHub does not confirm: the usual report, open (this one counts).
    oom_close; oc=$?
    case $oc in
      0) OOM_STOP=1; log "#$PR: out of memory alone in $(( seen + 1 )) checks at $HEAD_SHA: closed and reported" ;;
      1|3) log "#$PR: out of memory alone at ${HEAD_SHA:0:7}, and it changed while it was checked$( (( oc == 3 )) && echo " (closed as it changed: opened again)"): left open, checked again in a later run (no comment)"
         exit 1 ;;
      2) log "#$PR: out of memory alone at ${HEAD_SHA:0:7}, but its head could not be read: left open, checked again in a later run (no comment)"
         exit 1 ;;
      *) log "#$PR: out of memory alone in $(( seen + 1 )) checks at ${HEAD_SHA:0:7}, but GitHub did not confirm the close: reported, left open" ;;
    esac
  fi
fi

# --- report ----------------------------------------------------------------------------------------------------------
pending=0; held_any=0
{
  if (( CREDIT_ONLY )); then
    printf '**Batch #%s, credit sent again** for the %d files merged in %s:\n\n| File | Credit |\n|---|---|\n' "$PR" "${#LANDED[@]}" "$MERGED"
    for i in "${LANDED[@]}"; do printf '| `%s` | %s |\n' "$(md_cell "${PATHS[$i]}")" "$(md_cell "${CREDIT[$i]}")"; done
  elif (( TOO_MANY )); then
    printf '**Batch #%s**: %d files, more than the %d a batch may hold. Nothing was checked; split it into smaller batches.\n' "$PR" "$N" "$BATCH_MAX"
  else
    n_ok=0; for (( i = 0; i < N; i++ )); do [[ ${VERDICT[$i]} == accepted ]] && n_ok=$((n_ok + 1)); done
    if [[ -n $MERGED ]] && (( LANDED_UNKNOWN )); then
      printf '**Batch #%s**: %d files, merged in %s, but which of them landed could not be read here yet. A follow-up comment lists the files merged and the ones to send again.\n\n' "$PR" "$N" "$MERGED"
    elif [[ -n $MERGED ]]; then
      printf '**Batch #%s**: %d files, %d merged in %s, %d not merged.\n\n' "$PR" "$N" "${#LANDED[@]}" "$MERGED" $(( N - ${#LANDED[@]} ))
    elif (( HEAD_LANDED == 2 )); then
      # (r8: on main another way (status 3): said so, never "nothing was merged"; no landing of this batch owes more)
      printf '**Batch #%s**: %d files; this pull request'"'"'s head is on main, merged another way than by this batch, so this run merged none of its files itself.\n\n' "$PR" "$N"
    elif (( HEAD_LANDED )); then
      printf '**Batch #%s**: %d files; this pull request'"'"'s head is on main, but its landing could not be read here yet. A follow-up comment lists the files merged and the ones to send again.\n\n' "$PR" "$N"
    elif (( DRY_RUN )); then
      printf '**Batch #%s (dry run)**: %d files, %d would be merged.\n\n' "$PR" "$N" "$n_ok"
    elif (( HEAD_MOVED )); then
      printf '**Batch #%s**: the pull request changed while it was checked; nothing was merged. A maintainer can run the batch again.\n\n' "$PR"
    elif (( PUSH_FAILED && RESERVE_HELD )); then
      printf '**Batch #%s**: %d files passed, but the site credited one of them at acceptance (a submission received by the site, checked meanwhile) before this batch could land; nothing was merged now. The batch is tried again, without that file.\n\n' "$PR" "$n_ok"
    elif (( PUSH_FAILED && LANE_UNDECIDED )); then
      # (r7: the publisher may still land it: never "nothing was merged"; r8: a later landing names the report it owes)
      printf '**Batch #%s**: %d files passed and were offered to the publisher, which has not decided yet: nothing has landed so far. If they land later, a follow-up comment lists the files merged and the ones to send again; otherwise the batch is tried again.\n\n' "$PR" "$n_ok"
    elif (( PUSH_FAILED )); then
      printf '**Batch #%s**: %d files passed, but GitHub refused the push to main or could not be read; nothing was merged. A maintainer can run the batch again.\n\n' "$PR" "$n_ok"
    elif (( TOO_SLOW )); then
      printf '**Batch #%s**: %d files, none merged: its checks need more time than a run allows, so it is closed. Send the files again in smaller batches, and the slow ones on their own.\n\n' "$PR" "$N"
    elif (( OOM_STOP )); then
      printf '**Batch #%s**: %d files, none merged: checked alone, it ran out of memory in %d checks at this commit, so it is closed. A proof that needs less memory can be pushed here and the pull request reopened.\n\n' "$PR" "$N" "$oom_max"
    else
      printf '**Batch #%s**: %d files, none merged.\n\n' "$PR" "$N"
    fi
    printf '| File | Verdict | Reason |\n|---|---|---|\n'
    for (( i = 0; i < N; i++ )); do
      v=${VERDICT[$i]:-not checked}
      if [[ -n $MERGED ]] && (( ! LANDED_UNKNOWN )) && printf '%s\n' "${LANDED[@]}" | grep -qx "$i"; then
        if [[ ${CREDIT[$i]:-} == ok ]]; then v=merged
        elif [[ ${CREDIT[$i]:-} == held* || ${CREDIT[$i]:-} == withheld* ]]; then v="merged, credit ${CREDIT[$i]}"; held_any=1
        else v="merged, credit pending (${CREDIT[$i]:-not sent})"; pending=1; fi
      fi
      printf '| `%s` | %s | %s |\n' "$(md_cell "${PATHS[$i]}")" "$(md_cell "$v")" "$(md_cell "${REASON[$i]:0:300}")"
    done
    if [[ -n $MERGED ]] && (( ! LANDED_UNKNOWN && ${#LANDED[@]} < N )); then
      printf '\nFiles not merged can be sent again, in a new batch or on their own.\n'
    fi
    if (( held_any )); then
      printf '\nA proof or reduction of a statement that reached main less than %s hours earlier (in this batch or otherwise) is credited once the statement is %s hours old, if it has not been flagged in review meanwhile (sent automatically).\n' "$HOLD_HOURS" "$HOLD_HOURS"
    fi
    if (( pending )); then
      printf '\nPending credit can be sent again by a maintainer: batch-pr with credit_only.\n'
    fi
    (( ! OOM_ONLY )) || printf '\n%s\n' "$OOM_MARK"
  fi
} > "$BC/report.md"
cat "$BC/report.md"
(( DRY_RUN || SWEEP )) && exit 0   # the sweep only logs: it runs every few hours
# In the loop a batch whose head moved is tried again quietly; the third time it is closed (BATCH_MOVED_DIR counts).
CLOSE_MOVED=0
if (( HEAD_MOVED )) && [[ -n ${BATCH_MOVED_DIR:-} ]]; then
  mkdir -p "$BATCH_MOVED_DIR"
  moved=$(( $(cat "$BATCH_MOVED_DIR/$PR" 2>/dev/null || echo 0) + 1 )); echo "$moved" > "$BATCH_MOVED_DIR/$PR"
  if (( moved < 3 )); then log "#$PR changed while it was checked ($moved): tried again later, no comment"; (( ! RESUME )) || : > "$BC/resume.done"; exit 1; fi
  CLOSE_MOVED=1
  printf '\nThis batch changed three times while it waited, so it is closed: please send a new batch and do not push to it while it waits.\n' >> "$BC/report.md"
fi
# close_if_rejected=true (one line in the body, any letter case): close when every file was rejected or has already
# landed, so nothing left in this pull request can merge. A fault, a deferred check, a file not checked, or an
# accepted file that did not land stays open (it may merge on a retry). A batch with nothing merged and no fault is
# closed below either way, flag or not.
FLAG_CLOSE=0
if [[ -r $BC/pr.json ]] && jq -e '(.body // "") | test("(?i)(^|[^A-Za-z0-9_])close_if_rejected[[:space:]]*=[[:space:]]*true([^A-Za-z0-9_]|$)")' "$BC/pr.json" >/dev/null 2>&1; then
  FLAG_CLOSE=1
  if (( TOO_MANY || HEAD_MOVED || PUSH_FAILED || CREDIT_ONLY || N == 0 || HEAD_LANDED || LANDED_UNKNOWN )); then FLAG_CLOSE=0; fi
  for (( i = 0; i < N; i++ )); do
    if (( ${#LANDED[@]} )) && printf '%s\n' "${LANDED[@]}" | grep -qx "$i"; then continue; fi
    [[ ${VERDICT[$i]} == rejected ]] || FLAG_CLOSE=0
  done
  if (( FLAG_CLOSE && ${#LANDED[@]} > 0 )); then
    printf '\nClosed: this pull request set `close_if_rejected=true`, and nothing left in it can merge (every file was merged or rejected). Send a rejected file again in a new pull request if you fix it.\n' >> "$BC/report.md"
  fi
fi
# A timeout or a lost response may follow a successful POST: each part of the report carries a unique receipt, so an
# older identical report cannot stand in for the missing reply (tools/batch_lib.sh post_report). r7: in parts under
# GitHub's limit, a part whose POST failed and that is not found is posted again. r8: a landed report carries its part
# manifest (<!-- batch-landed <head> <landing> <M> part k/n <hash> -->), which confirms the report its landing owes;
# the parts go in order and the first that fails stops it. A report that says less than the landing (LANDED_UNKNOWN,
# HEAD_LANDED) carries none: the sweep posts the whole one from the landing.
landed_head=""; [[ -n $MERGED ]] && (( ! LANDED_UNKNOWN && ! CREDIT_ONLY )) && landed_head=$HEAD_SHA
if ! post_report "$REPO" "$PR" "$BC/report.md" "$BC" "$landed_head" "${landed_head:+$MERGED}" && [[ -n $landed_head ]]; then
  echo "::warning::#$PR: its report was not posted whole: the sweep posts it from its landing" >&2
fi
(( ! RESUME )) || : > "$BC/resume.done"
# Closed only when every file was turned away for a reason of its own: never after a refused push, a moved head, or a
# checker fault, which a maintainer can retry. TOO_SLOW (above) deliberately overrides the fault rule: its faults are
# files the run had no time for, and checking it again would take a shard's run again and again.
if (( CLOSE_MOVED || FLAG_CLOSE )) || [[ -z $MERGED && $CREDIT_ONLY == 0 && $HEAD_MOVED == 0 && $PUSH_FAILED == 0 && $HEAD_LANDED == 0 ]]; then
  # (defer: the checker could not read main, tools/batch_check.sh prepare: as a fault, tried again)
  faults=0; for (( i = 0; i < N; i++ )); do [[ ${VERDICT[$i]} == fault || ${VERDICT[$i]} == defer ]] && faults=1; done
  if (( ! faults || CLOSE_MOVED || TOO_SLOW || FLAG_CLOSE )); then   # (OOM_STOP: closed before its report, oom_close)
    for t in 1 2 3; do timeout 60 gh api -X PATCH "repos/$REPO/pulls/$PR" -f state=closed >/dev/null 2>&1 && break; sleep $(( 10 * t )); done
  fi
fi
[[ $PUSH_FAILED == 0 && $HEAD_MOVED == 0 ]]
