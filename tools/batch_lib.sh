#!/usr/bin/env bash
# Shared by the batch job's two inputs: [batch] pull requests (tools/batch_pr.sh) and submissions received by the site
# (tools/site_batch.sh). Sourced, never run. The functions read the caller's globals at call time: WS (the checkout of
# main), REPO, BC (work dir), G (git -C "$WS"), BATCH_PUSH_GAP/BATCH_PUSH_STAMP (landing gap).

# Every open batch's files, for the filing order between batches: "<path> <number> <author> <opened>" lines in $2, from the
# queue file $1 ("<number> <author> <opened>" lines). Time-boxed (BATCH_MAP_SECONDS, 240): which heads exist comes from
# one ls-remote, only heads not already in this checkout (from earlier passes) are fetched, in chunks, until the budget is
# spent. Batches that cannot land are listed in $2.nohead: no head on GitHub, or a head that shares no history with
# main (an orphan commit: tools/batch_pr.sh never lands it); batches with a head that could not be read in time (not
# fetched, a git timeout or error) in $2.missing; the map covers the others. $2.partial exists when the time budget or a
# failed fetch left heads unfetched (the map is partial this pass, not just one batch unreadable). Returns 1 only when
# nothing could be read; then the batches go ahead without this check (logged), as they do for the batches not covered.
# Each head's file list is kept in $WS/.git/oma-open-map/<sha> once read (a head's own files do not change with main:
# a new push is a new sha), so a later pass, or the site's lane on the same runner, reads only the heads it has not seen;
# reading the heads not yet kept has its own budget (BATCH_MAP_DIFF_SECONDS, 600) after the fetches. BATCH_MAP_KEEP
# (batch-pr.yml: /mnt/oma/open-map) puts that store outside the checkout, where the workflow restores it at the job's
# start and saves it at its end (actions/cache), so a new job starts with the file lists every earlier job read (the
# shared open-batch map) instead of reading ~4,000 heads again: a head whose entry is still right (_open_map_valid:
# whole, and main has not taken any of its commits since) is not fetched at all. The store is a cache only: an entry
# that is missing, damaged or out of date is read again from the head, as before. A head whose files
# cannot be read (a git timeout or error) is "not read" ($2.missing), never a failure of the whole map.
# Order: the batches whose description lists no files ($1.paths, from list_open_batches) are fetched and read first:
# while unread, such a batch holds every later site receipt (tools/site_batch.sh), one that lists its files only those.
# $3 (optional, the site's claim): a file of paths ("<path>" lines) the caller needs: a batch whose description lists
# one of them is read first too, with those that list none (the only batches that can hold the caller's files while
# unread), so a claim's own batches are not left unread behind ~4,000 others when the budget runs out. The others
# follow, in their listed order, as before; without $3, the order is as before.
# 19 Dec (site-0: 144 files claimed at 11:57:36, none sent to hz1 for 45+ minutes, the shared heads unreadable): with $3
# (a site claim) the heads are read under ONE deadline, SITE_HEADS_READ_SECONDS (300; 60 to 3600; 0: off, every step on
# its own budget as before) from the map's start. Each step had its own cap (the listing 2 x 180 s, the fetch by name
# 180 s, main 3 tries, the head fetches 240 s, the shared heads' chunk fetches 180 s each outside any budget) and on slow
# GitHub they added up to tens of minutes before a single file was checked. Now none runs past the deadline (the
# listing at most half the time left, so the fetch by name of the claim's own batches keeps the other half; main tried
# again only before it, when an earlier main is here); past it, the heads not yet read are unread (<map>.missing, the
# map partial): each holds only the receipts it may hold (tools/site_batch.sh: those of the files its description
# lists, every later one when it lists none, or when there is no description to read), never the whole claim. The
# heads of the batches whose description may hold the claim's files (one of $3, or none) are fetched first; the others
# (<out>.later: their description lists files, none of them the claim's) after them, while the deadline lasts.
# A description is not the head: tools/oma.sh's resend pushes more files onto an open batch (an older client leaves
# its description as it was), so a description alone never says a batch holds none of the claim's files (review, 19
# Dec: a later receipt could land ahead of an earlier open batch that holds its file). Such a batch is mapped from its
# kept file list when the entry for its current head is right (_open_map_valid: exact for that head), or from its head,
# fetched or already here, as any other; one updated since the shared heads (_open_heads_take: its shared head stale)
# is always fetched again; out of time, it is unread (<map>.missing) like the others, never skipped. (Round 2) An
# unread batch whose head moved since the shared heads (the REST list's head.sha; pushed within that tag's window) is
# also in <map>.moved: its description may not list what it holds yet, so it holds every later receipt while unread
# (tools/site_batch.sh); one only commented on since (its head unchanged) is not read again. And no head is read (merge-
# base, diff) past the claim's deadline.
# One line logs how many batches may hold the claim's files, the heads fetched, those left unread and the time; a
# ::warning when the deadline left some unread.
build_open_paths() {
  local queue=$1 out=$2 nums=() refs=() n a c mb sha ref chunk=() deadline=${deadline:-0} left rc kept files diff_deadline i t step order
  local -A unread=() moved=()
  local t0_map=$(date +%s)
  [[ -r $queue ]] || { echo "open batches map: the list $queue cannot be read" >&2; return 1; }
  : > "$out" && : > "$out.missing" && : > "$out.nohead" && : > "$out.moved" && rm -f "$out.partial" "$out.expired" "$out.unheard" "$out.exact" "$out.several" ||
    { echo "open batches map: cannot write $out" >&2; return 1; }
  rm -f "$out.main"   # pins belong to this pass only
  while read -r n a c; do [[ $n =~ ^[1-9][0-9]*$ ]] && { nums+=("$n"); refs+=("refs/pull/$n/head"); }; done < "$queue"
  (( ${#nums[@]} )) || return 0
  local rest=0 rcalls=0 rn=0; rm -rf -- "$out.rest" "$out.rest.known"
  # (22 Dec) GitHub refusing a fetch of heads (HTTP 429): none is asked for again, by this map or by those built within
  # BATCH_MAP_THROTTLE_SECONDS (300) of it from the same kept store (<kept>/.throttled, _map_cooldown), by name after the
  # shared heads or a failed listing (_open_heads_take, _open_heads_named) or below. It used to go on with the next 50
  # heads, one refused fetch per 50 heads missing. The heads not fetched stay unread (<map>.missing), and nobody knows
  # what they hold now, whatever their description lists (one may have been pushed again): they are in <map>.moved too,
  # so each holds every later receipt until it is read (tools/site_batch.sh); a later batch waits behind any unread one
  # (open_unread_firsts, below).
  kept=${BATCH_MAP_KEEP:-$WS/.git/oma-open-map}
  local cool refused=0; local -A refd=(); cool=$(_map_cooldown "$kept")
  # (a site claim: its heads deadline, and the batches that cannot hold its files, above)
  local hsecs hdl=0 hlater=/dev/null hrel=${#nums[@]} hfetched=0 hhit=0 lsend lt
  local -A irr=()
  hsecs=$(_sob_n "${SITE_HEADS_READ_SECONDS:-}" 300 0 3600); (( hsecs == 0 || hsecs >= 60 )) || hsecs=60
  if [[ -n ${3:-} ]] && (( hsecs > 0 )); then
    hdl=$(( t0_map + hsecs )); hlater=$out.later; : > "$hlater" || return 1
    if [[ -s $queue.paths ]]; then   # (no description list at all: every batch may hold the claim's files, all fetched)
      awk -F'\t' 'FILENAME == ARGV[1] { if (NF) need[$0] = 1; next } { t[$1] = 1; if ($2 in need) first[$1] = 1 }
        END { for (n in t) if (!(n in first)) print n }' "$3" "$queue.paths" > "$hlater" || return 1
    fi
    while read -r n; do [[ $n =~ ^[1-9][0-9]*$ ]] && irr[$n]=1; done < "$hlater"
    hrel=0; for n in "${nums[@]}"; do [[ -n ${irr[$n]:-} ]] || hrel=$(( hrel + 1 )); done
  fi
  # the heads: ONE listing of refs/pull/*/head, joined here with the queue. `git ls-remote origin <ref>...` sends no
  # ref-prefix (patterns are tail-matched), so every call downloads GitHub's whole advertisement (~276k pull heads,
  # ~20 MB) and matches each ref against every pattern on the client: the old 400-ref chunks cost ~32 full
  # advertisements per map (12.8k batches) and the client CPU that made "~3,000 refs pass 2 minutes". Tried twice; a
  # failure leaves every batch "not read" (missing, the map partial), as a failed chunk did.
  # 17 Dec: that listing, in every job's every pass (6 shards, the site's lanes and claims), was the largest steady git
  # read on GitHub (~600k refs, 20+ MB each). Now one job lists and shares the heads of its list for ~10 minutes
  # (_open_heads_take, BATCH_HEADS_SHARE): the others read them from a tag, and fetch by name only the heads of the
  # batches new or updated since; listed here as before when no young shared heads can be read. (Off unless
  # BATCH_HEADS_SHARE=1. The batches whose heads came from the tag: $2.tagged, checked again before they turn a file
  # away, open_blocker_first.)
  : > "$out.heads" || return 1
  rm -f "$out.tagged" "$out.recheck" "$out.recheck.ls" "$out.heads.all.tagged"   # (this map's: none yet)
  rm -f "$out.recheck.rest."*
  local listed=0 shared=0 t_ls=0
  OPEN_HEADS_REFUSED=0
  if _open_heads_take "$queue" "$out.heads.all" "$hlater" "$hdl" "$cool"; then
    listed=1; shared=1
    mv -f "$out.heads.all.tagged" "$out.tagged" || return 1
    hfetched=$(( hfetched + ${OPEN_HEADS_FETCHED:-0} )); (( ${OPEN_HEADS_HIT:-0} )) && hhit=1
    # (a site claim: the batches it left unread, not fetched in time or unable to hold the claim's files)
    if [[ -s $out.heads.all.unread ]]; then
      while read -r n; do [[ $n =~ ^[1-9][0-9]*$ ]] || continue
        unread[$n]=1; if (( cool > 0 || OPEN_HEADS_REFUSED )); then refd[$n]=1; fi
      done < "$out.heads.all.unread"
      : > "$out.partial"
    fi
    rm -f "$out.heads.all.unread"
    [[ ! -f $out.heads.all.known ]] || mv -f "$out.heads.all.known" "$out.rest.known"
    # (the batches pushed since the shared heads, _open_heads_take: unread, they hold every later receipt, below)
    if [[ -s $out.heads.all.moved ]]; then
      while read -r n; do [[ $n =~ ^[1-9][0-9]*$ ]] && moved[$n]=1; done < "$out.heads.all.moved"
    fi
    rm -f "$out.heads.all.moved"
  else
    rm -f "$out.heads.all.unread" "$out.heads.all.moved" "$out.heads.all.known"
    # (a site claim: the listing at most half the time left before its deadline; the fetch by name keeps the rest)
    lsend=0; (( hdl > 0 )) && lsend=$(( $(date +%s) + (hdl - $(date +%s)) / 2 ))
    # (once more after a failure, git_wait: a refusal, 60 to 90 s later, or not at all when a claim's time is shorter)
    for t in 1 2; do
      t_ls=$(date +%s)
      lt=$(_heads_left "${BATCH_MAP_LS_SECONDS:-180}" "$lsend") || { hhit=1; break; }
      if git_told "$out.ls.err" timeout "$lt" git -C "$WS" ls-remote --refs origin 'refs/pull/*/head' > "$out.heads.all"; then
        listed=1; break
      fi
      rm -f "$out.heads.all"; (( t < 2 )) || break
      lt=$(git_wait 1 "$out.ls.err" "$(_sob_n "${BATCH_MAP_RETRY_SLEEP:-}" 10 0 600)" "$lsend") || { (( lsend == 0 )) || hhit=1; break; }
      sleep "$lt"
    done
    rm -f "$out.ls.err"
  fi
  if (( listed )); then
    # (in the queue's order: the fetches below take the heads in this order while the budget lasts, so the oldest
    # batches stay first; GitHub's listing is in name order, where #99999 comes after #276000. The chunks kept the
    # queue's order between chunks only, each chunk's heads in name order)
    printf '%s\n' "${refs[@]}" > "$out.want" || return 1
    awk -F'\t' 'FILENAME == ARGV[1] { if (!($0 in want)) { want[$0] = 1; ord[++k] = $0 }; next }
      ($2 in want) && !($2 in line) { line[$2] = $0 }
      END { for (i = 1; i <= k; i++) if (ord[i] in line) print line[ord[i]] }' "$out.want" "$out.heads.all" > "$out.heads" ||
      return 1
    rm -f "$out.heads.all" "$out.want"
    # (listed here: shared for the other jobs when no young shared heads were seen; best effort, the map goes on)
    (( shared )) || _open_heads_publish "$out.heads" "$t_ls" "$queue"
  else
    echo "open batches map: the heads of ${#refs[@]} batches could not be listed ($t tries): not read this pass" >&2
    for n in "${nums[@]}"; do unread[$n]=1; done; : > "$out.partial"
    # (19 Dec: GitHub's git slow, the listing timed out in every claim; every batch unread, the oldest one whose
    # description lists no files held every receipt of every claim, "an open batch from another author opened before this
    # file was received (#186771) could not be read yet") the batches that can hold the caller's files while unread are
    # fetched by name instead (_open_heads_named: those that list no files, or one in $3), so only the receipts an unread
    # batch may really hold wait; the others stay unread (the map partial), as before
    # (none asked for by name after a refusal either: all unread)
    if (( ! OPEN_HEADS_REFUSED )) && _open_heads_named "$queue" "$out.heads" "${3:-}" "$hdl" "$cool"; then
      while IFS=$'\t' read -r n k; do
        [[ $n =~ ^[1-9][0-9]*$ ]] || continue
        unset "unread[$n]"   # (read by name: its head in $out.heads; none on GitHub: "nohead" below, as a listing finds it)
        [[ $k == ok ]] && hfetched=$(( hfetched + 1 ))
      done < "$out.heads.named"
    fi
    (( hdl > 0 && $(date +%s) + 5 >= hdl )) && hhit=1
    rm -f "$out.heads.named"
    if (( cool > 0 || OPEN_HEADS_REFUSED )); then for n in "${!unread[@]}"; do refd[$n]=1; done; fi
  fi
  # (kept for a map whose listing fails, below; from the shared heads: as of their time)
  if (( listed )); then
    k=$t_ls; (( shared )) && k=${OPEN_HEADS_NEWEST:-0}
    _bop_rest_keep "$kept" "$k" "$out.heads" "$queue" "${!unread[*]}"
  fi
  if (( OPEN_HEADS_REFUSED )); then
    echo "open batches map: GitHub refused a fetch of heads by name (HTTP 429): no other one this map" >&2
    refused=1; _map_note_refused "$kept"
  fi
  # (22 Dec) the heads that Git would not give, over REST (_bop_rest, below): a listing that failed is made up from the
  # last one kept here, and those refused by name are asked for one by one
  if (( ${#unread[@]} )) && { (( ! listed )) || (( ${#refd[@]} )); } && _bop_rest_on; then
    local rl=- rk=-
    (( listed )) || [[ ! -f $kept/.heads || -L $kept/.heads ]] || rl=$kept/.heads
    [[ ! -s $out.rest.known ]] || rk=$out.rest.known
    if [[ $rl != - || $rk != - ]] || (( ${#refd[@]} )); then
      while read -r n _; do if [[ -n ${unread[$n]:-} ]] && { [[ $rl != - || -n ${refd[$n]:-} ]]; }; then echo "$n"; fi; done < "$queue" > "$out.rest.want"
      _bop_rest heads "$rl" "$rk" < "$out.rest.want" > "$out.rest.heads"; rm -f "$out.rest.want"; rn=0
      while read -r n sha k; do
        [[ $n =~ ^[1-9][0-9]*$ && -n ${unread[$n]:-} ]] || continue
        if [[ $sha =~ ^[0-9a-f]{40}$ ]]; then
          printf '%s\trefs/pull/%s/head\n' "$sha" "$n" >> "$out.heads" || return 1
          # (not read again since that listing: checked again before it turns a file away, as a shared head)
          [[ $k != kept ]] || printf '%s\t%s\n' "$n" "$sha" >> "$out.tagged" || return 1
        elif [[ $k != nohead ]]; then continue; fi
        unset "unread[$n]" "refd[$n]"; rn=$(( rn + 1 ))
      done < "$out.rest.heads"
      rm -f "$out.rest.heads"
      echo "open batches map: $rn heads that Git did not give known over REST, ${#unread[@]} not" >&2
      # (in the queue's order again, as the fetches below take them)
      awk 'FILENAME == ARGV[1] { if ($1 ~ /^[1-9][0-9]*$/ && !($1 in o)) o[$1] = ++i; next }
        { n = $2; sub(/^refs\/pull\//, "", n); sub(/\/head$/, "", n); print o[n] + 0 "\t" $0 }' "$queue" "$out.heads" |
        sort -n -k1,1 | cut -f2- > "$out.heads.t" && mv -f "$out.heads.t" "$out.heads" || return 1
    fi
  fi
  rm -f "$out.rest.known"
  # (the batches whose head this map does not know: a map kept from before, tools/batch_pr.sh keep_last_map, cannot tell
  # either whether it moved)
  { (( ${#unread[@]} == 0 )) || printf '%s\n' "${!unread[@]}"; } > "$out.unheard" || return 1
  # main, tried BATCH_MAP_MAIN_TRIES (3) times with a growing pause (git_wait: from BATCH_MAP_RETRY_SLEEP, 10 s, or after a
  # refusal from 60 s, doubled each time, part of it random: one
  # slow answer from GitHub must not void the whole map), fetched after the heads: a head pushed onto a newer main while
  # they were listed then has its merge-base on the main read here. Negotiated from main as already here
  # (--negotiation-tip: refs/batch/main, HEAD), not from every ref of this clone: it keeps a ref per open batch
  # (refs/batch/open/<n>, ~14,000), each offered to GitHub as a "have" by default (18 Dec, site-0: main not fetched in 3
  # tries, the claims' files handed back twice).
  # Only that ref is written (--refmap=): another claim fetching main in this checkout never makes a try fail on the lock of
  # refs/remotes/origin/main with main already read (22 Dec: the map given up so, twice, the claims' files handed back).
  # Never fetched: the map is read on main as this clone already has it (refs/batch/main: for a site claim, the main it
  # claimed on, START), when there is one, instead of failing (a claim already checked handed back, exit 4). main_old: that
  # commit. Regardless of the REST-main switch, even a head that
  # does not contain that main needs the union of its commits' paths: a merged side branch can hide a restore in an
  # endpoint diff. These conservative lists carry separate provenance and cannot be certified exact. A head that
  # contains main_old (its merge-base is main_old itself) may be on a newer main,
  # whose changes would be taken for the batch's: a file too many (a later batch turned away for nothing), or, where main
  # changed a file that the batch puts back, one missing (a later batch goes first). It is left unread unless a kept list
  # covers the complete commit-path union (_open_map_valid); none of the kept entries is deleted then.
  # No refs/batch/main yet (a [batch] shard whose job started while GitHub refused fetches: 23 Dec, four shards, every pass
  # of three hours unread, so no batch at all): the same, for this map alone, on the main that the job's setup left in this
  # clone (refs/remotes/origin/main, main_setup). refs/batch/main is not made from it, and the map is not shared.
  local mtries msleep msl main_had="" main_old="" main_setup="" main_tip="" newer=0 ntips=()
  local map_ws=$WS map_main=${BATCH_MAIN_REF:-refs/batch/main} map_rest="" map_pin=0 map_guard=0 main_known=""
  mtries=$(_sob_n "${BATCH_MAP_MAIN_TRIES:-}" 3 1 10); msleep=$(_sob_n "${BATCH_MAP_RETRY_SLEEP:-}" 10 0 600)
  main_had=$(GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "${BATCH_MAIN_REF:-refs/batch/main}^{commit}" 2>/dev/null) || main_had=""
  # --refmap= leaves origin/main alone. Retain verified pre-fetch knowledge
  # before the named ref can move backwards.
  local main_before=${main_had:-refs/remotes/origin/main}
  if main_before=$(GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "$main_before^{commit}" 2>/dev/null); then
    main_before=$(_bop_main_known "$main_before") || main_before=""
  else main_before=""; fi
  for t in ${BATCH_MAIN_REF:-refs/batch/main} HEAD; do
    GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "$t^{commit}" > /dev/null 2>&1 && ntips+=("--negotiation-tip=$t")
  done
  local mt mdl=0
  (( hdl > 0 )) && [[ -n $main_had ]] && mdl=$hdl   # (a site claim with a main here: no try past its heads deadline)
  for (( t = 1; ; t++ )); do
    mt=$(_heads_left "${BATCH_MAP_MAIN_SECONDS:-120}" "$mdl") || mt=0
    (( mt > 0 )) && git_told "$out.main.err" timeout "$mt" git -C "$WS" fetch -q --no-tags --refmap= "${ntips[@]}" origin "+refs/heads/main:${BATCH_MAIN_REF:-refs/batch/main}" && break
    # (refused, HTTP 429, with a main here to read on: one more try, not two)
    if (( mtries > 2 )) && [[ -n $main_had ]] && _map_throttled "$out.main.err"; then mtries=2; fi
    # (the pause before the next try, git_wait; none that fits before that deadline: as if it had passed)
    msl=0; (( t >= mtries )) || msl=$(git_wait "$t" "$out.main.err" "$msleep" "$mdl") || { msl=0; mdl=1; }
    # (past that deadline: no try again, the main here used as below)
    if (( t >= mtries )) || { (( mdl > 0 )) && ! _heads_left 5 "$mdl" > /dev/null; }; then
      # Preserve pre-fetch knowledge before a failed fetch can regress the refs
      # used by the REST probe or historical fallback. Fresh OFF writes no metadata.
      [[ -z $main_before ]] || _bop_main_remember "$main_before" || return 1
      # REST gets the first chance at current main, before either historical fallback.
      if _bop_main_rest_on && map_rest=$(_bop_main_rest "$hdl"); then break; fi
      if [[ -z $main_had ]] && ! GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "${BATCH_MAIN_REF:-refs/batch/main}^{commit}" > /dev/null 2>&1; then
        main_setup=$(GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify 'refs/remotes/origin/main^{commit}' 2>/dev/null) || main_setup=""
      fi
      if [[ -n $main_setup ]]; then
        local BATCH_MAIN_REF=refs/remotes/origin/main
        echo "open batches map: main could not be fetched ($mtries tries): read on main as the job's setup left it (${main_setup:0:12}, committed $(git -C "$WS" log -1 --format=%cI "$main_setup" 2>/dev/null))" >&2
        main_old=$main_setup
        break
      fi
      [[ -n $main_had ]] && [[ $(GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "${BATCH_MAIN_REF:-refs/batch/main}^{commit}" 2>/dev/null) == "$main_had" ]] ||
        { echo "open batches map: main could not be fetched ($mtries tries)" >&2; return 1; }
      (( t >= mtries )) || echo "open batches map: main not fetched again: the claim's heads deadline (SITE_HEADS_READ_SECONDS) reached" >&2
      echo "open batches map: main could not be fetched ($mtries tries): read on main as already fetched here (${main_had:0:12}, committed $(git -C "$WS" log -1 --format=%cI "$main_had" 2>/dev/null))" >&2
      main_old=$main_had
      break
    fi
    (( msl == 0 )) || sleep "$msl"
  done
  map_main=${BATCH_MAIN_REF:-refs/batch/main}
  if [[ -n $map_rest ]]; then
    map_ws=$(_bop_main_store) || return 1
    map_main=$map_rest; map_pin=1; map_guard=1
  elif _bop_main_switch "$WS" "$map_main" tree-only; then
    map_main=$(GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse --verify "$map_main^{commit}") || return 1
    map_guard=1
    # Pin historical maps too: their rechecks must never silently switch snapshots.
    map_pin=1
  fi
  # Stale-main correctness is independent of the REST switch. Fresh OFF maps
  # retain main's legacy bytes; stale OFF maps use the same pinned, conservative
  # cache protocol as ON maps. Remember pre-fetch knowledge even while OFF.
  local main_snapshot
  main_snapshot=$(GIT_NO_LAZY_FETCH=1 git -C "$map_ws" rev-parse --verify "$map_main^{commit}") || return 1
  main_known=$(_bop_main_known "$main_snapshot" ${main_before:+"$main_before"}) || main_known=unread
  if [[ $main_known != "$main_snapshot" ]]; then
    # Keep the existing fresh, shallow OFF behavior. It supplies no complete
    # ancestry to remember; a failed fetch still selects the guarded fallback.
    if [[ $main_known != unread ]] || (( map_guard )) ||
       [[ $(git -C "$WS" rev-parse --is-shallow-repository) == false ]]; then
      main_old=$main_snapshot
    fi
  fi
  if [[ -n $main_old ]]; then map_main=$main_snapshot; map_guard=1; map_pin=1; fi
  if (( map_guard )); then
    [[ $main_known == unread ]] || _bop_main_remember "$main_known" || return 1
    [[ -n $main_old ]] || main_tip=$map_main
  fi
  mkdir -p "$kept" || { echo "open batches map: cannot create $kept" >&2; return 1; }
  # (main as GitHub just gave it: the entries that are exact on it are listed in <kept>/.exact, _open_map_valid)
  (( map_guard )) || [[ -n $main_old ]] || main_tip=$(GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "${BATCH_MAIN_REF:-refs/batch/main}^{commit}" 2>/dev/null) || main_tip=""
  # the commit graph makes the checks and each merge-base below quick on this long history (written once, then kept up
  # to date)
  git -C "$WS" config fetch.writeCommitGraph true
  [[ -f $WS/.git/objects/info/commit-graph || -d $WS/.git/objects/info/commit-graphs ]] ||
    timeout 300 git -C "$WS" commit-graph write --reachable --split 2>/dev/null || true
  # the kept entries of the listed heads that are still right (_open_map_valid), and the heads listed when the list is
  # complete (prune_open_map keeps only those)
  local -A good=()
  local checked=""
  while IFS= read -r sha; do
    if [[ $sha =~ ^[0-9a-f]{40}$ ]]; then good[$sha]=1; elif [[ $sha == ok ]]; then checked=1; fi
  done < <(WS=$map_ws BATCH_MAIN_REF=$map_main _open_map_valid "$kept" "$out.heads")
  if [[ -n $checked && -n $main_old ]]; then :   # (not used here is not wrong: it may only be of a newer main)
  elif [[ -n $checked ]]; then   # (an entry of a listed head that is not right goes now: read again below, written anew)
    while IFS= read -r sha; do
      if [[ -z ${good[$sha]:-} && -e $kept/$sha ]]; then rm -f -- "$kept/$sha"; fi
    done < <(awk '$1 ~ /^[0-9a-f]{40}$/ { print $1 }' "$out.heads" | sort -u)
  else good=(); echo "open batches map: the kept file lists could not be checked: none used this pass" >&2; fi
  (( ${#unread[@]} )) || { awk '$1 ~ /^[0-9a-f]{40}$/ { print $1 }' "$out.heads" | sort -u > "$kept/.live.tmp" && mv -f "$kept/.live.tmp" "$kept/.live"; } 2>/dev/null || true
  deadline=$(( $(date +%s) + ${BATCH_MAP_SECONDS:-240} ))
  (( hdl > 0 && deadline > hdl )) && deadline=$hdl   # (a site claim: no head fetched past its deadline)
  order=$queue
  if [[ -s $queue.paths ]]; then   # the batches that list no files (or a file in $3) first, each group in its listed order
    # (the batches read later: those that list files, none of them one the caller needs)
    awk -F'\t' 'FILENAME == ARGV[1] { if (NF) need[$0] = 1; next } { t[$1] = 1; if ($2 in need) first[$1] = 1 }
      END { for (n in t) if (!(n in first)) print n }' "${3:-/dev/null}" "$queue.paths" > "$out.later" || return 1
    awk -F'\t' 'FILENAME == ARGV[1] { t[$1] = 1; next }
      { n = $2; sub(/^refs\/pull\//, "", n); sub(/\/head$/, "", n); print ((n in t) ? 1 : 0) "\t" FNR "\t" $0 }' \
      "$out.later" "$out.heads" | sort -t$'\t' -k1,1n -k2,2n | cut -f3- > "$out.heads.t" && mv -f "$out.heads.t" "$out.heads" || return 1
    awk 'FILENAME == ARGV[1] { split($0, f, "\t"); t[f[1]] = 1; next } { print (($1 in t) ? 1 : 0) "\t" FNR "\t" $0 }' \
      "$out.later" "$queue" | sort -t$'\t' -k1,1n -k2,2n | cut -f3- > "$out.order" || return 1
    order=$out.order
  fi
  # Local checks only from here: in this partial clone a missing object is otherwise fetched on demand, one at a time.
  local -x GIT_NO_LAZY_FETCH=1 GIT_NO_REPLACE_OBJECTS=1
  # fetch what this checkout does not have yet, 50 heads at a time, while the budget lasts (a head whose files are kept
  # needs no fetch: its entry is read below)
  # which heads this checkout already has: one git cat-file for all of them (was one git per head: ~4,000-8,000 runs
  # a pass), and their refs in one update-ref. A head whose check fails is fetched below, as before.
  local -A here=() head_of=()
  local t_start=$(date +%s) t_fetch t_read
  while read -r sha ref; do [[ $sha =~ ^[0-9a-f]{40}$ ]] && { n=${ref#refs/pull/}; n=${n%/head}; head_of[$n]=$sha; }; done < "$out.heads"
  awk '$1 ~ /^[0-9a-f]{40}$/ { print $1 }' "$out.heads" | sort -u |
    GIT_NO_LAZY_FETCH=1 timeout 120 git -C "$WS" cat-file --batch-check='%(objectname) %(objecttype)' 2>/dev/null > "$out.here" || : > "$out.here"
  while read -r sha t; do [[ $t == commit ]] && here[$sha]=1; done < "$out.here"
  rm -f "$out.here"
  while read -r sha ref; do
    n=${ref#refs/pull/}; n=${n%/head}
    [[ -n ${good[$sha]:-} ]] && continue
    [[ -n ${here[$sha]:-} ]] && printf 'update refs/batch/open/%s %s\n' "$n" "$sha"
  done < "$out.heads" | git -C "$WS" update-ref --stdin 2>/dev/null || true
  # (22 Dec, round 2) a chunk that fails, not refused: its heads again in halves, down to the one that fails alone, so one
  # ref that never comes no longer leaves 49 others unread, nor the whole map partial for its sake. That one is unread
  # (bad) and asked for over REST below, also when the fetch says there is no such ref: the listing just gave its head, so
  # these are two different answers, not a batch without a head (which holds nothing, for every later claim). At most BATCH_MAP_SPLIT_MAX (40) failed
  # fetches a map (one bad ref in 50: 7): past it, as out of time
  local -A bad=()
  local fails=0 broke=0 split
  split=$(_sob_n "${BATCH_MAP_SPLIT_MAX:-}" 40 1 1000)
  _bop_chunk() {  # fetch the chunk (and empty it); 1 when out of time or refused (not fetched, no other: the map partial)
    local x=("${chunk[@]}"); chunk=()
    (( ${#x[@]} )) || return 0
    _bop_get "${x[@]}"
  }
  _bop_get() {  # these refs, in halves when the fetch fails; 1 as _bop_chunk
    left=$(( deadline - $(date +%s) ))
    if (( left <= 10 || fails >= split )); then : > "$out.partial"; if (( hdl > 0 && left <= 10 )); then hhit=1; fi; return 1; fi
    # (read again before each chunk: another map built from the same store may have been refused meanwhile)
    cool=$(_map_cooldown "$kept")
    if (( refused || cool > 0 )); then
      (( refused )) || echo "open batches map: GitHub refused a fetch of heads (HTTP 429) a short time ago: none fetched for ${cool} s more, those not here left unread" >&2
      refused=1; : > "$out.partial"; return 1
    fi
    if git_told "$out.fetch.err" timeout "$left" git -C "$WS" fetch -q --no-tags origin "$@" 2> /dev/null; then
      hfetched=$(( hfetched + $# )); return 0   # (a pause that another map set stays: it ends by its own time)
    fi
    fails=$(( fails + 1 ))
    if _map_throttled "$out.fetch.err"; then
      echo "open batches map: GitHub refused a fetch of heads (HTTP 429): no other one this map, those not here left unread" >&2
      refused=1; _map_note_refused "$kept"; : > "$out.partial"; return 1
    fi
    if (( deadline - $(date +%s) <= 10 )); then : > "$out.partial"; if (( hdl > 0 )); then hhit=1; fi; return 1; fi   # (cut by the time, not by a ref)
    # (GitHub's own failure, a 5xx or a cut answer, not a ref's: a pause first, longer after each one, and not past the
    # budget: then as out of time. The halves were asked for at once, up to 40 requests to a server that was failing)
    if _git_broke "$out.fetch.err"; then
      broke=$(( broke + 1 ))
      left=$(git_wait "$broke" "$out.fetch.err" "$msleep" "$(( deadline - 10 ))") || { : > "$out.partial"; if (( hdl > 0 )); then hhit=1; fi; return 1; }
      (( left == 0 )) || sleep "$left"
    fi
    if (( $# > 1 )); then
      local h=$(( $# / 2 ))
      _bop_get "${@:1:h}" && _bop_get "${@:h+1}"; return
    fi
    local b=${1#+refs/pull/}; b=${b%%/*}
    bad[$b]=1; echo "open batches map: the head of #$b could not be fetched alone either: $(tail -1 "$out.fetch.err" | cut -c1-160)" >&2
    return 0
  }
  if [[ -n $map_rest ]]; then
    # REST main may have commit-only objects (including leftovers from older
    # blocker readers). Only ancestors of main need no head trees: mb == sha.
    while read -r sha t; do
      [[ $t == commit && -z ${here[$sha]:-} ]] || continue
      lt=$(_heads_left 60 "$deadline") || break
      if GIT_NO_LAZY_FETCH=1 timeout "$lt" git -C "$map_ws" merge-base --is-ancestor "$sha" "$map_main" 2>/dev/null; then
        here[$sha]=1
      fi
    done < <(
      awk '$1 ~ /^[0-9a-f]{40}$/ { print $1 }' "$out.heads" | sort -u |
        GIT_NO_LAZY_FETCH=1 git -C "$map_ws" cat-file --batch-check='%(objectname) %(objecttype)' 2>/dev/null)
  fi
  local -A discarded=()
  if (( map_guard )) && [[ -n $main_old && -f $kept/.rest-discarded && ! -L $kept/.rest-discarded ]]; then
    while read -r sha k; do [[ $k == "$map_main" && $sha =~ ^[0-9a-f]{40}$ ]] && discarded[$sha]=1; done < "$kept/.rest-discarded"
  fi
  local clate=0 late
  while read -r sha ref; do
    n=${ref#refs/pull/}; n=${n%/head}
    [[ -n ${good[$sha]:-} || -n ${here[$sha]:-} || -n ${discarded[$sha]:-} ]] && continue
    # (a site claim: a batch whose description lists none of its files is fetched too, after the others (the order
    # above), never in one fetch with them (round 2): a description can be stale, only a head or its kept file list says
    # what the batch holds)
    late=0; [[ -n ${irr[$n]:-} ]] && late=1
    if (( ${#chunk[@]} && late != clate )); then _bop_chunk || break; fi
    clate=$late
    # GIT_NO_LAZY_FETCH: $WS is a partial clone, where a missing object makes git fetch it from origin one by one, with
    # no time limit (37 silent minutes on 1 Dec, ~950 heads); a head not here is fetched below, in chunks, under the budget
    chunk+=("+$ref:refs/batch/open/$n")
    if (( ${#chunk[@]} >= 50 )); then _bop_chunk || break; fi
  done < "$out.heads"
  _bop_chunk || true
  rm -f "$out.fetch.err" "$out.main.err"
  # (every fetch of heads failed: GitHub's failure, not those refs'; the map is partial, as after a refusal)
  if (( ${#bad[@]} && ! hfetched )); then : > "$out.partial"; fi
  # (22 Dec) refused: the files of the heads not here, over REST, the oldest batch first (_bop_rest, below); not refused:
  # of those that no fetch gives
  if (( refused || ${#bad[@]} )) && _bop_rest_on; then
    awk 'FILENAME == ARGV[1] { n = $2; sub(/^refs\/pull\//, "", n); sub(/\/head$/, "", n); h[n] = $1; next }
      ($1 in h) && !s[$1]++ { print $1, h[$1] }' "$out.heads" "$queue" |
      while read -r n sha; do if [[ -z ${good[$sha]:-} && -z ${here[$sha]:-} && -z ${discarded[$sha]:-} ]] && { (( refused )) || [[ -n ${bad[$n]:-} ]]; }; then echo "$n $sha"; fi; done > "$out.rest.want"
    if [[ -s $out.rest.want ]] && mkdir -p "$out.rest/objects/pack" "$out.rest/objects/info" "$out.rest/files"; then
      _bop_rest files "$map_ws" "$(GIT_NO_LAZY_FETCH=1 git -C "$map_ws" rev-parse -q --verify "$map_main^{commit}")" \
        "$(cd "$out.rest" && pwd -P)/objects" "$out.rest/files" < "$out.rest.want"
      echo "open batches map: $( (( refused )) && echo "GitHub refuses fetches of heads" || echo "heads that no fetch gives"): the files of $rn of $(wc -l < "$out.rest.want") read over REST, oldest first ($rcalls calls this map)" >&2
    fi
    rm -f "$out.rest.want"
  fi
  local used=0 fresh=0 line np k
  t_fetch=$(date +%s)
  diff_deadline=$(( $(date +%s) + ${BATCH_MAP_DIFF_SECONDS:-600} ))
  # (a site claim: no head read past its heads deadline either (round 2), each git below within the time left)
  (( hdl > 0 && diff_deadline > hdl )) && diff_deadline=$hdl
  local gt diff_alt alt0=${GIT_ALTERNATE_OBJECT_DIRECTORIES:-}
  # (round 2: every batch left unread after a refusal is taken as holding any file, whatever left it so, the time spent
  # too: only some of them were, and one whose files nobody had read could be passed)
  _bop_unread() { echo "$1" >> "$out.missing"; if (( refused )); then refd[$1]=1; fi; }
  while read -r n a c; do
    [[ $n =~ ^[1-9][0-9]*$ ]] || continue
    if [[ -n ${unread[$n]:-} ]]; then _bop_unread "$n"; continue; fi   # its head could not be listed
    sha=${head_of[$n]:-}   # (looked up in memory: was one awk over every head per batch)
    if [[ -z $sha ]]; then echo "$n" >> "$out.nohead"; continue; fi   # no head on GitHub: it cannot land
    if [[ -n ${good[$sha]:-} ]]; then   # read before (this job or an earlier one) and still right: its files, as then
      # (read here, no process per batch: _open_map_valid found the entry whole, its paths lines 3 to the end line)
      # (its P path lines exactly, the count in its header, which _open_map_valid checked: a file named "oma-open-map end"
      # is a path like any other; a write that fails fails the map)
      { read -r _ _ _ _ np _ && read -r _ && [[ $np =~ ^[0-9]{1,9}$ ]] || return 1
        np=$(( 10#$np ))   # (decimal, as _open_map_valid's awk reads it: "010" is 10, not octal 8)
        for (( k = 0; k < np; k++ )); do
          IFS= read -r line || return 1
          printf '%s\t%s\t%s\t%s\n' "$line" "$n" "$a" "${c:-}" || return 1
        done; } < "$kept/$sha" >> "$out" || return 1
      used=$(( used + 1 )); continue
    fi
    if [[ -n ${discarded[$sha]:-} && -z ${here[$sha]:-} ]]; then
      moved[$n]=1; : > "$out.partial"; _bop_unread "$n"; continue
    fi
    if (( $(date +%s) > diff_deadline )); then   # out of time: not covered (a site claim: past its heads deadline, the
      # claim's own batches read first; unread (<map>.missing), never taken as holding none of its files)
      _bop_unread "$n"; : > "$out.partial"; (( hdl > 0 )) && hhit=1; continue
    fi
    gt=60; if (( hdl > 0 )); then gt=$(_heads_left 60 "$hdl") || { _bop_unread "$n"; : > "$out.partial"; hhit=1; continue; }; fi
    # (read over REST: its commits in the map's own store, seen by the git commands of this one batch only)
    local -x GIT_ALTERNATE_OBJECT_DIRECTORIES=$alt0
    if [[ -f $out.rest/files/$sha ]]; then GIT_ALTERNATE_OBJECT_DIRECTORIES=$(cd "$out.rest" && pwd -P)/objects${alt0:+:$alt0}; fi
    if ! GIT_NO_LAZY_FETCH=1 git -C "$map_ws" cat-file -e "$sha^{commit}" 2>/dev/null; then
      _bop_unread "$n"; continue
    fi
    # (merge-base exits 1 when the head shares no history with main: such a batch can never land, so it holds nothing;
    # a timeout or another error is "not read")
    mb=$(GIT_NO_LAZY_FETCH=1 timeout "$gt" git -C "$map_ws" merge-base "$map_main" "$sha"); rc=$?
    # (exit 1 means unrelated histories only in a full clone: in a shallow one the shared history may simply be cut
    # off, so it is "not read", never "cannot land")
    if (( rc == 1 )) && [[ $(git -C "$WS" rev-parse --is-shallow-repository 2>/dev/null) == false ]]; then echo "$n" >> "$out.nohead"; continue; fi
    if (( rc != 0 )); then _bop_unread "$n"; continue; fi
    if [[ -n $main_old && $mb == "$main_old" ]]; then
      if (( map_guard )) && [[ -f $out.rest/files/$sha ]]; then discarded[$sha]=1; fi
      newer=$(( newer + 1 )); moved[$n]=1; : > "$out.partial"; _bop_unread "$n"; continue; fi   # (main_old, above; it holds any file, however old: what its description lists may not be all, and only a fetch of main tells)
    # (a diff that fails or times out: this batch is not read, as above; the rest of the map stands)
    if (( hdl > 0 )); then gt=$(_heads_left 60 "$hdl") || { _bop_unread "$n"; : > "$out.partial"; hhit=1; continue; }; fi
    local entry_kind=exact one_commit=0
    diff_alt=$GIT_ALTERNATE_OBJECT_DIRECTORIES
    [[ -z $map_rest ]] || diff_alt=$map_ws/objects${diff_alt:+:$diff_alt}
    if [[ -n $main_old ]]; then
      if [[ $(git -C "$map_ws" rev-parse --is-shallow-repository) == false &&
            $(GIT_NO_REPLACE_OBJECTS=1 GIT_NO_LAZY_FETCH=1 timeout "$gt" git -C "$map_ws" rev-list --count "$mb..$sha" 2>/dev/null) == 1 ]]; then one_commit=1; fi
      # Counting history can use the claim's remaining time; no path read after it.
      if (( hdl > 0 )); then gt=$(_heads_left 60 "$hdl") || { _bop_unread "$n"; : > "$out.partial"; hhit=1; continue; }; fi
    fi
    if [[ -n $main_old ]] && (( ! one_commit )); then
      # (one commit on its merge-base: read below as on a fetched main, _bop_map_valid; over REST too)
      # An endpoint diff can hide a restore across a merged side branch. The
      # union includes each commit's paths, with per-parent merge diffs. It may
      # over-list a side branch's q, so it must never become an exact certificate.
      entry_kind=union
      files=$(GIT_ALTERNATE_OBJECT_DIRECTORIES=$diff_alt _bop_union_paths "$WS" "$mb" "$sha" "$(( $(date +%s) + gt ))") || {
        if [[ -f $out.rest/files/$sha ]]; then discarded[$sha]=1; moved[$n]=1; : > "$out.partial"; fi
        _bop_unread "$n"; continue
      }
      files=$(printf '%s\n' "$files" | sed '/^$/d' | LC_ALL=C sort -u)
    elif [[ -f $out.rest/files/$sha ]]; then
      files=$(awk -v mb="$mb" 'NR == 1 { if ($0 != mb) { bad = 1; exit }; next } { print } END { exit bad }' "$out.rest/files/$sha") || { _bop_unread "$n"; continue; }
    elif (( map_guard )) && [[ $mb == "$sha" ]]; then files=""
    else files=$(GIT_ALTERNATE_OBJECT_DIRECTORIES=$diff_alt GIT_NO_LAZY_FETCH=1 timeout "$gt" git -C "$WS" diff --name-only --no-renames "$mb" "$sha")
    fi || { _bop_unread "$n"; continue; }
    WS=$map_ws _open_map_entry "$kept" "$sha" "$mb" "$files" && {
      fresh=$(( fresh + 1 ))
      if [[ -n $main_tip && $mb != "$main_tip" ]]; then
        if (( map_guard )); then echo "$sha $mb $map_main" >> "$out.exact"
        else echo "$sha $mb" >> "$out.exact"; fi
      fi
      if [[ -n $main_tip && $mb != "$sha" && $(sed -n 2p "$kept/$sha") != "roots $sha" ]]; then echo "$sha $mb" >> "$out.several"; fi
    }
    [[ -z $files ]] || awk -v n="$n" -v a="$a" -v c="${c:-}" 'NF { print $0 "\t" n "\t" a "\t" c }' <<< "$files" >> "$out" || return 1
  done < "$order"
  if [[ -n $alt0 ]]; then export GIT_ALTERNATE_OBJECT_DIRECTORIES=$alt0; else unset GIT_ALTERNATE_OBJECT_DIRECTORIES; fi
  rm -rf -- "$out.rest"
  # (whole or not written: another pass or claim may read it meanwhile. The lines of the heads that this pass did not have,
  # its listing refused or cut, stay as they were while their entries are kept)
  if [[ -n $main_tip ]]; then
    [[ -z $checked ]] || : >> "$out.exact"   # (no entry to check: none begun)
    if (( ! map_guard )) && [[ -n $checked && -f $kept/.exact && ! -L $kept/.exact ]]; then
      while read -r sha mb; do [[ $sha =~ ^[0-9a-f]{40}$ && -f $kept/$sha ]] && printf '%s %s\n' "$sha" "$mb"; done \
        < <(awk 'FILENAME == ARGV[1] { h[$1] = 1; next } NF == 2 && !($1 in h)' "$out.heads" "$kept/.exact") >> "$out.exact" || true
    fi
    { [[ -n $checked && -f $out.exact ]] && mv -f "$out.exact" "$kept/.exact.$BASHPID" && mv -f "$kept/.exact.$BASHPID" "$kept/.exact"; } 2>/dev/null ||
      rm -f "$out.exact" "$kept/.exact.$BASHPID" "$kept/.exact"
  fi
  if [[ -n $main_tip && -n $checked && -s $out.several && -z ${3:-} ]]; then
    _bop_whole_keep "$kept" "$out" "$( [[ -z $map_rest ]] || printf '%s/objects%s' "$map_ws" "${alt0:+:}")$alt0" || true
  fi
  rm -f "$out.several"
  if (( map_guard )); then
    # Cache verified-but-unusable REST outcomes by head and main; a new main
    # retries them. A local Git head is still read normally if it arrives later.
    { for sha in "${!discarded[@]}"; do printf '%s %s\n' "$sha" "$map_main"; done; } > "$kept/.rest-discarded.$BASHPID" &&
      mv -f "$kept/.rest-discarded.$BASHPID" "$kept/.rest-discarded"
  fi
  (( newer == 0 )) || echo "open batches map: $newer batches opened on the main read here or a newer one: left unread until main is fetched" >&2
  t_read=$(date +%s)
  [[ -s $out.missing ]] || rm -f "$out.partial"   # (every batch read after all: nothing to wait for)
  _map_unread_since "$kept" "$out"
  echo "open batches map: $used heads from the kept file lists, $fresh read now (heads listed and checked $(( t_start - t0_map ))s, fetched $(( t_fetch - t_start ))s, read $(( t_read - t_fetch ))s)" >&2
  [[ -s $out.missing ]] && echo "open batches with a head not in the map this pass (not fetched in time): $(wc -l < "$out.missing")" >&2
  # (round 2) the unread batches pushed since the shared heads (_open_heads_take: their head moved within the tag's
  # window): their description may not list what they hold yet, so each holds every later receipt while unread
  # (tools/site_batch.sh <map>.moved); the others unread hold the files their description lists, as before
  if (( ${#moved[@]} )) && [[ -s $out.missing ]]; then
    while read -r n; do if [[ -n ${moved[$n]:-} ]]; then echo "$n"; fi; done < "$out.missing" | sort -un > "$out.moved" || return 1
    [[ -s $out.moved ]] && echo "open batches map: $(wc -l < "$out.moved") unread batches pushed since the shared heads (each holds every later receipt): #$(paste -sd' ' "$out.moved" | sed 's/ / #/g')" >&2
  fi
  # (22 Dec) and those not asked for because GitHub refuses, shared heads or not
  if (( ${#refd[@]} )) && [[ -s $out.missing ]]; then
    { cat "$out.moved"; while read -r n; do if [[ -n ${refd[$n]:-} ]]; then echo "$n"; fi; done < "$out.missing"; } | sort -un > "$out.moved.t" &&
      mv -f "$out.moved.t" "$out.moved" || return 1
    echo "open batches map: ${#refd[@]} batches left unread because GitHub refuses (HTTP 429): each holds every later receipt until it is read" >&2
  fi
  [[ -s $out.nohead ]] && echo "open batches with no head on GitHub, or a head sharing no history with main (cannot land, not mapped): $(wc -l < "$out.nohead")" >&2
  if (( hdl > 0 )); then   # (a site claim: one line for its heads read, and a warning when the deadline left some unread)
    local hun hoth
    read -r hun hoth < <(awk 'FILENAME == ARGV[1] { x[$1] = 1; next } $1 ~ /^[1-9][0-9]*$/ && !s[$1]++ { if ($1 in x) o++; else u++ }
      END { print u + 0, o + 0 }' "$hlater" "$out.missing")
    echo "open batches map: heads read for this claim in $(( t_read - t0_map )) s (SITE_HEADS_READ_SECONDS $hsecs s$( (( hhit )) && echo ", reached")): $hrel of ${#nums[@]} batches may hold its files, $hfetched heads fetched, $hun of them left unread (each holds only the files it may hold); $hoth others left unread (their description lists none of its files)" >&2
    (( hhit )) &&
      echo "::warning title=open heads deadline::the open batches' heads not all read within SITE_HEADS_READ_SECONDS ($hsecs s): $hun batches that may hold this claim's files left unread, the files they may hold wait; $hoth more whose description lists none of them (tools/batch_lib.sh build_open_paths)" >&2
  fi
  # (kept for the site's next claims, tools/site_batch.sh dead_batches: only from a whole listing of the heads, so "no
  # head" is GitHub's answer, not a listing that failed)
  if (( listed )); then
    { printf 'oma-nohead 1 %s\n' "$(date +%s)" && sort -un "$out.nohead"; } > "$kept/.nohead.tmp" 2>/dev/null &&
      mv -f "$kept/.nohead.tmp" "$kept/.nohead" 2>/dev/null || rm -f "$kept/.nohead.tmp" 2>/dev/null
    [[ -n $main_old ]] || _open_map_publish "$out" "$queue" "$t0_map"
  fi
  unset GIT_NO_LAZY_FETCH
  (( ! map_pin )) || printf '%s\n' "$map_main" > "$out.main" || return 1
  return 0
}

# A store is usable only after its alternate was atomically installed and marked.
_bop_main_store() {
  local gd objects store
  gd=$(_bop_git 0 -C "$WS" rev-parse --absolute-git-dir) || return 1
  objects=$(_bop_git 0 -C "$WS" rev-parse --path-format=absolute --git-path objects) || return 1
  store=$gd/oma-map-rest-main/read.git
  [[ -f $store/oma-ready && -f $store/objects/info/alternates ]] &&
    cmp -s "$store/oma-ready" "$store/objects/info/alternates" &&
    [[ $(cat "$store/oma-ready") == "$objects" ]] || return 1
  printf '%s\n' "$store"
}

_bop_blocker_store() {
  local main store
  main=$(_bop_main_store) || return 1
  store=${main%/read.git}/blocker.git
  [[ -f $store/oma-ready && -f $store/objects/info/alternates ]] &&
    cmp -s "$store/oma-ready" "$store/objects/info/alternates" &&
    [[ $(cat "$store/oma-ready") == "$main/objects" ]] || return 1
  printf '%s\n' "$store"
}

# Blocker checks share one earliest caller deadline, including cache hits and
# the main/control helpers they call. Reserve timeout's five-second kill grace.
_bop_blocker_left() {
  local cap=$1 bound left
  bound=$(_bop_rest_bound "${_bop_validation_until:-0}") || return 1
  if (( bound > 0 )); then
    left=$(( bound - $(date +%s) - 5 ))
    (( left > 0 )) || return 1
    (( cap <= left )) || cap=$left
  fi
  printf '%s\n' "$cap"
}
_bop_blocker_run() {
  local secs rc=0
  secs=$(_bop_blocker_left "$1") || return 124
  shift
  timeout -k 5 "$secs" "$@" || rc=$?
  _bop_blocker_left 60 > /dev/null || return 124
  return "$rc"
}
_bop_git() {  # cap 0 preserves an unbounded local call outside blocker validation
  local cap=$1; shift
  if [[ -n ${_bop_validation_until+x} ]]; then
    (( cap > 0 )) || cap=60
    _bop_blocker_run "$cap" git "$@"
  elif (( cap > 0 )); then timeout "$cap" git "$@"
  else git "$@"; fi
}

# All candidates must have complete local ancestry; divergence or missing history
# is unread. Callers supply an object view containing every candidate, read-only.
_bop_newest_main() {
  local directory=$1 newest="" candidate rc; shift
  (( $# )) || return 1
  [[ $(GIT_NO_LAZY_FETCH=1 _bop_git 0 -C "$directory" rev-parse --is-shallow-repository 2>/dev/null) == false ]] || return 1
  GIT_NO_LAZY_FETCH=1 _bop_git 60 -C "$directory" --shallow-file "" rev-list --count "$@" > /dev/null 2>&1 || return 1
  for candidate in "$@"; do
    [[ $candidate =~ ^[0-9a-f]{40}$ ]] || return 1
    if [[ -z $newest ]]; then newest=$candidate; continue; fi
    [[ $candidate != "$newest" ]] || continue
    if GIT_NO_LAZY_FETCH=1 _bop_git 60 -C "$directory" merge-base --is-ancestor "$newest" "$candidate" 2>/dev/null; then newest=$candidate
    else rc=$?; (( rc == 1 )) || return 1; fi
  done
  for candidate in "$@"; do
    [[ $candidate != "$newest" ]] || continue
    GIT_NO_LAZY_FETCH=1 _bop_git 60 -C "$directory" merge-base --is-ancestor "$candidate" "$newest" 2>/dev/null || return 1
  done
  printf '%s\n' "$newest"
}

_bop_main_switch() {  # local controls only; tree-only checks the exact switch entry without reading its blob
  local directory=$1 sha=$2 rows switch
  rows=$(GIT_NO_LAZY_FETCH=1 _bop_git 0 -C "$directory" ls-tree "$sha" -- .github/lanes-rest-off .github/batch-map-rest-main 2>/dev/null) || return 1
  [[ $rows != *$'\t.github/lanes-rest-off'* ]] || return 1
  switch=$(printf '%s\n' "$rows" | awk '$4 == ".github/batch-map-rest-main" { print $1, $2, $3 }')
  # The exact on\n blob id; when reading bytes, an absent blob is OFF, never a lazy fetch.
  [[ $switch == "100644 blob b3d86404ab540b6e27a80c1e6db0d9c0113e2ddd" || $switch == "100755 blob b3d86404ab540b6e27a80c1e6db0d9c0113e2ddd" ]] || return 1
  [[ ${3:-} == tree-only ]] || cmp -s <(printf 'on\n') <(GIT_NO_LAZY_FETCH=1 _bop_git 0 -C "$directory" cat-file blob "${switch##* }" 2>/dev/null)
}

_bop_main_job_dir() {
  [[ -n ${ROOT:-} ]] || return 1
  local gd
  gd=$(_bop_git 0 -C "$ROOT" rev-parse --absolute-git-dir) || return 1
  printf '%s/oma-map-rest-main/%s-%s-%s-%s\n' "$gd" "${GITHUB_RUN_ID:-local}" "${GITHUB_RUN_ATTEMPT:-0}" "${GITHUB_JOB:-job}" "${SHARD:-default}"
}

# Accepted freshness rule: ROOT is the job's checkout of main at job start, with
# HEAD == origin/main and an exact ON entry in its committed tree. Never require
# ROOT's ancestry: checkout uses fetch-depth 1. Newer locally observed OFF wins.
# Accepted design decision: local ref equality does not prove remote freshness;
# stale ON snapshots in ROOT and WS may activate the probe after remote main is OFF.
# That stale activation or a mid-job OFF can cost one tip/control probe (ref, tip
# commit, root and .github trees; no parent-history calls); its OFF latch stops REST for this job.
# Combining WS/read-store object views does not change Git fetch negotiation.
_bop_main_control() (
  local sha root_sha store="" job r newest candidates=()
  local -x GIT_NO_LAZY_FETCH=1 GIT_NO_REPLACE_OBJECTS=1
  local -x GIT_ALTERNATE_OBJECT_DIRECTORIES=${GIT_ALTERNATE_OBJECT_DIRECTORIES:-}
  [[ -n ${ROOT:-} ]] || return 1
  root_sha=$(_bop_git 0 -C "$ROOT" rev-parse -q --verify refs/remotes/origin/main 2>/dev/null) &&
    [[ $(_bop_git 0 -C "$ROOT" rev-parse -q --verify HEAD 2>/dev/null) == "$root_sha" ]] || return 1
  _bop_main_switch "$ROOT" "$root_sha" tree-only || return 1
  job=$(_bop_main_job_dir) && [[ ! -e $job/off ]] || return 1
  for r in "${BATCH_MAIN_REF:-refs/batch/main}" refs/remotes/origin/main; do
    if sha=$(_bop_git 0 -C "$WS" rev-parse -q --verify "$r" 2>/dev/null); then candidates+=("$sha"); fi
  done
  if sha=$(_bop_main_remembered); then candidates+=("$sha"); fi
  if store=$(_bop_main_store); then
    GIT_ALTERNATE_OBJECT_DIRECTORIES=$store/objects${GIT_ALTERNATE_OBJECT_DIRECTORIES:+:$GIT_ALTERNATE_OBJECT_DIRECTORIES}
    if sha=$(_bop_git 0 -C "$store" rev-parse -q --verify refs/oma/main-rest 2>/dev/null); then candidates+=("$sha"); fi
  fi
  newest=$(_bop_newest_main "$WS" "${candidates[@]}") || return 1
  _bop_main_switch "$WS" "$newest" || return 1
  # Keep the existing lane-start kill-file guard too.
  if _bop_git 0 -C "$WS" merge-base --is-ancestor "$newest" refs/oma/lane-start 2>/dev/null; then
    r=$(_bop_git 0 -C "$WS" ls-tree --name-only refs/oma/lane-start -- .github/lanes-rest-off 2>/dev/null) || return 1
    [[ -z $r ]] || return 1
  fi
  printf '%s\n' "$newest"
)
_bop_main_rest_token() {
  # The workflow explicitly identifies GH_TOKEN as this job's installation token.
  # GITHUB_TOKEN is set only on the Python reader process, never the work step.
  local token=${GITHUB_TOKEN:-}
  [[ ${BATCH_MAP_REST_MAIN_JOB:-0} != 1 ]] || token=${GH_TOKEN:-}
  [[ $token =~ ^ghs_[A-Za-z0-9_.=-]+$ ]] || return 1
  printf '%s' "$token"
}
_bop_main_rest_on() {
  local _bop_validation_until=${_bop_validation_until:-0}
  _bop_validation_until=$(_bop_rest_bound "$_bop_validation_until") || return 1
  _bop_blocker_left 60 > /dev/null || return 1
  [[ ${LANES_REST:-1} == 1 && -n ${REPO:-} ]] && _bop_main_rest_token > /dev/null || return 1
  command -v python3 > /dev/null 2>&1 && command -v curl > /dev/null 2>&1 || return 1
  _bop_main_control > /dev/null
}
_bop_rest_bound() {  # earliest positive epoch, including the claim's live lease functions
  local bound=0 b f values=("${1:-0}" "${hdl:-0}" "${mdl:-0}" "${SITE_DEADLINE:-0}" "${BATCH_PR_DEADLINE:-0}"
    "${hold_until:-0}" "${lease_until:-0}" "${land_until:-0}" "${r_until:-0}" "${deadline:-0}" "${_bop_validation_until:-0}")
  for f in hold_until lease_until; do
    if declare -F "$f" > /dev/null; then
      b=$("$f") || return 1
      [[ $b =~ ^[0-9]{1,12}$ ]] || return 1
      values+=("$b")
    fi
  done
  for b in "${values[@]}"; do
    if [[ $b =~ ^[0-9]{1,12}$ ]] && (( 10#$b > 0 && (bound == 0 || 10#$b < bound) )); then bound=$(( 10#$b )); fi
  done
  printf '%s\n' "$bound"
}
_bop_main_rest() {  # stdout: verified main SHA; all state/objects isolated from Git fetches
  local secs gd job head newest bound
  local _bop_validation_until=${_bop_validation_until:-0}
  bound=$(_bop_rest_bound "$1") || return 1
  _bop_validation_until=$bound   # controls and post-read validation share the reader's deadline
  secs=$(_sob_n "${BATCH_MAP_REST_MAIN_SECONDS:-}" 120 5 600)
  secs=$(_heads_left "$secs" "$bound") || return 1
  (( secs > 5 )) || return 1
  shift   # optional blocker: batch number, selected main, complete paths destination
  gd=$(_bop_git 0 -C "$WS" rev-parse --absolute-git-dir) || return 1
  job=$(_bop_main_job_dir) || return 1
  secs=$(_bop_blocker_left "$secs") || return 1
  head=$(BATCH_MAP_REST_MAIN_UNTIL=$bound BATCH_MAIN_REF=${BATCH_MAIN_REF:-refs/batch/main} GITHUB_TOKEN=$(_bop_main_rest_token) timeout -k 5 "$secs" python3 -I "${BASH_SOURCE[0]%/*}/../.github/batch_map_rest_main.py" "$gd" "$secs" "$job" "$@") || return 1
  newest=$(_bop_main_control) || return 1
  [[ $head == "$newest" ]] || return 1   # REST cannot move the observed main backwards
  _bop_blocker_left 60 > /dev/null || return 1
  printf '%s\n' "$head"
}

# Latest main known locally, without importing any REST objects into WS.
_bop_main_known() (
  local store directory=$WS r sha candidates=("$@")
  local _bop_validation_until=${_bop_validation_until:-0}
  _bop_validation_until=$(_bop_rest_bound "$_bop_validation_until") || return 1
  _bop_blocker_left 60 > /dev/null || return 1
  local -x GIT_NO_LAZY_FETCH=1 GIT_NO_REPLACE_OBJECTS=1
  if store=$(_bop_main_store); then directory=$store; fi
  for r in "${BATCH_MAIN_REF:-refs/batch/main}" refs/remotes/origin/main; do
    if sha=$(_bop_git 0 -C "$WS" rev-parse -q --verify "$r^{commit}" 2>/dev/null); then candidates+=("$sha"); fi
  done
  if sha=$(_bop_main_remembered); then candidates+=("$sha"); fi
  if [[ -n $store ]] && sha=$(_bop_git 0 -C "$store" rev-parse -q --verify refs/oma/main-rest 2>/dev/null); then candidates+=("$sha"); fi
  _bop_newest_main "$directory" "${candidates[@]}"
)

# SHA metadata only, outside the fetch clone's refs/objects. Every consumer
# proves complete ancestry again; losing an old object causes a hold, never a
# backwards freshness decision. Git and REST observations use the same record.
_bop_main_remembered() {
  local gd sha
  gd=$(_bop_git 0 -C "$WS" rev-parse --absolute-git-dir) || return 1
  [[ -f $gd/oma-map-rest-main/known-main && ! -L $gd/oma-map-rest-main/known-main ]] || return 1
  read -r sha < "$gd/oma-map-rest-main/known-main" || return 1
  [[ $sha =~ ^[0-9a-f]{40}$ ]] || return 1
  printf '%s\n' "$sha"
}
_bop_main_remember() {
  local gd
  gd=$(_bop_git 0 -C "$WS" rev-parse --absolute-git-dir) || return 1
  mkdir -p "$gd/oma-map-rest-main" &&
    printf '%s\n' "$1" > "$gd/oma-map-rest-main/known-main.$BASHPID" &&
    mv -f "$gd/oma-map-rest-main/known-main.$BASHPID" "$gd/oma-map-rest-main/known-main"
}

# The second road to an open batch's head (22 Dec), when Git is refused (HTTP 429) or paused after a refusal, or the
# listing of the heads failed: GitHub's REST API, which answered while Git was refused. An unread batch holds everything
# filed after it, so the oldest are read first. What is read so is what Git would have read, or nothing:
# - which head: from the last listing kept here (<kept>/.heads, at most BATCH_HEADS_KEPT_SECONDS, 3600, old) and the pull
#   requests updated since (one call per 100, all of them or none, as _open_heads_updated), the heads that list gives, or
#   one call for refs/pull/<n>/head; as fresh as a listing. A head taken from the kept listing is in <map>.tagged:
#   checked again before it turns a file away (open_blocker_first), as a shared one;
# - its files: one comparison with main. Each commit is rebuilt and kept only if its id is right, git itself finds the
#   merge-base, and the files listed, put on the merge-base's tree, must give the tree id that the head's commit names:
#   a list with a file missing, or one too many, gives another id. Its entry in <kept> is then the one Git gives.
# Not read so, and left unread (they hold, as before): 300 files or more, over 100 commits, a new file that is executable,
# a name git quotes, a parent that is not here (a head on a main newer than the one here).
# Limits: BATCH_MAP_REST_CALLS (30) calls a map, BATCH_MAP_REST_HOUR (90) an hour for all maps of one kept store (a job),
# BATCH_MAP_REST_SECONDS (60) each time, up to BATCH_MAP_REST_AT_ONCE (4) under way at once (1: one after the other), the
# first alone, and one alone again after a failure; none once GitHub says that under BATCH_MAP_REST_FLOOR (50) percent of
# the hour's allowance is left, for every job's token is the same one. No call is made twice: a refusal (403, 429) ends them for
# BATCH_MAP_THROTTLE_SECONDS, three failures in a row for the map. Off: BATCH_MAP_REST=0, or a file
# .github/batch-map-rest-off on main.
_bop_rest_on() {
  [[ ${BATCH_MAP_REST:-1} == 1 && -n ${REPO:-} ]] && command -v gh > /dev/null 2>&1 && command -v python3 > /dev/null 2>&1 || return 1
  ! GIT_NO_LAZY_FETCH=1 git -C "$WS" ls-tree --name-only "${BATCH_MAIN_REF:-refs/batch/main}" -- .github/batch-map-rest-off 2>/dev/null | grep -q .
}
_bop_rest() {  # heads|files and its arguments (in build_open_paths, whose kept, out, hdl it reads): rn, how many read; rcalls
  local what=$1 left secs made=0; shift
  left=$(( $(_sob_n "${BATCH_MAP_REST_CALLS:-}" 30 0 1000) - rcalls )); secs=$(_sob_n "${BATCH_MAP_REST_SECONDS:-}" 60 5 600)
  secs=$(_heads_left "$secs" "$hdl") || return 0
  mkdir -p "$kept" 2>/dev/null; rm -f "$out.rest.said"
  timeout -k 5 $(( secs + 60 )) python3 -I -c "$_BOP_REST_PY" "$what" "$kept" "$left" "$secs" "$out.rest.said" "$@"
  read -r rn made 2>/dev/null < "$out.rest.said"; rm -f "$out.rest.said"
  [[ $rn =~ ^[0-9]+$ ]] || rn=0
  [[ $made =~ ^[0-9]+$ ]] || made=$left
  rcalls=$(( rcalls + made ))
  return 0
}
_bop_rest_keep() {  # $1 kept, $2 when the heads were listed, $3 the heads, $4 the queue, $5 the unread: <kept>/.heads
  local t
  [[ $2 =~ ^[1-9][0-9]{8,10}$ ]] && mkdir -p "$1" 2>/dev/null && t=$(mktemp "$1/.heads.XXXXXX" 2>/dev/null) || return 0
  # (an unread one: in no line, so it is asked for again)
  awk -v at="$2" -v un="$5" 'BEGIN { k = split(un, u, " "); for (i = 1; i <= k; i++) skip[u[i]] = 1 }
    FILENAME == ARGV[1] { n = $2; sub(/^refs\/pull\//, "", n); sub(/\/head$/, "", n); h[n] = $1; next }
    $1 ~ /^[1-9][0-9]*$/ && !s[$1]++ && !($1 in skip) { row[++c] = $1 " " (($1 in h) ? h[$1] : "-") }
    END { print "oma-heads 1 " at " " c + 0; for (i = 1; i <= c; i++) print row[i] }' "$3" "$4" > "$t" 2>/dev/null &&
    mv -fT "$t" "$1/.heads" 2>/dev/null || rm -f "$t"
  return 0
}
IFS= read -r -d '' _BOP_REST_PY <<'BOP_PY' || true
# Reads of open batches' heads over REST (build_open_paths). argv: heads|files, the kept store, calls left this map, seconds, ...
import base64, calendar, collections, concurrent.futures, datetime, fcntl, hashlib, json, os, re, subprocess, sys, threading, time
from email.utils import parsedate_to_datetime

OID = re.compile(r"[0-9a-f]{40}")
FILES = 300   # GitHub lists no more files than this in a comparison: such a list may be cut


class NoAnswer(Exception):
    pass


class Stop(Exception):   # no other call this map
    pass


BAD = (NoAnswer, KeyError, IndexError, TypeError, ValueError, AttributeError, OSError, subprocess.SubprocessError)


def number(name, default, low, high):
    v = os.environ.get(name, "")
    return int(v) if re.fullmatch(r"[0-9]{1,6}", v) and low <= int(v) <= high else default


def oid_of(kind, data):
    return hashlib.sha1(b"%s %d\0" % (kind.encode(), len(data)) + data).hexdigest()


class Api:
    def __init__(self, kept, calls, seconds):
        self.repo = os.environ.get("REPO", "")
        if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", self.repo):
            raise NoAnswer("REPO")
        self.kept, self.left, self.end = kept, calls, time.monotonic() + seconds
        self.hour, self.pause = number("BATCH_MAP_REST_HOUR", 90, 0, 5000), number("BATCH_MAP_THROTTLE_SECONDS", 300, 0, 3600)
        self.floor = number("BATCH_MAP_REST_FLOOR", 50, 0, 100)
        self.made, self.failed, self.why = 0, 0, ""
        self.lock, self.wide = threading.Lock(), False   # (wide: the last answer was a good one, others may be asked for with the next)

    def stop(self, why):
        self.left, self.why = 0, why
        raise Stop(why)

    def note(self, refused=False):
        # the hour's calls and the last refusal, for every map built from this store: "<epoch>" and "refused <epoch>" lines
        with open(os.path.join(self.kept, ".rest"), "a+", encoding="ascii") as f:
            fcntl.flock(f, fcntl.LOCK_EX)
            f.seek(0)
            now, calls, last = int(time.time()), [], 0
            for line in f.read().split("\n"):
                m = re.fullmatch(r"(refused )?([0-9]{9,11})", line)
                if m and now - 3600 < int(m[2]) <= now + 60:
                    if m[1]:
                        last = max(last, int(m[2]))
                    else:
                        calls.append(int(m[2]))
            why = ""
            if refused:
                last = now
            elif last and now - last < self.pause:
                why = "GitHub refused one a short time ago"
            elif len(calls) >= self.hour:
                why = f"{self.hour} calls made in the hour"
            else:
                calls.append(now)
            f.seek(0)
            f.truncate()
            f.write("".join(f"{c}\n" for c in calls) + (f"refused {last}\n" if last else ""))
        return why

    def get(self, path):
        """One call, never made again. Stop when no other may follow: the limits, GitHub's refusal, three failures in a row."""
        return self.call(path, self.take())

    def take(self):
        """Counts one call, in this map and in the hour, before it is made: the seconds it may take."""
        with self.lock:
            if self.left <= 0:
                self.stop(self.why or "the map's calls are spent")
            seconds = self.end - time.monotonic()
            if seconds < 2:
                self.stop("out of time")
            why = self.note()
            if why:
                self.stop(why)
            self.left -= 1
            self.made += 1
            return seconds

    def call(self, path, seconds):   # (safe from several threads)
        try:
            run = subprocess.run(["gh", "api", "-i", f"repos/{self.repo}/{path}"], capture_output=True, timeout=min(20, seconds))
            out, err, rc = run.stdout, run.stderr, run.returncode
        except (OSError, subprocess.SubprocessError):
            out, err, rc = b"", b"", 1
        head, _, body = out.replace(b"\r\n", b"\n").partition(b"\n\n")
        status = re.match(rb"HTTP/[0-9.]+ ([0-9]{3})", head)
        status = int(status[1]) if status else 0
        with self.lock:
            if status in (403, 429) or re.search(rb"HTTP (403|429)|rate limit", err, re.I):
                self.wide = False
                self.note(refused=True)
                self.stop("GitHub refused a call")
            left, limit = (re.search(rb"(?im)^x-ratelimit-%s: *([0-9]+)$" % k, head) for k in (b"remaining", b"limit"))
            if left and limit and int(left[1]) * 100 < int(limit[1]) * self.floor:
                self.left, self.why = 0, f"under {self.floor}% of the hour's allowance left ({int(left[1])} of {int(limit[1])})"
            if rc != 0 or status != 200:
                self.wide = False
                if status != 404:
                    self.failed += 1
                    if self.failed >= 3:
                        self.left, self.why = 0, "three calls in a row failed"
                raise NoAnswer(f"HTTP {status}")
            self.failed, self.wide = 0, True
            self.date = re.search(rb"(?im)^date: *(.+)$", head)
        return json.loads(body)

    def each(self, rows, path):
        """(row, a function that gives get(path(row)) or raises as it does), in the rows' order, up to BATCH_MAP_REST_AT_ONCE
        (4) calls under way. One alone first, and again after any answer that is not a good one. The calls are counted here,
        in the rows' order, so the last ones allowed go to the oldest batches; when no other may follow, those under way end it."""
        rows, under = collections.deque(rows), collections.deque()
        most = number("BATCH_MAP_REST_AT_ONCE", 4, 1, 8)
        with concurrent.futures.ThreadPoolExecutor(most) as pool:
            while rows or under:
                while rows and len(under) < (most if self.wide else 1):
                    try:
                        seconds = self.take()
                    except Stop:
                        rows.clear()
                        break
                    row = rows.popleft()
                    under.append((row, pool.submit(self.call, path(row), seconds)))
                if under:
                    row, answer = under.popleft()
                    concurrent.futures.wait([answer])   # (its outcome first: the next calls depend on it)
                    yield row, answer.result


# The commit as Git stores it (as tools/api_objects.py): kept only when its id is the one asked for.
def stamps(date):
    seconds = int(datetime.datetime.fromisoformat(date.replace("Z", "+00:00")).timestamp())
    return [f"{seconds} {'-' if m < 0 else '+'}{abs(m) // 60:02d}{abs(m) % 60:02d}"
            for m in sorted(range(-12 * 60, 14 * 60 + 1, 15), key=abs)]


def commit_bytes(oid, commit, parents):
    said = commit.get("verification") or {}
    if said.get("payload") and said.get("signature"):
        head, _, body = said["payload"].partition("\n\n")
        lines = said["signature"].rstrip("\n").replace("\n", "\n ")
        for end in ("", "\n ", "\n \n "):
            data = f"{head}\ngpgsig {lines}{end}\n\n{body}".encode()
            if oid_of("commit", data) == oid:
                return data
        raise NoAnswer("signed commit")
    author, committer = commit["author"], commit["committer"]
    first = f"tree {commit['tree']['sha']}\n" + "".join(f"parent {p['sha']}\n" for p in parents)
    ours, theirs = stamps(author["date"]), stamps(committer["date"])
    for a, c in list(zip(ours, theirs)) + [(a, c) for a in ours for c in theirs]:
        for end in ("\n", ""):
            data = (f"{first}author {author['name']} <{author['email']}> {a}\n"
                    f"committer {committer['name']} <{committer['email']}> {c}\n\n{commit['message']}{end}").encode()
            if oid_of("commit", data) == oid:
                return data
    raise NoAnswer("commit")


class Trees:
    """The trees of commits already here, as bytes (proofs/ alone has hundreds of thousands of rows, which are searched, not
    all read); the root id that a list of changed files gives on one of them. A row misread gives another id."""
    def __init__(self, git):
        self.git, self.kept = git, {}

    def read(self, oid):
        if oid not in self.kept:
            if len(self.kept) > 5:
                self.kept.pop(next(iter(self.kept)))
            self.kept[oid] = self.git("cat-file", "tree", oid)
        return self.kept[oid]

    @staticmethod
    def row(data, at):
        space = data.index(b" ", at)
        zero = data.index(b"\0", space)
        mode, name = data[at:space], data[space + 1:zero]
        return mode, name + (b"/" if mode == b"40000" else b""), data[zero + 1:zero + 21], zero + 21

    def find(self, data, key):
        """Where <key> (a name; a directory's ends with "/") is or would go: start, end (the same: not there), mode, id."""
        low, high = 0, len(data)
        while high - low > 4096:
            at = data.find(b"100644 ", (low + high) // 2, high)
            if at < 0 or at == low:
                break
            if self.row(data, at)[1] <= key:
                low = at
            else:
                high = at
        while low < len(data):
            mode, name, oid, end = self.row(data, low)
            if name >= key:
                return (low, end, mode, oid) if name == key else (low, low, None, None)
            low = end
        return low, low, None, None

    def apply(self, oid, changes):
        """changes: {path parts: a blob id, or None (gone)}. The new tree's id (None: empty) and the paths that differ."""
        data, below, paths, edits = self.read(oid) if oid else b"", {}, [], []
        for parts, blob in changes.items():
            if len(parts) > 1:
                below.setdefault(parts[0], {})[parts[1:]] = blob
                continue
            start, end, mode, was = self.find(data, parts[0])
            if blob is None and was is None:
                raise NoAnswer("a file gone that was not there")
            if blob != was:
                edits.append((start, end, parts[0], b"" if blob is None else (mode or b"100644") + b" " + parts[0] + b"\0" + blob))
                paths.append(parts)
        for name, inside in below.items():
            start, end, _, was = self.find(data, name + b"/")
            new, some = self.apply(was.hex() if was else None, inside)
            paths += [(name, *p) for p in some]
            edits.append((start, end, name + b"/", b"" if new is None else b"40000 " + name + b"\0" + bytes.fromhex(new)))
        out, at = [], 0
        for start, end, _, row in sorted(edits):
            out += [data[at:start], row]
            at = end
        data = b"".join(out + [data[at:]])
        return (oid_of("tree", data) if data else None), paths


def files(api, ws, main, store, out):
    """stdin: "<n> <head>" lines, in filing order. For each head read whole, <out>/<head>: its merge-base with <main>, then
    the files git diff --name-only --no-renames would list between the two."""
    env = {**os.environ, "GIT_NO_LAZY_FETCH": "1", "LC_ALL": "C", "GIT_ALTERNATE_OBJECT_DIRECTORIES": store}

    def git(*args, data=None, **more):
        return subprocess.run(["git", "-C", ws, *args], input=data, capture_output=True, check=True, timeout=60, env={**env, **more}).stdout
    trees, read = Trees(git), 0
    own = git("rev-parse", "--path-format=absolute", "--git-path", "objects").decode().strip()
    for (n, head), answer in api.each([line.split() for line in sys.stdin.read().split("\n") if line],
                                      lambda row: f"compare/{main}...{row[1]}?per_page=100"):
        try:
            said = answer()
            commits = {c["sha"]: c for c in said["commits"]}
            if said["total_commits"] != len(commits) or head not in commits or len(said["files"]) >= FILES:
                raise NoAnswer("too many commits or files for one answer")
            whole = {oid: commit_bytes(oid, c["commit"], c["parents"]) for oid, c in commits.items()}
            # (every parent, as the commit's own bytes name it: another of these, or a commit already here)
            outside = {m[1].decode() for data in whole.values()
                       for m in re.finditer(rb"(?m)^parent ([0-9a-f]{40})$", data.partition(b"\n\n")[0])} - set(whole)
            types = git("cat-file", "--batch-check=%(objecttype)", data="".join(o + "\n" for o in outside).encode()).split(b"\n")[:-1]
            if types != [b"commit"] * len(outside):
                raise NoAnswer("a parent not here")
            for oid, data in whole.items():   # (into the map's own store, never the checkout's: their trees are not here)
                if git("hash-object", "-t", "commit", "-w", "--stdin", data=data, GIT_OBJECT_DIRECTORY=store,
                       GIT_ALTERNATE_OBJECT_DIRECTORIES=own).decode().strip() != oid:
                    raise NoAnswer("object id")
            base = git("merge-base", main, head).decode().strip()
            changes = {}
            for f in said["files"]:
                if f["status"] == "renamed":
                    changes.setdefault(tuple(f["previous_filename"].encode().split(b"/")), None)
            for f in said["files"]:
                changes[tuple(f["filename"].encode().split(b"/"))] = None if f["status"] == "removed" else bytes.fromhex(f["sha"])
            tree = re.match(rb"tree ([0-9a-f]{40})\n", whole[head])[1].decode()
            new, paths = trees.apply(git("rev-parse", f"{base}^{{tree}}").decode().strip(), changes)
            if new != tree:
                raise NoAnswer("the files listed do not give the head's tree")
            names = sorted(b"/".join(p) for p in paths)
            if any(re.search(rb'[^ !#-\[\]-~]', p) for p in names):   # (git quotes these)
                raise NoAnswer("a path git would quote")
            with open(f"{out}/.{head}", "wb") as f:
                f.write(b"".join(line + b"\n" for line in [base.encode(), *names]))
            os.replace(f"{out}/.{head}", f"{out}/{head}")
            read += 1
        except Stop:
            continue   # (each() asks for no other, and ends with those under way)
        except BAD as error:
            print(f"open batches map: #{n} not read over REST ({type(error).__name__}: {str(error)[:80]})", file=sys.stderr)
    return read


def heads(api, listing, known):
    """stdin: the unread batches' numbers, in filing order. Prints "<n> <head> kept|now", or "<n> - nohead"."""
    want, got = [n for n in sys.stdin.read().split() if n], {}
    if known != "-":
        with open(known, encoding="ascii") as f:
            got = {n: (h, "now") for n, h in (line.split() for line in f) if OID.fullmatch(h)}
    if listing != "-":
        try:
            was, at = kept_listing(listing)
            since, moved = at - 120, updated(api, at)
            for n in want:
                if n in moved:
                    if OID.fullmatch(moved[n]):
                        got[n] = (moved[n], "now")
                elif n in was:
                    got.setdefault(n, (was[n], "kept" if was[n] != "-" else "nohead"))
        except (Stop, *BAD) as error:
            print(f"open batches map: the last listing kept here cannot be brought up to date ({str(error)[:80]})", file=sys.stderr)
    # (the others one by one; half of the calls left stay for the files)
    rest = [n for n in want if n not in got]
    for n in rest[:api.left // 2]:
        try:
            said = api.get(f"git/ref/pull/{n}/head")
            if said["ref"] == f"refs/pull/{n}/head" and said["object"]["type"] == "commit" and OID.fullmatch(said["object"]["sha"]):
                got[n] = (said["object"]["sha"], "now")
        except Stop:
            break
        except BAD:
            continue
    for n in want:
        if n in got:
            print(n, *got[n])
    return sum(n in got for n in want)


def kept_listing(path):
    with open(path, encoding="ascii") as f:
        lines = f.read().split("\n")
    m = re.fullmatch(r"oma-heads 1 ([1-9][0-9]{8,10}) ([0-9]{1,7})", lines[0])
    rows = [line.split(" ") for line in lines[1:-1]]
    if not m or lines[-1] or len(rows) != int(m[2]) or any(len(r) != 2 or not (r[1] == "-" or OID.fullmatch(r[1])) for r in rows):
        raise NoAnswer("damaged")
    age = time.time() - int(m[1])
    if not -5 <= age <= number("BATCH_HEADS_KEPT_SECONDS", 3600, 0, 7200):
        raise NoAnswer("too old")
    return dict(rows), int(m[1])


def updated(api, at):
    """The head of every pull request updated since <at> - 120 s, all of them or none (as _open_heads_updated)."""
    since = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(at - 120))
    size, most = number("BATCH_HEADS_SHARE_PER_PAGE", 100, 1, 100), number("BATCH_HEADS_SHARE_PAGES", 10, 1, 100)
    found, first, page = {}, None, 0

    def one(number_):
        rows = [(r["updated_at"], str(r["number"]), (r.get("head") or {}).get("sha") or "-") for r in
                api.get(f"pulls?state=all&sort=updated&direction=desc&per_page={size}&page={number_}")]
        if any(not re.fullmatch(r"[0-9-]{10}T[0-9:]{8}Z", r[0]) for r in rows):
            raise NoAnswer("page")
        # (this clock against GitHub's: <at> is this clock's)
        if not api.date or abs(parsedate_to_datetime(api.date[1].decode().strip()).timestamp() - time.time()) > 60:
            raise NoAnswer("the clock")
        return rows
    while True:
        page += 1
        if page > most:
            raise NoAnswer("too many pull requests updated since")
        rows = one(page)
        first = first or (rows[0][0] if rows else since)
        for when, n, head in rows:
            if when >= since:
                found.setdefault(n, head)
        if len(rows) < size or rows[-1][0] < since:
            break
    if page > 1:   # (updated while the pages were read: on the first page now, which must reach back past <first>)
        rows = one(1)
        for when, n, head in rows:
            if when >= since:
                found[n] = head
        if len(rows) >= size and rows[-1][0] >= first:
            raise NoAnswer("the list moved")
    return found


def main(args):
    what, kept, calls, seconds, note = args[:5]
    api, read = None, 0
    try:
        api = Api(kept, int(calls), int(seconds))
        read = {"heads": heads, "files": files}[what](api, *args[5:])
    finally:
        made = api.made if api else 0
        with open(note, "w", encoding="ascii") as f:
            f.write(f"{read} {made}\n")
        if api and api.why:
            print(f"open batches map: no other REST call this map: {api.why}", file=sys.stderr)


try:
    main(sys.argv[1:])
except BAD as error:
    print(f"open batches map: not read over REST ({type(error).__name__}: {str(error)[:80]})", file=sys.stderr)
    sys.exit(1)
BOP_PY

# The pause after GitHub refused a fetch of heads (build_open_paths), kept with the file lists so that it outlives the
# process and, with the saved map, the job: <kept>/.throttled, "oma-throttled 1 <epoch of the refusal>".
_map_throttled() {  # $1 git's stderr: 0 when GitHub refused for want of capacity (not a missing ref, a cut or a 5xx)
  grep -qiE '(returned error: |HTTP )429|gitmon refuses|fail-fast:network|rate limit|too many requests' "$1" 2>/dev/null
}
_git_broke() {  # $1 git's stderr: 0 when GitHub failed or its answer was cut (a 5xx, a dropped connection), whatever was asked
  grep -qiE '(returned error: |HTTP )5[0-9][0-9]|RPC failed|unexpected disconnect|early EOF|hung up|connection (was )?reset' "$1" 2>/dev/null
}
# How the loops that read GitHub with Git wait before they ask again (GitHub's request, 23 Dec: a wait after each 429, no
# repeated reads). One rule for all of them; what a loop does when it gives up stays its own.
git_told() {  # $1 a file, then a command that runs git: its error output is kept in the file, and shown as before
  # (GIT_HTTP_MAX_RETRIES=1: one request, no try of git's own; git 2.54 and later then says how long GitHub asks to wait,
  # "rate limited by ..., please try again in N seconds", its Retry-After; an older git ignores it)
  local f=$1 rc=0; shift
  { : > "$f"; } 2>/dev/null || f=/dev/null
  GIT_HTTP_MAX_RETRIES=1 "$@" 2> "$f" || rc=$?
  [[ ! -s $f ]] || sed 's/: rate limited by/: HTTP 429, rate limited by/' "$f" >&2
  return "$rc"
}
git_wait() {  # the seconds to wait before a read that failed is asked for again; 1 (nothing printed): not to be asked again
  # $1 which failure in a row (1, 2, ...), $2 git's error output (git_told), $3 the first wait when it was no refusal (s;
  # 0: no wait at all, the tests'), $4 the time (epoch) by which the next try has to have begun (0: none), $5 the longest
  # wait before the random part (240)
  # A refusal (HTTP 429): 60 s at least. Doubled each time, up to half more at random (jobs refused together do not come
  # back together), never less than GitHub asks for. Never cut to fit $4: a try made too early is one more refusal.
  local n=$1 w=$3 most=${5:-240} ask=0
  if (( w > 0 )); then
    if (( w < 60 )) && _map_throttled "$2"; then w=60; fi
    for (( ; n > 1 && w < most; n-- )); do w=$(( w * 2 )); done
    (( w <= most )) || w=$most
    w=$(( w + RANDOM % (w / 2 + 1) ))
    ask=$(sed -nE 's/.*(try again in|[Rr]etry-[Aa]fter:?) ([0-9]{1,6})([^0-9].*)?$/\2/p' "$2" 2>/dev/null | sort -n | tail -n 1)
    ask=$(( 10#${ask:-0} ))
    (( ask <= 900 )) || return 1   # (over 15 minutes: no job waits that long, a later one asks)
    (( ask <= w )) || w=$(( ask + RANDOM % 30 ))
  fi
  (( ${4:-0} == 0 || $(date +%s) + w + 5 <= $4 )) || return 1
  echo "$w"
}
land_pause() {  # a landing could not read main ($1: git's error output). LAND_PAUSE: the seconds before it asks again, 5 as
  # ever, or after a refusal git_wait's (60 to 90, then 120 to 180). 1: over LAND_REFUSED_SECONDS (600) of such waits in
  # a row (nothing is rejected then: what is not landed stays open and is tried again later). Main read again: the caller
  # sets LAND_REFUSED and LAND_WAITED back to 0
  LAND_PAUSE=5
  _map_throttled "$1" || return 0
  LAND_REFUSED=$(( ${LAND_REFUSED:-0} + 1 ))
  LAND_PAUSE=$(git_wait "$LAND_REFUSED" "$1" "${LAND_REFUSED_SLEEP:-60}" 0 120) || { LAND_PAUSE=300; return 1; }
  LAND_WAITED=$(( ${LAND_WAITED:-0} + LAND_PAUSE ))
  (( LAND_WAITED <= $(_sob_n "${LAND_REFUSED_SECONDS:-}" 600 0 3600) ))
}
_map_note_refused() {  # $1 <kept>: a refusal now (whole or not at all: a claim beside this one may read it meanwhile)
  local t
  mkdir -p "$1" 2>/dev/null && t=$(mktemp "$1/.throttled.XXXXXX" 2>/dev/null) || return 0
  if [[ -d $1/.throttled && ! -L $1/.throttled ]]; then rm -rf -- "${1:?}/.throttled"; fi
  printf 'oma-throttled 1 %s\n' "$(date +%s)" > "$t" && mv -fT "$t" "$1/.throttled" || rm -f "$t"
  return 0
}
_map_cooldown() {  # $1 <kept>: the seconds left of BATCH_MAP_THROTTLE_SECONDS (300; 0: no pause); 0 when none, damaged or dated ahead
  local a="" v="" at="" x="" s now
  s=$(_sob_n "${BATCH_MAP_THROTTLE_SECONDS:-}" 300 0 3600); now=$(date +%s)
  [[ -f $1/.throttled && ! -L $1/.throttled ]] && read -r a v at x 2>/dev/null < "$1/.throttled"
  if [[ "$a $v" == "oma-throttled 1" && -z $x && $at =~ ^[1-9][0-9]{8,10}$ ]] && (( at <= now + 60 && at + s > now )); then
    echo $(( at + s - now ))
  else echo 0; fi
}

# A batch behind an open batch that was not read (tools/batch_pr.sh). An unread batch (<map>.missing) opened earlier by
# another author may hold any of a later batch's files: were the later one to go on, it could land first and take the
# earlier one's credit. So it waits (left open, tried again) until the unread one is read, decided or closed. A batch
# waits only for those opened before it by others: the oldest ones, unread or not, still go, so a pass always has one.
# What ends the wait: the next map that reads the head (over REST while Git is refused, the oldest first; else the first
# one built when the pause is over, BATCH_MAP_THROTTLE_SECONDS, 300 s from the last refusal); the unread batch's own turn,
# as it comes first; and time: a batch opened over BATCH_MISSING_HOLD_HOURS (120) ago no longer waits behind one that
# stays unreadable (said as an error), as a receipt (SITE_MISSING_HOLD_HOURS). In a map that left batches for want of time
# or of GitHub (<map>.partial) only behind one left unread for BATCH_PARTIAL_HOLD_MINUTES (1440)
# (<map>.expired, _map_unread_since; round 2: such a map never ended the wait). So the longest wait, with a map built at
# least every BATCH_UNREAD_GAP_MINUTES: 7,200 minutes after the later batch was opened, or 1,440 after the earlier one was
# first left unread, whichever comes last, then the next map of a job that has itself seen it unread for 30 minutes. BATCH_MISSING_HOLD=0: a log line only.
# A day is longer than a job, so the dates go from job to job in a save of their own (BATCH_UNREAD_KEEP, a directory;
# batch-pr.yml "How long batches were left unread": the map's own save is made only when it covers more heads, which it
# never does while GitHub refuses). Another job may have read the batch since: so two maps of
# THIS job (BATCH_UNREAD_JOB), BATCH_UNREAD_JOB_MINUTES (30) apart, must have left it unread too (a loop shard builds 3 maps
# in 3 hours, a lane one a claim), and a line last seen over BATCH_UNREAD_GAP_MINUTES (360) ago starts again.
_map_unread_since() {  # $1 <kept>, $2 <map>: since when each batch of <map>.missing is unread, by any job and by
  # this one (.unread in BATCH_UNREAD_KEEP, else in <kept>: "oma-unread 2 <job>", then "<n> <first> <first in this job>
  # <last>" lines, epoch s); <map>.expired: those unread for BATCH_PARTIAL_HOLD_MINUTES, and for BATCH_UNREAD_JOB_MINUTES
  # in this job ("<n>" lines). Nothing kept, damaged or dated ahead: from now
  local t s g o now job f=/dev/null; set -- "${BATCH_UNREAD_KEEP:-$1}" "$2"
  job=${BATCH_UNREAD_JOB:-here}; [[ $job =~ ^[A-Za-z0-9_-]{1,100}$ ]] || job=here
  g=$(_sob_n "${BATCH_UNREAD_GAP_MINUTES:-}" 360 1 100000); o=$(_sob_n "${BATCH_UNREAD_JOB_MINUTES:-}" 30 1 100000)
  rm -f "$2.expired"
  if [[ ! -s $2.missing ]]; then rm -f "$1/.unread" 2>/dev/null; return 0; fi
  s=$(_sob_n "${BATCH_PARTIAL_HOLD_MINUTES:-}" 1440 1 100000); now=$(date +%s)
  mkdir -p "$1" 2>/dev/null && t=$(mktemp "$1/.unread.XXXXXX" 2>/dev/null) || return 0
  if [[ -d $1/.unread && ! -L $1/.unread ]]; then rm -rf -- "${1:?}/.unread"; fi
  if [[ -f $1/.unread && ! -L $1/.unread && $(head -n 1 "$1/.unread") == "oma-unread 2 "* ]]; then f=$1/.unread; fi
  awk -v now="$now" -v s="$(( s * 60 ))" -v g="$(( g * 60 ))" -v o="$(( o * 60 ))" -v job="$job" -v ex="$2.expired" '
    FILENAME == ARGV[1] { if (FNR == 1) own = ($3 == job)
      else if (NF == 4 && $1 ~ /^[1-9][0-9]*$/ && $2 ~ /^[1-9][0-9]*$/ && $3 ~ /^[1-9][0-9]*$/ && $4 ~ /^[1-9][0-9]*$/ && $2 + 0 <= $3 + 0 && $3 + 0 <= $4 + 0 && $4 + 0 <= now && now - $4 <= g) { at[$1] = $2; mine[$1] = own ? $3 : now }; next }
    FNR == 1 { print "oma-unread 2", job }
    $1 ~ /^[1-9][0-9]*$/ && !d[$1]++ { a = ($1 in at) ? at[$1] : now; k = ($1 in at) ? mine[$1] : now; print $1, a, k, now; if (now - a >= s && now - k >= o) print $1 > ex }' \
    "$f" "$2.missing" > "$t" 2>/dev/null && mv -fT "$t" "$1/.unread" 2>/dev/null || rm -f "$t" "$2.expired"
  return 0
}
# open_unread_firsts <map> <queue>: "<n> <its author> <m>": the first unread batch, and the first one by anyone else (0:
# none); nothing when every batch was read; 1 when that cannot be told. An unread batch not in the queue: author "-".
# With an <map>.expired: the same three of the unread ones that are not in it, after them (0 - 0: all are).
open_unread_firsts() {
  [[ -s $1.missing ]] || return 0
  awk -v ex="$([[ ! -s $1.expired ]] || echo "$1.expired")" '
    function firsts(x,  n, u, a, v) {
      for (n in m) if (!(x && (n in e)) && (!u || n + 0 < u)) { u = n + 0; a = m[n] }
      for (n in m) if (!(x && (n in e)) && (m[n] != a || a == "-") && n + 0 != u && (!v || n + 0 < v)) v = n + 0
      return (u + 0) " " (u ? a : "-") " " (v + 0) }
    BEGIN { while (ex != "" && (getline l < ex) > 0) { e[l] = 1; some = 1 } }
    FILENAME == ARGV[1] { if ($1 ~ /^[1-9][0-9]*$/) m[$1] = "-"; next } ($1 in m) && $2 != "" { m[$1] = tolower($2) }
    END { for (n in m) k++; if (k) print firsts(0) (some ? " " firsts(1) : "") }' "$1.missing" "$2"
}
_open_unread_by() {  # $1 $2 $3 the first ones, $4 the batch, $5 its author: OPEN_UNREAD_BY, behind which; 1 when none
  if [[ $1 =~ ^[0-9]+$ ]] && (( $1 > 0 && $1 < $4 )) && [[ $2 != "${5,,}" ]]; then OPEN_UNREAD_BY=$1
  elif [[ $3 =~ ^[0-9]+$ ]] && (( $3 > 0 && $3 < $4 )); then OPEN_UNREAD_BY=$3
  else return 1; fi
}
# open_unread_before <its answer> <map> <n> <author> <opened: a time or epoch s>: 0 when batch <n> waits (OPEN_UNREAD_BY:
# behind which), 1 when it does not (nothing before it unread), 2 when it would, but no longer or not at all (above)
open_unread_before() {
  local u a v x y z h at; OPEN_UNREAD_BY=""
  read -r u a v x y z <<< "$1"
  _open_unread_by "$u" "$a" "$v" "$3" "${4:-}" || return 1
  [[ ${BATCH_MISSING_HOLD:-1} != 0 ]] || return 2
  if [[ -e $2.partial ]] && { [[ -z $x ]] || _open_unread_by "$x" "$y" "$z" "$3" "${4:-}"; }; then return 0; fi
  h=$(_sob_n "${BATCH_MISSING_HOLD_HOURS:-}" 120 1 100000); at=${5:-}
  [[ $at =~ ^[0-9]+$ ]] || at=$(date -u -d "${at:-x}" +%s 2>/dev/null) || return 0
  if (( $(date +%s) - at > h * 3600 )); then return 2; fi
  return 0
}

# The open batches that cannot land (build_open_paths' <map>.nohead: no head on GitHub, or a head sharing no history
# with main), as kept in <kept>/.nohead ("oma-nohead 1 <epoch>", then "<number>" lines) by the last map built on this
# runner: a JSON array for the site's claim (dead, app/api/queue/route.ts), so receipts deferred behind such a batch are
# not held there (lib/submitstore.ts holdBlocked) and come back to the job, whose map decides as before. [] when it is
# off (SITE_DEAD_BATCHES=0), missing, damaged, older than SITE_DEAD_MAX_AGE (3600 s) or dated ahead, or over 5,000
# batches (the site's DEAD_BATCHES_MAX): every hold then stands, as before.
dead_batches() {
  local kept=${BATCH_MAP_KEEP:-$WS/.git/oma-open-map} max=${SITE_DEAD_MAX_AGE:-3600} f
  f=$kept/.nohead
  [[ ${SITE_DEAD_BATCHES:-1} != 0 && -f $f && ! -L $f && -r $f ]] || { echo '[]'; return 0; }
  [[ $max =~ ^[0-9]{1,6}$ ]] || max=3600
  awk -v now="$(date +%s)" -v max=$(( 10#$max )) '
    NR == 1 { if (NF != 3 || $1 != "oma-nohead" || $2 != "1" || $3 !~ /^[1-9][0-9]*$/ || length($3) > 11 || $3 + 0 > now + 60 || now - $3 > max) bad = 1; next }
    { if ($0 !~ /^[1-9][0-9]*$/ || length($0) > 9) bad = 1; else n[++k] = $0 }
    END { if (NR < 1 || bad || k > 5000) { print "[]"; exit }
      s = "["; for (i = 1; i <= k; i++) s = s (i > 1 ? "," : "") n[i]; print s "]" }' "$f" 2>/dev/null || echo '[]'
}

# The dead batches (build_open_paths' <map>.nohead: they cannot land) set aside from a pass's order and put back, so the
# order of the others can change (tools/batch_pr.sh: batch_routes.py priority needs every row's head, which a dead batch
# has not). order_live <order> <nohead>: the order's rows but the dead ones. order_put_back <order> <nohead> <live>: the
# order, its live rows replaced in turn by <live>'s (the dead ones in their places); 1 (nothing whole) when <live> has
# another number of rows.
order_live() {
  awk 'FILENAME == ARGV[1] { if ($1 ~ /^[1-9][0-9]*$/) d[$1] = 1; next } !($1 in d)' "$2" "$1"
}
order_put_back() {
  awk 'FILENAME == ARGV[1] { if ($1 ~ /^[1-9][0-9]*$/) d[$1] = 1; next } FILENAME == ARGV[2] { p[++k] = $0; next }
    { if ($1 in d) print; else if (++i <= k) print p[i]; else bad = 1 }
    END { exit (bad || i != k) }' "$2" "$3" "$1"
}

# _open_heads_named <queue> <heads> [<needed>]: when the heads could not be listed (build_open_paths), the heads of the
# batches that can hold the caller's files while unread, fetched by name: those whose description lists no files
# (<queue>.paths: none listed for them), and those that list a path of <needed> ("<path>" lines, the site's claim).
# `git fetch origin refs/pull/<n>/head` asks GitHub for those refs only (protocol v2 ref-prefix), unlike ls-remote, which
# downloads all ~290,000 pull refs. Each head is fetched now, so as current as a listing: a batch read so is mapped
# exactly as a listed one. 50 refs a fetch; a fetch that fails because a ref is missing is tried again one ref at a
# time; a ref GitHub says it does not have ("couldn't find remote ref": no head, the batch cannot land) is "nohead", as
# a listing would find it; any other failure (a 429, a 5xx, a timeout) stops the fetches: that batch and the rest stay
# unread (fail closed), no fetch one by one while GitHub refuses. Within BATCH_MAP_NAMED_SECONDS (180); none when over
# BATCH_MAP_NAMED_MAX (300) batches qualify (0: never). Writes <heads> ("<sha>\trefs/pull/<n>/head", the heads read) and
# <heads>.named ("<n>\tok" or "<n>\tnohead"); 1 when nothing was read. $4 (optional, a site claim's heads deadline,
# epoch: SITE_HEADS_READ_SECONDS, build_open_paths): no fetch runs past it (the rest unread, as when out of time).
# $5 (optional): the seconds left of a refusal's pause (_map_cooldown): over 0, nothing is asked for (1).
# OPEN_HEADS_REFUSED=1: GitHub refused a fetch here (HTTP 429).
_open_heads_named() {
  if (( ${5:-0} > 0 )); then
    echo "open batches map: GitHub refused a fetch of heads (HTTP 429) a short time ago: none read by name for $5 s more" >&2; return 1
  fi
  local queue=$1 heads=$2 need=${3:-} max deadline left i k n err="$2.named.err" ntips=() t hdl=${4:-0}
  local -a want=() chunk=() single=()
  local -A got=() none=()
  : > "$heads" && : > "$heads.named" || return 1
  max=$(_sob_n "${BATCH_MAP_NAMED_MAX:-}" 300 0 5000); (( max > 0 )) || return 1
  deadline=$(( $(date +%s) + $(_sob_n "${BATCH_MAP_NAMED_SECONDS:-}" 180 10 3600) ))
  [[ $hdl =~ ^[0-9]+$ ]] && (( hdl > 0 && deadline > hdl )) && deadline=$hdl
  # (the batches that list files, none of them one the caller needs: they hold only those files while unread)
  mapfile -t want < <(awk -F'\t' 'FILENAME == ARGV[1] { if (NF) need[$0] = 1; next }
      FILENAME == ARGV[2] { lists[$1] = 1; if ($2 in need) first[$1] = 1; next }
      { split($0, f, " "); n = f[1] }   # (the queue: "<number> <author> <opened>")
      n ~ /^[1-9][0-9]*$/ && !seen[n]++ && (!(n in lists) || (n in first)) { print n }' \
    "${need:-/dev/null}" "$( [[ -f $queue.paths ]] && echo "$queue.paths" || echo /dev/null)" "$queue")
  (( ${#want[@]} )) || return 1
  if (( ${#want[@]} > max )); then
    echo "open batches map: ${#want[@]} batches may hold these files while unread (over $max): none read by name" >&2; return 1
  fi
  for t in ${BATCH_MAIN_REF:-refs/batch/main} HEAD; do
    GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "$t^{commit}" > /dev/null 2>&1 && ntips+=("--negotiation-tip=$t")
  done
  _ohn_fetch() {  # the refs of these batches; 0 fetched, 1 not (err: git's message)
    local specs=() x
    for x in "$@"; do specs+=("+refs/pull/$x/head:refs/batch/open/$x"); done
    left=$(( deadline - $(date +%s) )); (( left > 5 )) || { echo "out of time" > "$err"; return 1; }
    GIT_NO_LAZY_FETCH=1 timeout -k 5 "$left" git -C "$WS" fetch -q --no-tags "${ntips[@]}" origin "${specs[@]}" 2> "$err"
  }
  for (( i = 0; i < ${#want[@]}; i += 50 )); do
    chunk=("${want[@]:i:50}")
    if _ohn_fetch "${chunk[@]}"; then for n in "${chunk[@]}"; do got[$n]=1; done; continue; fi
    # (one ref missing fails the whole fetch: then each again alone. Any other failure (a 429, a 5xx, a timeout: GitHub
    # refusing): no fetch one by one, and no further fetch; this chunk and the rest stay unread, fail closed)
    grep -qi "couldn't find remote ref" "$err" 2>/dev/null || { if _map_throttled "$err"; then OPEN_HEADS_REFUSED=1; fi; break; }
    for n in "${chunk[@]}"; do
      if _ohn_fetch "$n"; then got[$n]=1
      elif grep -qi "couldn't find remote ref" "$err" 2>/dev/null; then none[$n]=1
      else if _map_throttled "$err"; then OPEN_HEADS_REFUSED=1; fi; break 2; fi   # (refused or out of time: the rest unread)
    done
  done
  rm -f "$err"
  for n in "${want[@]}"; do
    if [[ -n ${got[$n]:-} ]]; then
      k=$(GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "refs/batch/open/$n^{commit}" 2>/dev/null) && [[ $k =~ ^[0-9a-f]{40}$ ]] || continue
      printf '%s\trefs/pull/%s/head\n' "$k" "$n" >> "$heads" && printf '%s\tok\n' "$n" >> "$heads.named" || return 1
    elif [[ -n ${none[$n]:-} ]]; then printf '%s\tnohead\n' "$n" >> "$heads.named" || return 1; fi
  done
  echo "open batches map: $(grep -c . "$heads") of ${#want[@]} batches that may hold these files read by name ($(grep -c $'\tnohead$' "$heads.named") with no head), the others unread" >&2
  [[ -s $heads.named ]]
}

# The open batches' heads, shared (BATCH_HEADS_SHARE=1; off by default, and any other value: every map lists them
# itself, as before; batch-pr.yml's repository variable turns it on). A job that
# listed refs/pull/*/head (build_open_paths) publishes the heads of its list's batches, unless a shared listing under
# BATCH_HEADS_SHARE_SECONDS / 2 old was seen:
#   refs/tags/oma-open-batches/heads/<at>   files "heads" ("<sha>\trefs/pull/<n>/head" lines, as ls-remote --refs gives
#                                            them), "nohead" (the list's batches with no head then: "<n>" lines) and
#                                            "meta" ("heads at <at> count <lines> nohead <lines>"); <at>: when the listing began
# (only from a clock within 30 s of GitHub's, as the lists). Another job takes the newest such tag under
# BATCH_HEADS_SHARE_SECONDS (600) old, with the tags shared_open_batches has just read (SOB_REFS, under 300 s old; else
# one read of those tags), and fetches by name the heads of the batches of its queue that it does not hold, or that
# were updated since the shared heads were listed (_open_heads_updated: the REST list of pull requests read at map
# time, not the search index; required, it failing: listed here) or since the shared list (<queue>.updated, from
# _sob_reconcile: a push updates a pull request): a fetch of
# named refs asks GitHub for those refs only, unlike ls-remote. Over BATCH_HEADS_SHARE_REREAD (300) of them, a fetch or a
# check that fails, a tag that fails its checks or none young enough: 1 (listed here, as before). A head shared that
# moved since is at most BATCH_HEADS_SHARE_SECONDS old in the map, which is a filing-order snapshot anyway (each pass's
# map stands for the whole pass); nothing lands on it: a landing fetches and checks the pull request's own head again
# (tools/batch_pr.sh, the head before every attempt; tools/git_merge.sh verify_current_head). Nor is a file turned away
# on it: a batch whose head came from the tag ($2.tagged) is checked again before it holds a later batch's file back
# (open_blocker_first: a head force-pushed without that file since would otherwise turn the file away from both). The
# old tags go with the lists' (_sob_prune).
# 19 Dec: a site claim (build_open_paths with $3) passes $3, the batches whose description lists files, none of them the
# claim's (<map>.later), and $4, its heads deadline (SITE_HEADS_READ_SECONDS from the map's start). Such a batch new or
# updated since the shared heads is fetched by name after the others (its head, not its description, says what it holds:
# a resend adds files to an open batch, its description unchanged), and is not counted in BATCH_HEADS_SHARE_REREAD; out
# of time it is left unread ($2.unread, "<n>" lines; not taken from the tag either, whose head for it is stale), as
# the others. No step runs past $4 (the tag, the pull requests updated since, the chunk fetches,
# which had no budget of their own beyond BATCH_MAP_LS_SECONDS each, and those one at a time); past it, or past
# BATCH_HEADS_SHARE_FETCH_SECONDS, the batches not yet fetched are left unread too ($2.unread: each holds only the
# receipts it may hold), instead of listing every head here (2 x 180 s on slow GitHub): fail closed per file, not for
# the whole claim. OPEN_HEADS_FETCHED: how many heads were fetched by name; OPEN_HEADS_HIT: 1 when the deadline or
# that budget left some unread.
_heads_left() {  # $1 a step's own cap (s), $2 a deadline (epoch; 0: none): the cap, or the time left before the deadline
  # when shorter; 1 (nothing printed) when under 5 s are left
  local c=$1 l
  [[ ${2:-0} =~ ^[0-9]+$ ]] && (( ${2:-0} > 0 )) || { echo "$c"; return 0; }
  l=$(( $2 - $(date +%s) )); (( l < c )) && c=$l
  (( c >= 5 )) && echo "$c"
}
_open_heads_take() {  # $1 the queue, $2 out: the heads ("<sha>\t<ref>" lines), and $2.tagged ("<n>\t<sha>": those taken
  # from the tag, not read again by name); OPEN_HEADS_NEWEST: the newest shared heads' time seen (0: none; empty: not
  # read, or sharing off); $3, $4 (optional, a site claim): above; $5 (optional): the seconds left of a refusal's pause
  # (_map_cooldown): over 0, no head is fetched by name, those to read again are left unread. A fetch refused here (HTTP
  # 429) leaves them unread too (OPEN_HEADS_REFUSED=1): never every head listed here, one more request, for them
  local queue=$1 out=$2 refs now secs at r="refs/oma/open-heads-$$" meta n m k rc max i sat irrf=${3:-} hdl=${4:-0} tt
  local -A have=() again=() seen=() irr=() left=()
  local reread=() rlate=() specs=() hit=0 nmay cs cool=${5:-0} ref=0
  OPEN_HEADS_NEWEST=""; OPEN_HEADS_FETCHED=0; OPEN_HEADS_HIT=0
  rm -f "$out.tagged" "$out.unread"
  [[ $hdl =~ ^[0-9]+$ ]] || hdl=0
  [[ ${BATCH_HEADS_SHARE:-0} == 1 ]] || return 1
  now=$(date +%s); secs=$(_sob_n "${BATCH_HEADS_SHARE_SECONDS:-}" 600 60 3600)
  sat=${SOB_REFS_AT:-0}
  if [[ $sat =~ ^[0-9]{1,12}$ ]] && (( sat > 0 && now - sat <= 300 && sat <= now + 5 )); then
    refs=${SOB_REFS:-}
  else
    refs=$(_sob_ls 'refs/tags/oma-open-batches/heads/*' 1) || { echo "open batches map: the shared heads could not be read: listed here" >&2; return 1; }
  fi
  # (the newest, none dated ahead of this clock over 60 s)
  at=$(sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/heads/([1-9][0-9]{8,10})$#\1#p' <<< "$refs" |
    awk -v lim=$(( now + 60 )) '$1 <= lim' | sort -n | tail -1)
  OPEN_HEADS_NEWEST=${at:-0}
  [[ -n $at ]] && (( now - at < secs )) || return 1
  rm -f "$out.shared" "$out.again" "$out.nohead" "$out.updated"
  { tt=$(_heads_left 120 "$hdl") && timeout -k 5 "$tt" git -C "$WS" fetch -q --no-tags --no-filter origin "+refs/tags/oma-open-batches/heads/$at:$r" 2>/dev/null; } ||
    { echo "open batches map: the shared heads heads/$at could not be fetched: listed here" >&2; return 1; }
  # (--no-filter: this partial clone's fetches leave the files out, and each of the three was then one more read of
  # GitHub's, when read below. A file still missing is fetched there as before, so each read is time-boxed; lazy fetching
  # on whatever the caller set)
  meta=$(tt=$(_heads_left 60 "$hdl") && GIT_NO_LAZY_FETCH=0 timeout -k 5 "$tt" git -C "$WS" cat-file blob "$r:meta" 2>/dev/null) &&
    tt=$(_heads_left 120 "$hdl") && GIT_NO_LAZY_FETCH=0 timeout -k 5 "$tt" git -C "$WS" cat-file blob "$r:heads" > "$out.shared" 2>/dev/null &&
    tt=$(_heads_left 60 "$hdl") && GIT_NO_LAZY_FETCH=0 timeout -k 5 "$tt" git -C "$WS" cat-file blob "$r:nohead" > "$out.nohead" 2>/dev/null
  rc=$?; git -C "$WS" update-ref -d "$r" 2>/dev/null
  n=0; [[ -f $out.shared ]] && n=$(wc -l < "$out.shared"); m=0; [[ -f $out.nohead ]] && m=$(wc -l < "$out.nohead")
  if (( rc != 0 || n == 0 )) || [[ $meta != "heads at $at count $n nohead $m" ]] ||
     grep -qvE $'^[0-9a-f]{40}\trefs/pull/[1-9][0-9]*/head$' "$out.shared" || grep -qvE '^[1-9][0-9]*$' "$out.nohead"; then
    echo "open batches map: the shared heads heads/$at could not be read or fail their checks: listed here" >&2
    rm -f "$out.shared" "$out.nohead"; return 1
  fi
  # the batches updated since these heads were listed (from heads/<at> - 120 s), read now from the REST list of pull
  # requests (not the search index, which lags): required, as a push since (a file added to a batch) is otherwise unseen
  # until the tag is old, and another author could land that file first (<queue>.updated alone covers the list's time,
  # not the tag's, and only up to its reconcile). Not read whole: listed here.
  if ! _open_heads_updated "$at" "$hdl" "$out.updated.sha" > "$out.updated"; then
    echo "open batches map: the pull requests updated since the shared heads heads/$at could not be read: listed here" >&2
    rm -f "$out.shared" "$out.nohead" "$out.updated" "$out.updated.sha"; return 1
  fi
  # the batches whose head is read again by name: not in the shared heads (new since), or updated since they were listed
  # (read just now, or since the shared list). (one with no head then is taken as such: "nohead" in the map, as a
  # listing here would find it)
  local -A tsha=() rsha=() moved=()
  while IFS=$'\t' read -r m k; do k=${k#refs/pull/}; k=${k%/head}; have[$k]=1; tsha[$k]=$m; done < "$out.shared"
  while read -r k; do have[$k]=1; done < "$out.nohead"; rm -f "$out.nohead"
  while read -r k; do [[ $k =~ ^[1-9][0-9]*$ ]] && again[$k]=1; done < "$out.updated"; rm -f "$out.updated"
  if [[ -f $queue.updated ]]; then while read -r k; do [[ $k =~ ^[1-9][0-9]*$ ]] && again[$k]=1; done < "$queue.updated"; fi
  # (round 2) the head each updated pull request has now (the REST list's head.sha): one whose head is the shared one
  # was updated otherwise (a comment, a label, its description): its shared head is current, not read again; one whose
  # head moved since the shared heads (or new since, or no head given) is "moved" ($2.moved, "<n>" lines): pushed within
  # this tag's window, so its description may not list what it holds yet (build_open_paths: <map>.moved, unread such
  # batches hold every later receipt, tools/site_batch.sh); bounded to the batches pushed since heads/<at> - 120 s
  while read -r k m; do [[ $k =~ ^[1-9][0-9]*$ ]] && rsha[$k]=$m; done < "$out.updated.sha" 2>/dev/null; rm -f "$out.updated.sha"
  for k in "${!rsha[@]}"; do
    if [[ ${rsha[$k]} =~ ^[0-9a-f]{40}$ && ${rsha[$k]} == "${tsha[$k]:-}" ]]; then unset "again[$k]"; else moved[$k]=1; fi
  done
  { (( ${#moved[@]} == 0 )) || printf '%s\n' "${!moved[@]}" | sort -n; } > "$out.moved" || { rm -f "$out.shared" "$out.moved"; return 1; }
  if [[ -n $irrf && -s $irrf ]]; then while read -r k; do [[ $k =~ ^[1-9][0-9]*$ ]] && irr[$k]=1; done < "$irrf"; fi
  while read -r k _; do
    [[ $k =~ ^[1-9][0-9]*$ && -z ${seen[$k]:-} ]] || continue
    seen[$k]=1
    [[ -z ${have[$k]:-} || -n ${again[$k]:-} ]] || continue
    # (a site claim: a batch whose description lists none of its files is fetched after the others, above)
    if [[ -n ${irr[$k]:-} ]]; then rlate+=("$k"); else reread+=("$k"); fi
  done < "$queue"
  max=$(_sob_n "${BATCH_HEADS_SHARE_REREAD:-}" 300 0 5000)
  if (( ${#reread[@]} > max )); then
    echo "open batches map: ${#reread[@]} batches new or updated since the shared heads heads/$at (over $max): listed here" >&2
    rm -f "$out.shared"; return 1
  fi
  nmay=${#reread[@]}; reread+=("${rlate[@]}")   # (their chunks after the others': never one chunk with both)
  # (19 Dec: #160638 has no head on GitHub, refs/pull/160638/head gone; one such ref fails the whole fetch of its 50,
  # so the shared heads were dropped and every head listed here, the one ls-remote that times out when GitHub is slow:
  # every batch unread, and #160638, listing no files, held every receipt. Now a chunk that fails is fetched again one
  # ref at a time; a ref GitHub says it does not have is a batch with no head ("nohead" in the map: it cannot land, as
  # a listing here finds it); any other failure: listed here, as before)
  # The fetches one at a time end by BATCH_HEADS_SHARE_FETCH_SECONDS (180) in all: past it, listed here, as before (no
  # batch taken from the tag unread: fail closed). Negotiated from main as here (--negotiation-tip), as main's fetch.
  local -A gone=()
  local fetched=() errf="$out.fetch.err" ntips=() t1 pdl pdl0
  for t1 in ${BATCH_MAIN_REF:-refs/batch/main} HEAD; do
    GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "$t1^{commit}" > /dev/null 2>&1 && ntips+=("--negotiation-tip=$t1")
  done
  pdl0=$(date +%s); pdl=$(( pdl0 + $(_sob_n "${BATCH_HEADS_SHARE_FETCH_SECONDS:-}" 180 10 3600) ))
  (( hdl > 0 && pdl > hdl )) && pdl=$hdl   # (a site claim: the fetches one at a time end by its deadline too)
  for k in "${reread[@]}"; do specs+=("+refs/pull/$k/head:refs/batch/open/$k"); done
  local j
  for (( i = 0; i < ${#specs[@]}; i += cs )); do
    if (( cool > 0 )); then for k in "${reread[@]}"; do left[$k]=1; done; ref=1; break; fi
    cs=50; (( i < nmay && i + cs > nmay )) && cs=$(( nmay - i ))
    # (a site claim: no chunk past its deadline; the chunk and the rest unread)
    if ! tt=$(_heads_left "${BATCH_MAP_LS_SECONDS:-180}" "$hdl"); then
      for k in "${reread[@]:i}"; do left[$k]=1; done; hit=1; break
    fi
    timeout -k 5 "$tt" git -C "$WS" fetch -q --no-tags "${ntips[@]}" origin "${specs[@]:i:cs}" 2> "$errf" && continue
    rc=$?
    if _map_throttled "$errf"; then for k in "${reread[@]:i}"; do left[$k]=1; done; ref=1; OPEN_HEADS_REFUSED=1; break; fi
    # (cut by the deadline, or a site claim's fetch timed out: the chunk and the rest unread, not every head listed here)
    if (( hdl > 0 )) && { ! _heads_left 5 "$hdl" > /dev/null || (( rc == 124 || rc == 137 )); }; then
      for k in "${reread[@]:i}"; do left[$k]=1; done; hit=1; break
    fi
    # (a site claim's batches whose description lists none of its files, fetched last: a failure leaves them and the
    # rest unread, as out of time, not every head listed here for them)
    if (( i >= nmay )) && ! grep -qi "couldn't find remote ref" "$errf" 2>/dev/null; then
      for k in "${reread[@]:i}"; do left[$k]=1; done; hit=1; break
    fi
    grep -qi "couldn't find remote ref" "$errf" 2>/dev/null || {
      echo "open batches map: the heads of the batches new or updated since heads/$at could not be fetched: listed here" >&2
      rm -f "$out.shared" "$errf"; return 1; }
    for (( j = i; j < i + cs && j < ${#reread[@]}; j++ )); do
      k=${reread[j]}
      t1=$(( pdl - $(date +%s) )); (( t1 > 60 )) && t1=60
      if (( t1 < 5 && hdl > 0 )); then   # (a site claim: this one and the rest unread, not every head listed here)
        for k in "${reread[@]:j}"; do left[$k]=1; done; hit=1; break 2
      fi
      (( t1 >= 5 )) || { echo "open batches map: ERROR BUDGET EXHAUSTED: the heads new or updated since heads/$at not all fetched one by one within BATCH_HEADS_SHARE_FETCH_SECONDS ($(( pdl - pdl0 )) s): listed here" >&2
        echo "::warning title=open heads budget exhausted::per-ref head fetches ran out of BATCH_HEADS_SHARE_FETCH_SECONDS; listed here (tools/batch_lib.sh _open_heads_take)" >&2
        rm -f "$out.shared" "$errf"; return 1; }
      timeout -k 5 "$t1" git -C "$WS" fetch -q --no-tags "${ntips[@]}" origin "+refs/pull/$k/head:refs/batch/open/$k" 2> "$errf" && continue
      rc=$?
      if _map_throttled "$errf"; then for k in "${reread[@]:j}"; do left[$k]=1; done; ref=1; OPEN_HEADS_REFUSED=1; break 2; fi
      if grep -qi "couldn't find remote ref" "$errf" 2>/dev/null; then gone[$k]=1; continue; fi
      # (a late one, or a site claim's fetch that timed out, the priority ones too: this one and the rest unread)
      if (( j >= nmay )) || (( hdl > 0 && (rc == 124 || rc == 137) )); then
        for k in "${reread[@]:j}"; do left[$k]=1; done; hit=1; break 2
      fi
      echo "open batches map: the head of #$k (new or updated since heads/$at) could not be fetched: listed here" >&2
      rm -f "$out.shared" "$errf"; return 1
    done
  done
  rm -f "$errf"
  for k in "${reread[@]}"; do [[ -n ${gone[$k]:-} || -n ${left[$k]:-} ]] || fetched+=("$k"); done
  # (the batches left unread: neither fetched nor taken from the tag; build_open_paths maps them as unread)
  # (and the heads the REST list just gave for them, for _bop_rest)
  for k in "${!left[@]}"; do if [[ ${rsha[$k]:-} =~ ^[0-9a-f]{40}$ ]]; then echo "$k ${rsha[$k]}"; fi; done > "$out.known"
  { (( ${#left[@]} == 0 )) || printf '%s\n' "${!left[@]}" | sort -n; } > "$out.unread" || { rm -f "$out.shared" "$out.unread"; return 1; }
  if (( hit )); then
    j=0; for k in "${reread[@]}"; do [[ -n ${left[$k]:-} ]] && j=$(( j + 1 )); done
    echo "open batches map: ERROR BUDGET EXHAUSTED: the heads new or updated since heads/$at not all fetched by the claim's deadline (SITE_HEADS_READ_SECONDS) or within BATCH_HEADS_SHARE_FETCH_SECONDS ($(( pdl - pdl0 )) s): $j batches left unread (each holds only the files it may hold)" >&2
  fi
  (( ! ref )) || echo "open batches map: GitHub refuses fetches of heads (HTTP 429$( (( cool > 0 )) && echo ", asked again in $cool s")): ${#left[@]} batches new or updated since heads/$at left unread" >&2
  (( ${#gone[@]} == 0 )) || echo "open batches map: no head on GitHub (cannot land): #$(printf '%s\n' "${!gone[@]}" | sort -n | paste -sd' ' | sed 's/ / #/g')" >&2
  : > "$out.again" || { rm -f "$out.shared"; return 1; }
  if (( ${#fetched[@]} )); then
    git -C "$WS" for-each-ref --format='%(objectname)%09refs/pull/%(refname:lstrip=3)/head' "${fetched[@]/#/refs/batch/open/}" > "$out.again" &&
      (( $(grep -cE $'^[0-9a-f]{40}\trefs/pull/[1-9][0-9]*/head$' "$out.again") == ${#fetched[@]} )) ||
      { echo "open batches map: the heads fetched again could not be read: listed here" >&2; rm -f "$out.shared" "$out.again"; return 1; }
  fi
  # the shared heads, those read again in their place (a batch with no head now: none, whatever the tag had)
  # (and those left unread: none, whatever the tag had)
  { awk -F'\t' 'FILENAME == ARGV[1] { again[$2] = 1; next } FILENAME == ARGV[2] { gone["refs/pull/" $1 "/head"] = 1; next }
      !($2 in again) && !($2 in gone)' "$out.again" <( (( ${#gone[@]} == 0 )) || printf '%s\n' "${!gone[@]}"; cat "$out.unread") "$out.shared" && cat "$out.again"; } > "$out" &&
    awk -F'\t' 'FILENAME == ARGV[1] { again[$2] = 1; next } FILENAME == ARGV[2] { gone["refs/pull/" $1 "/head"] = 1; next }
      !($2 in again) && !($2 in gone) { k = $2; sub(/^refs\/pull\//, "", k); sub(/\/head$/, "", k); print k "\t" $1 }' \
      "$out.again" <( (( ${#gone[@]} == 0 )) || printf '%s\n' "${!gone[@]}"; cat "$out.unread") "$out.shared" > "$out.tagged" ||
    { rm -f "$out.shared" "$out.again" "$out.tagged" "$out.unread"; return 1; }
  rm -f "$out.shared" "$out.again"
  [[ -s $out.unread ]] || rm -f "$out.unread"
  OPEN_HEADS_FETCHED=${#fetched[@]}; OPEN_HEADS_HIT=$hit
  echo "open batches map: the heads shared at $(date -u -d "@$at" +%H:%M:%S) (heads/$at, $(( now - at )) s old), ${#reread[@]} read again by name (new or updated since)$( (( ${#left[@]} == 0 )) || echo ", ${#left[@]} left unread")" >&2
}
_open_heads_updated() {  # $1 when the shared heads were listed: the pull requests updated since ($1 - 120 s: the
  # clocks' slack), one number a line, read now from the REST list of pull requests (repos/<repo>/pulls, newest update
  # first), NOT the search: the search answers from an index that can lag a push by minutes, and a batch pushed since the
  # tag but not yet indexed would keep its stale head for the pass (another author could land its file first). Paged
  # back (BATCH_HEADS_SHARE_PER_PAGE, 100) until an update older than that; state=all, so a pull request closed or merged
  # meanwhile stays in the list (with state=open it would leave it, and the next page would start one later: one pull
  # request skipped). One updated while the pages are read moves to the front (it could be skipped on a later page): when
  # more than one page was read, the first page is read again and must reach back past the newest update first seen.
  # Each page tried 3 times, all within BATCH_LIST_SHARE_SYNC_SECONDS (180 s), at most BATCH_HEADS_SHARE_PAGES (10)
  # pages. 1 when it cannot be read whole (no gh or REPO, a page that fails or is malformed, too many pages, the deadline,
  # the first page not reaching back): never a partial answer (the caller then lists every head, as before). $2
  # (optional, a site claim's heads deadline, epoch: SITE_HEADS_READ_SECONDS): the deadline no later than that, and no
  # page read past it (19 Dec). $3 (optional): a file for "<number> <head sha>" lines, the head each pull request had
  # when read ("-" when the list gave none; the last read wins: page 1 read again is the newest)
  local since got u n h deadline tries w page=0 pp maxp done=0 first="" last cnt tl
  [[ $1 =~ ^[1-9][0-9]{8,10}$ && -n ${REPO:-} ]] && command -v gh > /dev/null 2>&1 || return 1
  since=$(date -u -d "@$(( $1 - 120 ))" +%Y-%m-%dT%H:%M:%SZ) || return 1
  deadline=$(( $(date +%s) + $(_sob_n "${BATCH_LIST_SHARE_SYNC_SECONDS:-}" 180 10 3600) ))
  [[ ${2:-0} =~ ^[0-9]+$ ]] && (( ${2:-0} > 0 && deadline > ${2:-0} )) && deadline=$2
  w=$(_sob_n "${BATCH_LIST_SHARE_SYNC_RETRY:-}" 20 0 600)
  pp=$(_sob_n "${BATCH_HEADS_SHARE_PER_PAGE:-}" 100 1 100); maxp=$(_sob_n "${BATCH_HEADS_SHARE_PAGES:-}" 10 1 100)
  local -A upd=() hsha=()
  _ohu_page() {  # $1 page: its "<updated_at> <number>" lines in $got (1: not read within the deadline)
    tries=0
    until tl=$(( deadline - $(date +%s) )); (( tl > 60 )) && tl=60; (( tl >= 1 )) || return 1
      got=$(timeout "$tl" gh api "repos/$REPO/pulls?state=all&sort=updated&direction=desc&per_page=$pp&page=$1" \
      --jq '.[] | "\(.updated_at) \(.number) \(.head.sha // "-")"') &&
      { [[ -z $got ]] || ! grep -qvE '^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z [1-9][0-9]* ([0-9a-f]{40}|-)$' <<< "$got"; }; do
      (( ++tries < 3 )) && (( $(date +%s) + tries * w < deadline )) || return 1
      sleep $(( tries * w ))
    done
    (( $(date +%s) <= deadline ))
  }
  while (( ! done )); do
    (( ++page <= maxp )) || return 1
    _ohu_page "$page" || return 1
    cnt=0
    while read -r u n h; do
      [[ -n $u ]] || continue
      cnt=$(( cnt + 1 )); [[ -n $first ]] || first=$u
      if [[ $u < $since ]]; then done=1; break; fi
      upd[$n]=1; [[ -n ${hsha[$n]:-} ]] || hsha[$n]=$h
    done <<< "$got"
    if (( cnt < pp )); then done=1; fi   # (the end of the list)
    if (( ! done )); then sleep "${BATCH_LIST_GAP:-2}"; fi
  done
  if (( page > 1 )); then
    # (updated while the pages were read: on the first page now, which must reach back past the newest update seen then)
    _ohu_page 1 || return 1
    cnt=0; last=""
    while read -r u n h; do
      [[ -n $u ]] || continue
      cnt=$(( cnt + 1 )); last=$u
      [[ $u < $since ]] || { upd[$n]=1; hsha[$n]=$h; }
    done <<< "$got"
    (( cnt < pp )) || [[ $last < ${first:-$since} ]] || return 1
  fi
  if [[ -n ${3:-} ]]; then
    : > "$3" || return 1
    for n in "${!upd[@]}"; do printf '%s %s\n' "$n" "${hsha[$n]:--}"; done >> "$3" || return 1
  fi
  (( ${#upd[@]} == 0 )) || printf '%s\n' "${!upd[@]}"
}
_open_heads_publish() {  # $1 the heads just listed for the queue ("<sha>\t<ref>" lines), $2 when that listing began,
  # $3 the queue: shared as refs/tags/oma-open-batches/heads/<$2>, unless the newest shared heads seen
  # (OPEN_HEADS_NEWEST) are under half of BATCH_HEADS_SHARE_SECONDS older, or were not read. Best effort: always 0
  local n b m tr c at=$2 secs nh no k
  [[ ${BATCH_HEADS_SHARE:-0} == 1 && ${OPEN_HEADS_NEWEST:-} =~ ^[0-9]+$ && $at =~ ^[1-9][0-9]{8,10}$ ]] || return 0
  secs=$(_sob_n "${BATCH_HEADS_SHARE_SECONDS:-}" 600 60 3600)
  (( at - OPEN_HEADS_NEWEST >= secs / 2 )) || return 0
  [[ -s $1 ]] || return 0
  n=$(wc -l < "$1") || return 0
  grep -qvE $'^[0-9a-f]{40}\trefs/pull/[1-9][0-9]*/head$' "$1" && return 0
  # (the queue's batches with no head in that listing)
  no=$(awk 'FILENAME == ARGV[1] { k = $2; sub(/^refs\/pull\//, "", k); sub(/\/head$/, "", k); h[k] = 1; next }
    $1 ~ /^[1-9][0-9]*$/ && !($1 in h) && !s[$1]++ { print $1 }' "$1" "$3") || return 0
  k=$(grep -c . <<< "$no")
  if ! _sob_clock_ok; then echo "open batches map: the heads not shared (this clock is not within 30 s of GitHub's, or GitHub's is unknown)" >&2; return 0; fi
  b=$(git -C "$WS" hash-object -w "$1") && m=$(printf 'heads at %s count %s nohead %s\n' "$at" "$n" "$k" | git -C "$WS" hash-object -w --stdin) &&
    nh=$( { [[ -z $no ]] || printf '%s\n' "$no"; } | git -C "$WS" hash-object -w --stdin) &&
    tr=$(printf '100644 blob %s\theads\n100644 blob %s\tmeta\n100644 blob %s\tnohead\n' "$b" "$m" "$nh" | git -C "$WS" mktree) &&
    c=$(git -C "$WS" -c user.name=batch -c user.email=batch@localhost commit-tree "$tr" -m "open batch heads listed at $at: $n") ||
    { echo "open batches map: the heads could not be shared (git)" >&2; return 0; }
  if _sob_push "$c:refs/tags/oma-open-batches/heads/$at"; then echo "open batches map: the heads of $n batches shared (heads/$at)" >&2
  else echo "open batches map: the heads could not be shared: $SOB_ERR" >&2; fi
  return 0
}

# The map itself, shared (22 Dec; unless BATCH_MAP_SHARE=0): the merger's road for one-file
# "[batch]" pull requests keeps the filing order (tools/verdict_one.sh one_file_batch_order) but reads no head, and the
# shared list only knows the files a description names (4,289 of 13,478 open batches named none). A job that has just
# built a map from a whole listing publishes it, when the newest one is over BATCH_MAP_SHARE_SECONDS (1800) old (one REST
# read, at most once in that time for a job: .map-shared in its kept store) and at most BATCH_MAP_SHARE_MISSING (200) of
# its batches were not read:
#   refs/tags/oma-open-batches/map/<at>   files "files" ("<n>\t<path>"), "read" ("<n> <head sha>": the batches whose files
#                                         are all in it), "nohead" (cannot land: "<n>") and "meta"
#                                         ("map at <at> read <lines> nohead <lines> files <lines>")
# <at>: when the map began. A batch of the list in neither file
# was not read: its files are not known. No Git read; one push, 30 s at most in a site claim, 120 s elsewhere.
_open_map_newest() {  # $1 the tags read, $2 now: the newest shared map's time (0: none)
  local at
  at=$(sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/map/([1-9][0-9]{8,10})$#\1#p' <<< "$1" |
    awk -v lim=$(( $2 + 60 )) '$1 <= lim' | sort -n | tail -1)
  echo "${at:-0}"
}
_open_map_publish() {  # $1 the map just built, $2 its queue, $3 when it began. Best effort: always 0
  local at=$3 b=() f k m tr c own refs every push=120 mark=${BATCH_MAP_KEEP:-$WS/.git/oma-open-map}/.map-shared
  own=$(head -c 10 "$mark" 2>/dev/null); [[ $own =~ ^[1-9][0-9]{8,10}$ ]] && (( own <= at )) || own=0
  every=$(_sob_n "${BATCH_MAP_SHARE_SECONDS:-}" 1800 60 86400)
  [[ ${BATCH_MAP_SHARE:-1} == 1 && $at =~ ^[1-9][0-9]{8,10}$ ]] && (( at - own >= every )) || return 0
  (( $(sort -u "$1.missing" | wc -l) <= $(_sob_n "${BATCH_MAP_SHARE_MISSING:-}" 200 0 100000) )) || return 0
  refs=$(timeout -k 5 15 gh api "repos/$REPO/git/matching-refs/tags/oma-open-batches/map" --jq '.[] | "\(.object.sha)\t\(.ref)"' 2>/dev/null) || return 0
  own=$(_open_map_newest "$refs" "$(date +%s)")
  if (( at - own < every )); then printf '%s\n' "$own" > "$mark" 2>/dev/null || :; return 0; fi   # (another job's)
  (( ${hdl:-0} > 0 )) && push=30   # (build_open_paths' own: a site claim, its lease running)
  # (read: the queue's batches with a head, not among those not read or that cannot land)
  sort -un "$1.nohead" > "$1.share.nohead" &&
    awk 'FILENAME == ARGV[1] || FILENAME == ARGV[2] { out[$1] = 1; next }
      FILENAME == ARGV[3] { n = $2; sub(/^refs\/pull\//, "", n); sub(/\/head$/, "", n); if ($1 ~ /^[0-9a-f]{40}$/) h[n] = $1; next }
      ($1 in h) && !($1 in out) && !s[$1]++ { print $1, h[$1] }' "$1.missing" "$1.nohead" "$1.heads" "$2" > "$1.share.read" &&
    awk -F'\t' 'FILENAME == ARGV[1] { split($0, f, " "); r[f[1]] = 1; next } ($2 in r) { print $2 "\t" $1 }' "$1.share.read" "$1" > "$1.share.files" &&
    [[ -s $1.share.read ]] || { rm -f "$1".share.*; return 0; }
  if (( $(stat -c %s "$1.share.files") > 40000000 )) || ! _sob_clock_ok; then
    echo "open batches map: not shared (over 40 MB, or this clock is not within 30 s of GitHub's)" >&2; rm -f "$1".share.*; return 0
  fi
  for f in files nohead read; do k=$(git -C "$WS" hash-object -w "$1.share.$f") || { rm -f "$1".share.*; return 0; }; b+=("$k"); done
  m=$(printf 'map at %s read %s nohead %s files %s\n' "$at" "$(wc -l < "$1.share.read")" "$(wc -l < "$1.share.nohead")" \
      "$(wc -l < "$1.share.files")" | git -C "$WS" hash-object -w --stdin) &&
    tr=$(printf '100644 blob %s\tfiles\n100644 blob %s\tmeta\n100644 blob %s\tnohead\n100644 blob %s\tread\n' \
      "${b[0]}" "$m" "${b[1]}" "${b[2]}" | git -C "$WS" mktree) &&
    c=$(git -C "$WS" -c user.name=batch -c user.email=batch@localhost commit-tree "$tr" -m "open batches' files at $at") ||
    { echo "open batches map: the map could not be shared (git)" >&2; rm -f "$1".share.*; return 0; }
  printf '%s\n' "$at" > "$mark" 2>/dev/null || :   # (a push that failed too: not tried again by every claim)
  if SOB_PUSH_SECONDS=$push _sob_push "$c:refs/tags/oma-open-batches/map/$at"; then echo "open batches map: shared (map/$at, $(wc -l < "$1.share.read") batches)" >&2
  else echo "open batches map: the map could not be shared: $SOB_ERR" >&2; fi
  rm -f "$1".share.*; return 0
}

# open_blocker_first <map> <path> <n>...: of the batches <n> (the map's earlier open batches with <path>, in its order),
# the first that has <path> still. The map may hold a batch's files as of a head taken from the shared heads
# (_open_heads_take: <map>.tagged, up to BATCH_HEADS_SHARE_SECONDS old and not read again unless known as updated): a
# batch force-pushed since without the file would still turn that file away from a later batch, which then closes,
# and neither lands it. So before such a batch holds a file back its head is fetched again by name (one ref,
# refs/pull/<n>/head, not a listing) and its files read: at most BATCH_HEADS_RECHECK_MAX (4) fetches a map (a pass),
# each batch's result kept in <map>.recheck for the pass's other batches; past that, one listing of every head for the
# map (<map>.recheck.ls): a head unchanged since the tag stands, a moved one is read from this checkout if it holds it.
# A batch whose head came from a listing or a fetch by name in this map is taken as the map says, as before (no
# <map>.tagged: sharing off, every head listed). Prints the batch that has it (0), nothing (1: none has it now), or the
# batch that could not be read again (2: the caller tries the file again later, never turns it away nor closes on it).
open_blocker_first() {
  local map=$1 p=$2 n st unknown=""
  shift 2
  for n in "$@"; do
    [[ $n =~ ^[1-9][0-9]*$ ]] || continue
    _open_blocker_has "$map" "$n" "$p"; st=$?
    if (( st == 0 )); then printf '%s\n' "$n"; return 0; fi
    (( st == 2 )) && [[ -z $unknown ]] && unknown=$n
  done
  [[ -z $unknown ]] && return 1
  printf '%s\n' "$unknown"; return 2
}
_open_blocker_has() {  # $1 the map, $2 the batch, $3 the path: 0 it has the file, 1 not (now), 2 cannot tell now
  local map=$1 n=$2 p=$3 sha cur how max fetched out mb
  [[ -f $map.tagged ]] || return 0
  sha=$(awk -F'\t' -v n="$n" '$1 == n { print $2; exit }' "$map.tagged")
  [[ $sha =~ ^[0-9a-f]{40}$ ]] || return 0   # (its head listed, or read by name, for this map: as the map says)
  local _bop_validation_until
  _bop_validation_until=$(_bop_rest_bound) || return 2
  _bop_blocker_left 60 > /dev/null || return 2
  cur=$(awk -F'\t' -v n="$n" '$1 == n { c = $2 } END { print c }' "$map.recheck" 2>/dev/null)
  if [[ -z $cur ]]; then
    max=$(_sob_n "${BATCH_HEADS_RECHECK_MAX:-}" 4 0 50)
    fetched=0; [[ -f $map.recheck ]] && fetched=$(awk -F'\t' '$3 == "fetch"' "$map.recheck" | wc -l)
    if (( fetched < max )); then
      how=fetch
      if _bop_git 120 -C "$WS" fetch -q --no-tags --refmap= origin "+refs/pull/$n/head:refs/batch/open/$n" 2>/dev/null; then
        cur=$(_bop_git 0 -C "$WS" rev-parse -q --verify "refs/batch/open/$n^{commit}" 2>/dev/null) || cur=unknown
      else cur=unknown; fi
    else
      how=ls
      if [[ ! -s $map.recheck.ls ]]; then
        if _bop_git "${BATCH_MAP_LS_SECONDS:-180}" -C "$WS" ls-remote --refs origin 'refs/pull/*/head' > "$map.recheck.ls.$$" 2>/dev/null &&
           [[ -s $map.recheck.ls.$$ ]]; then mv -f "$map.recheck.ls.$$" "$map.recheck.ls"
        else rm -f "$map.recheck.ls.$$"; echo failed > "$map.recheck.ls"; fi
      fi
      if [[ $(head -n 1 "$map.recheck.ls" 2>/dev/null) == failed ]]; then cur=unknown
      else
        cur=$(awk -F'\t' -v r="refs/pull/$n/head" '$2 == r { print $1; exit }' "$map.recheck.ls" 2>/dev/null)
        [[ -n $cur ]] || cur=gone   # (no head now: it cannot land, it holds nothing)
      fi
    fi
    [[ $cur =~ ^([0-9a-f]{40}|unknown|gone)$ ]] || cur=unknown
    printf '%s\t%s\t%s\n' "$n" "$cur" "$how" >> "$map.recheck" 2>/dev/null || true
    echo "open batches map: #$n's head (shared, ${sha:0:12}) checked again ($how): $([[ $cur == "$sha" ]] && echo unchanged || echo "$cur")" >&2
  fi
  _bop_blocker_left 60 > /dev/null || return 2
  case $cur in
    "$sha") return 0 ;;   # (unchanged since it was shared: the map is right)
    gone) return 1 ;;
    rest) _open_blocker_rest_has "$map" "$n" "$p"; return $? ;;
    restfail) return 2 ;;
    unknown) _open_blocker_rest "$map" "$n" "$p"; return $? ;;
  esac
  # Only pinned maps require newest-main ancestry; unpinned maps keep the
  # legacy recheck below verbatim, including when WS is shallow.
  if [[ -f $map.main ]]; then
    local map_ws=$WS map_main store
    local -x GIT_NO_LAZY_FETCH=1 GIT_NO_REPLACE_OBJECTS=1
    if store=$(_bop_main_store); then map_ws=$store; fi
    map_main=$(_open_blocker_main "$map") || return 2
    GIT_NO_LAZY_FETCH=1 _bop_git 0 -C "$map_ws" cat-file -e "$cur^{commit}" 2>/dev/null || { _open_blocker_rest "$map" "$n" "$p"; return $?; }
    mb=$(GIT_NO_LAZY_FETCH=1 _bop_git 60 -C "$map_ws" merge-base "$map_main" "$cur" 2>/dev/null) || return 2
    [[ $mb != "$map_main" ]] || return 2   # may have been pushed on a newer, unknown main
    [[ $mb != "$cur" ]] || return 1
    # Do not path-limit log: history simplification can hide a delete restored
    # by a merge. Compare the requested path against the full, NUL-delimited union.
    out=$(set -o pipefail
      GIT_NO_LAZY_FETCH=1 _bop_git 60 -C "$map_ws" log -m --no-renames --name-only --format= -z "$mb..$cur" 2>/dev/null |
        python3 -I -c 'import os, sys; print("yes" if os.fsencode(sys.argv[1]) in sys.stdin.buffer.read().split(b"\0") else "")' "$p") || { _open_blocker_rest "$map" "$n" "$p"; return $?; }
    [[ -n $out ]]; return $?
  fi
  # pushed again since: its files now, from this checkout (fetched above, or held from before)
  GIT_NO_LAZY_FETCH=1 _bop_git 0 -C "$WS" cat-file -e "$cur^{commit}" 2>/dev/null || { _open_blocker_rest "$map" "$n" "$p"; return $?; }
  mb=$(GIT_NO_LAZY_FETCH=1 _bop_git 60 -C "$WS" merge-base ${BATCH_MAIN_REF:-refs/batch/main} "$cur" 2>/dev/null) || return 2
  # (on the last commit of main here: it may be on a newer one, whose own changes that diff would show or hide)
  [[ $mb != "$(GIT_NO_LAZY_FETCH=1 _bop_git 0 -C "$WS" rev-parse -q --verify "${BATCH_MAIN_REF:-refs/batch/main}^{commit}" 2>/dev/null)" ]] || return 2
  out=$(GIT_NO_LAZY_FETCH=1 _bop_git 60 -C "$WS" diff --name-only --no-renames "$mb" "$cur" -- ":(literal)$p" 2>/dev/null) || { _open_blocker_rest "$map" "$n" "$p"; return $?; }
  [[ -n $out ]]
}

_open_blocker_main() {  # newest verified main, including the map pin and remembered main
  local main
  if [[ -f $1.main ]]; then
    read -r main < "$1.main" || return 1
    [[ $main =~ ^[0-9a-f]{40}$ ]] || return 1
    _bop_main_known "$main"
  else
    _bop_main_known
  fi
}
_open_blocker_rest_has() {
  local entry=$1.recheck.rest.$2 head main base found newest store mb identity
  local _bop_validation_until=${_bop_validation_until:-0}
  local -x GIT_NO_LAZY_FETCH=1 GIT_NO_REPLACE_OBJECTS=1
  _bop_validation_until=$(_bop_rest_bound "$_bop_validation_until") || return 2
  _bop_blocker_left 60 > /dev/null || return 2
  [[ -f $entry && -r $entry ]] || return 2
  identity=$(_bop_blocker_run 60 python3 -I "${BASH_SOURCE[0]%/*}/../.github/batch_map_rest_main.py" --blocker-entry "$entry" "$3") || return 2
  read -r head main base found <<< "$identity"
  [[ $found == 0 || $found == 1 ]] || return 2
  newest=$(_open_blocker_main "$1") || return 2
  # A different main may change the merge-base even for an unchanged head.
  # Conservatively hold; the next map may compute a fresh complete list.
  [[ $newest == "$main" ]] || return 2
  store=$(_bop_blocker_store) || return 2
  _bop_git 60 -C "$store" --shallow-file "" rev-list --count "$main" "$head" > /dev/null 2>&1 || return 2
  mb=$(_bop_git 60 -C "$store" --shallow-file "" merge-base --all "$main" "$head" 2>/dev/null) || return 2
  [[ $mb == "$base" && $mb != "$main" ]] || return 2
  _bop_blocker_left 60 > /dev/null || return 2
  return "$found"
}
_open_blocker_rest() {  # one complete REST file list (or one failure) per batch in this map
  local _bop_validation_until=${_bop_validation_until:-0}
  _bop_validation_until=$(_bop_rest_bound "$_bop_validation_until") || return 2
  _bop_blocker_left 60 > /dev/null || return 2
  _bop_main_rest_on || return 2
  local map=$1 n=$2 p=$3 main state=restfail
  # Never recheck against a main older than either the map or the newest local view.
  if main=$(_open_blocker_main "$map") &&
     _bop_main_rest 0 "$n" "$main" "$map.recheck.rest.$n" > /dev/null && [[ -f $map.recheck.rest.$n ]]; then
    state=rest
  fi
  printf '%s\t%s\trest\n' "$n" "$state" >> "$map.recheck" 2>/dev/null || true
  [[ $state == rest ]] || return 2
  _open_blocker_rest_has "$map" "$n" "$p"
}

# The kept file lists (BATCH_MAP_KEEP, the shared open-batch map): "<kept>/<head sha>" files of the form
#   oma-open-map 3 <merge-base> <R> <P>
#   roots <sha> ...             (R shas: the head's root commits, those of <merge-base>..<head> none of whose parents
#                                is in that range: every commit of the head descends from one, so main has taken one
#                                of the head's commits only if it has taken one of these)
#   <path>                      (P lines: the files the head changes against the merge-base, git diff --name-only)
#   oma-open-map end
# Written to a temporary file and renamed. The counts make a cut-off or damaged entry show (_open_map_valid). Bounded
# (BATCH_MAP_KEEP_MAX_PATHS, 1 MB, 1,000 roots), so no one batch can make the map too big to save.
_open_map_entry() {  # $1 kept dir, $2 head, $3 merge-base, $4 files (lines)
  local roots np nr t proof="" history=()
  [[ $2 =~ ^[0-9a-f]{40}$ && $3 =~ ^[0-9a-f]{40}$ ]] || return 1
  [[ ${entry_kind:-} != union ]] || history=(--shallow-file "")
  roots=$(set -o pipefail; GIT_NO_REPLACE_OBJECTS=1 GIT_NO_LAZY_FETCH=1 timeout 60 git -C "$WS" "${history[@]}" rev-list --parents "$3..$2" |
    awk '{ c[$1] = 1; line[NR] = $0 } END { for (i = 1; i <= NR; i++) { n = split(line[i], f, " "); r = 1; for (j = 2; j <= n; j++) if (f[j] in c) r = 0; if (r) print f[1] } }') || return 1
  nr=$(grep -c . <<< "$roots"); np=$(grep -c . <<< "$4")
  (( nr > 0 || np == 0 )) || return 1   # (no commit of its own: the head is on main, and changes nothing)
  # (a head beyond BATCH_MAP_KEEP_MAX_PATHS paths (20,000), 1 MB of paths or 1,000 roots is not kept: read each time)
  (( np <= ${BATCH_MAP_KEEP_MAX_PATHS:-20000} && nr <= 1000 && ${#4} <= 1000000 )) || return 1
  t=$(mktemp "$1/.entry.XXXXXX" 2>/dev/null) || return 1
  { if [[ ${map_guard:-0} == 1 ]]; then printf 'oma-open-map 5 %s %s %s %s %s\n' "$3" "$nr" "$np" "$map_main" "${entry_kind:-exact}"
    else printf 'oma-open-map 3 %s %s %s\n' "$3" "$nr" "$np"; fi
    printf 'roots%s\n' "$( [[ -z $roots ]] || printf ' %s' $roots)"
    [[ -z $4 ]] || printf '%s\n' "$4"
    printf 'oma-open-map end\n'; } > "$t" || { rm -f "$t"; return 1; }
  # A union just read from complete history can be reused in a cold checkout.
  # Bind its proof to the same temporary entry, before either file is published.
  if [[ ${entry_kind:-} == union ]]; then proof=$(_bop_whole_record "$1" "$2" "$3" yes "$t") || proof=""; fi
  mv -f "$t" "$1/$2" || { rm -f "$t"; return 1; }
  if [[ -n $proof && ! -L $1/.whole ]]; then printf '%s\n' "$proof" >> "$1/.whole" || true; fi
  return 0
}
# The heads of $2 ("<sha> <ref>" lines) whose entry in $1 can be used, one sha a line: the entry is whole (its header,
# its counts of roots and paths, its last line) and main as fetched (refs/batch/main) has its merge-base but none of
# the head's root commits (then main has none of the head's commits: the list is the one git diff would give now).
# Any other entry is read again from the head. Stale maps use the guarded validator
# below: an exact certificate alone cannot authorize a nonempty head on stale main. Fresh
# OFF keeps the legacy format; fresh guarded maps key certificates by main. With
# main fetched (main_tip) that list begins here, in $out.exact. Batched: one awk over all
# entries, one git cat-file, one update-ref, one for-each-ref --merged, each with a time limit; if any step fails, no entry is used (all are read from the heads) and
# the last line "ok" is missing.
_open_map_valid() {
  if [[ ${map_guard:-0} == 1 ]]; then _bop_map_valid "$@"; return; fi
  local kept=$1 heads=$2 f ok=1
  f=$(mktemp -d) || return 0
  ( set -o pipefail
    awk '$1 ~ /^[0-9a-f]{40}$/ { print $1 }' "$heads" | sort -u |
      while IFS= read -r h; do if [[ -f $kept/$h && -r $kept/$h && ! -L $kept/$h ]]; then printf '%s\0' "$kept/$h" || exit 1; fi; done > "$f/list" || exit 1
    [[ -s $f/list ]] || { : > "$f/good"; exit 0; }
    # "<head> <merge-base> <root> ..." for each whole entry
    xargs -0 -r awk '
      function done_() { if (cur != "" && ok && nlines == np + 3 && last == "oma-open-map end") print cur, mb, roots }
      FNR == 1 { done_(); cur = FILENAME; sub(/.*\//, "", cur); nlines = 1; last = ""
        ok = (((NF == 5 && $2 == "3") || (NF == 7 && $2 == "5" && $6 ~ /^[0-9a-f]{40}$/ && $7 == "exact")) && $1 == "oma-open-map" && $3 ~ /^[0-9a-f]{40}$/ && $4 ~ /^(0|[1-9][0-9]*)$/ && $5 ~ /^(0|[1-9][0-9]*)$/ && length($4) <= 9 && length($5) <= 9)
        mb = $3; nr = $4 + 0; np = $5 + 0; roots = ""; if (nr == 0 && (np != 0 || mb != cur)) ok = 0; next }
      { nlines++; last = $0 }
      FNR == 2 { if ($1 != "roots" || NF != nr + 1) ok = 0; for (i = 2; i <= NF; i++) { if ($i !~ /^[0-9a-f]{40}$/) ok = 0; roots = roots " " $i } next }
      FNR > 2 && FNR <= np + 2 { if ($0 == "" || index($0, "\t")) ok = 0 }
      END { done_() }' < "$f/list" > "$f/e" || exit 1
    [[ -s $f/e ]] || { : > "$f/good"; exit 0; }
    # the merge-bases and roots that are here, then which of them main has (one temporary ref each)
    awk '{ for (i = 2; i <= NF; i++) print $i }' "$f/e" | sort -u |
      GIT_NO_LAZY_FETCH=1 timeout 120 git -C "$WS" cat-file --batch-check='%(objectname) %(objecttype)' > "$f/types" || exit 1
    (( $(wc -l < "$f/types") == $(awk '{ for (i = 2; i <= NF; i++) print $i }' "$f/e" | sort -u | wc -l) )) || exit 1
    awk '$2 == "commit" { print "update refs/batch/omv/" $1 " " $1 }' "$f/types" > "$f/refs" || exit 1
    : > "$f/merged"
    if [[ -s $f/refs ]]; then
      GIT_NO_LAZY_FETCH=1 timeout 120 git -C "$WS" update-ref --stdin < "$f/refs" || exit 1
      GIT_NO_LAZY_FETCH=1 timeout 300 git -C "$WS" for-each-ref --merged=${BATCH_MAIN_REF:-refs/batch/main} --format='%(objectname)' refs/batch/omv/ > "$f/merged"; rc=$?
      sed 's/^update /delete /; s/ [0-9a-f]*$//' "$f/refs" | GIT_NO_LAZY_FETCH=1 timeout 120 git -C "$WS" update-ref --stdin || true
      (( rc == 0 )) || exit 1
    fi
    : > "$f/exact"
    if [[ -n ${main_old:-} && -f $kept/.exact && ! -L $kept/.exact ]]; then cat "$kept/.exact" > "$f/exact" || exit 1; fi
    awk -v old="${main_old:-}" 'FILENAME == ARGV[1] { m[$1] = 1; next } FILENAME == ARGV[2] { x[$1 " " $2] = 1; next }
      { if (old != "" && NF > 2) next
        if (!(old != "" && ($1 " " $2) in x) && ($2 == old || !($2 in m))) next
        for (i = 3; i <= NF; i++) if ($i in m) next; print $1, $2 }' "$f/merged" "$f/exact" "$f/e" > "$f/used" || exit 1
    if [[ -n ${main_tip:-} ]]; then
      awk -v tip="$main_tip" '$2 != tip' "$f/used" > "$out.exact" || exit 1
      awk 'FILENAME == ARGV[1] { u[$1] = 1; next } ($1 in u) && NF > 2 && !(NF == 3 && $3 == $1) { print $1, $2 }' "$f/used" "$f/e" > "$out.several" || exit 1
    fi
    awk '{ print $1 }' "$f/used" > "$f/good" || exit 1
  ) 2>/dev/null || ok=0
  git -C "$WS" for-each-ref --format='delete %(refname)' refs/batch/omv/ 2>/dev/null | git -C "$WS" update-ref --stdin 2>/dev/null
  # (the last line "ok" says the check ran to the end; without it the caller uses no entry and deletes none)
  if (( ok )) && [[ -f $f/good ]]; then cat "$f/good"; echo ok; fi
  rm -rf "$f"
  return 0
}

# Guarded entries carry atomic v5 provenance: <merge-base> <roots> <paths> <main> <exact|union>.
# Fresh v3/v5 exact lists use the merge-base/root proof regardless of their recorded main.
# On stale main, reuse needs one commit, a persisted .whole proof, or the existing local
# per-parent/no-renames coverage check. None issues a fresh exact certificate.
# V5 unions need bound coverage too: earlier writers could be shallow.
_bop_map_valid() {
  local kept=$1 heads=$2 f ok=1
  local -x GIT_NO_LAZY_FETCH=1 GIT_NO_REPLACE_OBJECTS=1
  f=$(mktemp -d) || return 0
  ( set -o pipefail
    awk '$1 ~ /^[0-9a-f]{40}$/ { print $1 }' "$heads" | sort -u |
      while IFS= read -r h; do if [[ -f $kept/$h && -r $kept/$h && ! -L $kept/$h ]]; then printf '%s\0' "$kept/$h"; fi; done > "$f/list" || exit 1
    : > "$f/good"; : > "$f/e"
    if [[ -s $f/list ]]; then
      xargs -0 -r awk '
        function done_() { if (cur != "" && ok && nlines == np + 3 && last == "oma-open-map end") print cur, mb, main, kind, roots }
        FNR == 1 { done_(); cur = FILENAME; sub(/.*\//, "", cur); nlines = 1; last = ""
          ok = ($1 == "oma-open-map" && $3 ~ /^[0-9a-f]{40}$/ && $4 ~ /^(0|[1-9][0-9]*)$/ && $5 ~ /^(0|[1-9][0-9]*)$/ && length($4) <= 9 && length($5) <= 9 &&
            ((NF == 5 && $2 == "3") || (NF == 7 && $2 == "5" && $6 ~ /^[0-9a-f]{40}$/ && ($7 == "exact" || $7 == "union"))))
          mb = $3; nr = $4 + 0; np = $5 + 0; main = ($2 == "3" ? mb : $6); kind = ($2 == "3" ? "exact" : $7); roots = ""
          if (nr == 0 && (np != 0 || mb != cur)) ok = 0; next }
        { nlines++; last = $0 }
        FNR == 2 { if ($1 != "roots" || NF != nr + 1) ok = 0; for (i = 2; i <= NF; i++) { if ($i !~ /^[0-9a-f]{40}$/) ok = 0; roots = roots " " $i }; next }
        FNR > 2 && FNR <= np + 2 { if ($0 == "" || index($0, "\t")) ok = 0 }
        END { done_() }' < "$f/list" > "$f/e" || exit 1
    fi
    # Exactness depends on merge-base and roots, not the main on which the list
    # was written. In particular a shared kept store can be ahead of this job.
    awk '{ print $2; for (i = 5; i <= NF; i++) print $i }' "$f/e" | sort -u > "$f/oids" || exit 1
    GIT_NO_LAZY_FETCH=1 timeout 120 git -C "$WS" cat-file --batch-check='%(objectname) %(objecttype)' < "$f/oids" > "$f/types" || exit 1
    [[ $(wc -l < "$f/types") == $(wc -l < "$f/oids") ]] || exit 1
    awk '$2 == "commit" { print "update refs/batch/omv/" $1 " " $1 }' "$f/types" > "$f/refs"
    : > "$f/merged"
    if [[ -s $f/refs ]]; then
      GIT_NO_LAZY_FETCH=1 timeout 120 git -C "$WS" update-ref --stdin < "$f/refs" || exit 1
      GIT_NO_LAZY_FETCH=1 timeout 300 git -C "$WS" for-each-ref --merged="$map_main" --format='%(objectname)' refs/batch/omv/ > "$f/merged" || exit 1
    fi
    : > "$f/exact"; : > "$f/whole"
    if [[ -n ${main_old:-} ]]; then
      if [[ -f $kept/.exact && ! -L $kept/.exact ]]; then
        awk 'NF == 2 || NF == 3 { print $1, $2 }' "$kept/.exact" > "$f/exact" || exit 1
      fi
      if [[ -f $kept/.whole && ! -L $kept/.whole ]]; then
        _bop_whole_records "$kept" 0 "$heads" | awk '{ print $1, $2 }' > "$f/whole" || { : > "$f/whole"; exit 1; }
      fi
    fi
    awk -v old="${main_old:-}" '
      FILENAME == ARGV[1] { m[$1] = 1; next }
      FILENAME == ARGV[2] { x[$1 " " $2] = 1; next }
      FILENAME == ARGV[3] { w[$1 " " $2] = 1; next }
      {
        if (!($2 in m)) next
        if ($4 == "union" && old == "") next
        for (i = 5; i <= NF; i++) if ($i in m) next
        kind = ($4 == "union" && !(($1 " " $2) in w) ? "check" : $4)
        if (old != "" && kind == "exact" && NF > 4) {
          # Persisted coverage or one commit needs no head objects in this job.
          # Otherwise retain the bounded local coverage check.
          if (((NF == 5 && $5 == $1) || ($1 " " $2) in w) &&
              ($2 != old || ($1 " " $2) in x)) kind = "union"
          else kind = "check"
        }
        print $1, $2, kind
      }' "$f/merged" "$f/exact" "$f/whole" "$f/e" > "$f/candidates" || exit 1
    : > "$f/used"
    local h mb kind limit
    limit=$(( $(date +%s) + ${BATCH_MAP_DIFF_SECONDS:-600} ))
    (( ${hdl:-0} == 0 || hdl >= limit )) || limit=$hdl
    while read -r h mb kind; do
      if [[ $kind == check ]]; then
        # An endpoint diff may hide a restore across a merged side branch.
        # Prove coverage locally; missing history/trees or time is not evidence.
        # No lazy fetch, path limiting, combined merge diff, or rename folding.
        _bop_union_paths "$WS" "$mb" "$h" "$limit" > "$f/paths" || continue
        awk 'FILENAME == ARGV[1] { if (FNR == 1) np = $5; if (FNR > 2 && FNR <= np + 2) p[$0] = 1; next }
          $0 != "" && !($0 in p) { bad = 1 } END { exit bad }' "$kept/$h" "$f/paths" || continue
        kind=union   # use conservatively; never issue an exact certificate
      fi
      printf '%s %s %s\n' "$h" "$mb" "$kind" >> "$f/used" || exit 1
    done < "$f/candidates"
    if [[ -n ${main_tip:-} ]]; then
      awk -v tip="$main_tip" '$2 != tip && $3 == "exact" { print $1, $2, tip }' "$f/used" > "$out.exact" || exit 1
      awk 'FILENAME == ARGV[1] { if ($3 == "exact") u[$1] = 1; next }
        ($1 in u) && NF > 4 && !(NF == 5 && $5 == $1) { print $1, $2 }' "$f/used" "$f/e" > "$out.several" || exit 1
    fi
    awk '{ print $1 }' "$f/used" > "$f/good" || exit 1
  ) 2>/dev/null || ok=0
  GIT_NO_LAZY_FETCH=1 git -C "$WS" for-each-ref --format='delete %(refname)' refs/batch/omv/ 2>/dev/null |
    GIT_NO_LAZY_FETCH=1 git -C "$WS" update-ref --stdin 2>/dev/null
  if (( ok )) && [[ -f $f/good ]]; then cat "$f/good"; echo ok; fi
  rm -rf "$f"
  return 0
}

# Complete local history only: a successful log alone can omit a shallow side
# branch, and replacement objects can hide paths. Missing commits or trees fail.
_bop_union_paths() {  # directory, merge-base, head, deadline
  local directory=$1 mb=$2 head=$3 limit=$4 left
  local -x GIT_NO_LAZY_FETCH=1 GIT_NO_REPLACE_OBJECTS=1
  left=$(_heads_left 60 "$limit") || return 1
  [[ $(timeout "$left" git -C "$directory" rev-parse --is-shallow-repository) == false ]] || return 1
  left=$(_heads_left 60 "$limit") || return 1
  timeout "$left" git -C "$directory" --shallow-file "" rev-list --count "$mb" "$head" > /dev/null 2>&1 || return 1
  left=$(_heads_left 60 "$limit") || return 1
  timeout "$left" git -C "$directory" --shallow-file "" log -m --no-renames --name-only --format= "$mb..$head"
}

# Bind coverage (including its yes/no result) to all entry bytes, head, base and
# recorded main. The end marker and checksum reject cut-off/edited records;
# legacy pairs supply no proof. Current-main/root membership is checked separately.
_bop_whole_record() {  # kept dir, head, merge-base, yes|no, optional entry snapshot
  local file=${5:-$1/$2} magic version mb nr np main kind extra digest
  [[ -f $file && ! -L $file && $2 =~ ^[0-9a-f]{40}$ && $3 =~ ^[0-9a-f]{40}$ && ( $4 == yes || $4 == no ) ]] || return 1
  read -r magic version mb nr np main kind extra < "$file" || return 1
  [[ $magic == oma-open-map && $mb == "$3" && -z $extra ]] || return 1
  if [[ $version == 3 && -z $main && -z $kind ]]; then main=$mb
  else [[ $version == 5 && $main =~ ^[0-9a-f]{40}$ && ( $kind == exact || $kind == union ) ]] || return 1; fi
  digest=$(set -o pipefail; { printf 'oma-whole 1 %s %s %s %s\n' "$2" "$3" "$main" "$4" && cat "$file"; } | git hash-object --stdin) || return 1
  printf '%s %s %s %s %s oma-whole-end\n' "$2" "$3" "$main" "$4" "$digest"
}
_bop_whole_records() {  # kept dir, optional deadline, optional heads (yes records only)
  local records _bop_validation_until=${_bop_validation_until:-0}
  _bop_validation_until=$(_bop_rest_bound "${2:-0}") || return 1
  # Buffer stdout until the entire bounded pass and its deadline recheck succeed:
  # a timeout must never expose a partially verified set to either caller.
  records=$(_bop_blocker_run 60 python3 -I - "$1" "${3:-}" <<'PY'
import hashlib
import os
import re
import stat
import sys

kept, heads = sys.argv[1:]
oid = re.compile(rb"[0-9a-f]{40}")

def fields(line):
    return re.split(rb"[ \t]+", line.rstrip(b"\n").strip(b" \t"))

wanted = None
if heads:
    with open(heads, "rb") as stream:
        wanted = {parts[0] for line in stream if (parts := fields(line))
                  and oid.fullmatch(parts[0])}

# Group before opening entries: duplicate appends cost no extra reads/hashes;
# stale-map consumers never open entries for negatives or unlisted heads.
pending = {}
with open(os.path.join(kept, ".whole"), "rb") as stream:
    for line in stream:
        parts = fields(line)
        if not line.endswith(b"\n") or len(parts) != 6:
            continue
        head, base, main, result, digest, end = parts
        if (not all(oid.fullmatch(value) for value in (head, base, main, digest))
                or result not in (b"yes", b"no") or end != b"oma-whole-end"):
            continue
        if wanted is not None and (head not in wanted or result != b"yes"):
            continue
        pending.setdefault(head, set()).add(tuple(parts))

for head, candidates in pending.items():
    try:
        fd = os.open(os.path.join(kept, head.decode("ascii")),
                     os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        with os.fdopen(fd, "rb") as stream:
            if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
                continue
            entry = stream.read()
    except OSError:
        continue
    header, newline, _ = entry.partition(b"\n")
    parts = fields(header)
    if not newline or not 3 <= len(parts) <= 7:
        continue
    magic, version, base, nr, np, main, kind = parts + [b""] * (7 - len(parts))
    if magic != b"oma-open-map":
        continue
    if version == b"3" and not main and not kind:
        main = base
    elif version != b"5" or not oid.fullmatch(main) or kind not in (b"exact", b"union"):
        continue
    checksums = {}
    for record in sorted(candidates):
        _, recorded_base, recorded_main, result, digest, _ = record
        if (recorded_base, recorded_main) != (base, main):
            continue
        if result not in checksums:
            prefix = b"oma-whole 1 " + b" ".join((head, base, main, result)) + b"\n"
            # git hash-object --stdin: SHA-1 of the blob header and exact bytes.
            checksum = hashlib.sha1(b"blob " + str(len(prefix) + len(entry)).encode("ascii") + b"\0")
            checksum.update(prefix)
            checksum.update(entry)
            checksums[result] = checksum.hexdigest().encode("ascii")
        if digest == checksums[result]:
            sys.stdout.buffer.write(b" ".join(record) + b"\n")
PY
  ) || return 1
  [[ -z $records ]] || printf '%s\n' "$records"
  return 0
}

# <kept>/.whole: <head> <base> <entry-main> <yes|no> <checksum> oma-whole-end.
# Coverage is independent of the current main while the bound entry stays intact.
# Written by the maps on main as fetched, never by a
# site claim (it has its deadline), from <map>.several. A head that is not in this clone is fetched for it, at most
# BATCH_MAP_WHOLE_MAX (100; 0: none) a map in one fetch, after all the others and never while GitHub refuses. No answer
# (not fetched, out of time) changes nothing for this map: the head's list is used as before, and it is asked again.
_bop_whole_keep() {  # $1 kept dir, $2 the map, $3 the extra object directories of $WS
  local kept=$1 out=$2 max end n sha mb ref p r last all left want=()
  local _bop_validation_until=${_bop_validation_until:-0}
  local -x GIT_NO_LAZY_FETCH=1 GIT_NO_REPLACE_OBJECTS=1 GIT_ALTERNATE_OBJECT_DIRECTORIES=$3
  [[ -n $3 ]] || unset GIT_ALTERNATE_OBJECT_DIRECTORIES
  max=$(_sob_n "${BATCH_MAP_WHOLE_MAX:-}" 100 0 1000); end=$(( $(date +%s) + 60 ))
  : > "$out.whole"
  end=$(_bop_rest_bound "$end") || return 0
  _bop_validation_until=$end
  left=$(_heads_left 60 "$end") || return 0
  if [[ -f $kept/.whole && ! -L $kept/.whole ]]; then
    _bop_whole_records "$kept" "$end" > "$out.whole" || { : > "$out.whole"; return 0; }
  fi
  awk 'FILENAME == ARGV[1] { d[$1 " " $2] = 1; next } FILENAME == ARGV[2] { if (!($1 in ref)) ref[$1] = $2; next }
    !(($1 " " $2) in d) && ($1 in ref) && !s[$1]++ { print $1, $2, ref[$1] }' "$out.whole" "$out.heads" "$out.several" > "$out.several.t" || return 1
  if [[ -s $out.several.t && $(git -C "$WS" rev-parse --is-shallow-repository) == false ]]; then
    left=$(_heads_left 60 "$end") || { : > "$out.whole"; return 0; }
    awk '{ print $1 }' "$out.several.t" | timeout "$left" git -C "$WS" cat-file --batch-check='%(objectname) %(objecttype)' > "$out.several.here" 2>/dev/null
    while read -r sha mb ref; do
      (( ${#want[@]} < max )) || break
      n=${ref#refs/pull/}; want+=("+$ref:refs/batch/open/${n%/head}")
    done < <(awk 'FILENAME == ARGV[1] { if ($2 == "commit") h[$1] = 1; next } !($1 in h)' "$out.several.here" "$out.several.t")
    if (( ${#want[@]} && ! ${refused:-0} && $(_map_cooldown "$kept") == 0 )); then
      left=$(_heads_left 60 "$end") || { : > "$out.whole"; return 0; }
      timeout "$left" git -C "$WS" fetch -q --no-tags --refmap= origin "${want[@]}" 2> "$out.several.err" ||
        { if _map_throttled "$out.several.err"; then _map_note_refused "$kept"; fi; }
    fi
    while read -r sha mb ref; do
      left=$(_heads_left 60 "$end") || break
      git -C "$WS" cat-file -e "$sha^{commit}" 2>/dev/null || continue
      cp "$kept/$sha" "$out.several.entry" || continue
      p=$(set -o pipefail; _bop_union_paths "$WS" "$mb" "$sha" "$end" 2>/dev/null | sed '/^$/d' | LC_ALL=C sort -u) || continue
      all=$(sed '1,2d;$d' "$out.several.entry" | LC_ALL=C sort -u) || continue
      last=$(LC_ALL=C comm -23 <(printf '%s\n' "$p") <(printf '%s\n' "$all")) || continue
      r=yes; [[ -z $last ]] || r=no
      _bop_whole_record "$kept" "$sha" "$mb" "$r" "$out.several.entry" >> "$out.whole" || continue
    done < "$out.several.t"
  fi
  _bop_blocker_left 60 > /dev/null || { : > "$out.whole"; return 0; }
  p=$kept/.whole.$BASHPID; { cp -f "$out.whole" "$p" && mv -f "$p" "$kept/.whole"; } 2>/dev/null || rm -f "$p"
  rm -f "$out.whole" "$out.several" "$out.several."*
  return 0
}

# The kept file lists, before the workflow saves them: only the entries of the heads in the last complete list
# (<kept>/.live, written by build_open_paths) stay, and <kept>/.nohead (dead_batches) and <kept>/.throttled
# (_map_cooldown), and nothing else (temporary files, links, directories). Prints
# "<entries> <live heads> <live heads with an entry>" (the workflow saves the map only when it covers most of them).
prune_open_map() {
  local kept=${BATCH_MAP_KEEP:-$WS/.git/oma-open-map} x entries=0 live=0 covered=0
  [[ -d $kept ]] || { echo "0 0 0"; return 0; }
  [[ -s $kept/.live && -f $kept/.live && ! -L $kept/.live ]] || rm -rf -- "$kept/.live"
  find "$kept" -mindepth 1 -maxdepth 1 -printf '%f\n' 2>/dev/null | while IFS= read -r x; do
    if [[ $x == .live || ( ( $x == .nohead || $x == .throttled || $x == .unread || $x == .heads || $x == .exact || $x == .whole || $x == .rest-discarded ) && -f $kept/$x && ! -L $kept/$x ) ]]; then continue
    elif [[ ! $x =~ ^[0-9a-f]{40}$ || ! -f $kept/$x || -L $kept/$x ]]; then rm -rf -- "${kept:?}/$x"
    elif [[ -f $kept/.live ]] && ! grep -qxF -- "$x" "$kept/.live"; then rm -f -- "$kept/$x"; fi
  done
  entries=$(find "$kept" -maxdepth 1 -type f -regextype posix-extended -regex '.*/[0-9a-f]{40}' 2>/dev/null | wc -l)
  if [[ -f $kept/.live ]]; then
    live=$(sort -u "$kept/.live" | grep -cE '^[0-9a-f]{40}$')
    covered=$(sort -u "$kept/.live" | while IFS= read -r x; do if [[ -f $kept/$x ]]; then echo; fi; done | wc -l)
  fi
  echo "$entries $live $covered"
}

# $1 file: "<number> <author> <opened>" of EVERY open batch, oldest first; $1.paths: "<number>\t<path>" for the files
# each batch's description lists in its file table (tools/oma.sh writes one: "| `proofs/x.lean` | ... |"), none for a
# batch without one. The author's word only (the map, read from the head, is the truth): used to tell which receipts an
# unread batch may hold back. Returns 1, both files empty, when the list is
# not complete (a search failed after its retries, BATCH_LIST_SECONDS ran out, a window made no progress): no part of
# it can be trusted then (a batch reopened behind the windows is only found at the end).
# GitHub's search returns at most 1,000 results per query (page 11 is an error), and offset pages over a set that changes
# while it is read skip items. So each request is its own window, opened at the last opening time seen
# (created:>=<that time>, sorted by opening, oldest first, page 1): a batch opened in that same second comes again and
# is skipped. A batch reopened, retitled or retargeted to main behind the window while the list is read would be
# missed: each of those changes its update time, so at the end the batches updated since the list began are read (in
# windows of their update time, as above: updated:>=<last update time seen>) and the ones not yet listed are added.
# Search allows 30 requests a minute: requests are spaced by BATCH_LIST_GAP
# (2 s), and a failed one is retried after 1, 2, 3 minutes (BATCH_LIST_RETRY_SLEEP, 60 s), GitHub's advice for a
# rate limit with no reset time given.
list_open_batches() {
  local out=$1 since="" got q last count n a c u rest deadline windows=0 began ulast fail="" fresh
  local -A seen=()
  : > "$out" && : > "$out.paths" || return 1
  deadline=$(( $(date +%s) + ${BATCH_LIST_SECONDS:-900} ))
  began=$(date -u -d "@$(( $(date +%s) - 120 ))" +%Y-%m-%dT%H:%M:%SZ) || return 1
  _lob_search() {  # $1 query, $2 sort -> got: "<number> <author> <opened>" (a batch), then "P <number> <path>" for each
                   # file its description lists, or "- <opened>" lines; sort updated: each line starts with the update time
    local tries=0 pre=""
    [[ $2 == updated ]] && pre='\($u) '
    until got=$(timeout 60 gh api -X GET search/issues -f q="$1" -f sort="$2" -f order=asc -f per_page=100 -f page=1 \
        --jq 'if .incomplete_results then error("incomplete search")
          else (.items[] | .number as $n | .updated_at as $u | if (.title | test("^\\s*\\[batch\\]"; "i"))
            then ("'"$pre"'\($n) \(.user.login) \(.created_at)",
              ([(.body // "") | scan("\\| `((?:proofs|reductions|statements)/[A-Za-z0-9_.\\x27-]+\\.lean)` \\|") | .[0]] | unique[] | "'"$pre"'P \($n) \(.)"))
            else "'"$pre"'- \(.created_at)" end) end'); do
      (( ++tries < 4 )) && (( $(date +%s) + tries * ${BATCH_LIST_RETRY_SLEEP:-60} < deadline )) || return 1
      sleep $(( tries * ${BATCH_LIST_RETRY_SLEEP:-60} ))
    done
  }
  _lob_take() {  # got -> new batches appended to $out (their listed files to $out.paths); count, last (the last opening
                 # time on the page)
    count=0; last=""; fresh=""
    while read -r n a c rest; do
      [[ -n $n ]] || continue
      if [[ $n == P ]]; then [[ -n $fresh && $a == "$fresh" ]] && { printf '%s\t%s\n' "$a" "$c" >> "$out.paths" || return 1; }; continue; fi
      count=$(( count + 1 )); fresh=""
      if [[ $n == - ]]; then last=$a; continue; fi
      last=$c
      [[ $n =~ ^[1-9][0-9]*$ && -z ${seen[$n]:-} ]] || continue
      seen[$n]=1; fresh=$n; printf '%s %s %s\n' "$n" "$a" "$c${rest:+ $rest}" >> "$out" || return 1
    done <<< "$got"
  }
  while :; do
    if (( ++windows > ${BATCH_LIST_WINDOWS:-500} )); then fail="over ${BATCH_LIST_WINDOWS:-500} search windows"; break; fi
    q="repo:$REPO is:pr is:open base:main in:title \"[batch]\""; [[ -z $since ]] || q="$q created:>=$since"
    _lob_search "$q" created || { fail="the search failed 4 times"; break; }
    _lob_take || return 1
    (( count >= 100 )) || break   # a short page: the end
    # a full page: the next window starts at its last opening time, which must have moved on (else over 100 pull
    # requests opened in one second would keep it in place)
    if [[ ! $last =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]]; then fail="unreadable opening time '$last'"; break; fi
    if [[ $last == "$since" ]]; then fail="over 100 pull requests opened at $last"; break; fi
    if (( $(date +%s) >= deadline )); then fail="out of time (BATCH_LIST_SECONDS)"; break; fi
    since=$last
    sleep "${BATCH_LIST_GAP:-2}"
  done
  if [[ -z $fail ]]; then
    # the batches updated since the list began (reopened, retitled, retargeted behind the window): any not listed yet.
    # In windows of their update time, which only moves forward: one updated again while this is read comes later.
    ulast=$began
    while :; do
      if (( ++windows > ${BATCH_LIST_WINDOWS:-500} )); then fail="over ${BATCH_LIST_WINDOWS:-500} search windows"; break; fi
      sleep "${BATCH_LIST_GAP:-2}"
      _lob_search "repo:$REPO is:pr is:open base:main in:title \"[batch]\" updated:>=$ulast" updated ||
        { fail="the search of updated batches failed 4 times"; break; }
      count=0; last=""; fresh=""
      while read -r u n a c rest; do
        [[ -n $u ]] || continue
        if [[ $n == P ]]; then [[ -n $fresh && $a == "$fresh" ]] && { printf '%s\t%s\n' "$a" "$c" >> "$out.paths" || return 1; }; continue; fi
        count=$(( count + 1 )); last=$u; fresh=""
        [[ $n =~ ^[1-9][0-9]*$ && -z ${seen[$n]:-} ]] || continue
        seen[$n]=1; fresh=$n; printf '%s %s %s\n' "$n" "$a" "$c${rest:+ $rest}" >> "$out" || return 1
      done <<< "$got"
      (( count >= 100 )) || break
      if [[ ! $last =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ || $last == "$ulast" ]]; then
        fail="the updated batches could not be read past $last"; break
      fi
      if (( $(date +%s) >= deadline )); then fail="out of time (BATCH_LIST_SECONDS)"; break; fi
      ulast=$last
    done
  fi
  if [[ -n $fail ]]; then : > "$out"; : > "$out.paths"; echo "open batches: $fail: list not complete" >&2; return 1; fi
  sort -s -k3,3 "$out" > "$out.t" && mv -f "$out.t" "$out"   # oldest first (a batch added at the end in its place)
}

# The open batches, listed once for every job (shared_open_batches): the loop's 6 shards, the site's lanes and their
# claims each listed all of them with GitHub's search, ~80 requests for ~8,000 batches; from 7 Dec 08:30 GitHub refused
# them (secondary rate limit), the claims died "cannot read the open batches (filing order)" and lane landings stopped.
# Now one job lists, at most once per BATCH_LIST_SHARE_SECONDS (600), and publishes the list as a tag the others read
# with git. Tags: the workflow's token may push them, and no workflow runs on them (as the credit markers); each points
# at a commit of its own with no parent and no workflow file (GitHub refuses the token a ref to a commit that carries
# workflow files):
#   refs/tags/oma-open-batches/list/<at>    a complete list, begun at <at> (epoch seconds): files queue, paths (as
#                                            list_open_batches writes $1 and $1.paths) and meta ("at <at> count <lines>")
#   refs/tags/oma-open-batches/lock/<slot>  the job listing for slot <slot> (<at> / BATCH_LIST_SHARE_SECONDS): a new tag
#                                            is refused when it exists, so one job per slot wins the right to list
# $1: as list_open_batches (its queue file, and $1.paths); sets OPEN_LIST_AT, when the list began (OPEN_LIST_LOCAL=1: listed
# by this call), what the claims take as
# SITE_OPEN_QUEUE_AT (a receipt received after it waits for the next list, tools/site_batch.sh open_listed). Each turn:
# - the newest list under BATCH_LIST_SHARE_SECONDS old: taken;
# - else, unless a listing is under way (the newest lock has no list begun after it, and is younger than a listing's
#   longest run, BATCH_LIST_SECONDS + 180: a lease), the job that takes this slot's lock lists (list_open_batches, as
#   before), publishes and uses its list. Another lock still active once this one is taken (two jobs either side of a
#   slot's edge): this one is freed and the job waits. A lister whose listing failed or could not be published deletes its
#   lock, so the next job takes over at once. Only a job whose clock agrees with GitHub's (30 s) takes the lock;
# - meanwhile the newest list under BATCH_LIST_SHARE_MAX (6600 s: under the claims' 2-hour limit) is taken, stale but safe;
# - else (none that young) the job looks again every BATCH_LIST_SHARE_POLL (20 s), up to BATCH_LIST_SHARE_WAIT (the
#   lease + 600 s; counted again from each new listing seen, up to 3 times). Then it lists by itself, unless a listing
#   is still under way: 1 then (the caller's failure path), never two full listings at once.
# - A job that cannot take a lock (its clock is off, or the lock is refused: not there after the push) and has no young
#   list lists by itself at once, as before sharing.
# A list taken from another job is brought up to date first (_sob_reconcile: the batches updated since, as
# list_open_batches reads them at its end); that search failing, the list is not used (1, as a listing that failed).
# Clocks: lists and locks dated over 60 s ahead of this clock are ignored, and a job publishes only when its clock is
# within 30 s of GitHub's (the Date of an HTTPS answer), so a fast clock cannot date a list after batches it missed.
# A list that fails its checks (meta, line count, line format) is skipped for the next older one. Tags that cannot be
# read (BATCH_LIST_SHARE_LS_TRIES tries within the wait): 1 and a warning, never a listing here (Dec 8: a job listing
# alone ran into GitHub's search limit for 15 minutes and slowed the one listing for all). BATCH_LIST_SHARE=0: no sharing. The lister deletes tags over
# BATCH_LIST_SHARE_KEEP (3600 s) old, keeping the newest list (best effort: a refused delete is logged).
_sob_n() {  # $1 value, $2 default, $3 min, $4 max: a whole number in range, else the default
  [[ ${1:-} =~ ^[0-9]{1,7}$ ]] && (( 10#$1 >= $3 && 10#$1 <= $4 )) && echo $(( 10#$1 )) || echo "$2"
}
shared_open_batches() {
  local out=$1 s max lease wmax poll now refs cands at t r L lk lt bad=" " until cap slot busy seenL="" clock="" nolock=0
  OPEN_LIST_AT=""; OPEN_LIST_LOCAL=0; SOB_REFS=""; SOB_REFS_AT=0
  : > "$out" && : > "$out.paths" || return 1   # (every return of 1 leaves both empty, as list_open_batches)
  rm -f "$out.updated"   # (the batches updated since a list taken: _sob_reconcile, for build_open_paths' shared heads)
  s=$(_sob_n "${BATCH_LIST_SHARE_SECONDS:-}" 600 60 86400); max=$(_sob_n "${BATCH_LIST_SHARE_MAX:-}" 6600 0 7000)
  lease=$(( $(_sob_n "${BATCH_LIST_SECONDS:-}" 900 1 86400) + 180 ))
  wmax=$(_sob_n "${BATCH_LIST_SHARE_WAIT:-}" $(( lease + 600 )) 0 86400); poll=$(_sob_n "${BATCH_LIST_SHARE_POLL:-}" 20 1 600)
  if [[ ${BATCH_LIST_SHARE:-1} == 0 ]]; then
    _sob_list "$out"; return
  fi
  until=$(( $(date +%s) + wmax )); cap=$(( $(date +%s) + 3 * wmax ))
  while :; do
    if ! refs=$(_sob_ls 'refs/tags/oma-open-batches/*' "$(_sob_n "${BATCH_LIST_SHARE_LS_TRIES:-}" 3 1 10)" "$until"); then
      # (not listed here: a job listing alone runs into GitHub's search limit while the others list or reconcile, and
      # slows the one listing for all, Dec 8: shard 4 listed for 15 minutes and got nothing; the caller's failure path.
      # BATCH_LIST_SHARE=0, the repository variable, turns sharing off if the tags stay unreadable)
      _sob_unread; return 1
    fi
    now=$(date +%s); SOB_REFS=$refs; SOB_REFS_AT=$now   # (the shared heads' tags too: _open_heads_take)
    # the lists, newest first: none dated ahead of this clock (over 60 s), none that failed its checks this call
    cands=$(sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/list/([1-9][0-9]{8,10})$#\1#p' <<< "$refs" |
      awk -v lim=$(( now + 60 )) '$1 <= lim' | sort -rn)
    at=""; for t in $cands; do [[ $bad == *" $t "* ]] || { at=$t; break; }; done
    if [[ -n $at ]] && (( now - at < s )); then
      _sob_take_list "$out" "$at"; r=$?
      (( r == 0 )) && return 0
      (( r == 3 )) && return 1   # (GitHub's search refused: listing here would not do better)
      (( r == 2 )) && { bad+="$at "; continue; }   # (fails its checks: the next older one)
    fi
    # a listing under way: the newest lock (slot L; none dated ahead of this clock) with no list begun after it, younger
    # than the lease
    L=$(_sob_locks "$refs" "$s" "$now" | tail -1)
    busy=0
    if [[ -n $L ]] && ! awk -v b=$(( L * s )) '$1 >= b { f = 1 } END { exit !f }' <<< "$cands"; then
      lt=$(_sob_lock_time "$L" "$s"); (( now - lt < lease )) && busy=1
    fi
    # a new listing (another lock) began since this job started waiting: the wait runs from its start (up to 3 waits)
    if (( busy )) && [[ $L != "$seenL" ]]; then
      seenL=$L; (( until < now + wmax )) && until=$(( now + wmax )); (( until <= cap )) || until=$cap
    fi
    slot=$(( now / s ))
    if (( ! busy && ! nolock )) && ! grep -qE "[[:space:]]refs/tags/oma-open-batches/lock/$slot\$" <<< "$refs"; then
      # only a clock that agrees with GitHub's takes the lock (a fast one would hold it, and could not publish)
      [[ -n $clock ]] || { if _sob_clock_ok; then clock=1; else clock=0; fi; }
      if (( ! clock )); then
        nolock=1; echo "open batches: this clock is not within 30 s of GitHub's (or GitHub's is unknown): no lock taken" >&2
      elif _sob_take "refs/tags/oma-open-batches/lock/$slot"; then
        # one lister: another lock still active (taken across a slot's edge, either side of this one; GitHub orders the
        # pushes, so the later of two sees the earlier) -> this one is freed and the job waits (both freed: both try again)
        if ! _sob_other_lock "$slot" "$s" "$lease" "$cands"; then _sob_lead "$out" "refs/tags/oma-open-batches/lock/$slot"; return; fi
        echo "open batches: another job's lock is active: lock/$slot freed, that job lists" >&2
        _sob_push ":refs/tags/oma-open-batches/lock/$slot" || echo "open batches: lock/$slot could not be freed: $SOB_ERR" >&2
        busy=1
      elif ! lk=$(_sob_ls "refs/tags/oma-open-batches/lock/$slot"); then
        _sob_unread; return 1   # (unknown whether another job took it: never a second listing)
      elif [[ -n $lk ]]; then
        busy=1   # (another job took it)
      else
        # not there after a push that failed: refused (a rule, a permission), not taken by another job
        nolock=1; echo "open batches: the lock could not be written (${SOB_ERR:-?})" >&2
      fi
    fi
    # another job lists (or this slot's lister is done): the newest list young enough, meanwhile
    for at in $cands; do
      [[ $bad == *" $at "* ]] && continue
      (( now - at < max )) || break
      _sob_take_list "$out" "$at" ", meanwhile"; r=$?
      (( r == 0 )) && return 0
      (( r == 3 )) && return 1
      (( r == 2 )) && bad+="$at "
    done
    (( nolock )) && { echo "open batches: no young shared list and no lock: listed here" >&2; break; }
    if (( $(date +%s) + poll >= until )); then
      # never beside a listing still under way (its lease): the caller's failure path instead
      (( busy )) && { echo "open batches: no shared list in the wait, a listing still under way: not listed here" >&2; return 1; }
      echo "open batches: no shared list in the wait: listed here" >&2; break
    fi
    sleep $(( poll + RANDOM % 5 ))   # (jitter: two jobs that freed their locks together do not meet again)
  done
  _sob_list "$out" || return 1
  if _sob_shrunk "$out"; then : > "$out"; : > "$out.paths"; OPEN_LIST_AT=""; OPEN_LIST_LOCAL=0; return 1; fi
  _sob_publish "$out"; return 0   # (not published: this job still has its list)
}
_sob_ls() {  # $1 a pattern, $2 tries (1), $3 by (epoch: no try but the first starts after it or runs past it): git ls-remote of
  # the tags (--tags: GitHub sends refs/tags/* only, not the pull requests' refs), each try up to
  # BATCH_LIST_SHARE_LS_SECONDS (60), BATCH_LIST_SHARE_LS_BACKOFF (10 s, more each time: git_wait) between; the output of the try
  # that succeeded only. Retried only where no lock is held (the lease counts a lister's time from its lock)
  # (after a refusal the pause is git_wait's, 60 s at least: none that fits before $3, no other try)
  local i tries=${2:-1} by=${3:-0} secs back t out err rc=1
  # (at most 60 s a try: the lease, after a lock is taken, and the claims' waits count on it)
  secs=$(_sob_n "${BATCH_LIST_SHARE_LS_SECONDS:-}" 60 5 60); back=$(_sob_n "${BATCH_LIST_SHARE_LS_BACKOFF:-}" 10 0 600)
  err=$(mktemp) || return 1
  for (( i = 1; i <= tries; i++ )); do
    t=$secs   # (the first try whole; a later one only within the time left before $3)
    if (( by && i > 1 )); then t=$(( by - $(date +%s) )); (( t > secs )) && t=$secs; (( t >= 5 )) || break; fi
    if out=$(git_told "$err" timeout -k 5 "$t" git -C "$WS" ls-remote --refs --tags origin "$1" 2>/dev/null); then
      [[ -z $out ]] || printf '%s\n' "$out"
      rc=0; break
    fi
    (( i < tries )) || break
    t=$(git_wait "$i" "$err" "$back" "$by") || break
    sleep "$t"
  done
  rm -f "$err"; return "$rc"
}
_sob_unread() {
  echo "open batches: the shared lists could not be read: not listed here" >&2
  echo "::warning title=Open batches::the shared open-batch list tags could not be read (git ls-remote): no list this time; if it lasts, set the repository variable BATCH_LIST_SHARE=0"
}
_sob_locks() {  # $1 refs, $2 slot length, $3 now: the locks' slots, oldest first, none dated ahead of this clock
  sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/lock/([1-9][0-9]{0,8})$#\1#p' <<< "$1" |
    awk -v lim=$(( ($3 + 60) / $2 )) '$1 <= lim' | sort -n
}
_sob_other_lock() {  # $1 the slot of this job's lock, $2 slot length, $3 lease, $4 the lists' times: 0 when another
  # lock is active (no list begun at or after its slot's start, younger than the lease; none dated ahead)
  local refs L now
  refs=$(_sob_ls 'refs/tags/oma-open-batches/*' 2>/dev/null) || return 0   # (unknown: wait)
  now=$(date +%s)
  for L in $(_sob_locks "$refs" "$2" "$now"); do
    (( L == $1 )) && continue
    (( now - (L + 1) * $2 >= $3 )) && continue   # (taken by its slot's end: older than the lease, no fetch)
    sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/list/([1-9][0-9]{8,10})$#\1#p' <<< "$refs" |
      awk -v b=$(( L * $2 )) '$1 >= b { f = 1 } END { exit !f }' && continue
    (( now - $(_sob_lock_time "$L" "$2") < $3 )) && return 0
  done
  return 1
}
_sob_take_list() {  # $1 out, $2 a list's time, $3 log note: fetched (1: not), checked (2: fails its checks) and brought up
  # to date (3: the search failed, the list older than BATCH_LIST_SHARE_SECONDS; younger, it is used as it is)
  local r
  _sob_fetch "$2" "$1"; r=$?; (( r == 0 )) || return "$r"
  if ! _sob_reconcile "$1" "$2"; then   # (it changes the list only once all is read)
    if (( $(date +%s) - $2 < $(_sob_n "${BATCH_LIST_SHARE_SECONDS:-}" 600 60 86400) )); then
      echo "open batches: the batches updated since the shared list list/$2 could not be read: used as it is (under BATCH_LIST_SHARE_SECONDS old)" >&2
    else
      echo "open batches: the batches updated since the shared list list/$2 could not be read: not used" >&2; : > "$1"; : > "$1.paths"; return 3
    fi
  fi
  OPEN_LIST_AT=$2
  echo "open batches: the shared list from $(date -u -d "@$2" +%H:%M:%S) ($(wc -l < "$1") batches)${3:-}" >&2
}
_sob_lock_time() {  # $1 slot, $2 slot length: when its lock was taken (its commit's time; unreadable: the slot's end)
  local r="refs/oma/open-lock-$$" t=""
  if timeout -k 5 60 git -C "$WS" fetch -q --no-tags origin "+refs/tags/oma-open-batches/lock/$1:$r" 2>/dev/null; then
    t=$(timeout -k 5 30 git -C "$WS" log -1 --format=%ct "$r" 2>/dev/null); git -C "$WS" update-ref -d "$r" 2>/dev/null
  fi
  [[ $t =~ ^[0-9]+$ ]] && (( t >= $1 * $2 && t < ($1 + 1) * $2 )) || t=$(( ($1 + 1) * $2 - 1 ))
  echo "$t"
}
_sob_lead() {  # $1 out, $2 the lock this job holds: list, publish, prune; a listing that failed, shrank (_sob_shrunk: not
  # used, a failed listing) or was not published frees the lock (the next job takes over at once, not after the lease)
  local r=1
  if _sob_list "$1"; then
    if _sob_shrunk "$1"; then : > "$1"; : > "$1.paths"; OPEN_LIST_AT=""
    else r=0; _sob_publish "$1" && { _sob_prune; return 0; }; fi
  fi
  _sob_push ":$2" || echo "open batches: the lock $2 could not be freed: $SOB_ERR" >&2
  return "$r"
}
_sob_shrunk() {  # $1 a list just made: 0 (and a warning) when it is empty after the newest shared list had over 100
  # batches, or under half of it: a search that answered too little, never shared nor used. Only against a list under
  # BATCH_LIST_SHARE_SHRINK_SECONDS (1800) old: a real drop (a sweep closing many) is taken once that list is older,
  # so the newest list is always replaced in time (meanwhile the jobs use it: it only holds more)
  local refs at r="refs/oma/open-prev-$$" prev n
  refs=$(_sob_ls 'refs/tags/oma-open-batches/list/*' 2>/dev/null) || return 1
  at=$(sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/list/([1-9][0-9]{8,10})$#\1#p' <<< "$refs" |
    awk -v lim=$(( $(date +%s) + 60 )) '$1 <= lim' | sort -n | tail -1)
  [[ -n $at ]] || return 1
  (( $(date +%s) - at < $(_sob_n "${BATCH_LIST_SHARE_SHRINK_SECONDS:-}" 1800 0 6000) )) || return 1
  timeout -k 5 60 git -C "$WS" fetch -q --no-tags origin "+refs/tags/oma-open-batches/list/$at:$r" 2>/dev/null || return 1
  prev=$(git -C "$WS" log -1 --format=%s "$r" 2>/dev/null | sed -nE 's/^open batches listed at [0-9]+: ([0-9]+)$/\1/p')
  git -C "$WS" update-ref -d "$r" 2>/dev/null
  [[ $prev =~ ^[0-9]+$ ]] || return 1
  n=$(wc -l < "$1") || return 1
  if (( (n == 0 && prev > 100) || n * 2 < prev )); then
    echo "::warning title=Open batches::list_open_batches gave $n batches, the shared list from $(date -u -d "@$at" +%H:%M) had $prev: not used nor shared"
    echo "open batches: $n listed, under half of the $prev of list/$at: not used nor shared (a failed listing)" >&2; return 0
  fi
  return 1
}
_sob_push() {  # git push of the refspecs given, with the token, as batch_pr.sh's landings; SOB_ERR: the error's last lines
  local a=() o
  [[ -n ${GH_TOKEN:-} ]] && a=(-c "http.https://github.com/.extraheader=AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)")
  o=$(timeout -k 5 "${SOB_PUSH_SECONDS:-120}" git -C "$WS" "${a[@]}" push -q origin "$@" 2>&1) && return 0
  SOB_ERR=$(printf '%s' "$o" | grep -v 'negotiation' | tail -2 | tr '\n' ' ' | cut -c1-200); return 1
}
_sob_take() {  # $1 the lock's ref: 0 when this job created it
  local e c
  e=$(git -C "$WS" hash-object -t tree -w /dev/null) &&
    c=$(git -C "$WS" -c user.name=batch -c user.email=batch@localhost commit-tree "$e" \
      -m "open batches: listing (${GITHUB_RUN_ID:-?}/${BATCH_SHARD:-${SHARD:-?}} $$ $RANDOM$RANDOM)") || return 1
  _sob_push "$c:$1"
}
_sob_list() {  # $1: listed here (list_open_batches); OPEN_LIST_AT its start, OPEN_LIST_LOCAL=1
  local at; at=$(date +%s)
  list_open_batches "$1" || return 1
  OPEN_LIST_AT=$at; OPEN_LIST_LOCAL=1
}
_sob_clock_ok() {  # this clock within 30 s of GitHub's (the Date of an HTTPS answer; unreadable: not shown, so no)
  local d g
  d=$(curl -sSI -m 15 https://github.com 2>/dev/null | tr -d '\r' | sed -nE 's/^[Dd]ate: (.*)$/\1/p' | head -1)
  [[ -n $d ]] && g=$(date -u -d "$d" +%s 2>/dev/null) || return 1
  (( $(date +%s) - g <= 30 && g - $(date +%s) <= 30 ))
}
_sob_publish() {  # $1 the list just made (OPEN_LIST_AT): published as refs/tags/oma-open-batches/list/<at> (1: not)
  local q p m tr c n
  n=$(wc -l < "$1") || return 1
  if ! _sob_clock_ok; then echo "open batches: $n listed; not shared (this clock is not within 30 s of GitHub's, or GitHub's is unknown)" >&2; return 1; fi
  q=$(git -C "$WS" hash-object -w "$1") && p=$(git -C "$WS" hash-object -w "$1.paths") &&
    m=$(printf 'at %s count %s\n' "$OPEN_LIST_AT" "$n" | git -C "$WS" hash-object -w --stdin) &&
    tr=$(printf '100644 blob %s\tmeta\n100644 blob %s\tpaths\n100644 blob %s\tqueue\n' "$m" "$p" "$q" | git -C "$WS" mktree) &&
    c=$(git -C "$WS" -c user.name=batch -c user.email=batch@localhost commit-tree "$tr" -m "open batches listed at $OPEN_LIST_AT: $n") ||
    { echo "open batches: the list could not be published (git)" >&2; return 1; }
  if _sob_push "$c:refs/tags/oma-open-batches/list/$OPEN_LIST_AT"; then echo "open batches: $n listed and shared (list/$OPEN_LIST_AT)" >&2; return 0; fi
  echo "open batches: $n listed; the list could not be shared: $SOB_ERR" >&2; return 1
}
_sob_fetch() {  # $1 a list's time, $2 out: the list fetched and checked into $2 and $2.paths (1: not fetched; 2: fails
  # its checks). The checkout is a partial clone (--filter=blob:none): --no-filter brings the three files in the same
  # read; one not fetched with the commit is fetched when read, so every read is time-boxed too
  local at=$1 out=$2 r="refs/oma/open-list-$$" meta n
  timeout -k 5 120 git -C "$WS" fetch -q --no-tags --no-filter origin "+refs/tags/oma-open-batches/list/$at:$r" 2>/dev/null || return 1
  meta=$(timeout -k 5 60 git -C "$WS" cat-file blob "$r:meta" 2>/dev/null) &&
    timeout -k 5 120 git -C "$WS" cat-file blob "$r:queue" > "$out.sob" 2>/dev/null &&
    timeout -k 5 120 git -C "$WS" cat-file blob "$r:paths" > "$out.sob.paths" 2>/dev/null ||
    { git -C "$WS" update-ref -d "$r" 2>/dev/null; rm -f "$out.sob" "$out.sob.paths"; return 1; }
  git -C "$WS" update-ref -d "$r" 2>/dev/null
  n=$(wc -l < "$out.sob")
  if [[ $meta != "at $at count $n" ]] || (( n < $(_sob_n "${BATCH_LIST_SHARE_MIN:-}" 1 0 1000000) )) ||
     grep -qvE '^[1-9][0-9]* [^ ]+ [^ ]+' "$out.sob" ||
     grep -qvE $'^[1-9][0-9]*\t[^\t]+$' "$out.sob.paths"; then
    echo "open batches: the shared list list/$at fails its checks (or is empty): not taken" >&2; rm -f "$out.sob" "$out.sob.paths"; return 2
  fi
  mv -f "$out.sob" "$out" && mv -f "$out.sob.paths" "$out.paths" || return 1
}
# $1 a list taken from another job, begun at $2: brought up to date with the open batches updated since (from $2 - 120 s),
# as list_open_batches reads them at its end: one not on it (closed while the list was made and reopened since,
# retitled or retargeted to main) is added; for each of them, on it or not, the files its description lists now
# replace those listed then (a description edited since). Each search is tried 3 times (BATCH_LIST_SHARE_SYNC_RETRY,
# 20 s, more each time), within BATCH_LIST_SHARE_SYNC_SECONDS (180). 1: not read (the list unchanged).
_sob_reconcile() {
  local out=$1 ulast got count last u n a c rest windows=0 deadline tries w
  local -A seen=() upd=()
  ulast=$(date -u -d "@$(( $2 - 120 ))" +%Y-%m-%dT%H:%M:%SZ) || return 1
  deadline=$(( $(date +%s) + $(_sob_n "${BATCH_LIST_SHARE_SYNC_SECONDS:-}" 180 10 3600) ))
  w=$(_sob_n "${BATCH_LIST_SHARE_SYNC_RETRY:-}" 20 0 600)
  while read -r n _; do [[ -n $n ]] && seen[$n]=1; done < "$out"
  : > "$out.add" || return 1
  local -A tbl=()
  while :; do
    (( ++windows <= 50 )) || return 1
    tries=0
    until got=$(timeout 60 gh api -X GET search/issues -f q="repo:$REPO is:pr is:open base:main in:title \"[batch]\" updated:>=$ulast" \
      -f sort=updated -f order=asc -f per_page=100 -f page=1 \
      --jq 'if .incomplete_results then error("incomplete search")
        else (.items[] | .number as $n | .updated_at as $u | if (.title | test("^\\s*\\[batch\\]"; "i"))
          then ("\($u) \($n) \(.user.login) \(.created_at)",
            ([(.body // "") | scan("\\| `((?:proofs|reductions|statements)/[A-Za-z0-9_.\\x27-]+\\.lean)` \\|") | .[0]] | unique[] | "\($u) P \($n) \(.)"))
          else "\($u) - \(.created_at)" end) end'); do
      (( ++tries < 3 )) && (( $(date +%s) + tries * w < deadline )) || return 1
      sleep $(( tries * w ))
    done
    count=0; last=""
    while read -r u n a c rest; do
      [[ -n $u ]] || continue
      # (a batch's line, then its files: each time a batch comes again, updated again, its files read then replace)
      if [[ $n == P ]]; then [[ $a =~ ^[1-9][0-9]*$ && -n ${upd[$a]:-} ]] && tbl[$a]+=$a$'\t'$c$'\n'; continue; fi
      count=$(( count + 1 )); last=$u
      [[ $n =~ ^[1-9][0-9]*$ ]] || continue
      upd[$n]=1; tbl[$n]=""
      [[ -z ${seen[$n]:-} ]] || continue
      seen[$n]=1; printf '%s %s %s\n' "$n" "$a" "$c" >> "$out.add" || return 1
      echo "open batches: #$n updated since the shared list: added" >&2
    done <<< "$got"
    (( count >= 100 )) || break
    [[ $last =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ && $last != "$ulast" ]] || return 1
    (( $(date +%s) < deadline )) || return 1
    ulast=$last; sleep "${BATCH_LIST_GAP:-2}"
  done
  # the updated batches' listed files: the ones read last, in place of the ones listed then
  { awk -F'\t' -v u=" ${!upd[*]} " 'index(u, " " $1 " ") == 0' "$out.paths" && printf '%s' "${tbl[@]}"; } > "$out.paths.t" &&
    cat "$out" "$out.add" | sort -s -k3,3 > "$out.t" && mv -f "$out.t" "$out" && mv -f "$out.paths.t" "$out.paths" || return 1
  rm -f "$out.add"
  # (the batches updated since, whose heads build_open_paths reads again rather than take shared: a push updates them)
  { (( ${#upd[@]} == 0 )) || printf '%s\n' "${!upd[@]}"; } > "$out.updated" || rm -f "$out.updated"
}
_sob_prune() {  # the tags over BATCH_LIST_SHARE_KEEP old, but the newest list (and the newest shared heads,
  # _open_heads_publish): deleted (best effort, one push)
  local keep s now refs newest newest_heads newest_map old=() ref t
  keep=$(_sob_n "${BATCH_LIST_SHARE_KEEP:-}" 3600 600 604800); s=$(_sob_n "${BATCH_LIST_SHARE_SECONDS:-}" 600 60 86400)
  refs=$(_sob_ls 'refs/tags/oma-open-batches/*' 2>/dev/null) || return 0
  now=$(date +%s)
  newest=$(sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/list/([1-9][0-9]{8,10})$#\1#p' <<< "$refs" |
    awk -v lim=$(( now + 60 )) '$1 <= lim' | sort -n | tail -1)
  newest_heads=$(sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/heads/([1-9][0-9]{8,10})$#\1#p' <<< "$refs" |
    awk -v lim=$(( now + 60 )) '$1 <= lim' | sort -n | tail -1)
  newest_map=$(_open_map_newest "$refs" "$now")
  while read -r _ ref; do
    if [[ $ref =~ ^refs/tags/oma-open-batches/map/([1-9][0-9]*)$ ]]; then t=${BASH_REMATCH[1]}; [[ $t == "$newest_map" ]] && continue
    elif [[ $ref =~ ^refs/tags/oma-open-batches/list/([1-9][0-9]*)$ ]]; then t=${BASH_REMATCH[1]}; [[ $t == "$newest" ]] && continue
    elif [[ $ref =~ ^refs/tags/oma-open-batches/heads/([1-9][0-9]*)$ ]]; then t=${BASH_REMATCH[1]}; [[ $t == "$newest_heads" ]] && continue
    elif [[ $ref =~ ^refs/tags/oma-open-batches/lock/([0-9]{1,9})$ ]]; then t=$(( 10#${BASH_REMATCH[1]} * s ))
    else continue; fi
    (( now - t > keep )) && old+=(":$ref")   # (one dated ahead of this clock stays: never the newest above)
  done <<< "$refs"
  (( ${#old[@]} )) || return 0
  _sob_push "${old[@]:0:200}" || echo "::warning title=Open batches::${#old[@]} old shared-list tags (refs/tags/oma-open-batches/) could not be deleted: $SOB_ERR"
  return 0
}

gap_wait_for() {  # $1 main as fetched: seconds before a landing may push (BATCH_PUSH_GAP after the last batch landing,
                  # this job's or another's: the last batch commit on main; BATCH_STARVED_GAP while the merger is starved)
  local last on w g t
  [[ ${BATCH_PUSH_GAP:-0} =~ ^[1-9][0-9]*$ ]] || { echo 0; return; }
  g=$(( 10#$BATCH_PUSH_GAP ))
  # (.github/lanes-push-gap on main, the one line "100": 100 s in place of the usual 150, for every job from its next look at
  # main on, while the merger lands: its newest group on main under BATCH_MERGER_YIELD (600) s old. Older, it is late, or
  # has nothing to land: 150, for it needs main unmoved from its fetch to its push. 150 too for no group seen, no file, or
  # anything else in it. A job given another gap keeps its own.
  # Known by the file's Git id, so nothing is read from GitHub)
  if (( g == 150 )) && [[ $(GIT_NO_LAZY_FETCH=1 git -C "$WS" ls-tree "$1" -- .github/lanes-push-gap 2>/dev/null | awk '$1 == "100644" { print $3 }') == 29d6383b52c1352e92a45875b5bb206f89139643 ]]; then
    local y=${BATCH_MERGER_YIELD:-600}
    [[ $y =~ ^[0-9]{1,5}$ ]] || y=600
    read -r _ t <<< "$(merger_group "$1")"
    if [[ ${t:-} =~ ^[0-9]{1,12}$ ]] && (( $(date +%s) - 10#$t < 10#$y )); then g=100; fi
  fi
  # (9 Dec, 14:06-14:37Z: no merger group for 31 min, 2,234 pull requests queued, while [site] landings pushed every
  # ~150-200 s from 14:20Z, once each job's yield for the 14:06:04Z group (BATCH_MERGER_YIELD, 600 s) was over. The
  # merger needs main unmoved from its fetch to its push (~90-180 s once its 180 s gap is over; ~280 s after a refused
  # push). So while its newest group on main (in main's last 200 first-parent commits) was built over BATCH_MERGER_YIELD
  # ago, landings keep BATCH_STARVED_GAP (480 s) apart across jobs, as the push gap does: the merger
  # gets windows, landings go on, fewer and larger. BATCH_STARVED_GAP=0, or BATCH_MERGER_YIELD=0: the push gap alone)
  if [[ ${BATCH_STARVED_GAP:-480} =~ ^[0-9]{1,5}$ ]] && (( 10#${BATCH_STARVED_GAP:-480} > g )) &&
     [[ ${BATCH_MERGER_YIELD:-600} =~ ^[0-9]{1,5}$ ]] && (( 10#${BATCH_MERGER_YIELD:-600} > 0 )); then
    read -r _ t <<< "$(merger_group "$1")"
    if [[ ${t:-} =~ ^[0-9]{1,12}$ ]] && (( $(date +%s) - 10#$t >= 10#${BATCH_MERGER_YIELD:-600} )); then g=$(( 10#${BATCH_STARVED_GAP:-480} )); fi
  fi
  last=$(head -c 20 "${BATCH_PUSH_STAMP:-/dev/null}" 2>/dev/null); [[ $last =~ ^[0-9]+$ ]] || last=0
  on=$(git -C "$WS" log -1 --first-parent --since=1.hour.ago --format=%ct -E --grep='^\[(batch|site)\] ' "$1" 2>/dev/null)
  [[ $on =~ ^[0-9]+$ ]] && (( on > last )) && last=$on
  w=$(( last + g - $(date +%s) )); (( w <= g )) || w=$g; (( w > 0 )) || w=0
  echo "$w"
}

# (A look's time is when its fetch of main STARTED: callers set merger_t0 before it; the group landed after the
# previous look's start, so the opening ends BATCH_MERGER_OPEN after that, not after now: a push starts at most OPEN after
# the group landed, and the merger reads main for its next group ~91 s after its push at the earliest (tools/merger_spacing.sh). BATCH_MERGER_YIELD (600) covers the
# merger's slow cycles, 180 s + up to ~180 s of fetch, build and push.)
# The merger's turn (9 Dec, 07:53:54-08:21:31Z: no pull request merged while the site lanes pushed every ~155 s): the
# merger pushes a group at most every 180 s (.github/merger-push-gap) after its last, fetching main and building the group
# from ~91 s after that at the earliest, and its push is refused when main moved since. A group's commit time is when it was built (up to
# minutes before its push), so it says nothing of when it landed; nor does the first time a job sees it, unless that job
# was looking just before (a job that slept, or just started, sees a group late). So a landing may push only in the
# BATCH_MERGER_OPEN (45) seconds after the previous look started, when this job saw a NEW merger group appear while it was polling (its previous look at
# most BATCH_MERGER_SLICE + 30 s before: the group landed within that), and checks it again right before the push
# (merger_push_ok, after the push was prepared). Otherwise it waits, BATCH_MERGER_SLICE (15) seconds at a time, for the
# next group, at most BATCH_MERGER_YIELD (600) seconds after it first saw the current one (a merger with nothing to
# merge, or stuck, holds nothing back longer); a group built over BATCH_MERGER_IDLE (1800) seconds ago: no turns (the
# merger idle since; such a group first seen late stops its yield at that cutoff). BATCH_MERGER_YIELD=0: off. Only with a push gap (BATCH_PUSH_GAP), as gap_wait_for. State per job:
# BATCH_PUSH_STAMP.merger, "<group sha> <first seen> <open until> <last look>". The merger's group: a merge on main's
# first-parent line whose subject ends in "(#<pull request>)" and is no [batch]/[site] landing, the newest among main's
# last 200 first-parent commits.
merger_params() {
  my_y=${BATCH_MERGER_YIELD:-600}; [[ $my_y =~ ^[0-9]{1,5}$ ]] || my_y=600; my_y=$(( 10#$my_y ))
  my_o=${BATCH_MERGER_OPEN:-45}; [[ $my_o =~ ^[0-9]{1,4}$ ]] || my_o=45; my_o=$(( 10#$my_o ))
  my_sl=${BATCH_MERGER_SLICE:-15}; [[ $my_sl =~ ^[1-9][0-9]{0,3}$ ]] || my_sl=15; my_sl=$(( 10#$my_sl ))
  my_idle=${BATCH_MERGER_IDLE:-1800}; [[ $my_idle =~ ^[1-9][0-9]{0,5}$ ]] || my_idle=1800; my_idle=$(( 10#$my_idle ))
  my_d=${BATCH_MERGER_DONE:-70}; [[ $my_d =~ ^[0-9]{1,4}$ ]] || my_d=70; my_d=$(( 10#$my_d ))
  (( my_o <= my_d - 10 )) || { my_o=$(( my_d - 10 )); (( my_o >= 0 )) || my_o=0; }   # (an opening leaves a push 10 s)
  my_f="${BATCH_PUSH_STAMP:-${BC:-/tmp}/push-stamp}.merger"
  (( my_y > 0 )) && [[ ${BATCH_PUSH_GAP:-0} =~ ^[1-9][0-9]*$ ]]
}
merger_group() {  # $1 main: "<sha> <commit time>" of the merger's newest group, or nothing
  git -C "$WS" log --first-parent -n 200 --format='%H %ct %P%x09%s' "$1" 2>/dev/null |
    awk -F'\t' '{ n = split($1, h, " ") } n == 4 && $2 !~ /^\[(batch|site)\] / && $2 ~ /\(#[0-9]+\)$/ { print h[1], h[2]; exit }'
}
merger_state() {  # reads $my_f into ms_sha ms_seen ms_open ms_look (decimal; nothing usable: empty / 0)
  local a b c d
  ms_sha=""; ms_seen=0; ms_open=0; ms_look=0
  [[ -r $my_f ]] || return 0
  read -r a b c d < "$my_f" 2>/dev/null || return 0
  [[ $a =~ ^[0-9a-f]{40}$ && $b =~ ^[0-9]{1,12}$ && $c =~ ^[0-9]{1,12}$ && $d =~ ^[0-9]{1,12}$ ]] || return 0
  ms_sha=$a; ms_seen=$(( 10#$b )); ms_open=$(( 10#$c )); ms_look=$(( 10#$d ))
}
merger_yield_for() {  # $1 main as fetched: seconds to wait for the merger's turn (0: none)
  local my_y my_o my_sl my_idle my_d my_f ms_sha ms_seen ms_open ms_look m t now look
  merger_params || { echo 0; return 0; }
  read -r m t <<< "$(merger_group "$1")"
  [[ $m =~ ^[0-9a-f]{40}$ && $t =~ ^[0-9]{1,12}$ ]] || { echo 0; return 0; }
  now=$(date +%s); merger_state
  look=$now; [[ ${merger_t0:-} =~ ^[0-9]{1,12}$ ]] && (( 10#$merger_t0 <= now )) && look=$(( 10#$merger_t0 ))   # (the fetch's start)
  # (the clock stepped back: what was noted is weighed again from now, no opening)
  if (( ms_seen > now || ms_look > look )); then ms_seen=$now; ms_open=0; ms_look=0; fi
  if (( now - 10#$t >= my_idle )); then ms_sha=$m; ms_seen=$now; ms_open=0
  elif [[ $ms_sha != "$m" ]]; then
    # (a new group: an opening only when this job's previous look started just before this one, so the group landed
    # after the previous look's start; it ends BATCH_MERGER_OPEN after that start)
    if (( ms_look > 0 && look - ms_look <= my_sl + 30 )); then ms_open=$(( ms_look + my_o )); else ms_open=0; fi
    ms_sha=$m; ms_seen=$now
  fi
  { printf '%s %s %s %s\n' "$ms_sha" "$ms_seen" "$ms_open" "$look" > "$my_f.$BASHPID" && mv -f "$my_f.$BASHPID" "$my_f" || rm -f "$my_f.$BASHPID"; } 2>/dev/null
  if (( now - 10#$t >= my_idle || now < ms_open || now - ms_seen >= my_y )); then echo 0; return 0; fi
  t=$(( my_y - (now - ms_seen) )); (( t <= my_sl )) || t=$my_sl
  echo "$t"
}
# merger_push_ok <main the prepared push goes on>: 0 when it may go now (checked right before the push), and
# merger_push_s: the seconds the push may take (callers cut their push's timeout to it). Inside an opening the push must
# END by BATCH_MERGER_DONE (70) seconds after the previous look's start (timeout -k 5: killed by 75, leaving GitHub ~15 s
# to finish a push already sent) (the group landed after it; the merger's next
# group reads main from ~91 s after its landing at the earliest, tools/merger_spacing.sh): a push cut there is looked for
# on main as any cut push (took_late / ls-remote). Under 10 s left: no push. Outside openings (no turns, the yield over,
# the merger idle): 150, as before.
merger_push_ok() {
  local my_y my_o my_sl my_idle my_d my_f ms_sha ms_seen ms_open ms_look m t now
  merger_push_s=150
  merger_params || return 0
  read -r m t <<< "$(merger_group "$1")"
  [[ $m =~ ^[0-9a-f]{40}$ && $t =~ ^[0-9]{1,12}$ ]] || return 0
  now=$(date +%s)
  (( now - 10#$t >= my_idle )) && return 0
  merger_state
  [[ $ms_sha == "$m" ]] || return 1   # (a group not weighed yet: merger_yield_for first)
  (( now - ms_seen >= my_y )) && return 0
  (( now < ms_open )) || return 1
  merger_push_s=$(( ms_open - my_o + my_d - now ))
  (( merger_push_s >= 10 )) || { merger_push_s=150; return 1; }
  (( merger_push_s <= 150 )) || merger_push_s=150
}

# A landing's own cap on its waits for the merger's turn: BATCH_LAND_YIELD_CAP (600) seconds from its FIRST real wait
# (land_yield_stamp), then it pushes as outside any turn (0: no cap of its own, the 90 waits' cap alone, as before).
# merger_yield_for counts its BATCH_MERGER_YIELD from the newest group it saw, so with groups ~3 min apart it never ran
# out, and a landing that missed the 45 s opening (its fetch and plan take longer) waited until the 90-wait cap, ~35 min
# (12 Dec: the site lanes, fixed by the same cap in tools/site_batch.sh: [site] 38 -> 98 files/h the next hour). No
# wait yet (an opening, a push gap, a starved or idle merger) uses none of it. land_yield_t0: the caller's, 0 per landing.
land_yield_capped() {  # 0 while this landing may still wait
  local y=${BATCH_LAND_YIELD_CAP:-600}
  [[ $y =~ ^[0-9]{1,5}$ ]] || y=600
  (( 10#$y > 0 && ${land_yield_t0:-0} > 0 )) || return 0
  (( $(date +%s) - land_yield_t0 < 10#$y ))
}
# main_tips: MAIN_TIPS, the --negotiation-tip options of a landing's fetch of main: this clone's main (refs/batch/main) and
# HEAD, those it has. Without them git offers every ref here as a "have", one per open batch (refs/batch/open/<n>,
# ~14,000), in several requests to GitHub for each fetch, while GitHub limits our requests (22 Dec, run 50950629003:
# 19 accepted files took 52 min to land). Neither ref here: no option, as before.
main_tips() {
  local t; MAIN_TIPS=()
  for t in "${BATCH_MAIN_REF:-refs/batch/main}" HEAD; do
    GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "$t^{commit}" > /dev/null 2>&1 && MAIN_TIPS+=("--negotiation-tip=$t")
  done
  return 0
}
land_yield_stamp() { (( ${land_yield_t0:-0} > 0 )) || land_yield_t0=$(date +%s); }

# review_blob <commit> <blob id>: a review file's content. Not in this clone: one Git read, cut after REVIEW_GIT_SECONDS
# (60; a refused one held a landing 21 to 28 min, four times in three lane runs, 23 Dec), then one REST read of the same
# blob, cut after 30 s and used only when its Git id is the one asked for (none with LANES_REST=0 or .github/lanes-rest-off,
# nor for 120 s after a REST read that failed). 1: not read; the caller holds the file, as for any unread flag.
review_blob() {
  local c=$1 id=$2 s=${REVIEW_GIT_SECONDS:-60} f at=0 off
  [[ $s =~ ^[1-9][0-9]{0,2}$ ]] || s=60
  if GIT_NO_LAZY_FETCH=1 "${G[@]}" cat-file -e "$id" 2>/dev/null; then GIT_NO_LAZY_FETCH=1 "${G[@]}" cat-file blob "$id"; return; fi
  timeout -k 2 "$s" "${G[@]}" cat-file -e "$id" < /dev/null && { GIT_NO_LAZY_FETCH=1 "${G[@]}" cat-file blob "$id"; return; }
  [[ ${LANES_REST:-1} == 1 && -n ${REPO:-} && $id =~ ^[0-9a-f]{40}$ && ! -e ${ROOT:-}/.github/lanes-rest-off ]] || return 1
  off=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree --name-only "$c" -- .github/lanes-rest-off 2>/dev/null) && [[ -z $off ]] || return 1
  read -r at 2>/dev/null < "$BC/review.rest-failed" || at=0
  [[ $at =~ ^[0-9]{1,12}$ ]] || at=0
  (( $(date +%s) - 10#$at >= 120 )) || return 1
  f=$(mktemp "$BC/review.XXXXXX") || return 1
  if timeout -k 2 30 gh api "repos/$REPO/git/blobs/$id" -H "Accept: application/vnd.github.raw" > "$f" 2>/dev/null < /dev/null &&
     [[ $("${G[@]}" hash-object --no-filters -- "$f" 2>/dev/null) == "$id" ]]; then
    "${G[@]}" hash-object -w --no-filters -- "$f" > /dev/null 2>&1 || :   # (kept: the next commit with the same file reads nothing)
    cat -- "$f"; rm -f -- "$f"; return 0
  fi
  rm -f -- "$f"; date +%s > "$BC/review.rest-failed"; return 1
}

# The ids flagged in the review files the merger reads (tools/flagged_hold.sh) at commit $1, one per line, in a file
# (cached per commit). Fails when a review file is in that tree but cannot be read: the batch job's blob-less clone reads
# file contents from GitHub, which fails under load, and an unreadable file must never count as "nothing flagged".
# FLAGS_CACHE_ONLY=1 (tools/site_batch.sh, a wave under its time kept for the checks here): the cache only, never a
# read of a blob (which has no time limit): not cached, it fails (unknown), so the caller's own bounded read decides.
flags_of() {
  local c out src entry json
  c=$("${G[@]}" rev-parse -q --verify "$1^{commit}") || return 1
  out="$BC/flags.$c"
  [[ -f $out ]] && { printf '%s\n' "$out"; return 0; }
  [[ ${FLAGS_CACHE_ONLY:-0} == 1 ]] && return 1
  : > "$out.tmp" || return 1
  for src in content/open_review.json content/community_review.json; do
    entry=$("${G[@]}" ls-tree "$c" -- "$src") || { rm -f "$out.tmp"; return 1; }
    [[ -n $entry ]] || continue   # not in that tree: nothing flagged there
    json=$(review_blob "$c" "$(awk '{ print $3 }' <<< "$entry")") || { rm -f "$out.tmp"; return 1; }
    jq -r '(.flagged // {}) | if type == "object" then keys[] else error("flagged is not an object") end' <<< "$json" >> "$out.tmp" ||
      { rm -f "$out.tmp"; return 1; }
  done
  mv -f "$out.tmp" "$out" && printf '%s\n' "$out"
}

flagged_on() {  # $1 commit, $2 statement id: 0 flagged, 1 not flagged, 2 unknown (the review files could not be read)
  local f
  f=$(flags_of "$1") || return 2
  grep -qxF -- "$2" "$f" && return 0
  return 1
}

# (tools/batch_pr.sh --land-group: its planned chain, $chainf, members ("<pr>:<commit>"), tip)
# group_rebase <plan's main> <main now>: the planned group's chain made again on <main now>, in seconds, when main's change
# since the plan touches none of what the plan read: the files the chain lands ($chainf), their prerequisites (their
# statements or reductions: whether they are on main, unchanged), and the review files (the flags). Each member's commit
# again with the same files, the same pull request head as second parent and the same message, on the one before
# (members, tip updated). 1: planned again (main touched one of them, or a git step failed)
group_rebase() {
  local from=$1 to=$2 ch watch p pre m n c prev idx tree msg st mode blob path dt rc out=()
  (( ${#members[@]} )) && [[ -s $chainf ]] || return 1   # (no chain to make again: planned again)
  git -C "$WS" merge-base --is-ancestor "$from" "$to" 2>/dev/null || return 1
  ch=$(git -C "$WS" diff --name-only --no-renames "$from" "$to" 2>/dev/null) || return 1
  watch=$'content/open_review.json\ncontent/community_review.json'
  while read -r p; do
    [[ -n $p ]] || continue; watch+=$'\n'"$p"$'\n'"$(catalogue_files "$p")"
    while pre=$(prerequisite_of "$p"); do watch+=$'\n'"$pre"; p=$pre; done
  done < "$chainf"
  if [[ -n $ch ]]; then
    rc=0; grep -qxF -f <(printf '%s\n' "$watch") <<< "$ch" || rc=$?
    (( rc == 1 )) || return 1   # (0: main touched what the plan read; 2: grep failed: planned again either way)
  fi
  prev=$to
  for m in "${members[@]}"; do
    n=${m%%:*}; c=${m#*:}
    # (the member's own change, read whole first: a failed or empty read is planned again, never a partial commit)
    dt=$(git -C "$WS" diff-tree -r --no-renames --no-commit-id "$c^1" "$c" 2>/dev/null) && [[ -n $dt ]] || return 1
    idx=$(mktemp "${BC}.idx.XXXXXX") || return 1
    GIT_INDEX_FILE=$idx git -C "$WS" read-tree "$prev" || { rm -f "$idx"; return 1; }
    while IFS=$'\t' read -r st path; do
      read -r _ mode _ blob st <<< "$st"
      case $st in
        A|M) GIT_INDEX_FILE=$idx git -C "$WS" update-index --add --cacheinfo "$mode,$blob,$path" || { rm -f "$idx"; return 1; } ;;
        D) GIT_INDEX_FILE=$idx git -C "$WS" update-index --force-remove -- "$path" || { rm -f "$idx"; return 1; } ;;
        *) rm -f "$idx"; return 1 ;;
      esac
    done <<< "$dt"
    # (--missing-ok: the blobs main landed meanwhile are not here in the blob-less clone, and the tree needs none of them)
    tree=$(GIT_INDEX_FILE=$idx git -C "$WS" write-tree --missing-ok) || { rm -f "$idx"; return 1; }
    rm -f "$idx"
    msg=$(git -C "$WS" log -1 --format=%B "$c") || return 1
    c=$(git -C "$WS" -c user.name="github-actions[bot]" -c user.email="41898282+github-actions[bot]@users.noreply.github.com" \
      commit-tree "$tree" -p "$prev" -p "$(git -C "$WS" rev-parse "$c^2")" -m "$msg") || return 1
    out+=("$n:$c"); prev=$c
  done
  members=("${out[@]}"); tip=$prev
  echo "$(date -u +%H:%M:%S) main moved since the plan (${from:0:10}..${to:0:10}, nothing the plan read): the chain made again on it" >&2
}
# group_open_same: 0 when every member's pull request is still open, on main, at the head it was checked at (as
# head_still_checked, read again right before the push); 1 when one was closed, retargeted or moved (planned again); 2 when
# one could not be read (the plan kept, tried again). The members are read at once, each read cut at BATCH_OPEN_READ_S
# (15 s): eight one after another outlast the merger's opening (45 s).
group_open_same() {
  local m t=${BATCH_OPEN_READ_S:-15} rc=0 pids=() ns=() wants=() st=() i dir
  (( ${#members[@]} )) || return 1
  [[ $t =~ ^[0-9]{1,3}$ ]] && (( 10#$t > 0 )) || t=15
  for m in "${members[@]}"; do   # every head first (a member that cannot be read here: planned again)
    ns+=("${m%%:*}"); wants+=("$(git -C "$WS" rev-parse --verify -q "${m#*:}^2" 2>/dev/null)") || return 1
  done
  dir=$(mktemp -d "$BC.open.XXXXXX") || return 2   # this call's own answers only
  for i in "${!ns[@]}"; do
    ( timeout -k 1 "$(( 10#$t ))" bash -c 'gh "$@"' _ api "repos/$REPO/pulls/${ns[$i]}" > "$dir/$i.part" 2> /dev/null &&
      mv -f -- "$dir/$i.part" "$dir/$i.json" ) &
    pids+=("$!")
  done
  for i in "${!pids[@]}"; do st[$i]=0; wait "${pids[$i]}" || st[$i]=$?; done
  for i in "${!ns[@]}"; do
    if (( st[i] )) || ! jq -e 'type == "object" and (.head.sha | type == "string")' "$dir/$i.json" > /dev/null 2>&1; then rc=2; continue; fi
    jq -e --arg h "${wants[$i]}" '.state == "open" and .head.sha == $h and .base.ref == "main"' "$dir/$i.json" > /dev/null || { rc=1; break; }
  done
  rm -rf -- "$dir"
  return "$rc"
}
# group_tried <tip>: notes a push about to be tried (tried+=, with the members and each member's land.try.sh as they are
# now, or that it has none); 1 when the note could not be written whole (not pushed then)
group_tried() {
  local m n d="$BC.tried.${#tried[@]}"
  rm -rf -- "$d" && mkdir -p "$d" || return 1
  printf '%s\n' "${members[@]}" > "$d/members" || return 1
  for m in "${members[@]}"; do
    n=${m%%:*}
    if [[ -f $BC.$n/land.try.sh ]]; then cp -- "$BC.$n/land.try.sh" "$d/land.try.$n.sh" || return 1
    else : > "$d/none.$n" || return 1; fi
  done
  : > "$d/whole" || return 1
  tried+=("$1")
}
# group_took_late <main>: 0 when a push tried earlier is on <main> (its answer lost): the members and records of that push
# are restored (what it pushed is what lands, is credited and reported), the newest such push first; 2 when such a push
# is on main but its records could not be restored (nothing restored: not reported as landed, left for a later pass)
group_took_late() {
  local k m n d ms=()
  for (( k = ${#tried[@]} - 1; k >= 0; k-- )); do
    git -C "$WS" merge-base --is-ancestor "${tried[$k]}" "$1" 2>/dev/null || continue
    d="$BC.tried.$k"
    { [[ -f $d/whole ]] && mapfile -t ms < "$d/members" && (( ${#ms[@]} )); } || { echo "$(date -u +%H:%M:%S) a group push tried before (${tried[$k]:0:10}) is on main, but its records are lost" >&2; return 2; }
    for m in "${ms[@]}"; do
      n=${m%%:*}
      if [[ -f $d/land.try.$n.sh ]]; then cp -- "$d/land.try.$n.sh" "$BC.$n/land.try.sh.r" || return 2
      elif [[ -f $d/none.$n ]]; then rm -f -- "$BC.$n/land.try.sh.r"
      else return 2; fi
    done
    for m in "${ms[@]}"; do
      n=${m%%:*}
      if [[ -f $d/land.try.$n.sh ]]; then mv -f -- "$BC.$n/land.try.sh.r" "$BC.$n/land.try.sh" || return 2
      else rm -f -- "$BC.$n/land.try.sh" || return 2; fi
    done
    members=("${ms[@]}"); tip=${tried[$k]}
    echo "$(date -u +%H:%M:%S) a group push tried before (${tip:0:10}) is on main: its answer was lost" >&2
    return 0
  done
  return 1
}
catalogue_files() {  # $1 a statement, reduction or proof path: its root problem's catalogue files (content/proposals/<id>.json,
  # content/physics/problems/<id>.json: the lint's extra problems, tools/lint.py), one per line; a reduction or a step
  # (<id>.R1, <id>.R1.H2, nested) maps to its root problem, as the lint reads it
  local id
  id=$(root_of "$(basename "$1" .lean)")
  printf 'content/proposals/%s.json\ncontent/physics/problems/%s.json\n' "$id" "$id"
}
catalogue_changed() {  # $1 a statement, reduction or proof path, $2 the paths changed on main (one per line): 0 when its
  # root problem's catalogue file is among them, so the lint that accepted it may not accept it now
  grep -qxF -f <(catalogue_files "$1") <<< "$2"
}
prerequisite_of() {  # the statement or reduction a submission is checked against (none for a statement)
  local p=$1 id target
  id=$(basename "$p" .lean)
  case "$p" in
    statements/*) return 1 ;;
    reductions/*)
      target=${id%.R*}
      if [[ $target =~ ^(.+\.R[0-9]+)\.H[0-9]+$ ]]; then printf 'reductions/%s.lean\n' "${BASH_REMATCH[1]}"
      else printf 'statements/%s.lean\n' "$target"; fi ;;
    proofs/*)
      if [[ $id =~ ^(.+\.R[0-9]+)\.H[0-9]+$ ]]; then printf 'reductions/%s.lean\n' "${BASH_REMATCH[1]}"
      else printf 'statements/%s.lean\n' "$id"; fi ;;
  esac
}

root_of() { local id=$1; while [[ $id =~ ^(.+)\.R[0-9]+(\.H[0-9]+)?$ ]]; do id=${BASH_REMATCH[1]}; done; printf '%s\n' "$id"; }

md_cell() {  # text safe in a table cell: no line break, pipe, backtick, mention or HTML
  printf '%s' "$1" | tr '\n\r' '  ' | sed -e 's/\\/\\\\/g' -e 's/|/\\|/g' -e "s/\`/'/g" -e 's/@/\&#64;/g' -e 's/</\&lt;/g' -e 's/>/\&gt;/g'
}

# CHECK_MEM_ALONE (default 13G): the memory cap of a check the runner runs alone (a second try, alone), where
# CHECK_MEM (6G) is the cap of checks that share it. check-proof.yml checks one file on the same 16 GB runner uncapped,
# so a proof that needs 6-13 GB is accepted there and must not fail here every time it is checked again alone.
# A value that is not a size systemd takes (as CHECK_MEM, tools/batch_check.sh sandbox()) is taken as 13G; without a
# valid CHECK_MEM (no cap) none is set.
# (tools/batch_check.sh has its own copy: it stands alone.)
alone_mem() { local m=${CHECK_MEM_ALONE:-13G}
  [[ ${CHECK_MEM:-} =~ ^([1-9][0-9]{0,14}(\.[0-9]{1,6})?[KMGT]?|[1-9][0-9]{0,2}(\.[0-9]{1,6})?%|infinity)$ ]] || { echo ""; return; }
  [[ $m =~ ^([1-9][0-9]{0,14}(\.[0-9]{1,6})?[KMGT]?|[1-9][0-9]{0,2}(\.[0-9]{1,6})?%|infinity)$ ]] || m=13G; echo "$m"; }

# --- Phase B lanes (PB4): [batch] and [site] landings through the one publisher ------------------------------------------
# .github/publisher-lanes on main: "use <expiry, epoch seconds>" turns the lanes over to the publisher until then; absent,
# "off", "shadow", unreadable or expired: the lanes push themselves, as before (byte for byte the same path). Read from
# the main the lane has just fetched (refs/batch/main or its sha), never from the job's own checkout: a rollback on main
# (delete the file) reaches every running lane at its next landing.
# publisher_lanes_on <commit of main>: 0 when the lanes go through the publisher.
# Round 8: no remote call while the switch is off. $WS is a blob-less partial clone in production: the switch's blob is
# not in it (its sparse checkout leaves .github out), and reading it fetched it from GitHub, a lazy fetch main's tools
# never make, at the first claim or landing of every job whenever the file is present (off, shadow or expired). Its
# content is read with no lazy fetch: from $WS when the blob is there, else from the job's own checkout of main
# ($ROOT/.github/publisher-lanes: the jobs that land check .github out, batch-pr.yml), believed only when its blob id is
# the one main's tree names (git hash-object: the same content).
# Round 9: never a lazy fetch at all. A switch edited on main since the job started (its blob neither here nor in the
# job's checkout) cannot be read without one (round 8 fetched it then: one GitHub fetch main's tools never make), so it
# reads as off for the rest of that job: main's behaviour (the lane pushes itself, after the decision of any row it has
# already offered); the next job reads the new switch from its own checkout. A switch turned off or removed is seen at
# once (off, or no such file in main's tree).
# Round 10 (Neon P2): renewing the switch ("use T1" -> "use T2" on main) is routine, and round 9 read the new blob as off
# for the rest of every running job (neither in the blob-less $WS nor in the job's checkout): every batch-pr shard and
# site_land job pushed its landings itself while the sole publisher was active. Now a job that STARTED under use (its own
# checkout's copy reads "use <expiry>" with the expiry after that checkout was written) never falls back to pushing on a
# switch it cannot read: it may make the one lazy fetch of the new blob (a job under use only: with the switch off,
# still zero fetches), and when that read fails too it answers 2: stop landing (the files keep their place, the landing
# is left for a later pass), never "off". A switch turned off or removed is still seen at once.
# publisher_lanes_on <commit of main>: 0 the lanes go through the publisher; 1 off; 2 unreadable in a job started under
# use: land nothing now (the callers: tools/batch_pr.sh, tools/site_batch.sh).
publisher_lanes_on() {
  local line mode exp oid f started=0 at
  [[ -n ${1:-} ]] || return 1
  f=${ROOT:-}/.github/publisher-lanes
  if [[ -n ${ROOT:-} && -f $f ]]; then
    read -r mode exp _ < "$f" || :
    at=$(stat -c %Y -- "$f" 2>/dev/null) || at=$(date +%s)
    [[ $mode == use && $exp =~ ^[0-9]{1,12}$ ]] && (( 10#$exp > at )) && started=1
  fi
  # (ls-tree first, from the trees alone: no such file costs no blob fetch in the blob-less clone)
  # (a tree not in this clone (a tree-less one): read as before, fetching it)
  line=$(GIT_NO_LAZY_FETCH=1 git -C "$WS" ls-tree "$1" -- .github/publisher-lanes 2>/dev/null) ||
    line=$(git -C "$WS" ls-tree "$1" -- .github/publisher-lanes 2>/dev/null) || return $(( started ? 2 : 1 ))
  oid=$(awk '$2 == "blob" { print $3; exit }' <<< "$line")
  [[ $oid =~ ^[0-9a-f]{40}([0-9a-f]{24})?$ ]] || return 1
  if GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file -e "$oid" 2>/dev/null; then
    line=$(GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file blob "$oid" 2>/dev/null) || return $(( started ? 2 : 1 ))
  elif [[ -n ${ROOT:-} && -f $f && $(git -C "$WS" hash-object --no-filters -- "$f" 2>/dev/null) == "$oid" ]]; then
    line=$(cat -- "$f") || return $(( started ? 2 : 1 ))
  elif (( started )); then
    # (the switch changed on main since this job started under use: its one lazy fetch; unreadable: land nothing)
    line=$(timeout -k 5 60 git -C "$WS" cat-file blob "$oid" 2>/dev/null) || return 2
  else
    line=$(GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file blob "$oid" 2>/dev/null) || return 1
  fi
  line=${line%%$'\n'*}
  read -r mode exp _ <<< "$line"
  [[ $mode == use && $exp =~ ^[0-9]{1,12}$ ]] && (( 10#$exp > $(date +%s) ))
}
# The site gate (.github/workflows/site-gate.yml, its workers tools/site_lane.sh SITE_LANE_GATE=1): .github/site-gate on
# main, "use <expiry, epoch seconds>" while the workers may claim; absent, "off", expired or unreadable: they stop.
# site_gate_on <commit of main>: 0 on, 1 off. Read from the trees alone first (no such file: no fetch at all); the blob
# from $WS, else the job's own checkout ($ROOT, when its blob id is main's), else ONE lazy fetch of that blob (a switch
# edited on main since the job started; in the clone after that, so once per edit). A read that fails: off (fail closed:
# a worker that cannot read its switch claims nothing).
site_gate_on() {
  local line mode exp oid f
  [[ -n ${1:-} ]] || return 1
  line=$(GIT_NO_LAZY_FETCH=1 git -C "$WS" ls-tree "$1" -- .github/site-gate 2>/dev/null) || return 1
  oid=$(awk '$2 == "blob" { print $3; exit }' <<< "$line")
  [[ $oid =~ ^[0-9a-f]{40}([0-9a-f]{24})?$ ]] || return 1
  f=${ROOT:-}/.github/site-gate
  if GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file -e "$oid" 2>/dev/null; then
    line=$(GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file blob "$oid" 2>/dev/null) || return 1
  elif [[ -n ${ROOT:-} && -f $f && $(git -C "$WS" hash-object --no-filters -- "$f" 2>/dev/null) == "$oid" ]]; then
    line=$(cat -- "$f") || return 1
  else
    line=$(timeout -k 5 60 git -C "$WS" cat-file blob "$oid" 2>/dev/null) || return 1
  fi
  line=${line%%$'\n'*}
  read -r mode exp _ <<< "$line"
  [[ $mode == use && $exp =~ ^[0-9]{1,12}$ ]] && (( 10#$exp > $(date +%s) ))
}
# Whose landing a commit on main is (round 7). Decided LOCALLY first, from the landing commit itself: every [batch]/[site]
# commit the sole publisher builds ends with the line "Published-by: oma-sole-publisher" (tools/writer_publish.py
# PUBLISHED_BY, lane_commit, since round 5), and no lane, nor anything else, writes that line. No publisher has ever run
# live, so no publisher landing without it exists in production (the assumption this rests on: docs/durable-publisher.md).
#   * A commit without the line is a lane's own push: main's behaviour, NO store call whatever the secret, the URL or the
#     store's health (so the switch-off path never depends on Postgres: an outage, a bad CA or a missing grant changes
#     nothing while no publisher landing is credited).
#   * A commit with the line may be the publisher's, and only the decision store says whose it is (035
#     merger_handoff.publisher_landings: "confirmed" once confirm() ran, "staged" while the attempt that pushed it is not
#     confirmed; any other commit: not the publisher's). Its ownership is REQUIRED: no secret (OMA_WRITER_PG_URL;
#     PUBLISHER_CLI in tests), a store that cannot be read, or a store that does not name itself 035 revision >= 7 with
#     publisher_landings() ("store 028", "store unknown": tools/writer_admission.py) is UNKNOWN (2): nothing is settled,
#     the site's credit stays owed, and the sweep asks again. Never "ordinary" for such a commit.
# A sweep asks the store ONCE for every line-carrying commit it is about to credit (publisher_landings_load); answers are
# kept for the run (PUB_LANDING: 0 the publisher's, 1 not, 2 unknown, asked again at the next load; and
# PUBLISHER_LANDINGS_FILE, exported by a sweep for its CREDIT_ONLY children, which then ask nothing; a sweep whose answer
# was unknown exports PUBLISHER_STORE=down, so its children do not ask either). An answer "none" from settle-items
# (staged, not confirmed yet) means not settled: the credit stays owed. (Round 6 asked the store about every commit whenever the secret was set, and took
# a missing secret or a 028-only store as "ordinary": both let a recovered publisher landing be credited unsettled, and
# made the switch-off path depend on Postgres.)
PUBLISHED_BY="Published-by: oma-sole-publisher"
declare -gA PUB_LANDING=()
publisher_store_secret() { [[ -n ${PUBLISHER_CLI:-} || -n ${OMA_WRITER_PG_URL:-} ]]; }
# publisher_line <commit>...: stdout "<commit> 0" for each commit whose message carries the PUBLISHED_BY line, "<commit>
# 1" for one that does not, "<commit> 2" for one not readable here. Local only (GIT_NO_LAZY_FETCH: never a remote call).
publisher_line() {
  local c; local -A ok=()
  while read -r c _; do ok[$c]=1; done < <(printf '%s\n' "$@" | GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file --batch-check='%(objectname) %(objecttype)' 2>/dev/null | awk '$2 == "commit"')
  local -a have=(); for c; do [[ -n ${ok[$c]:-} ]] && have+=("$c"); done
  local -A has=()
  if (( ${#have[@]} )); then
    while read -r c; do has[$c]=1; done < <(GIT_NO_LAZY_FETCH=1 git -C "$WS" log --no-walk=unsorted --format='%x01%H%n%B' "${have[@]}" 2>/dev/null |
      awk -v line="$PUBLISHED_BY" 'substr($0, 1, 1) == "\001" && length($0) == 41 { c = substr($0, 2); next } $0 == line && c != "" { print c; c = "" }')
  fi
  for c; do
    if [[ -z ${ok[$c]:-} ]]; then echo "$c 2"; elif [[ -n ${has[$c]:-} ]]; then echo "$c 0"; else echo "$c 1"; fi
  done
}
publisher_landings_load() {  # <commit>...: 0 every one's answer known (PUB_LANDING 0 or 1); 2 some unknown (PUB_LANDING 2)
  local c out first st rc=0; local -a ask=() line=(); local -A asked=()
  if [[ -z ${PUB_LANDING_FILE_READ:-} && -n ${PUBLISHER_LANDINGS_FILE:-} && -s $PUBLISHER_LANDINGS_FILE ]]; then
    while read -r c st; do [[ $c =~ ^[0-9a-f]{40}$ && $st =~ ^[01]$ ]] && PUB_LANDING[$c]=$st; done < "$PUBLISHER_LANDINGS_FILE"
  fi
  PUB_LANDING_FILE_READ=1
  # (an unknown answer, 2, is asked again at the next load: the store may answer by then)
  for c; do [[ $c =~ ^[0-9a-f]{40}$ && ${PUB_LANDING[$c]:-2} == 2 ]] && ask+=("$c"); done
  if (( ${#ask[@]} )); then
    # 1. locally: a commit without the line is a lane's own (main's behaviour, nothing asked)
    while read -r c st; do
      case $st in 0) line+=("$c") ;; 1) PUB_LANDING[$c]=1 ;; *) PUB_LANDING[$c]=2 ;; esac
    done < <(publisher_line "${ask[@]}")
    # 2. the line-carrying ones: the store's answer is required (no secret, a store not readable, or not 035 rev >= 7:
    # unknown). (down: a sweep whose question failed; 028 / unknown: the store's schema, kept for the run)
    if (( ${#line[@]} )); then
      for c in "${line[@]}"; do PUB_LANDING[$c]=2; asked[$c]=1; done
      if publisher_store_secret && ! [[ ${PUBLISHER_STORE:-} =~ ^(down|028|unknown)$ ]]; then
        if out=$(printf '%s\n' "${line[@]}" | sort -u | lane_cli publisher-landings 2>/dev/null); then
          first=$(head -1 <<< "$out")
          case $first in
            "store 035") export PUBLISHER_STORE=035
              for c in "${line[@]}"; do PUB_LANDING[$c]=1; done
              while read -r c st; do [[ $c =~ ^[0-9a-f]{40}$ && $st =~ ^(confirmed|staged)$ && -n ${asked[$c]:-} ]] && PUB_LANDING[$c]=0; done < <(tail -n +2 <<< "$out") ;;
            "store 028") export PUBLISHER_STORE=028 ;;
            "store unknown") export PUBLISHER_STORE=unknown ;;
          esac
        fi
      fi
    fi
    if [[ -n ${PUBLISHER_LANDINGS_FILE:-} ]]; then   # (known answers only: a child asks about an unknown one again)
      for c in "${ask[@]}"; do [[ ${PUB_LANDING[$c]} == 2 ]] || printf '%s %s\n' "$c" "${PUB_LANDING[$c]}"; done >> "$PUBLISHER_LANDINGS_FILE" 2>/dev/null || :
    fi
  fi
  for c; do [[ $c =~ ^[0-9a-f]{40}$ && ${PUB_LANDING[$c]:-2} == 2 ]] && rc=2; done
  return $rc
}
# publisher_landing <commit>: 0 the publisher's (its store credit is settled by the lane that credits it), 1 not (a lane's
# own push: nothing asks the store), 2 unknown (a line-carrying commit whose owner the store did not answer for: the
# caller decides nothing: no settle, the credit stays owed)
publisher_landing() {
  local c=${1:-}
  [[ $c =~ ^[0-9a-f]{40}$ ]] || return 1
  [[ ${PUB_LANDING[$c]:-2} != 2 ]] || publisher_landings_load "$c"
  return "${PUB_LANDING[$c]:-2}"
}
# settle_answers_ok: stdin, settle-items' "<commit> <key> <answer>" lines; stdout "<commit> <key>" of every row whose
# answer is settled or partial (every named file of it is settled then). "none" (the row not confirmed yet: staged
# only; or a named file not a file of that row landed there: round 12, nothing settled) or no answer is not settled.
settle_answers_ok() { awk '$1 ~ /^[0-9a-f]{40}$/ && $2 ~ /^[0-9]+$/ && ($3 == "settled" || $3 == "partial") { print $1, $2 }'; }
# final_answers_ok: the same for finalize-items' answers (final or partial)
final_answers_ok() { awk '$1 ~ /^[0-9a-f]{40}$/ && $2 ~ /^[0-9]+$/ && ($3 == "final" || $3 == "partial") { print $1, $2 }'; }
# receipt_landed_in <git dir> <commit> <seq> <path> <entry hash or -> <blob or ->: 0 when <commit> is this receipt's
# own landing (round 12): its message carries the receipt's Receipt: line (its number and path, and its entry hash when
# the receipt has one), its tree holds the file (that blob, when given) and the commit changed the file against its first
# parent. Bytes at the path alone are never a landing: an earlier commit may have brought the same blob, and a commit
# that lands other receipts still holds it (a19d591 took a returned receipt as landed so: credit to the wrong claim).
receipt_landed_in() {
  local g=$1 c=$2 s=$3 p=$4 e=${5:--} b=${6:--} m at pa
  m=$(git -C "$g" log -1 --format=%B "$c" 2>/dev/null) || return 1
  awk -v s="$s" -v p="$p" -v e="$e" '$1 == "Receipt:" && $2 == s && $3 == p && (e == "-" || $5 == e) { f = 1 } END { exit !f }' <<< "$m" || return 1
  at=$(git -C "$g" rev-parse -q --verify "$c:$p" 2>/dev/null) || return 1
  [[ $b == - || $at == "$b" ]] || return 1
  pa=$(git -C "$g" rev-parse -q --verify "$c^1:$p" 2>/dev/null) || pa=""
  [[ $pa != "$at" ]]
}
# The decision store's CLI (tools/writer_admission.py, track A: offer-lane and wait), or PUBLISHER_CLI (a command, for
# tests). Its stderr goes to the lane's log.
lane_cli() {
  if [[ -n ${PUBLISHER_CLI:-} ]]; then $PUBLISHER_CLI "$@"
  else python3 -I "${ROOT:-.}/tools/writer_admission.py" "$@"; fi
}
# lane_offer_wait <lane> <ref_key> <head> <filing_at ISO> <request.json> <seconds>: the row offered, then its decision
# waited for, at most <seconds> (BATCH_LANE_WAIT / SITE_LANE_WAIT, 1200). Prints ONE line:
#   merged <commit>     the publisher landed the row in <commit> (on main)
#   returned <reason>   decided not landed (a member failed its inputs at current main, the same path filed earlier...):
#                       the lane plans again on the new main
#   timeout             offered, not decided in time: the row stays in the store (a later offer of the same key, or the
#                       outbox's replay, reads its decision)
#   refused <what>      not offered: full | closed | retry (admission closed or the store full: the lane keeps its work
#                       and tries again later, exactly as after a refused push) | error (the CLI failed)
# conflict (the key is in the store already with other inputs) and merged (decided already) are waited on: the row that
# is in the store is the one that lands, and the wait reads it.
lane_offer_wait() {
  local lane=$1 key=$2 head=$3 at=$4 req=$5 budget=$6 d
  if [[ ${OMA_PUBLISHER_MIRROR:-} == 1 && ( $lane == batch || $lane == site ) ]]; then
    python3 -I "${ROOT:-.}/tools/writer_mirror.py" "$WS" "$lane" "$head" "$req" || {
      echo "refused object-handoff"; return 0;
    }
  fi
  d=$(lane_cli offer-lane "$lane" "$key" "$head" "$at" "$req" | tail -1) || d=error
  case $d in
    acknowledged|conflict|merged) ;;
    full|closed|retry) echo "refused $d"; return 0 ;;
    *) echo "refused error"; return 0 ;;
  esac
  lane_wait "$lane" "$key" "$head" "$budget"
}
# lane_wait <lane> <ref_key> <head> <seconds>: the decision of a row already offered, waited for at most <seconds>, in
# calls of at most LANE_WAIT_SLICE (300) s each: one wait call is at most 3600 s (tools/writer_admission.py refuses a
# longer one, which a caller then read as "not decided", again every 5 s for its whole budget). Prints ONE line: merged
# <40-hex commit> (a merged line without a commit id is not believed; [site], round 12: "merged <seq>=<commit>|<seq>=
# returned:<reason> ...", each receipt of the set with its own row's decision: each receipt file is a row of its own,
# may land in another turn or be returned while its siblings land), returned [<reason>], or timeout. Every wait of a lane goes through here (the offer's, a row offered earlier in the
# run, the outbox's replay).
SITE_MERGED_RE='^[0-9]{1,18}=([0-9a-f]{40}|returned:[a-z][a-z0-9-]{0,39})( [0-9]{1,18}=([0-9a-f]{40}|returned:[a-z][a-z0-9-]{0,39}))*$'
lane_wait() {
  local lane=$1 key=$2 head=$3 budget=$4 out t0 t1 left w slice
  [[ $budget =~ ^[0-9]{1,6}$ ]] || budget=1200; budget=$(( 10#$budget ))
  slice=${LANE_WAIT_SLICE:-300}; [[ $slice =~ ^[1-9][0-9]{0,3}$ ]] && (( 10#$slice <= 3600 )) || slice=300; slice=$(( 10#$slice ))
  # Use one clock sample for the first wait. A one-second replay can cross a tick before its first read.
  t0=$(date +%s); t1=$t0
  while :; do
    left=$(( budget - (t1 - t0) ))
    (( left > 0 )) || { echo timeout; return 0; }
    w=$left; (( w <= slice )) || w=$slice
    out=$(lane_cli wait "$lane" "$key" "$head" "$w" | tail -1) || out=""
    case $out in
      "merged "*)
        if [[ ( $lane != site && ${out#merged } =~ ^[0-9a-f]{40}$ ) || ( $lane == site && ${out#merged } =~ $SITE_MERGED_RE && ${out#merged } =~ =[0-9a-f]{40} ) ]]; then
          echo "$out"; return 0
        fi; sleep 2 ;;
      returned|"returned "*) echo "$out"; return 0 ;;
      timeout) (( $(date +%s) - t1 >= w )) || sleep 1 ;;   # (a timeout that came back early: never a busy loop)
      *) sleep 5 ;;   # (the store unreadable for a moment: asked again within the budget)
    esac
    t1=$(date +%s)
  done
}
lane_iso() { date -u -d "@$1" +%Y-%m-%dT%H:%M:%SZ; }   # epoch seconds -> the filing time the store takes

# A [site] landing commit names its claim: "[site] N files (claim c...)" from a lane, "[site] N files (claims c1 c2 ...)"
# from the publisher's ONE aggregated commit of a turn (several claims' Receipt: lines). site_subject_claims <subject>:
# the claims it names, comma-joined, or nothing (not a landing subject).
site_subject_claims() {
  awk '/^\[site\] [0-9]+ files \(claims? c[0-9]+( c[0-9]+)*\)$/ { s = $0; sub(/^.*\(claims? /, "", s); sub(/\)$/, "", s); gsub(/ /, ",", s); print s }' <<< "$1"
}

# --- the site handoff's outbox (D1 <-> PG) ------------------------------------------------------------------------------
# Every receipt a [site] lane offers to the publisher is written here BEFORE the offer, and its fate after: offered ->
# merged <commit> | returned -> reported (the site's /api/queue acknowledged the landing) -> credited (its credit decided:
# ok or refused) -> settled (the decision store's credit of that file settled, writer_admission.py settle-items) | handed (the site no longer
# holds it under that claim: the claim that holds it now recognises the landing on main by its Receipt: line). The
# durable, Postgres-visible copy is the offered row itself (merger_handoff.review, lane 'site', ref_key the claim, head the
# receipt set's key, receipts with each entry hash); this file is the lane's cursor between the store and the site: a run
# that dies, or a reply lost, between "merged" and the site's acknowledgement is replayed (outbox_replay) by the next run
# on this runner, idempotently by (claim, entry hash): the site answers ok to the same landing sent again (same seq and
# sha, lib/submitstore.ts report), and the store's row is one per (lane, claim, key). Never written while the lanes are
# off. SITE_OUTBOX: the file (default <the checkout's git dir>/oma-site-outbox.tsv: kept across runs of a runner that
# keeps its checkout); lines "<epoch>\t<state>\t<claim>\t<key>\t<seq>\t<entry>\t<path>\t<commit or ->", the last line of
# a (claim, seq, entry) its state.
outbox_file() {
  local g
  if [[ -n ${SITE_OUTBOX:-} ]]; then printf '%s\n' "$SITE_OUTBOX"; return 0; fi
  g=$(git -C "$WS" rev-parse --absolute-git-dir 2>/dev/null) || return 1
  printf '%s\n' "$g/oma-site-outbox.tsv"
}
# outbox_put <state> <claim> <key> <commit or -> ; stdin "<seq> <entry> <path>" lines. 1 when it could not be written
# (the caller does not offer then: an offer the outbox does not hold is the one a lost reply would lose)
outbox_put() {
  local f st=$1 cl=$2 key=$3 c=${4:--} now seq e p
  f=$(outbox_file) || return 1
  now=$(date +%s)
  {
    flock -x 9 || return 1
    while read -r seq e p; do
      [[ -n $seq ]] || continue
      printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$now" "$st" "$cl" "$key" "$seq" "${e:--}" "${p:--}" "$c" >> "$f" || return 1
    done
  } 9>> "$f.lock"
}
outbox_latest() {  # the last line of every (claim, seq, entry), in first-seen order
  local f; f=$(outbox_file) || return 0; [[ -s $f ]] || return 0
  awk -F'\t' 'NF >= 8 { k = $3 "\t" $5 "\t" $6; if (!(k in last)) keys[++n] = k; last[k] = $0 } END { for (i = 1; i <= n; i++) print last[keys[i]] }' "$f"
}
# outbox_offered_elsewhere <claim> <entry>: the claim and key under which this receipt (its entry hash) is offered and not
# decided yet, by another claim of this runner; nothing when none (then this claim may offer it)
outbox_offered_elsewhere() {
  [[ -n $2 && $2 != - ]] || return 0
  outbox_latest | awk -F'\t' -v c="$1" -v e="$2" '$6 == e && $3 != c && $2 == "offered" { print $3, $4; exit }'
}
# outbox_offered_any <entry>: the claim and key under which this receipt is offered and not decided yet, by ANY claim of
# this runner, this one included (an earlier run of the same claim: a SITE_SPLIT=land rerun); nothing when none. The
# push path's guard: a receipt the publisher may still land is never pushed by a lane.
outbox_offered_any() {
  [[ -n $1 && $1 != - ]] || return 0
  outbox_latest | awk -F'\t' -v e="$1" '$6 == e && $2 == "offered" { print $3, $4; exit }'
}
# outbox_replay [<wait seconds>]: the rows of earlier runs settled. Offered and undecided: their decision read from the
# store (wait, a second each); merged and not acknowledged by the site: the landing reported again under its claim
# (queue_api, the caller's: tools/site_batch.sh), acknowledged -> reported, refused for that claim -> handed. Offered rows
# older than SITE_OUTBOX_HOURS (72) whose decision cannot be read are dropped (expired): the receipt is back in the
# site's queue by then, and its landing, if any, is on main under its Receipt: line. The file is compacted to the rows
# still open. Safe to run any number of times, at once in several processes (flock).
# outbox_commit_readable <commit>: 0 once the commit is in this clone (main fetched, else the commit itself), 1 if not
outbox_commit_readable() {
  git -C "$WS" cat-file -e "$1^{commit}" 2>/dev/null && return 0
  timeout 300 git -C "$WS" fetch -q --no-tags origin "+refs/heads/main:${BATCH_MAIN_REF:-refs/batch/main}" 2>/dev/null
  git -C "$WS" cat-file -e "$1^{commit}" 2>/dev/null && return 0
  timeout 120 git -C "$WS" fetch -q --no-tags --no-write-fetch-head origin "$1" 2>/dev/null
  git -C "$WS" cat-file -e "$1^{commit}" 2>/dev/null
}
# outbox_open: outbox_latest less the rows of the claims still running in the lane's other slot (SITE_OUTBOX_LIVE, a
# directory: tools/site_lane.sh's overlap writes one file per running claim, its claim id, from its claim to its end):
# that claim reports, credits and settles its own rows, and a replay here would race it (a report sent twice, a
# settle answered for the other run: a credit recorded owed). Unset or empty: every row, as before
outbox_open() {
  local live=""
  [[ -n ${SITE_OUTBOX_LIVE:-} && -d $SITE_OUTBOX_LIVE ]] && live=$(cat "$SITE_OUTBOX_LIVE"/* 2> /dev/null | grep -xE '[A-Za-z0-9_-]{1,64}' | tr '\n' ' ')
  if [[ -z $live ]]; then outbox_latest; return 0; fi
  outbox_latest | awk -F'\t' -v live=" $live " 'index(live, " " $3 " ") == 0'
}
outbox_replay() {
  local f w=${1:-1} cl key seq e p c res st now keep ans k r ok rest tok; local -a settle=(); local -A dec=()
  f=$(outbox_file) || return 0; [[ -s $f ]] || return 0
  now=$(date +%s); keep=${SITE_OUTBOX_HOURS:-72}; [[ $keep =~ ^[0-9]{1,4}$ ]] || keep=72
  # 1. offered: the store's decision, once per (claim, key) (lane_wait: a merged answer only with commit ids). Merged:
  # each receipt by its own row's decision (round 12: "<seq>=<commit>" or "<seq>=returned:<reason>"), and a landing only
  # when that commit is its own (receipt_landed_in: its Receipt: line by number, path and entry hash, the file there,
  # changed against the first parent); returned otherwise. A commit that cannot be read here leaves them offered (the
  # next replay), never merged on the store's word alone
  while IFS=$'\t' read -r cl key; do
    res=$(lane_wait site "$cl" "$key" "$w" 2>/dev/null) || res=""
    case $res in
      "merged "*)
        dec=(); rest=0
        for tok in ${res#merged }; do
          dec[${tok%%=*}]=${tok#*=}
          [[ ${tok#*=} =~ ^[0-9a-f]{40}$ ]] || continue
          outbox_commit_readable "${tok#*=}" || rest=1
        done
        (( rest == 0 )) || continue
        outbox_open | awk -F'\t' -v c="$cl" -v k="$key" '$2 == "offered" && $3 == c && $4 == k { print $5, $6, $7 }' |
          while read -r seq e p; do
            r=${dec[$seq]:--}
            [[ $r =~ ^[0-9a-f]{40}$ ]] && receipt_landed_in "$WS" "$r" "$seq" "$p" "$e" - || r=-
            if [[ $r != - ]]; then
              printf '%s %s %s\n' "$seq" "$e" "$p" | outbox_put merged "$cl" "$key" "$r"
            else
              printf '%s %s %s\n' "$seq" "$e" "$p" | outbox_put returned "$cl" "$key" -
            fi
          done ;;
      returned|"returned "*)
        outbox_open | awk -F'\t' -v c="$cl" -v k="$key" '$2 == "offered" && $3 == c && $4 == k { print $5, $6, $7 }' | outbox_put returned "$cl" "$key" - ;;
      *)
        outbox_open | awk -F'\t' -v c="$cl" -v k="$key" -v old=$(( now - 10#$keep * 3600 )) '$2 == "offered" && $3 == c && $4 == k && $1 < old { print $5, $6, $7 }' |
          outbox_put expired "$cl" "$key" - ;;
    esac
  done < <(outbox_open | awk -F'\t' '$2 == "offered" && !s[$3 "\t" $4]++ { print $3 "\t" $4 }')
  # 2. merged: the landing reported to the site under its claim (the same report again is a no-op the site answers ok)
  while read -r cl; do
    r=$(outbox_open | awk -F'\t' -v c="$cl" '$2 == "merged" && $3 == c { print $5 "\t" $8 }' |
      jq -Rsc 'split("\n") | map(select(length > 0) | split("\t") | {seq: (.[0] | tonumber), outcome: "landed", sha: .[1]})')
    [[ $r != "[]" ]] || continue
    ans=$(queue_api "$(jq -nc --arg c "$cl" --argjson r "$r" '{action: "report", claim: $c, results: $r}')") || continue   # (no answer: next replay)
    while IFS=$'\t' read -r seq key e p c; do
      ok=$(jq -r --argjson s "$seq" '[.results[]? | select(.seq == $s) | .ok] | if length == 0 then "none" else (first | tostring) end' <<< "$ans" 2>/dev/null) || ok=none
      case $ok in
        true) st=reported ;;
        false) st=handed ;;
        *) continue ;;
      esac
      printf '%s %s %s\n' "$seq" "$e" "$p" | outbox_put "$st" "$cl" "$key" "$c"
    done < <(outbox_open | awk -F'\t' -v c="$cl" '$2 == "merged" && $3 == c { print $5 "\t" $4 "\t" $6 "\t" $7 "\t" $8 }')
  done < <(outbox_open | awk -F'\t' '$2 == "merged" && !s[$3]++ { print $3 }')
  # 3. credited (the run credited them, then died or could not reach the store): the store's credit of exactly those
  # files settled (writer_admission.py settle-items, by the commit they landed in, their receipt numbers and their
  # paths), then each one the store settled marked settled (round 12: per receipt, not per commit)
  while read -r c; do
    mapfile -t settle < <(outbox_open | awk -F'\t' -v c="$c" '$2 == "credited" && $8 == c { print $5 " " $7 }' | sort -u)
    (( ${#settle[@]} )) || continue
    # (not reachable, or "none": the row not confirmed yet, so there is no credit to settle yet: the next replay)
    ans=$(for p in "${settle[@]}"; do printf '%s %s\n' "$c" "$p"; done | lane_cli settle-items site - 2>/dev/null) || continue
    ok=$(settle_answers_ok <<< "$ans")
    [[ -n $ok ]] || continue
    outbox_open | awk -F'\t' -v c="$c" '$2 == "credited" && $8 == c { print $5 "\t" $3 "\t" $4 "\t" $5 " " $6 " " $7 }' |
      while IFS=$'\t' read -r seq cl key rest; do
        grep -qxF -- "$c $seq" <<< "$ok" || continue
        printf '%s\n' "$rest" | outbox_put settled "$cl" "$key" "$c"
      done
  done < <(outbox_open | awk -F'\t' '$2 == "credited" && $8 ~ /^[0-9a-f]{40}$/ && !s[$8]++ { print $8 }')
  # 4. compacted: only the rows still open (offered, merged, credited) are kept
  {
    flock -x 9 || return 0
    k=$(mktemp "$f.XXXXXX") || return 0
    awk -F'\t' 'NF >= 8 { kk = $3 "\t" $5 "\t" $6; if (!(kk in last)) keys[++n] = kk; last[kk] = $0 } END { for (i = 1; i <= n; i++) { split(last[keys[i]], a, "\t"); if (a[2] == "offered" || a[2] == "merged" || a[2] == "credited") print last[keys[i]] } }' "$f" > "$k" &&
      mv -f "$k" "$f" || rm -f "$k"
  } 9>> "$f.lock"
}
