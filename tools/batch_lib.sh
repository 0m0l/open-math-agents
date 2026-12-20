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
  local queue=$1 out=$2 nums=() refs=() n a c mb sha ref chunk=() deadline left rc kept files diff_deadline i t step order
  local -A unread=() moved=()
  local t0_map=$(date +%s)
  [[ -r $queue ]] || { echo "open batches map: the list $queue cannot be read" >&2; return 1; }
  : > "$out" && : > "$out.missing" && : > "$out.nohead" && : > "$out.moved" && rm -f "$out.partial" ||
    { echo "open batches map: cannot write $out" >&2; return 1; }
  while read -r n a c; do [[ $n =~ ^[1-9][0-9]*$ ]] && { nums+=("$n"); refs+=("refs/pull/$n/head"); }; done < "$queue"
  (( ${#nums[@]} )) || return 0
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
  local listed=0 shared=0 t_ls=0
  if _open_heads_take "$queue" "$out.heads.all" "$hlater" "$hdl"; then
    listed=1; shared=1
    mv -f "$out.heads.all.tagged" "$out.tagged" || return 1
    hfetched=$(( hfetched + ${OPEN_HEADS_FETCHED:-0} )); (( ${OPEN_HEADS_HIT:-0} )) && hhit=1
    # (a site claim: the batches it left unread, not fetched in time or unable to hold the claim's files)
    if [[ -s $out.heads.all.unread ]]; then
      while read -r n; do [[ $n =~ ^[1-9][0-9]*$ ]] && unread[$n]=1; done < "$out.heads.all.unread"
      : > "$out.partial"
    fi
    rm -f "$out.heads.all.unread"
    # (the batches pushed since the shared heads, _open_heads_take: unread, they hold every later receipt, below)
    if [[ -s $out.heads.all.moved ]]; then
      while read -r n; do [[ $n =~ ^[1-9][0-9]*$ ]] && moved[$n]=1; done < "$out.heads.all.moved"
    fi
    rm -f "$out.heads.all.moved"
  else
    rm -f "$out.heads.all.unread" "$out.heads.all.moved"
    # (a site claim: the listing at most half the time left before its deadline; the fetch by name keeps the rest)
    lsend=0; (( hdl > 0 )) && lsend=$(( $(date +%s) + (hdl - $(date +%s)) / 2 ))
    for t in 1 2; do
      t_ls=$(date +%s)
      lt=$(_heads_left "${BATCH_MAP_LS_SECONDS:-180}" "$lsend") || { hhit=1; break; }
      if timeout "$lt" git -C "$WS" ls-remote --refs origin 'refs/pull/*/head' > "$out.heads.all"; then
        listed=1; break
      fi
      rm -f "$out.heads.all"; (( t < 2 )) && sleep "${BATCH_MAP_RETRY_SLEEP:-10}"
    done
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
    echo "open batches map: the heads of ${#refs[@]} batches could not be listed (2 tries): not read this pass" >&2
    for n in "${nums[@]}"; do unread[$n]=1; done; : > "$out.partial"
    # (19 Dec: GitHub's git slow, the listing timed out in every claim; every batch unread, the oldest one whose
    # description lists no files held every receipt of every claim, "an open batch from another author opened before this
    # file was received (#186771) could not be read yet") the batches that can hold the caller's files while unread are
    # fetched by name instead (_open_heads_named: those that list no files, or one in $3), so only the receipts an unread
    # batch may really hold wait; the others stay unread (the map partial), as before
    if _open_heads_named "$queue" "$out.heads" "${3:-}" "$hdl"; then
      while IFS=$'\t' read -r n k; do
        [[ $n =~ ^[1-9][0-9]*$ ]] || continue
        unset "unread[$n]"   # (read by name: its head in $out.heads; none on GitHub: "nohead" below, as a listing finds it)
        [[ $k == ok ]] && hfetched=$(( hfetched + 1 ))
      done < "$out.heads.named"
    fi
    (( hdl > 0 && $(date +%s) + 5 >= hdl )) && hhit=1
    rm -f "$out.heads.named"
  fi
  # main, tried BATCH_MAP_MAIN_TRIES (3) times with a growing pause (BATCH_MAP_RETRY_SLEEP, 10 s, doubled each time: one
  # slow answer from GitHub must not void the whole map), fetched after the heads: a head pushed onto a newer main while
  # they were listed then has its merge-base on the main read here. Negotiated from main as already here
  # (--negotiation-tip: refs/batch/main, HEAD), not from every ref of this clone: it keeps a ref per open batch
  # (refs/batch/open/<n>, ~14,000), each offered to GitHub as a "have" by default (18 Dec, site-0: main not fetched in 3
  # tries, the claims' files handed back twice).
  # Never fetched: the map is read on main as this clone already has it (refs/batch/main: for a site claim, the main it
  # claimed on, START), when there is one, instead of failing (a claim already checked handed back, exit 4). Safe: a
  # head's files are diffed from its merge-base with that main; an older main only moves that merge-base back, so the
  # diff can only list MORE files (main's own changes since, as the batch's), never fewer: a file of an open batch is
  # never missed, at worst one more file waits (an entry kept so self-invalidates: its root is a commit of main's,
  # _open_map_valid, once main is fetched again).
  local mtries msleep msl main_had="" ntips=()
  mtries=$(_sob_n "${BATCH_MAP_MAIN_TRIES:-}" 3 1 10); msleep=$(_sob_n "${BATCH_MAP_RETRY_SLEEP:-}" 10 0 600)
  main_had=$(GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "${BATCH_MAIN_REF:-refs/batch/main}^{commit}" 2>/dev/null) || main_had=""
  for t in ${BATCH_MAIN_REF:-refs/batch/main} HEAD; do
    GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "$t^{commit}" > /dev/null 2>&1 && ntips+=("--negotiation-tip=$t")
  done
  local mt mdl=0
  (( hdl > 0 )) && [[ -n $main_had ]] && mdl=$hdl   # (a site claim with a main here: no try past its heads deadline)
  for (( t = 1; ; t++ )); do
    mt=$(_heads_left "${BATCH_MAP_MAIN_SECONDS:-120}" "$mdl") || mt=0
    (( mt > 0 )) && timeout "$mt" git -C "$WS" fetch -q --no-tags "${ntips[@]}" origin "+refs/heads/main:${BATCH_MAIN_REF:-refs/batch/main}" && break
    # (past that deadline: no try again, the main here used as below)
    if (( t >= mtries )) || { (( mdl > 0 )) && ! _heads_left 5 "$mdl" > /dev/null; }; then
      [[ -n $main_had ]] && [[ $(GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "${BATCH_MAIN_REF:-refs/batch/main}^{commit}" 2>/dev/null) == "$main_had" ]] ||
        { echo "open batches map: main could not be fetched ($mtries tries)" >&2; return 1; }
      (( t >= mtries )) || echo "open batches map: main not fetched again: the claim's heads deadline (SITE_HEADS_READ_SECONDS) reached" >&2
      echo "open batches map: main could not be fetched ($mtries tries): read on main as already fetched here (${main_had:0:12}, committed $(git -C "$WS" log -1 --format=%cI "$main_had" 2>/dev/null))" >&2
      break
    fi
    msl=$(( msleep * (1 << (t - 1)) )); (( msl <= 300 )) || msl=300   # (10, 20, 40 s ...; at most 300)
    (( mdl > 0 && msl > mdl - $(date +%s) )) && msl=$(( mdl - $(date +%s) )); (( msl > 0 )) && sleep "$msl"
  done
  kept=${BATCH_MAP_KEEP:-$WS/.git/oma-open-map}; mkdir -p "$kept" || { echo "open batches map: cannot create $kept" >&2; return 1; }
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
  done < <(_open_map_valid "$kept" "$out.heads")
  if [[ -n $checked ]]; then   # (an entry of a listed head that is not right goes now: read again below, written anew)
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
  local GIT_NO_LAZY_FETCH=1; export GIT_NO_LAZY_FETCH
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
  _bop_chunk() {  # fetch the chunk (and empty it); 1 when out of time (the chunk not fetched: the map partial)
    (( ${#chunk[@]} )) || return 0
    left=$(( deadline - $(date +%s) ))
    if (( left <= 10 )); then : > "$out.partial"; (( hdl > 0 )) && hhit=1; chunk=(); return 1; fi
    if timeout "$left" git -C "$WS" fetch -q --no-tags origin "${chunk[@]}" 2>/dev/null; then hfetched=$(( hfetched + ${#chunk[@]} ))
    else : > "$out.partial"; fi
    chunk=()
  }
  local clate=0 late
  while read -r sha ref; do
    n=${ref#refs/pull/}; n=${n%/head}
    [[ -n ${good[$sha]:-} || -n ${here[$sha]:-} ]] && continue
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
  local used=0 fresh=0 line np k
  t_fetch=$(date +%s)
  diff_deadline=$(( $(date +%s) + ${BATCH_MAP_DIFF_SECONDS:-600} ))
  # (a site claim: no head read past its heads deadline either (round 2), each git below within the time left)
  (( hdl > 0 && diff_deadline > hdl )) && diff_deadline=$hdl
  local gt
  while read -r n a c; do
    [[ $n =~ ^[1-9][0-9]*$ ]] || continue
    if [[ -n ${unread[$n]:-} ]]; then echo "$n" >> "$out.missing"; continue; fi   # its head could not be listed
    sha=${head_of[$n]:-}   # (looked up in memory: was one awk over every head per batch)
    if [[ -z $sha ]]; then echo "$n" >> "$out.nohead"; continue; fi   # no head on GitHub: it cannot land
    if [[ -n ${good[$sha]:-} ]]; then   # read before (this job or an earlier one) and still right: its files, as then
      # (read here, no process per batch: _open_map_valid found the entry whole, its paths lines 3 to the end line)
      # (its P path lines exactly, the count in its header, which _open_map_valid checked: a file named "oma-open-map end"
      # is a path like any other; a write that fails fails the map)
      { read -r _ _ _ _ np && read -r _ && [[ $np =~ ^[0-9]{1,9}$ ]] || return 1
        np=$(( 10#$np ))   # (decimal, as _open_map_valid's awk reads it: "010" is 10, not octal 8)
        for (( k = 0; k < np; k++ )); do
          IFS= read -r line || return 1
          printf '%s\t%s\t%s\t%s\n' "$line" "$n" "$a" "${c:-}" || return 1
        done; } < "$kept/$sha" >> "$out" || return 1
      used=$(( used + 1 )); continue
    fi
    if (( $(date +%s) > diff_deadline )); then   # out of time: not covered (a site claim: past its heads deadline, the
      # claim's own batches read first; unread (<map>.missing), never taken as holding none of its files)
      echo "$n" >> "$out.missing"; : > "$out.partial"; (( hdl > 0 )) && hhit=1; continue
    fi
    gt=60; if (( hdl > 0 )); then gt=$(_heads_left 60 "$hdl") || { echo "$n" >> "$out.missing"; : > "$out.partial"; hhit=1; continue; }; fi
    if ! GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file -e "$sha^{commit}" 2>/dev/null; then echo "$n" >> "$out.missing"; continue; fi
    # (merge-base exits 1 when the head shares no history with main: such a batch can never land, so it holds nothing;
    # a timeout or another error is "not read")
    mb=$(GIT_NO_LAZY_FETCH=1 timeout "$gt" git -C "$WS" merge-base ${BATCH_MAIN_REF:-refs/batch/main} "$sha"); rc=$?
    # (exit 1 means unrelated histories only in a full clone: in a shallow one the shared history may simply be cut
    # off, so it is "not read", never "cannot land")
    if (( rc == 1 )) && [[ $(git -C "$WS" rev-parse --is-shallow-repository 2>/dev/null) == false ]]; then echo "$n" >> "$out.nohead"; continue; fi
    if (( rc != 0 )); then echo "$n" >> "$out.missing"; continue; fi
    # (a diff that fails or times out: this batch is not read, as above; the rest of the map stands)
    if (( hdl > 0 )); then gt=$(_heads_left 60 "$hdl") || { echo "$n" >> "$out.missing"; : > "$out.partial"; hhit=1; continue; }; fi
    files=$(GIT_NO_LAZY_FETCH=1 timeout "$gt" git -C "$WS" diff --name-only --no-renames "$mb" "$sha") || { echo "$n" >> "$out.missing"; continue; }
    # kept (_open_map_entry): with the merge-base and the head's root commits, so a later read can tell whether main has
    # taken any of the head's commits since (the list would then be wrong)
    _open_map_entry "$kept" "$sha" "$mb" "$files" && fresh=$(( fresh + 1 ))
    [[ -z $files ]] || awk -v n="$n" -v a="$a" -v c="${c:-}" 'NF { print $0 "\t" n "\t" a "\t" c }' <<< "$files" >> "$out" || return 1
  done < "$order"
  t_read=$(date +%s)
  echo "open batches map: $used heads from the kept file lists, $fresh read now (heads listed and checked $(( t_start - t0_map ))s, fetched $(( t_fetch - t_start ))s, read $(( t_read - t_fetch ))s)" >&2
  [[ -s $out.missing ]] && echo "open batches with a head not in the map this pass (not fetched in time): $(wc -l < "$out.missing")" >&2
  # (round 2) the unread batches pushed since the shared heads (_open_heads_take: their head moved within the tag's
  # window): their description may not list what they hold yet, so each holds every later receipt while unread
  # (tools/site_batch.sh <map>.moved); the others unread hold the files their description lists, as before
  if (( ${#moved[@]} )) && [[ -s $out.missing ]]; then
    while read -r n; do if [[ -n ${moved[$n]:-} ]]; then echo "$n"; fi; done < "$out.missing" | sort -un > "$out.moved" || return 1
    [[ -s $out.moved ]] && echo "open batches map: $(wc -l < "$out.moved") unread batches pushed since the shared heads (each holds every later receipt): #$(paste -sd' ' "$out.moved" | sed 's/ / #/g')" >&2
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
  fi
  unset GIT_NO_LAZY_FETCH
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
_open_heads_named() {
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
    grep -qi "couldn't find remote ref" "$err" 2>/dev/null || break
    for n in "${chunk[@]}"; do
      if _ohn_fetch "$n"; then got[$n]=1
      elif grep -qi "couldn't find remote ref" "$err" 2>/dev/null; then none[$n]=1
      else break 2; fi   # (refused or out of time: the rest unread)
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
  # read, or sharing off); $3, $4 (optional, a site claim): above
  local queue=$1 out=$2 refs now secs at r="refs/oma/open-heads-$$" meta n m k rc max i sat irrf=${3:-} hdl=${4:-0} tt
  local -A have=() again=() seen=() irr=() left=()
  local reread=() rlate=() specs=() hit=0 nmay cs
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
  { tt=$(_heads_left 120 "$hdl") && timeout -k 5 "$tt" git -C "$WS" fetch -q --no-tags origin "+refs/tags/oma-open-batches/heads/$at:$r" 2>/dev/null; } ||
    { echo "open batches map: the shared heads heads/$at could not be fetched: listed here" >&2; return 1; }
  # (a partial clone: the files are fetched when read, so each read is time-boxed; lazy fetching on whatever the caller set)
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
    cs=50; (( i < nmay && i + cs > nmay )) && cs=$(( nmay - i ))
    # (a site claim: no chunk past its deadline; the chunk and the rest unread)
    if ! tt=$(_heads_left "${BATCH_MAP_LS_SECONDS:-180}" "$hdl"); then
      for k in "${reread[@]:i}"; do left[$k]=1; done; hit=1; break
    fi
    timeout -k 5 "$tt" git -C "$WS" fetch -q --no-tags "${ntips[@]}" origin "${specs[@]:i:cs}" 2> "$errf" && continue
    rc=$?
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
  { (( ${#left[@]} == 0 )) || printf '%s\n' "${!left[@]}" | sort -n; } > "$out.unread" || { rm -f "$out.shared" "$out.unread"; return 1; }
  if (( hit )); then
    j=0; for k in "${reread[@]}"; do [[ -n ${left[$k]:-} ]] && j=$(( j + 1 )); done
    echo "open batches map: ERROR BUDGET EXHAUSTED: the heads new or updated since heads/$at not all fetched by the claim's deadline (SITE_HEADS_READ_SECONDS) or within BATCH_HEADS_SHARE_FETCH_SECONDS ($(( pdl - pdl0 )) s): $j batches left unread (each holds only the files it may hold)" >&2
  fi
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
  cur=$(awk -F'\t' -v n="$n" '$1 == n { c = $2 } END { print c }' "$map.recheck" 2>/dev/null)
  if [[ -z $cur ]]; then
    max=$(_sob_n "${BATCH_HEADS_RECHECK_MAX:-}" 4 0 50)
    fetched=0; [[ -f $map.recheck ]] && fetched=$(awk -F'\t' '$3 == "fetch"' "$map.recheck" | wc -l)
    if (( fetched < max )); then
      how=fetch
      if timeout -k 5 120 git -C "$WS" fetch -q --no-tags origin "+refs/pull/$n/head:refs/batch/open/$n" 2>/dev/null; then
        cur=$(git -C "$WS" rev-parse -q --verify "refs/batch/open/$n^{commit}" 2>/dev/null) || cur=unknown
      else cur=unknown; fi
    else
      how=ls
      if [[ ! -s $map.recheck.ls ]]; then
        if timeout "${BATCH_MAP_LS_SECONDS:-180}" git -C "$WS" ls-remote --refs origin 'refs/pull/*/head' > "$map.recheck.ls.$$" 2>/dev/null &&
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
  case $cur in
    "$sha") return 0 ;;   # (unchanged since it was shared: the map is right)
    gone) return 1 ;;
    unknown) return 2 ;;
  esac
  # pushed again since: its files now, from this checkout (fetched above, or held from before)
  GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file -e "$cur^{commit}" 2>/dev/null || return 2
  mb=$(GIT_NO_LAZY_FETCH=1 timeout 60 git -C "$WS" merge-base ${BATCH_MAIN_REF:-refs/batch/main} "$cur" 2>/dev/null) || return 2
  out=$(GIT_NO_LAZY_FETCH=1 timeout 60 git -C "$WS" diff --name-only --no-renames "$mb" "$cur" -- ":(literal)$p" 2>/dev/null) || return 2
  [[ -n $out ]]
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
  local roots np nr t
  [[ $2 =~ ^[0-9a-f]{40}$ && $3 =~ ^[0-9a-f]{40}$ ]] || return 1
  roots=$(set -o pipefail; GIT_NO_LAZY_FETCH=1 timeout 60 git -C "$WS" rev-list --parents "$3..$2" |
    awk '{ c[$1] = 1; line[NR] = $0 } END { for (i = 1; i <= NR; i++) { n = split(line[i], f, " "); r = 1; for (j = 2; j <= n; j++) if (f[j] in c) r = 0; if (r) print f[1] } }') || return 1
  nr=$(grep -c . <<< "$roots"); np=$(grep -c . <<< "$4")
  (( nr > 0 || np == 0 )) || return 1   # (no commit of its own: the head is on main, and changes nothing)
  # (a head beyond BATCH_MAP_KEEP_MAX_PATHS paths (20,000), 1 MB of paths or 1,000 roots is not kept: read each time)
  (( np <= ${BATCH_MAP_KEEP_MAX_PATHS:-20000} && nr <= 1000 && ${#4} <= 1000000 )) || return 1
  t=$(mktemp "$1/.entry.XXXXXX" 2>/dev/null) || return 1
  { printf 'oma-open-map 3 %s %s %s\nroots%s\n' "$3" "$nr" "$np" "$( [[ -z $roots ]] || printf ' %s' $roots)"
    [[ -z $4 ]] || printf '%s\n' "$4"
    printf 'oma-open-map end\n'; } > "$t" && mv -f "$t" "$1/$2" || { rm -f "$t"; return 1; }
}
# The heads of $2 ("<sha> <ref>" lines) whose entry in $1 can be used, one sha a line: the entry is whole (its header,
# its counts of roots and paths, its last line) and main as fetched (refs/batch/main) has its merge-base but none of
# the head's root commits (then main has none of the head's commits: the list is the one git diff would give now).
# Any other entry is read again from the head. Batched: one awk over all entries, one git cat-file, one update-ref, one
# for-each-ref --merged, each with a time limit; if any step fails, no entry is used (all are read from the heads) and
# the last line "ok" is missing.
_open_map_valid() {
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
        ok = (NF == 5 && $1 == "oma-open-map" && $2 == "3" && $3 ~ /^[0-9a-f]{40}$/ && $4 ~ /^(0|[1-9][0-9]*)$/ && $5 ~ /^(0|[1-9][0-9]*)$/ && length($4) <= 9 && length($5) <= 9)
        mb = $3; nr = $4 + 0; np = $5 + 0; roots = ""; next }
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
    awk 'FILENAME == ARGV[1] { m[$1] = 1; next }
      { if (!($2 in m)) next; for (i = 3; i <= NF; i++) if ($i in m) next; print $1 }' "$f/merged" "$f/e" > "$f/good" || exit 1
  ) 2>/dev/null || ok=0
  git -C "$WS" for-each-ref --format='delete %(refname)' refs/batch/omv/ 2>/dev/null | git -C "$WS" update-ref --stdin 2>/dev/null
  # (the last line "ok" says the check ran to the end; without it the caller uses no entry and deletes none)
  if (( ok )) && [[ -f $f/good ]]; then cat "$f/good"; echo ok; fi
  rm -rf "$f"
  return 0
}

# The kept file lists, before the workflow saves them: only the entries of the heads in the last complete list
# (<kept>/.live, written by build_open_paths) stay, and <kept>/.nohead (dead_batches), and nothing else (temporary files,
# links, directories). Prints
# "<entries> <live heads> <live heads with an entry>" (the workflow saves the map only when it covers most of them).
prune_open_map() {
  local kept=${BATCH_MAP_KEEP:-$WS/.git/oma-open-map} x entries=0 live=0 covered=0
  [[ -d $kept ]] || { echo "0 0 0"; return 0; }
  [[ -s $kept/.live && -f $kept/.live && ! -L $kept/.live ]] || rm -rf -- "$kept/.live"
  find "$kept" -mindepth 1 -maxdepth 1 -printf '%f\n' 2>/dev/null | while IFS= read -r x; do
    if [[ $x == .live || ( $x == .nohead && -f $kept/.nohead && ! -L $kept/.nohead ) ]]; then continue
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
  # BATCH_LIST_SHARE_LS_SECONDS (60), BATCH_LIST_SHARE_LS_BACKOFF (10 s, times the try) between; the output of the try
  # that succeeded only. Retried only where no lock is held (the lease counts a lister's time from its lock)
  local i tries=${2:-1} by=${3:-0} secs back t out
  # (at most 60 s a try: the lease, after a lock is taken, and the claims' waits count on it)
  secs=$(_sob_n "${BATCH_LIST_SHARE_LS_SECONDS:-}" 60 5 60); back=$(_sob_n "${BATCH_LIST_SHARE_LS_BACKOFF:-}" 10 0 600)
  for (( i = 1; i <= tries; i++ )); do
    t=$secs   # (the first try whole; a later one only within the time left before $3)
    if (( by && i > 1 )); then t=$(( by - $(date +%s) )); (( t > secs )) && t=$secs; (( t >= 5 )) || return 1; fi
    if out=$(timeout -k 5 "$t" git -C "$WS" ls-remote --refs --tags origin "$1" 2>/dev/null); then
      [[ -n $out ]] && printf '%s\n' "$out"; return 0
    fi
    (( i < tries )) || break
    if (( by )) && (( $(date +%s) + back * i + 5 > by )); then return 1; fi
    sleep $(( back * i ))
  done
  return 1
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
  o=$(timeout -k 5 120 git -C "$WS" "${a[@]}" push -q origin "$@" 2>&1) && return 0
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
  # its checks). The checkout is a partial clone (--filter=blob:none): a blob not fetched with the commit is fetched
  # when read, so every read is time-boxed too
  local at=$1 out=$2 r="refs/oma/open-list-$$" meta n
  timeout -k 5 120 git -C "$WS" fetch -q --no-tags origin "+refs/tags/oma-open-batches/list/$at:$r" 2>/dev/null || return 1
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
  local keep s now refs newest newest_heads old=() ref t
  keep=$(_sob_n "${BATCH_LIST_SHARE_KEEP:-}" 3600 600 604800); s=$(_sob_n "${BATCH_LIST_SHARE_SECONDS:-}" 600 60 86400)
  refs=$(_sob_ls 'refs/tags/oma-open-batches/*' 2>/dev/null) || return 0
  now=$(date +%s)
  newest=$(sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/list/([1-9][0-9]{8,10})$#\1#p' <<< "$refs" |
    awk -v lim=$(( now + 60 )) '$1 <= lim' | sort -n | tail -1)
  newest_heads=$(sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/heads/([1-9][0-9]{8,10})$#\1#p' <<< "$refs" |
    awk -v lim=$(( now + 60 )) '$1 <= lim' | sort -n | tail -1)
  while read -r _ ref; do
    if [[ $ref =~ ^refs/tags/oma-open-batches/list/([1-9][0-9]*)$ ]]; then t=${BASH_REMATCH[1]}; [[ $t == "$newest" ]] && continue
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
land_yield_stamp() { (( ${land_yield_t0:-0} > 0 )) || land_yield_t0=$(date +%s); }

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
    json=$("${G[@]}" cat-file blob "$(awk '{ print $3 }' <<< "$entry")") || { rm -f "$out.tmp"; return 1; }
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
    [[ -n $p ]] || continue; watch+=$'\n'"$p"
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
# r13 (Codex r12 P2-2): with PUB_READ_UNTIL set (the credit sweep's deadline), these reads and the store's question
# (publisher_landings_load) end by it (capped, 120 s at most; none started with under 5 s left); a read cut short or
# failed answers 2 (unknown: nothing settled, asked again by the next sweep), never 1.
pub_capped() { if [[ -n ${PUB_READ_UNTIL:-} ]]; then capped "$PUB_READ_UNTIL" 120 "$@"; else "$@"; fi; }
publisher_line() {
  local c out; local -A ok=()
  while read -r c _; do ok[$c]=1; done < <(printf '%s\n' "$@" | GIT_NO_LAZY_FETCH=1 pub_capped git -C "$WS" cat-file --batch-check='%(objectname) %(objecttype)' 2>/dev/null | awk '$2 == "commit"')
  local -a have=(); for c; do [[ -n ${ok[$c]:-} ]] && have+=("$c"); done
  local -A has=()
  if (( ${#have[@]} )); then
    if out=$(GIT_NO_LAZY_FETCH=1 pub_capped git -C "$WS" log --no-walk=unsorted --format='%x01%H%n%B' "${have[@]}" 2>/dev/null); then
      while read -r c; do has[$c]=1; done < <(printf '%s\n' "$out" |
        awk -v line="$PUBLISHED_BY" 'substr($0, 1, 1) == "\001" && length($0) == 41 { c = substr($0, 2); next } $0 == line && c != "" { print c; c = "" }')
    else
      ok=()   # (their messages not read whole: unknown)
    fi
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
        if out=$(printf '%s\n' "${line[@]}" | sort -u | pub_capped lane_cli publisher-landings 2>/dev/null); then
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
# land_files_of <git dir> <commit> <pr>: the files a [land] commit (.github/landing-batch: the sole publisher's ONE
# content commit of a turn, tools/writer_publish.py land_message) landed for the [batch] rows of pull request <pr>, one
# "<status>\t<path>" per line (A added, M replaced, against its first parent), from its "File: <row> <path> <blob>
# @<author> pr#<pr>" lines (a PR row's line has "-" for its author: never a [batch] file, its credit is the store's);
# status 1 and nothing printed when <commit> is not a [land] commit: one parent, authored and committed by the bot,
# subject "[land] N files (". Status 2 and nothing printed when it IS one but its first parent (or that tree) cannot be
# read here (r4): the caller credits nothing, settles nothing and writes no marker (never its first-parent diff, which
# may lazy-fetch), and a later run tries again. Its first-parent diff is every row's files: a [batch] row reads only its
# own (a 2-parent [batch] commit's diff is the batch alone). A replaced file is told from an added one by the first parent's tree, never by its
# blob (r2: in the blob-less clone `cat-file -e` fetches the blob, and a failed fetch read as "added").
LAND_BOT_EMAIL='41898282+github-actions[bot]@users.noreply.github.com'   # (the publisher's commits: tools/writer_publish.py BOT)
land_files_of() {
  local g=$1 c=$2 n=$3 m p b
  m=$(git -C "$g" log -1 --format='%P%x09%ae%x09%ce%n%B' "$c" 2>/dev/null) || return 1
  p=${m%%$'\n'*}
  [[ $p == *$'\t'"$LAND_BOT_EMAIL"$'\t'"$LAND_BOT_EMAIL" && ${p%%$'\t'*} =~ ^[0-9a-f]{40}$ ]] || return 1
  m=${m#*$'\n'}
  [[ ${m%%$'\n'*} =~ ^\[land\]\ [0-9]+\ files\ \( ]] || return 1
  # (r3: each file looked up in the first parent's tree by ls-tree, which fails when that tree (or the commit) is not
  # readable here: then nothing is printed and status 2 (r4: not 1, which callers read as "not a [land] commit"), never
  # a file called "added" because its parent was unreadable)
  local out="" t
  GIT_NO_LAZY_FETCH=1 git -C "$g" rev-parse -q --verify "$c^1^{commit}" > /dev/null 2>&1 || return 2
  while read -r p b; do
    t=$(GIT_NO_LAZY_FETCH=1 git -C "$g" --literal-pathspecs ls-tree "$c^1" -- "$p" 2> /dev/null) || return 2
    if [[ -n $t ]]; then out+=$'M\t'"$p"$'\n'; else out+=$'A\t'"$p"$'\n'; fi
  done < <(awk -v o="pr#$n" '$1 == "File:" && NF == 6 && $5 ~ /^@[^ ]+$/ && $6 == o { print $3, $4 }' <<< "$m")
  printf '%s' "$out"
}
# seal_landings_of <git dir> <ref> <head> (r6): the [land] commits S whose seal sealed <head>, newest first, one per
# line: each bot seal (author and committer the bot, subject "[seal] K pull requests landed in <S>", at least two
# parents) on <ref>'s first-parent history that has <head> as a parent other than its first, and whose first-parent
# chain of such seals (each the bot's, S's tree, at least two parents, its subject naming the same S) reaches S within
# SEAL_CHAIN_MAX commits. A seal whose chain cannot be read here prints "unreadable" (the caller credits nothing, never
# an older landing in its place). S itself is checked by the caller (land_files_of).
SEAL_CHAIN_MAX=256
seal_landings_of() {
  local g=$1 ref=$2 h=$3 seal s t c k m ok ct cp ca cc cs seals
  local -a ps
  # (r8: a history that cannot be read is "unreadable", never "no seal": before, the log's failure was swallowed)
  seals=$(git -C "$g" log --first-parent --format='%H%x09%P%x09%ae%x09%ce%x09%s' -E \
            --grep='^\[seal\] [0-9]+ pull requests landed in [0-9a-f]{40}$' "$ref" 2>/dev/null) || { echo unreadable; return 0; }
  while read -r seal; do
    s=$(git -C "$g" log -1 --format=%s "$seal" 2>/dev/null) || { echo unreadable; continue; }
    s=${s##* }
    c=$seal; t=""; ok=0
    for (( k = 0; k < SEAL_CHAIN_MAX; k++ )); do
      m=$(GIT_NO_LAZY_FETCH=1 git -C "$g" log -1 --format='%T%x09%P%x09%ae%x09%ce%x09%s' "$c" 2>/dev/null) || { ok=2; break; }
      IFS=$'\t' read -r ct cp ca cc cs <<< "$m"
      read -ra ps <<< "$cp"; t=${t:-$ct}
      [[ $ca == "$LAND_BOT_EMAIL" && $cc == "$LAND_BOT_EMAIL" && $ct == "$t" && ${#ps[@]} -ge 2 &&
         $cs =~ ^\[seal\]\ [0-9]+\ pull\ requests\ landed\ in\ ([0-9a-f]{40})$ && ${BASH_REMATCH[1]} == "$s" ]] || break
      if [[ ${ps[0]} == "$s" ]]; then
        # (S reached: every seal of the chain has S's tree)
        m=$(GIT_NO_LAZY_FETCH=1 git -C "$g" log -1 --format=%T "$s" 2>/dev/null) || { ok=2; break; }
        [[ $m == "$t" ]] && ok=1
        break
      fi
      c=${ps[0]}
    done
    if (( ok == 2 )); then echo unreadable; elif (( ok == 1 )); then echo "$s"; fi
  done < <(awk -F'\t' -v h="$h" -v e="$LAND_BOT_EMAIL" '$3 == e && $4 == e &&
             $5 ~ /^\[seal\] [0-9]+ pull requests landed in [0-9a-f]+$/ {
               n = split($2, p, " "); for (k = 2; k <= n; k++) if (p[k] == h) { print $1; next } }' <<< "$seals")
  return 0
}
# --- r8: the landing report, owed by the landing itself ----------------------------------------------------------------
# A [batch] pull request whose accepted subset landed is sealed as merged (its head on main), and its author must be told
# which files landed and that the rest may be sent again (the maintainer's policy, 18 Dec). The run that lands it posts
# that report, but the report comes last: a crash, a cancel or a timeout before it, a landing the publisher made after
# the run stopped waiting, or a read that failed after the landing can leave it unsaid.
# r8: the record of that obligation is the landing itself, so it exists the moment the landing does, with no extra ref,
# push or round trip (r7's notify/notified tags, pushed before every landing, are gone). The [batch] commit (batch_pr.sh
# batch_commit) carries "Unlanded: #<PR> <head> <count> <sha256>": the head's files NOT in this landing, counted and
# hashed (report_py digest); through the publisher, its [land] commit S copies that line from the row's message
# (tools/writer_publish.py land_message). The sweep (notify_sweep) reads the obligations from main's recent first-parent
# history (bot [batch] commits, bot [land] commits' Unlanded: lines; a bounded window and depth), derives each one's
# files locally (the head's diff, the landing's files; checked against the count and hash) and confirms it by the
# report's receipts on the pull request: every part of one manifest, each part's body hashing to its marker. Anything it
# cannot read or check is deferred to the next sweep, never counted as reported.
# report_py <command> ...: the report's deterministic pieces (python3 -I):
#   digest                                   stdin NUL-terminated paths -> "<count> <sha256 of the sorted set>"
#   parts <md> <dir> <limit> <head> <landing> the report in parts of at most <limit> characters, a long line split (never
#                                            cut); <dir>/part.<k>, <dir>/manifest ("<M>" then "<k> <sha256 of part k>"
#                                            lines; M binds head, landing, n and every part's hash); prints n
#   posted <comments> <head> <landing> <bot> the bot's parts of that landing's reports: "part <M> <n> <k> <hash>" for each
#                                            part whose body hashes to its marker; "complete <M>" for a manifest whose
#                                            n parts are all there and hash to M
#   report <pr> <landing> <head> <head.z> <landed.z> <count|-> <hash|->  the sweep's report (exit 3: the derived files
#                                            are not the ones the landing's Unlanded: line names)
report_py() { python3 -I -c "$REPORT_PY" "$@"; }
read -r -d '' REPORT_PY <<'PY' || :
import hashlib, json, os, re, sys

def sha(data):
    return hashlib.sha256(data).hexdigest()

def manifest_of(head, landing, hashes):
    return sha(f'{head} {landing} {len(hashes)}\n'.encode() + ''.join(f'{h}\n' for h in hashes).encode())

def cell(text):
    text = text.replace('\r', ' ').replace('\n', ' ').replace('\\', '\\\\').replace('|', '\\|').replace('`', "'")
    return text.replace('@', '&#64;').replace('<', '&lt;').replace('>', '&gt;')

command, args = sys.argv[1], sys.argv[2:]
if command == 'digest':
    paths = sorted({p for p in sys.stdin.buffer.read().split(b'\0') if p})
    print(len(paths), sha(b''.join(p + b'\0' for p in paths)))
elif command == 'parts':
    src, out, limit, head, landing = args
    lines = open(src, encoding='utf-8', errors='replace').read().rstrip('\n').split('\n')
    budget = max(400, int(limit) - 800)   # (room for the part line and the markers)
    width = budget - 200
    parts, cur, size, header = [], [], 0, None
    for i, line in enumerate(lines):
        if line.startswith('|---') and i and lines[i - 1].startswith('| '):
            header = [lines[i - 1], line]
        # (r8: a line longer than a part is split into pieces, never cut: nothing of the report is lost)
        for piece in [line[j:j + width] for j in range(0, len(line), width)] or ['']:
            if cur and size + len(piece) + 1 > budget:
                parts.append(cur)
                cur = ['(continued)', ''] + header if header and piece.startswith('| ') else []
                size = sum(len(x) + 1 for x in cur)
            cur.append(piece)
            size += len(piece) + 1
    parts.append(cur)
    os.makedirs(out, exist_ok=True)
    hashes = []
    for k, part in enumerate(parts, 1):
        data = ('\n'.join(part) + '\n').encode('utf-8')
        with open(os.path.join(out, f'part.{k}'), 'wb') as f:
            f.write(data)
        hashes.append(sha(data))
    with open(os.path.join(out, 'manifest'), 'w') as f:
        f.write(manifest_of(head, landing, hashes) + '\n' + ''.join(f'{k} {h}\n' for k, h in enumerate(hashes, 1)))
    print(len(parts))
elif command == 'posted':
    src, head, landing, bot = args
    comments = json.load(open(src, encoding='utf-8'))
    marker = re.compile(r'\n<!-- batch-landed ' + re.escape(head) + ' ' + re.escape(landing)
                        + r' ([0-9a-f]{64}) part ([1-9][0-9]{0,3})/([1-9][0-9]{0,3}) ([0-9a-f]{64}) -->\s*\Z')
    found = {}
    for c in comments if isinstance(comments, list) else []:
        if not isinstance(c, dict) or (c.get('user') or {}).get('login') != bot or not isinstance(c.get('body'), str):
            continue
        body = c['body'].replace('\r\n', '\n')
        m = marker.search(body)
        if not m:
            continue
        mf, k, n, h = m[1], int(m[2]), int(m[3]), m[4]
        text = body[:m.start()]
        cut = text.rfind('\n<!-- batch-report ')
        if cut < 0 or k > n:
            continue
        text = text[:cut]
        line = f'\n_Part {k} of {n}._\n'
        if n > 1:
            if not text.endswith(line):
                continue
            text = text[:-len(line)]
        if sha(text.encode('utf-8')) != h:
            continue   # (a body that is not the part its marker names: never counted)
        found.setdefault((mf, n), {})[k] = h
    for (mf, n), got in sorted(found.items()):
        for k, h in sorted(got.items()):
            print('part', mf, n, k, h)
        if sorted(got) == list(range(1, n + 1)) and manifest_of(head, landing, [got[k] for k in range(1, n + 1)]) == mf:
            print('complete', mf)
elif command == 'report':
    pr, landing, head, head_z, landed_z, count, digest = args
    files = sorted({p for p in open(head_z, 'rb').read().split(b'\0') if p})
    landed = {p for p in open(landed_z, 'rb').read().split(b'\0') if p}
    unlanded = [p for p in files if p not in landed]
    if count != '-' and (str(len(unlanded)) != count or sha(b''.join(p + b'\0' for p in unlanded)) != digest):
        sys.exit(3)
    rows = files + sorted(landed - set(files))
    merged = sum(1 for p in rows if p in landed)
    out = [f'**Batch #{pr}**: {len(rows)} files, {merged} merged in {landing}, {len(rows) - merged} not merged.', '',
           '| File | Verdict | Reason |', '|---|---|---|']
    for p in rows:
        name = cell(p.decode('utf-8', 'replace'))
        if p in landed:
            out.append(f'| `{name}` | merged |  |')
        else:
            out.append(f'| `{name}` | not merged | not in this landing (its reason is in the check report of the batch) |')
    if merged < len(rows):
        out += ['', 'Files not merged can be sent again, in a new batch or on their own.']
    out += ['', f'_Reported by the sweep for head {head[:12]}: the run that landed it did not post this report whole._']
    print('\n'.join(out))
else:
    sys.exit(2)
PY
# report_receipt: a fresh receipt for one posted part (hex; python, else /dev/urandom)
report_receipt() {
  python3 -I -c 'import uuid; print(uuid.uuid4().hex)' 2>/dev/null ||
    od -An -tx1 -N16 /dev/urandom 2>/dev/null | tr -d ' \n' | grep -E '^[0-9a-f]{32}$'
}
# report_comments <repo> <pr> <out> [<since, ISO 8601>]: the pull request's comments (updated since <since>), page by
# page: at most BATCH_COMMENT_PAGES (5) pages of 100, never an open-ended --paginate (r8). 1 when a page cannot be read,
# or there are more pages than that (not read whole: what is on the pull request is unknown).
report_comments() {
  local repo=$1 pr=$2 out=$3 since=${4:-} p max=${BATCH_COMMENT_PAGES:-5} page n
  [[ $max =~ ^[1-9][0-9]?$ ]] || max=5
  : > "$out.pages" || return 1
  for (( p = 1; p <= max; p++ )); do
    # (r10: --include, so that a refusal's Retry-After reaches the sweep's counter (its cooldown); the headers are cut off)
    page=$(timeout 60 gh api --include "repos/$repo/issues/$pr/comments?per_page=100&page=$p${since:+&since=$since}" 2>/dev/null) || break
    page=$(tr -d '\r' <<< "$page" | awk 'NR == 1 && !/^HTTP\// { b = 1 } b { print; next } /^$/ { b = 1 }')
    n=$(jq 'if type == "array" then length else error("not a list") end' <<< "$page" 2>/dev/null) || break
    printf '%s\n' "$page" >> "$out.pages" || break
    if (( n < 100 )); then
      jq -s 'add // []' "$out.pages" > "$out" 2>/dev/null; n=$?; rm -f "$out.pages"; return "$n"
    fi
  done
  rm -f "$out.pages"; return 1
}
# post_part <repo> <pr> <comment json> <receipt> <work dir> <since>: 0 once GitHub holds the comment: its answer, or (a
# 5xx, a timeout, an answer lost) the bot's comment carrying the receipt, found by reading the comments updated since
# <since>. Not found, it is posted again (4 tries); unreadable, it is not (a duplicate is worse than a warning).
# r9: a rate limit (429, or a 403 that says so: gh_rate_limited) is retried only after its Retry-After (else 10 s per
# try), and never while the sweep's cooldown runs; any other 4xx (a locked conversation, a pull request gone, a body
# refused) is permanent for this pull request: status 4 at once, never retried (the sweep backs that one off and goes
# on). Every sleep ends by the deadline (GH_BUDGET_UNTIL, the sweep's): no time left, status 1 (the next sweep).
post_part() {
  local repo=$1 pr=$2 f=$3 r=$4 d=$5 since=$6 t id code wait
  for t in 1 2 3 4; do
    timeout 60 gh api --include -X POST "repos/$repo/issues/$pr/comments" --input "$f" > "$d/response" 2>/dev/null && return 0
    # (only gh's status line, never text in the body, says which answer it was)
    code=$(head -n 1 "$d/response" 2>/dev/null | sed -nE 's#^HTTP/[0-9.]+[[:space:]]+([1-5][0-9][0-9])([[:space:]].*)?$#\1#p' | tr -d '\r')
    if [[ $code == 429 || $code == 403 ]] && gh_rate_limited "$d/response"; then
      gh_budget_blocked && return 1   # (the sweep's cooldown: no more calls)
      wait=$(gh_retry_after "$d/response"); [[ -n $wait ]] || wait=$(( 10 * t ))
      if (( t == 4 )) || ! post_wait "$wait"; then echo "::warning::#$pr report refused (rate limit) after $t attempts" >&2; return 1; fi
      continue
    fi
    if [[ $code =~ ^4[0-9][0-9]$ ]]; then
      echo "::warning::#$pr report refused (HTTP $code): permanent for this pull request, not retried" >&2; return 4
    fi
    if ! report_comments "$repo" "$pr" "$d/comments.json" "$since"; then
      echo "::warning::#$pr report delivery uncertain ($r). Check comments before resending." >&2; return 1
    fi
    id=$(jq -r --arg m "<!-- batch-report $r -->" --arg b "${BATCH_BOT_LOGIN:-github-actions[bot]}" \
      '[.[] | select(.user.login == $b and ((.body // "") | gsub("\r\n"; "\n") | contains($m))) | .id][0] // empty' "$d/comments.json" 2>/dev/null)
    if [[ $id =~ ^[0-9]+$ ]]; then echo "$(date -u +%H:%M:%S) #$pr: found comment $id after a failed POST" >&2; return 0; fi
    gh_budget_blocked && return 1
    if (( t < 4 )) && ! post_wait $(( 10 * t )); then break; fi
  done
  echo "::warning::#$pr report delivery uncertain ($r): not found after $t attempts; the sweep posts it from its landing" >&2
  return 1
}
# post_wait <seconds> (r9): sleeps, unless that would end within 2 s of the deadline (GH_BUDGET_UNTIL): 1, no sleep
post_wait() {
  [[ $1 =~ ^[0-9]+$ ]] || return 1
  (( $(date +%s) + $1 + 2 <= ${GH_BUDGET_UNTIL:-9999999999} )) || return 1
  sleep "$1"
}
# gh_rate_limited <gh output file(s)> (r9): 0 when the answer is GitHub's rate limit: a 429, or a refusal that says
# "rate limit" (primary or secondary), "abuse", or x-ratelimit-remaining: 0. A plain 403 (a locked conversation, no
# permission) is not: it concerns one pull request, never the whole sweep.
gh_rate_limited() {
  cat -- "$@" 2>/dev/null | tr -d '\r' | grep -qiE '^HTTP/[0-9.]+ 429|HTTP 429|rate limit|abuse detection|^x-ratelimit-remaining: 0$'
}
# GH_HEADER_BLOCKS (r12, Codex 5): awk over gh --include output: hdr is 1 on the lines of a header block (a status line
# "HTTP/<v> <code>", its headers, to the blank line), 0 after; a block is followed by another only when its status was
# 1xx or 3xx (a 100 Continue, a redirect) and the next line is a status line: anything else is the body (never cut).
# A new block resets v (the caller's value); off is the byte offset of the body (C locale: length in bytes).
GH_HEADER_BLOCKS='
  !hdr && (NR == 1 || more) && /^HTTP\/[0-9.]+[ \t]+[1-5][0-9][0-9]([ \t\r]|$)/ { hdr = 1; more = 0; st = $2; v = ""; n += length($0) + 1; next }
  !hdr { exit }
  { n += length($0) + 1 }
  /^\r?$/ { hdr = 0; off = n; more = (st ~ /^[13]/); next }'
# gh_retry_after <gh --include output> (r9): the answer's Retry-After in seconds, or nothing. r10: at most a day (r9
# cut it to 3600: a longer wait GitHub asked for was not kept, and the calls went on while it still refused them).
# r11: seconds or an HTTP-date (r10 read seconds only); 0, a date already past, or anything unreadable is nothing (the
# caller's fallback: r10 took "Retry-After: 0" for a cooldown of 0 s). Also the sweep's counter's (gh_budget_install).
# r12 (Codex 5): the LAST header block's (a 1xx or 3xx block before it, as a 100 Continue or a redirect, is skipped:
# r11 read the first block only), its value trimmed of white space at both ends.
gh_retry_after() {
  local v s
  v=$(tr -d '\r' < "$1" 2>/dev/null | awk "$GH_HEADER_BLOCKS"'
    hdr && tolower($1) == "retry-after:" { x = $0; sub(/^[^:]*:[ \t]*/, "", x); sub(/[ \t]+$/, "", x); v = x }
    END { print v }')
  if [[ $v =~ ^[0-9]{1,9}$ ]]; then s=$(( 10#$v ))
  elif [[ $v =~ ^[A-Za-z]{3},\ [0-9]{2}\ [A-Za-z]{3}\ [0-9]{4}\ [0-9]{2}:[0-9]{2}:[0-9]{2}\ GMT$ ]] && s=$(date -u -d "$v" +%s 2> /dev/null); then
    s=$(( s - $(date +%s) ))
  else return 0; fi
  (( s >= 1 )) || return 0
  echo $(( s > 86400 ? 86400 : s ))
}
# post_report <repo> <pr> <report.md> <work dir> [<landed head> <landing> [<posted>]]: the report, part by part
# (report_py parts), each with its own receipt (<!-- batch-report <receipt> -->); for a landing, each part also carries
# <!-- batch-landed <head> <landing> <M> part <k>/<n> <hash> --> (the part manifest: notify_sweep confirms a landing's
# report by it). <posted> (report_py posted) names the parts already on the pull request: a part is skipped only when
# that manifest, n, k and hash are all there. r8: parts go in order and the first that fails stops the report (the
# rest wait for the sweep, never posted out of order). 0 when every part is confirmed; r9: 4 when GitHub refused a part
# for good (post_part), else 1.
post_report() {
  local repo=$1 pr=$2 md=$3 d=$4 head=${5:-} landing=${6:-} posted=${7:-} n k r line mark m hk since
  since=$(date -u -d "@$(( $(date +%s) - 600 ))" +%Y-%m-%dT%H:%M:%SZ)
  rm -rf "$d/parts"
  n=$(report_py parts "$md" "$d/parts" "${BATCH_REPORT_PART:-60000}" "${head:--}" "${landing:--}") && [[ $n =~ ^[1-9][0-9]*$ ]] ||
    { echo "::warning::#$pr: the report could not be prepared; the sweep posts it from its landing" >&2; return 1; }
  m=$(head -n 1 "$d/parts/manifest")
  for (( k = 1; k <= n; k++ )); do
    hk=$(awk -v k="$k" '$1 == k { print $2 }' "$d/parts/manifest")
    if [[ -n $head && -n $posted ]] && grep -qxF "part $m $n $k $hk" "$posted"; then continue; fi
    r=$(report_receipt) || { echo "::warning::#$pr: the report could not be identified" >&2; return 1; }
    line=""; (( n == 1 )) || line=$'\n'"_Part $k of $n._"$'\n'
    mark=""; [[ -z $head ]] || mark=$'\n'"<!-- batch-landed $head $landing $m part $k/$n $hk -->"
    jq -n --rawfile b "$d/parts/part.$k" --arg p "$line" --arg id "$r" --arg m "$mark" \
      '{body: ($b + $p + "\n<!-- batch-report " + $id + " -->" + $m)}' > "$d/comment.json" ||
      { echo "::warning::#$pr: the report could not be prepared" >&2; return 1; }
    post_part "$repo" "$pr" "$d/comment.json" "$r" "$d" "$since" || return $?   # (r9: 4, refused for good, kept)
  done
  return 0
}
# gh_budget_install <dir> (r8, the sweep): from here on every gh of this process and its children (the credit children,
# credit.sh, python's `gh api graphql`: PATH) goes through one counter. A call is refused at once (exit 1, "rate limit"
# in its message) when GH_BUDGET_CAP calls were made, when GH_BUDGET_UNTIL (epoch) is less than 2 s away, or while the
# shared cooldown runs: GitHub's rate limit (r9: a 429, or a 403 that says so; never a plain 403) starts it for the
# answer's Retry-After when gh shows it (r10: up to a day; r11: every REST call shows it, below), else GH_BUDGET_COOLDOWN (300) seconds.
# Each call is cut at the deadline. A gh that is an exported function (a runner's token wrapper, tools/merger_loop.sh)
# is kept behind the counter: it becomes gh_unbudgeted, and gh the counter. gh_budget_blocked: 0 when no call may go now.
gh_budget_install() {
  local d=$1 real
  [[ ${GH_BUDGET_DIR:-} != "$d" ]] || { echo 0 > "$d/calls"; return; }
  mkdir -p "$d/bin" && echo 0 > "$d/calls" || return 1
  if declare -F gh > /dev/null; then
    eval "gh_unbudgeted() $(declare -f gh | sed 1d)" && export -f gh_unbudgeted || return 1
    gh() { "$GH_BUDGET_DIR/bin/gh" "$@"; }; export -f gh
    real=gh_unbudgeted
  else
    real=$(type -P gh) || return 1
  fi
  { echo '#!/usr/bin/env bash'; declare -p GH_HEADER_BLOCKS; declare -f gh_retry_after; cat <<'SH'; } > "$d/bin/gh" || return 1
# the sweep's GitHub budget (tools/batch_lib.sh gh_budget_install)
d=${GH_BUDGET_DIR:?}; real=${GH_BUDGET_REAL:?}
exec 9>> "$d/lock" && flock -x 9 || exit 1
now=$(date +%s); n=$(cat "$d/calls" 2>/dev/null); cool=$(cat "$d/cooldown" 2>/dev/null)
[[ $n =~ ^[0-9]+$ ]] || n=0; [[ $cool =~ ^[0-9]+$ ]] || cool=0
cap=${GH_BUDGET_CAP:-400}; until=${GH_BUDGET_UNTIL:-9999999999}
# (a refusal says "rate limit": a caller that tells throttling apart (tools/credit_retries.py) sends no fallback for it)
if (( now < cool )); then echo "gh (sweep budget): not sent: GitHub's rate limit, the cooldown runs until $cool" >&2; exit 1; fi
if (( n >= cap )); then echo "gh (sweep budget): not sent: its $cap GitHub calls are spent (rate limit of the sweep)" >&2; exit 1; fi
if (( now + 2 > until )); then echo "gh (sweep budget): not sent: its deadline (rate limit of the sweep)" >&2; exit 1; fi
echo $(( n + 1 )) > "$d/calls"; exec 9>&-
t=$(( until - now )); c=${GH_BUDGET_CALL_SECONDS:-120}; (( t <= c )) || t=$c
o=$(mktemp) && e=$(mktemp) || exit 1
PATH=${PATH//"$d/bin:"/}   # (the gh behind the counter never finds the counter again)
# (r11: every REST read shows its headers to the counter (--include, cut off again below), so that a rate limit's
# Retry-After is the cooldown for any GET (tools/gh_get.sh, credit.sh's reads), not only the comment reads; r10 fell
# back to GH_BUDGET_COOLDOWN for them. Not with --paginate: a header block per page. r12 (Codex 5): right after `api`,
# never after the caller's last argument)
inc=0
if [[ ${1:-} == api ]] && ! printf '%s\n' "$@" | grep -qxE -- '--include|-i|--paginate'; then set -- api --include "${@:2}"; inc=1; fi
if [[ $real == gh_unbudgeted ]]; then rc=0; timeout -k 2 "$t" bash -c 'gh_unbudgeted "$@"' _ "$@" > "$o" 2> "$e" || rc=$?
else rc=0; timeout -k 2 "$t" "$real" "$@" > "$o" 2> "$e" || rc=$?; fi
# (r12, Codex 5: every leading header block is cut, a 100 Continue's or a redirect's before the answer's: GH_HEADER_BLOCKS.
# r13 (r12 review P3): a header block cut short (no blank line: no body) is cut whole too, never passed to the caller)
if (( inc )) && [[ $(head -c 5 "$o") == HTTP/ ]] && off=$(LC_ALL=C awk "$GH_HEADER_BLOCKS"' END { if (hdr) print -1; else if (off) print off; exit !(hdr || off) }' "$o"); then
  (( off < 0 )) || tail -c +"$(( off + 1 ))" "$o"
else cat "$o"; fi
cat "$e" >&2
# (r9: only GitHub's rate limit starts the cooldown: a 429, or a refusal that says "rate limit", "abuse" or
# x-ratelimit-remaining: 0 (tools/batch_lib.sh gh_rate_limited); a plain 403 (a locked conversation) concerns one pull
# request, never every call. Its Retry-After, when gh shows the headers (--include), is the cooldown; else
# GH_BUDGET_COOLDOWN)
if (( rc )) && ! grep -q '^gh (sweep budget): not sent' "$e" &&
   cat "$o" "$e" | tr -d '\r' | grep -qiE '^HTTP/[0-9.]+ 429|HTTP 429|rate limit|abuse detection|^x-ratelimit-remaining: 0$'; then
  ra=$(gh_retry_after "$o"); ra=$(( $(date +%s) + ${ra:-${GH_BUDGET_COOLDOWN:-300}} ))
  # (r12, Codex 5: under the lock, and never shortened: a call answered later with a shorter wait (or none: the
  # fallback) kept the cooldown another call had just set to a longer Retry-After; r11 wrote it unlocked, last one wins)
  if exec 9>> "$d/lock" && flock -x 9; then
    cool=$(cat "$d/cooldown" 2>/dev/null); [[ $cool =~ ^[0-9]+$ ]] || cool=0
    (( ra <= cool )) || { echo "$ra" > "$d/cooldown.tmp" && mv -f "$d/cooldown.tmp" "$d/cooldown"; }
    exec 9>&-
  fi
fi
rm -f "$o" "$e"; exit "$rc"
SH
  chmod +x "$d/bin/gh" || return 1
  export GH_BUDGET_DIR=$d GH_BUDGET_REAL=$real PATH="$d/bin:$PATH"
}
# sweep_child <seconds> <command...> (r10, Codex/Neon 4; the credit sweep's children): the command in a session of its
# own, stopped WHOLE at <seconds> (TERM to every process of the session and their descendants, SIGKILL 10 s later:
# tools/credit_retries.py run_session, the session kill of tools/writer_credit.py). GNU timeout signalled only its own
# process group: a nested `timeout 60 git` (a process group of its own) or a descendant in a new session ran on.
# 124 when it was cut. (No python3 or credit_retries.py beside this file: GNU timeout, as r9.)
sweep_child() {
  local secs=$1 py; shift
  py=$(dirname "${BASH_SOURCE[0]}")/credit_retries.py
  if [[ -f $py ]] && command -v python3 > /dev/null 2>&1; then
    python3 -I "$py" session "$secs" "$@"
  else
    timeout -k 10 "$secs" "$@"
  fi
}
gh_budget_calls() { local n; n=$(cat "${GH_BUDGET_DIR:-/nonexistent}/calls" 2>/dev/null); [[ $n =~ ^[0-9]+$ ]] || n=0; echo "$n"; }
gh_budget_blocked() {
  [[ -n ${GH_BUDGET_DIR:-} ]] || return 1
  local now cool; now=$(date +%s); cool=$(cat "$GH_BUDGET_DIR/cooldown" 2>/dev/null); [[ $cool =~ ^[0-9]+$ ]] || cool=0
  (( $(gh_budget_calls) >= ${GH_BUDGET_CAP:-400} || now + 2 > ${GH_BUDGET_UNTIL:-9999999999} || now < cool ))
}
# landing_obligations (r8): stdin `git log --first-parent --format='%x01%H %P%x09%ae%x09%ce%x09%ct%n%B'` of main;
# stdout one "<time> <landing> <pr> <head> <count|-> <sha256|-> <merge base|->" line per report a landing owes (r9: the
# merge base the head's files were listed from at the check, the Unlanded: line's 5th field; "-" for a 4-field line,
# which r8 wrote, and for a landing without one): a two-parent [batch]
# commit (its subject the lane's, as the credit sweep reads it; its head the second parent; its Unlanded: line for that
# pull request and head, else "- -": landed before r8); a bot [land] commit's Unlanded: lines; and, for a [batch]-lane pull request of a [land] commit (a "File: ... @<author>
# pr#<PR>" line) without one, the head a bot seal of the window names for it as a parent ("- -"). Nothing else: no PR
# lane, no [site] row, no other Sealed: line.
# r11 (Codex 5, again): a [land] commit and its seals are always in the same log, so r10's carried joins (<pending in>
# <pending out>, and their 7-day drop) are gone. r12: notify_found reads the [land] commit each seal names into the
# seal's log (r11 kept the chunk from ending between them, which held only for seals right after S).
landing_obligations() {
  awk -v e="$LAND_BOT_EMAIL" '
    function flush(   n) {
      if (kind == "batch") print ct, c, pr, head, (cnt == "" ? "-" : cnt), (dig == "" ? "-" : dig), (mb == "" ? "-" : mb)
      if (kind == "land") for (n in bpr) if (!(n in have) && sealed[c " " n] != "") print ct, c, n, sealed[c " " n], "-", "-", "-"
      kind = ""; cnt = ""; dig = ""; mb = ""; split("", bpr); split("", have); split("", sp)
    }
    function hex(s, l) { return length(s) == l && s ~ /^[0-9a-f]+$/ }
    substr($0, 1, 1) == "\001" {
      flush(); split(substr($0, 2), f, "\t"); np = split(f[1], ps, " "); c = ps[1]; ct = f[4]
      bot = (f[2] == e && f[3] == e && ct ~ /^[0-9]+$/); subject = 1; next
    }
    subject {
      subject = 0
      if (np == 3 && ct ~ /^[0-9]+$/ && $0 ~ /^\[batch\] [0-9]+ files? from @[^ ]+ \(#[1-9][0-9]*\)$/) {
        kind = "batch"; pr = $NF; gsub(/[^0-9]/, "", pr); head = ps[3]
      } else if (!bot) {
        next
      } else if (np == 2 && $0 ~ /^\[land\] [0-9]+ files \(/) {
        kind = "land"
      } else if (np >= 3 && $0 ~ /^\[seal\] [0-9]+ pull requests landed in [0-9a-f]+$/ && hex($NF, 40)) {
        kind = "seal"; s = $NF; for (k = 3; k <= np; k++) sp[ps[k]] = 1
      }
      next
    }
    kind == "batch" && $1 == "Unlanded:" && (NF == 5 || (NF == 6 && hex($6, 40))) && $2 == "#" pr && $3 == head && $4 ~ /^[0-9]+$/ && hex($5, 64) {
      cnt = $4; dig = $5; mb = (NF == 6 ? $6 : "")
    }
    kind == "seal" && $1 == "Sealed:" && NF == 3 && $2 ~ /^#[1-9][0-9]*$/ && ($3 in sp) { sealed[s " " substr($2, 2)] = $3 }
    kind == "land" && $1 == "Unlanded:" && (NF == 5 || (NF == 6 && hex($6, 40))) && $2 ~ /^#[1-9][0-9]*$/ && hex($3, 40) && $4 ~ /^[0-9]+$/ && hex($5, 64) {
      n = substr($2, 2); if (!(n in have)) print ct, c, n, $3, $4, $5, (NF == 6 ? $6 : "-"); have[n] = 1
    }
    kind == "land" && $1 == "File:" && NF == 6 && $5 ~ /^@[^ ]+$/ && $6 ~ /^pr#[1-9][0-9]*$/ { bpr[substr($6, 4)] = 1 }
    END { flush() }'
}
# notify_report <pr> <head> <landing> <count|-> <sha256|-> <merge base|-> <out.md> (r8): the report the landing owes,
# derived here (local reads only, GIT_NO_LAZY_FETCH): every file of the head (its diff against the merge base the check
# listed it from: r9, the Unlanded: line's own, so a commit of the head that landed on main in between changes nothing;
# without one, its merge base with the landing's first parent, as r8) as merged or not, the landing's files read from
# the landing (a [batch] commit's diff, a [land] commit's File: lines for the pull request). 0 written; 2 anything
# unreadable, the head not on main, or files that are not the ones the Unlanded: line names (the sweep defers it, never
# counts it reported).
# r12 (Codex 4): every step of it (its git reads, land_files_of, report_py) ends by the report sweep's deadline
# (notify_cap), and none starts with under 5 s left (r11: none had a limit).
notify_report() {
  local pr=$1 h=$2 c=$3 cnt=$4 dig=$5 mb=$6 out=$7 s lf
  local -x GIT_NO_LAZY_FETCH=1
  notify_git merge-base --is-ancestor "$h" refs/batch/main 2>/dev/null || return 2
  s=$(notify_git log -1 --format=%s "$c" 2>/dev/null) || return 2
  if [[ $s == "[batch] "* ]]; then
    notify_git diff --name-only --no-renames -z "$c^1" "$c" > "$out.landed" 2>/dev/null || return 2
  else
    lf=$(notify_cap land_files_of "$WS" "$c" "$pr") && [[ -n $lf ]] || return 2
    cut -f2 <<< "$lf" | tr '\n' '\0' > "$out.landed" || return 2
  fi
  if [[ $mb =~ ^[0-9a-f]{40}$ ]]; then
    notify_git merge-base --is-ancestor "$mb" "$h" 2>/dev/null || return 2
  else
    mb=$(notify_git merge-base "$c^1" "$h" 2>/dev/null) || return 2
  fi
  notify_git diff --name-only --no-renames -z "$mb" "$h" > "$out.head" 2>/dev/null || return 2
  notify_cap report_py report "$pr" "$c" "$h" "$out.head" "$out.landed" "$cnt" "$dig" > "$out" || return 2
}
# notify_sweep (r8, r9; the credit sweep, --sweep): the reports main's landings owe. r9: the set of reports still owed
# (<state>/unresolved) is the record, kept across jobs: BATCH_NOTIFY_STATE (batch-pr.yml keeps it in a cache of its
# own, restored and saved by the jobs that sweep), else this clone's .git/batch-notify. An obligation once read stays
# owed, whatever its age, until its report is confirmed (it leaves the set); r10: past BATCH_NOTIFY_KEEP_DAYS (30) it is
# kept and said as an ::error:: every sweep. Nothing is ever dropped for its age (r11: r10's 7-day drop of carried
# [land] commits is gone with them).
# Discovery (r11, Codex/Neon a-e): two cursors over main's first-parent line, each read in chunks of BATCH_NOTIFY_DEPTH
# (2000) commits (r12: a seal's [land] commit read with it: notify_found):
#   * live: the commits after <state>/checkpoint (r12: listed newest first, DEPTH + 1 at most; a gap over DEPTH is read
#     as a catch-up from the tip that stops at the old checkpoint, "<next> <stop>" in <state>/backfill; r13: it ends at
#     that stop only, whatever the commits' dates, never at the floor; r14: a gap folded into a catch-up already under
#     way keeps that catch-up's stop, the older one);
#   * catch-up: with no checkpoint (a first sweep, a lost or evicted cache), or one not on main, the checkpoint becomes
#     main's tip and <state>/backfill the commit the catch-up reads next, BACKWARDS from that tip (newest first), a chunk
#     a sweep (`git log -n`: its cost is the chunk's, never the whole history's, as r10's rev-list of the range was),
#     until main's first commit; then <state>/backfill is removed. r14 (Codex/Neon r13 P2-1): never at a date (r11-r13
#     ended it at a floor, BATCH_NOTIFY_SINCE / NOTIFY_SINCE_DEFAULT with a day's margin, read from the date of a
#     chunk's last commit: a backdated commit there ended it, and the landings below it were never read). Every catch-up
#     ends at a commit: its stop, or main's first commit.
#     New landings are read by the live cursor meanwhile, and their reports go first (below).
# A landing before r8 (no Unlanded: line) is owed only from BATCH_NOTIFY_SINCE on: r11, a fixed date (batch-pr.yml; else
# NOTIFY_SINCE_DEFAULT), never r10's "now - 72 h", which moved with every catch-up. The state's files are written set
# first, then the catch-up cursor, then the checkpoint, each only after its chunk was read and parsed whole (r11: a
# failed parse (landing_obligations) moves no cursor): a sweep cut between them reads a chunk again, never skips one.
# Every git read ends by the report sweep's own deadline (notify_git; r12: notify_report's steps too). One sweep at a
# time per state: a lock (flock) on <state>/lock from the load to the last save; a sweep that finds it held leaves the
# reports to the one that holds it.
# Delivery: each one BATCH_NOTIFY_GRACE (3 h) after its landing (the run that landed it posts it first): its report
# derived locally (notify_report; unreadable: deferred), the pull request's comments since the landing read
# (report_comments, a few pages at most), confirmed when one manifest is there whole; otherwise its missing parts posted
# in order. r11: the ones landed in the last BATCH_NOTIFY_HOURS (72) go first (their cursor <state>/cursor), then the
# older ones (<state>/cursor.old), so a catch-up's backlog never holds up a new landing's report. GitHub refusing a part
# for good (a 4xx other than a rate limit: post_report 4), or (r11, Neon f) the comments that cannot be read whole (a
# pull request gone, more than BATCH_COMMENT_PAGES pages, an answer that is not a list), backs that one off
# (BATCH_NOTIFY_BACKOFF (3600 s), doubled each time, a day at most) and the sweep goes on. Bounded: at most
# BATCH_NOTIFY_MAX (20) reports posted a sweep (r10: confirmed ones not counted), BATCH_NOTIFY_CALLS (60) gh calls and
# BATCH_NOTIFY_SECONDS (900) within the sweep's budget (gh_budget_install); a rate limit stops the sweep (no next pull
# request). Rotating cursors (the last one handled; a random start without one): one that always fails never holds up
# the others.
# <state>/unresolved lines: "<time> <landing> <pr> <head> <count|-> <sha256|-> <merge base|-> <not before> <tries>".
NOTIFY_SINCE_DEFAULT=1797552000   # (2026-12-18 00:00 UTC: the maintainer's report policy; batch-pr.yml sets the same)
# capped <until (epoch)> <most (s)> <command...> (r12, Codex 4): the command ended by <until>, <most> s at most (TERM,
# then KILL 5 s later); 124 at once, nothing started, when under 5 s are left. A function of this file runs in a bash of
# its own (its definition and the variables it reads: LAND_BOT_EMAIL, REPORT_PY, WS; r13: lane_cli's PUBLISHER_CLI, ROOT).
capped() {
  local u=$1 m=$2 t; shift 2
  [[ $u =~ ^[0-9]+$ ]] || u=9999999999
  t=$(( u - $(date +%s) - 2 )); (( t <= m )) || t=$m
  (( t >= 5 )) || return 124
  if declare -F "$1" > /dev/null; then
    timeout -k 5 "$t" bash -c "$(declare -f "$1"; declare -p LAND_BOT_EMAIL REPORT_PY WS PUBLISHER_CLI ROOT 2> /dev/null)"$'\n''"$@"' _ "$@"
  else
    timeout -k 5 "$t" "$@"
  fi
}
# notify_cap <command...>: by the report sweep's deadline (NOTIFY_UNTIL), 120 s at most. notify_git <git args>: git in
# $WS so (r11: r10's discovery had no limit, and ran on after the deadline)
notify_cap() { capped "${NOTIFY_UNTIL:-9999999999}" 120 "$@"; }
notify_git() { GIT_NO_LAZY_FETCH=1 notify_cap git -C "$WS" "$@"; }
# notify_found <out> <commit>...: the obligations of these commits (given newest first) to <out>; 1 when the log or the
# parser failed (r11, Codex d: r10 read the parser through a process substitution, its status never seen).
# r12 (Codex 6): each bot seal among them brings the [land] commit S it names into the same log (read by its id when it
# is not among them), so a [land] commit without an Unlanded: line is joined with every seal of it wherever a chunk
# ends. r11 kept them in one chunk by going on over the seals next to S, and lost S's report when a commit came between
# S and a seal, or (catch-up) its seals were more than SEAL_CHAIN_MAX. Such an S brought in owes only what its seals
# here name (its own Unlanded: lines are read in its own chunk).
notify_found() {
  local out=$1 f='%x01%H %P%x09%ae%x09%ce%x09%ct%n%B'; shift
  : > "$out" || return 1
  (( $# )) || return 0
  printf '%s\n' "$@" > "$out.ids" && notify_git log --no-walk=unsorted --stdin --format="$f" < "$out.ids" > "$out.log" || return 1
  awk -v e="$LAND_BOT_EMAIL" 'FILENAME == ARGV[1] { id[$1] = 1; next }
    substr($0, 1, 1) == "\001" { split(substr($0, 2), x, "\t"); np = split(x[1], ps, " "); bot = (x[2] == e && x[3] == e && np >= 3); subj = 1; next }
    subj { subj = 0; if (bot && $0 ~ /^\[seal\] [0-9]+ pull requests landed in [0-9a-f]+$/ && length($NF) == 40) s[$NF] = 1 }
    END { for (k in s) if (!(k in id)) print k }' "$out.ids" "$out.log" > "$out.more" || return 1
  if [[ -s $out.more ]]; then notify_git log --no-walk=unsorted --stdin --format="$f" < "$out.more" >> "$out.log" || return 1; fi
  landing_obligations < "$out.log" > "$out.all" || return 1
  awk 'FILENAME == ARGV[1] { x[$1] = 1; next } !($2 in x) || $5 == "-"' "$out.more" "$out.all" > "$out"
}
# notify_rotate <cursor file> <line>...: the lines from the first after the cursor's (time, landing, pr), wrapping
notify_rotate() {
  local f=$1 ct c pr i start x w h; shift
  (( $# )) || return 0
  local -a l=("$@")
  start=$(( RANDOM % $# ))
  if [[ -s $f ]] && read -r ct c pr < "$f" && [[ $ct =~ ^[0-9]+$ && $pr =~ ^[0-9]+$ ]]; then
    start=0
    for i in "${!l[@]}"; do
      read -r x w h _ <<< "${l[$i]}"
      if (( x > ct )) || { (( x == ct )) && [[ $w > $c || ( $w == "$c" && $h -gt $pr ) ]]; }; then start=$i; break; fi
    done
  fi
  printf '%s\n' "${l[@]:start}" "${l[@]:0:start}"
}
notify_sweep() {
  local st fd
  st=${BATCH_NOTIFY_STATE:-}
  [[ -n $st ]] || { st=$(git -C "$WS" rev-parse --absolute-git-dir 2>/dev/null) && st+=/batch-notify; } || return 0
  command -v flock > /dev/null || { echo "::warning::the report sweep needs flock (util-linux): no reports this sweep" >&2; return 0; }
  mkdir -p "$st" && exec {fd}>> "$st/lock" || return 0
  if flock -n "$fd"; then
    notify_sweep_locked "$st"
  else
    echo "::warning::another report sweep holds $st: the reports are left to it" >&2
  fi
  exec {fd}>&-
  return 0
}
notify_sweep_locked() {
  local st=$1 hours=${BATCH_NOTIFY_HOURS:-72} depth=${BATCH_NOTIFY_DEPTH:-2000} grace=${BATCH_NOTIFY_GRACE:-10800}
  local max=${BATCH_NOTIFY_MAX:-20} since=${BATCH_NOTIFY_SINCE:-$NOTIFY_SINCE_DEFAULT} calls=${BATCH_NOTIFY_CALLS:-60}
  local secs=${BATCH_NOTIFY_SECONDS:-900} keep=${BATCH_NOTIFY_KEEP_DAYS:-30} back=${BATCH_NOTIFY_BACKOFF:-3600}
  local now line ct c pr h cnt dig mb nb tries w rc took=0 i k cp tip bf stop next_bf="" live_ok=0 back_ok=0 x cursor
  local -a list=() recent=() older=() live=() past=() ids=()
  local -A owed=()
  [[ $hours =~ ^[1-9][0-9]{0,3}$ ]] || hours=72; [[ $depth =~ ^[1-9][0-9]{0,5}$ ]] || depth=2000
  [[ $grace =~ ^[0-9]{1,6}$ ]] || grace=10800; [[ $max =~ ^[1-9][0-9]{0,2}$ ]] || max=20
  [[ $since =~ ^[0-9]{1,12}$ ]] || since=$NOTIFY_SINCE_DEFAULT; [[ $calls =~ ^[1-9][0-9]{0,3}$ ]] || calls=60; [[ $secs =~ ^[1-9][0-9]{0,4}$ ]] || secs=900
  [[ $keep =~ ^[1-9][0-9]{0,3}$ ]] || keep=30; [[ $back =~ ^[1-9][0-9]{0,5}$ ]] || back=3600
  # (r12, Codex 2: BATCH_NOTIFY_SINCE bounds only the reports owed by landings before r8 (no Unlanded: line), never how
  # far back an Unlanded: line is read. r14: no date bounds the read at all: a catch-up ends at its stop or main's
  # first commit)
  now=$(date +%s)
  local -x NOTIFY_UNTIL=$(( now + secs ))
  (( NOTIFY_UNTIL <= ${GH_BUDGET_UNTIL:-9999999999} )) || NOTIFY_UNTIL=$GH_BUDGET_UNTIL
  # (the set as kept: one line per landing, pull request and head; a malformed line is dropped)
  if [[ -s $st/unresolved ]]; then
    while read -r ct c pr h cnt dig mb nb tries; do
      [[ $ct =~ ^[0-9]+$ && $c =~ ^[0-9a-f]{40}$ && $pr =~ ^[1-9][0-9]*$ && $h =~ ^[0-9a-f]{40}$ && $nb =~ ^[0-9]+$ && $tries =~ ^[0-9]+$ ]] || continue
      owed["$c $pr $h"]="$ct $c $pr $h $cnt $dig $mb $nb $tries"
    done < "$st/unresolved"
  fi
  notify_save() { printf '%s\n' "${owed[@]}" | sed '/^$/d' | sort -k1,1n -k2,2 -k3,3n > "$st/unresolved.tmp" && mv -f "$st/unresolved.tmp" "$st/unresolved"; }
  notify_take() {  # <obligations file>: each one not yet owed (one before r8 only from BATCH_NOTIFY_SINCE on)
    while read -r ct c pr h cnt dig mb; do
      [[ -n $c && -z ${owed["$c $pr $h"]:-} ]] || continue
      [[ $cnt != - ]] || (( ct >= since )) || continue
      owed["$c $pr $h"]="$ct $c $pr $h $cnt $dig $mb 0 0"
    done < "$1"
  }
  # discovery: the live cursor, then the catch-up
  cp=$(head -c 41 "$st/checkpoint" 2>/dev/null | tr -d '\n')
  # (<state>/backfill: "<next> [<stop>]"; r12: the catch-up of a live gap ends at its <stop>, the old checkpoint)
  bf=""; stop=""; [[ ! -s $st/backfill ]] || read -r bf stop _ < "$st/backfill" || true
  [[ $bf =~ ^[0-9a-f]{40}$ ]] || bf=""; [[ -n $bf && $stop =~ ^[0-9a-f]{40}$ ]] || stop=""
  rc=0; tip=$(notify_git rev-parse -q --verify 'refs/batch/main^{commit}' 2>/dev/null) || rc=1
  if (( ! rc )) && [[ $cp =~ ^[0-9a-f]{40}$ ]]; then
    notify_git merge-base --is-ancestor "$cp" "$tip" 2>/dev/null || rc=$?
    (( rc == 0 || rc == 124 || rc == 137 )) || rc=1   # (a checkpoint this clone does not have is not on main either)
  else (( rc )) || rc=1; fi
  if (( rc == 0 )); then
    # (r12, Codex 3: newest first, DEPTH + 1 commits at most. r11 listed the whole cp..tip range oldest first (--reverse)
    # and read it DEPTH a sweep from its old end: a stale checkpoint's gap was listed whole every sweep, and the
    # landings at main's tip waited behind it)
    mapfile -t live < <(notify_git log --first-parent -n "$(( depth + 1 ))" --format=%H "$cp..$tip" 2>/dev/null; echo "rc=$?")
    if [[ ${live[-1]} == rc=0 ]]; then
      unset 'live[-1]'
      if (( ${#live[@]} <= depth )); then
        notify_found "$BC.notify.live" "${live[@]}" && live_ok=1
        (( ! ${#live[@]} )) || cp=${live[0]}
      else
        # (a gap larger than a chunk: a catch-up back from the tip, the tip's chunk this sweep, that ends at the old
        # checkpoint; one already under way is folded into it: then the whole catch-up again, from the tip to THAT
        # catch-up's stop (the older one: below the old checkpoint), or to main's first commit when it has none, so that
        # no range is ever left out. r14 (Codex/Neon r13 P2-1): r12-r13 dropped the stop here, and the catch-up ended at
        # the floor: a backdated commit at a chunk's end left the landings below it unread)
        echo "$(date -u +%H:%M:%S) the report sweep's checkpoint ${cp:0:12} is over $depth commits behind main: read back from ${tip:0:12}" >&2
        [[ -n $bf ]] || stop=$cp
        cp=$tip; bf=$tip; live_ok=1; : > "$BC.notify.live" || live_ok=0
      fi
    fi
  elif (( rc == 1 )) && [[ -n $tip ]]; then
    # (no checkpoint, or one not on main: the catch-up, from main's tip backwards)
    [[ ! -s $st/checkpoint ]] || echo "::warning::the report sweep's checkpoint ${cp:0:12} is not on main: main's landings are read again, back from its tip (a catch-up)" >&2
    echo "$(date -u +%H:%M:%S) the report sweep catches up from ${tip:0:12} back to main's first commit" >&2
    cp=$tip; bf=$tip; stop=""; live_ok=1; : > "$BC.notify.live" || live_ok=0
  fi
  if (( live_ok )) && [[ -n $bf ]]; then
    # ("<commit> <time> <parents>", a separator that is not white space: main's first commit has no parent). r12
    # (Codex 6): a chunk may end anywhere, between a [land] commit and its seals too: notify_found reads the [land]
    # commit each seal names with it (r11 went on past the oldest seals, SEAL_CHAIN_MAX at most)
    mapfile -t past < <(notify_git log --first-parent -n "$depth" --format='%H%x1f%ct%x1f%P' "$bf" ${stop:+"^$stop"} 2>/dev/null; echo "rc=$?")
    if [[ ${past[-1]} == rc=0 ]]; then
      unset 'past[-1]'; next_bf=""
      if (( ${#past[@]} )); then
        ids=("${past[@]%%$'\x1f'*}")
        IFS=$'\x1f' read -r x ct next_bf <<< "${past[-1]}"; next_bf=${next_bf%% *}
        # (done: main's first commit (no parent), or the stop. r13 (Codex r12 P2-1): never at the floor with a stop; r14
        # (Codex/Neon r13 P2-1): never at the floor without one either (an empty-cache recovery): a commit dated before
        # it (a backdated one) at a chunk's end left the rest of main, and its landings, unread)
        [[ -z $stop || $next_bf != "$stop" ]] || next_bf=""
        notify_found "$BC.notify.past" "${ids[@]}" && back_ok=1
      else
        : > "$BC.notify.past" && back_ok=1   # (nothing left above the stop)
      fi
    fi
  fi
  if (( ! live_ok || ( ${#bf} && ! back_ok ) )); then
    echo "::warning::the landings of main could not be read whole by the deadline: the reports they owe are found by the next sweep (those already owed are sent now)" >&2
  fi
  (( ! live_ok )) || notify_take "$BC.notify.live"
  (( ! back_ok )) || notify_take "$BC.notify.past"
  # (the set first, then the catch-up's cursor, then the checkpoint: a sweep cut between them reads a chunk again)
  notify_save || { echo "::warning::the reports still owed could not be saved ($st)" >&2; return 0; }
  if [[ -n $bf ]]; then
    (( back_ok )) && bf=$next_bf
    if [[ -n $bf ]]; then echo "$bf${stop:+ $stop}" > "$st/backfill.tmp" && mv -f "$st/backfill.tmp" "$st/backfill" || return 0
    else rm -f "$st/backfill" || return 0; echo "$(date -u +%H:%M:%S) the report sweep's catch-up is done" >&2; fi
  fi
  (( ! live_ok )) || { echo "$cp" > "$st/checkpoint.tmp" && mv -f "$st/checkpoint.tmp" "$st/checkpoint"; } || return 0
  # (r10, Codex/Neon 2: one owed longer than BATCH_NOTIFY_KEEP_DAYS stays in the set, tried as any other, and is said
  # as an error every sweep, where the owner sees it)
  i=0
  for k in "${!owed[@]}"; do
    read -r ct c pr h _ <<< "${owed[$k]}"
    if (( ct + keep * 86400 < now )); then
      i=$(( i + 1 ))
      (( i > 20 )) || echo "::error title=Batch report not sent::#$pr: the report of its landing ${c:0:12} (head ${h:0:12}) is still not confirmed after $keep days: kept, tried every sweep" >&2
    fi
  done
  (( i <= 20 )) || echo "::error title=Batch reports not sent::$i landing reports are still not confirmed after $keep days (20 named above): kept, tried every sweep" >&2
  # (r11, item a: the ones landed in the last BATCH_NOTIFY_HOURS first, each class in its own rotating order)
  while read -r line; do
    [[ -n $line ]] || continue
    if (( ${line%% *} + hours * 3600 >= now )); then recent+=("$line"); else older+=("$line"); fi
  done < <(printf '%s\n' "${owed[@]}" | awk -v now="$now" -v g="$grace" 'NF == 9 && $1 + g <= now && $8 <= now' | sort -k1,1n -k2,2 -k3,3n)
  mapfile -t list < <(notify_rotate "$st/cursor" "${recent[@]}"; notify_rotate "$st/cursor.old" "${older[@]}")
  (( ${#list[@]} )) || return 0
  # (its share of the sweep's budget: never more than the sweep's own cap and deadline)
  local cap0=${GH_BUDGET_CAP:-400}
  local -x GH_BUDGET_CAP=$(( $(gh_budget_calls) + calls )) GH_BUDGET_UNTIL=$NOTIFY_UNTIL
  (( GH_BUDGET_CAP <= cap0 )) || GH_BUDGET_CAP=$cap0
  # (backed off: BATCH_NOTIFY_BACKOFF, doubled each time, a day at most)
  notify_later() {
    tries=$(( tries + 1 )); k=$(( back << (tries < 6 ? tries - 1 : 5) )); (( k <= 86400 )) || k=86400
    owed["$c $pr $h"]="$ct $c $pr $h $cnt $dig $mb $(( $(date +%s) + k )) $tries"
    echo "::warning::#$pr: $1 (the report of ${c:0:12}, try $tries): tried again in ${k}s" >&2
  }
  # (r10, Codex/Neon 3: every one that is due is looked at, until the budget ends: BATCH_NOTIFY_MAX caps the reports
  # POSTED a sweep, not the ones read. A confirmed one costs its comment reads, within BATCH_NOTIFY_CALLS.)
  for line in "${list[@]}"; do
    read -r ct c pr h cnt dig mb nb tries <<< "$line"
    cursor=$st/cursor; (( ct + hours * 3600 >= now )) || cursor=$st/cursor.old
    if gh_budget_blocked; then
      echo "$(date -u +%H:%M:%S) the report sweep stops at #$pr (its GitHub budget is spent, or GitHub throttles it): the rest wait for the next sweep" >&2; break
    fi
    w="$BC.notify.$pr.${c:0:12}"; rm -rf "$w"; mkdir -p "$w" || break
    rc=0; notify_report "$pr" "$h" "$c" "$cnt" "$dig" "$mb" "$w/report.md" || rc=$?
    if (( rc )); then
      echo "::warning::#$pr: the landing ${c:0:12} of head ${h:0:12} cannot be read or checked here: the report it owes waits for the next sweep" >&2
      echo "$ct $c $pr" > "$cursor"; continue
    fi
    if ! report_comments "$REPO" "$pr" "$w/comments.json" "$(date -u -d "@$(( ct - 600 ))" +%Y-%m-%dT%H:%M:%SZ)" ||
       ! report_py posted "$w/comments.json" "$h" "$c" "${BATCH_BOT_LOGIN:-github-actions[bot]}" > "$w/posted"; then
      gh_budget_blocked && { echo "$(date -u +%H:%M:%S) the report sweep stops at #$pr (GitHub throttles it): the rest wait" >&2; break; }
      notify_later "its comments could not be read whole"   # (r11, Neon f: r10 read them again every sweep, forever)
    elif grep -q '^complete ' "$w/posted"; then
      unset "owed[$c $pr $h]"
    elif (( took >= max )); then
      echo "$(date -u +%H:%M:%S) the report sweep posted $max reports (BATCH_NOTIFY_MAX): #$pr and the rest wait for the next sweep" >&2; break
    elif took=$(( took + 1 )); post_report "$REPO" "$pr" "$w/report.md" "$w" "$h" "$c" "$w/posted"; then
      echo "$(date -u +%H:%M:%S) #$pr: the report of its landing in ${c:0:12} posted by the sweep" >&2
      unset "owed[$c $pr $h]"
    else
      rc=$?
      if (( rc == 4 )); then   # (r9: refused for good on this pull request: backed off, the next one goes on)
        notify_later "GitHub refused the report for good"
      else
        gh_budget_blocked && { notify_save; echo "$(date -u +%H:%M:%S) the report sweep stops at #$pr (GitHub throttles it): its report and the rest wait" >&2; break; }
        echo "$(date -u +%H:%M:%S) #$pr: the report of ${c:0:12} was not posted whole: the next sweep posts the rest" >&2
      fi
    fi
    notify_save || echo "::warning::the reports still owed could not be saved ($st)" >&2
    echo "$ct $c $pr" > "$cursor"
  done
  return 0
}
# notify_landing <git dir> <ref> <pr> <head>: the landing of <head> on <ref> and the files it landed for <pr>: prints
# "<commit>" then "<path>" lines. Status 1: <head> did not land (not on <ref>); 2: it did, but its landing (a [batch]
# commit with the head as second parent, or the [land] commit S its seal names, seal_landings_of) cannot be read here,
# or a read failed (r8: never swallowed); 3: it is on <ref> by another way (no lane landing).
notify_landing() {
  local g=$1 ref=$2 pr=$3 h=$4 c lf lr=0 log
  git -C "$g" rev-parse -q --verify "$h^{commit}" > /dev/null 2>&1 && git -C "$g" merge-base --is-ancestor "$h" "$ref" 2>/dev/null || return 1
  log=$(git -C "$g" log --first-parent --format='%H %P %s' "$ref" 2>/dev/null) || return 2
  c=$(awk -v h="$h" -v pr="(#$pr)" '$3 == h && $4 == "[batch]" && $NF == pr {print $1; exit}' <<< "$log")
  if [[ -n $c ]]; then
    lf=$(git -C "$g" diff --name-only --no-renames "$c^1" "$c" 2>/dev/null) || return 2
    printf '%s\n' "$c"; [[ -z $lf ]] || printf '%s\n' "$lf"; return 0
  fi
  while read -r c; do
    [[ $c == unreadable ]] && return 2
    lr=0; lf=$(land_files_of "$g" "$c" "$pr") || lr=$?
    (( lr == 2 )) && return 2
    [[ $lr == 0 && -n $lf ]] && { printf '%s\n' "$c"; cut -f2 <<< "$lf"; return 0; }
  done < <(seal_landings_of "$g" "$ref" "$h")
  return 3
}
# land_sweep_awk '<action>': over `git log --format='%x01%H %P %ae %ce%n%B'` of [land] commits, <action> run once for
# each (c, n): c a one-parent commit of the bot (author and committer) whose SUBJECT is "[land] N files (" (a body
# line that only looks like one names nothing), n a pull request a [batch] row's "File: ... @<author> pr#<n>" line of
# it names.
land_sweep_awk() {
  awk -v e="$LAND_BOT_EMAIL" 'substr($0, 1, 1) == "\001" { c = (NF == 4 && $3 == e && $4 == e) ? substr($1, 2) : ""; subj = 1; next }
    subj { subj = 0; if ($0 !~ /^\[land\] [0-9]+ files \(/) c = ""; next }
    c != "" && $1 == "File:" && NF == 6 && $5 ~ /^@[^ ]+$/ && $6 ~ /^pr#[1-9][0-9]*$/ { n = substr($6, 4); k = c " " n; if (!(k in s)) { s[k] = 1; '"$1"' } }'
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
  t0=$(date +%s)
  while :; do
    left=$(( budget - ($(date +%s) - t0) ))
    (( left > 0 )) || { echo timeout; return 0; }
    w=$left; (( w <= slice )) || w=$slice
    t1=$(date +%s)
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
  done
}
lane_iso() { date -u -d "@$1" +%Y-%m-%dT%H:%M:%SZ; }   # epoch seconds -> the filing time the store takes

# A [site] landing commit names its claim: "[site] N files (claim c...)" from a lane, "[site] N files (claims c1 c2 ...)"
# from the publisher's ONE aggregated commit of a turn (several claims' Receipt: lines; "[land] ..." under
# .github/landing-batch). site_subject_claims <subject>:
# the claims it names, comma-joined, or nothing (not a landing subject).
site_subject_claims() {
  awk '/^\[(site|land)\] [0-9]+ files \(claims? c[0-9]+( c[0-9]+)*\)$/ { s = $0; sub(/^.*\(claims? /, "", s); sub(/\)$/, "", s); gsub(/ /, ",", s); print s }' <<< "$1"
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
