#!/usr/bin/env bash
# Main's clone for the other jobs, as a workflow artifact (oma-ws-clone): main-clone.yml makes one every two hours,
# batch-pr.yml starts from the newest. An artifact, not a cache: one clone is 5.6 GB and the repository's caches may hold
# 10 GB, 3.6 GB of them taken, so a newer save could only replace the last one, never stand beside it (23 Dec).
#   take   $WS from the newest usable artifact, else the one before it, within 29 minutes; stopped, it leaves nothing.
#          Usable: not expired, and made by a finished, successful run of main-clone.yml on this repository's main (asked of
#          GitHub: any workflow, a fork's too, can give an artifact that name). Outputs ok=1, restored=oma-ws-v1-<its day> (what tools/ws_cache_fetch.sh calls a save). Anything wrong:
#          no output, $WS untouched, exit 0: the job goes on as if there were none
#   clean  what a take cut off may have left, before anything else fills $WS
#   pause  the wait for this run's time (two hours after the last)
#   goal   main's tip as GitHub's REST API gives it, asked before the fetch (output tip)
#   steps  main brought nearer when a whole fetch is refused: a few hours of main at a time, each kept
#   check  the clone, before it is given to anyone: main holds TIP, whole, no credential, few packs
#   tar    $WS/.git into $OUT
#   drop   this workflow's artifacts beyond this run's and the last usable one, once this run's is listed
#   day    the caches' save of the day (oma-ws-v1-*), what a job starts from without an artifact: is a new one due, and is
#          there room (output key)
set -uo pipefail
WS=${WS:-/mnt/oma/ws}; NAME=oma-ws-clone; REF=refs/remotes/origin/main; P=$WS/.git/objects/pack
out() { [[ -n ${GITHUB_OUTPUT:-} ]] && echo "$1" >> "$GITHUB_OUTPUT"; return 0; }
say() { echo "main's clone: $*"; }
# <seconds>: that, or what is left until END (set by take alone)
cap() { local l=$(( ${END:-SECONDS + $1} - SECONDS )); echo $(( l >= $1 ? $1 : l > 1 ? l : 1 )); }
# (the clone read with no network: never a lazy fetch, and bounded)
g() { GIT_NO_LAZY_FETCH=1 timeout -k 10 "$(cap "${GT:-60}")" git -C "$WS" -c gc.auto=0 -c maintenance.auto=false "$@"; }
npacks() { find "$P" -maxdepth 1 -name '*.pack' 2> /dev/null | wc -l; }
# "<id> <bytes> <made, epoch s> <its run>" of the artifacts of that name still there, newest first
list() {
  timeout -k 10 "$(cap 60)" gh api --paginate "repos/$REPO/actions/artifacts?name=$NAME&per_page=100" --jq \
    '.artifacts[] | select(.name == "'$NAME'" and .expired == false and .workflow_run.head_branch == "main" and .workflow_run.head_repository_id == .workflow_run.repository_id) | "\(.id) \(.size_in_bytes) \(.created_at | sub("\\.[0-9]+"; "") | fromdateiso8601) \(.workflow_run.id)"' |
    grep -E '^[0-9]+ [0-9]+ [0-9]+ [0-9]+$' | sort -k3,3nr
}
# <run> [done|failed]: is it a run of main-clone.yml on this repository's main (done: finished, and successful; failed:
# finished, and not)
ours() {
  local got; [[ $1 =~ ^[0-9]+$ ]] || return 1
  got=$(timeout -k 10 "$(cap 60)" gh api "repos/$REPO/actions/runs/$1" --jq \
    '"\(.path | sub("@(refs/heads/)?main$"; "")) \(.head_branch) \(.event) \(.repository.full_name) \(.head_repository.full_name) \(.conclusion)"') || return 1
  [[ $got =~ ^\.github/workflows/main-clone\.yml\ main\ (schedule|workflow_dispatch|push)\ ([^ ]+)\ ([^ ]+)\ ([a-z_]+)$ ]] || return 1
  [[ ${BASH_REMATCH[2]} == "$REPO" && ${BASH_REMATCH[3]} == "$REPO" ]] || return 1
  case ${2:-} in done) [[ ${BASH_REMATCH[4]} == success ]] ;; failed) [[ ${BASH_REMATCH[4]} != success && ${BASH_REMATCH[4]} != null ]] ;; esac
}
# <artifact> <zip>: the bytes that run uploaded? (GitHub's digest of the artifact is its zip's sha256)
same() {
  local d; d=$(timeout -k 10 "$(cap 60)" gh api "repos/$REPO/actions/artifacts/$1" --jq '.digest // ""') || return 1
  [[ $d =~ ^sha256:[0-9a-f]{64}$ && $(timeout -k 10 "$(cap 300)" sha256sum < "$2") == "${d#sha256:} "* ]]
}
# <commit>: main's tip as GitHub gives it now, or one before it? (page 2: the answer without the changed files)
on_main() {
  local s k; [[ $1 =~ ^[0-9a-f]{40}$ ]] || return 1
  for k in 1 2 3; do
    s=$(timeout -k 10 "$(cap 60)" gh api "repos/$REPO/compare/$1...refs/heads/main?per_page=1&page=2" --jq .status) && { [[ $s == ahead || $s == identical ]]; return; }
    (( k == 3 )) || sleep $(( k * 10 ))
  done
  return 1
}
# is $WS the clone a job makes itself, whole: ws_cache_fetch.sh's own tests, and nothing of a credential or a hook in it
intact() {
  local c; WHY="not that clone (origin, filter, shallow, HEAD or index)"
  [[ $(g remote get-url origin 2> /dev/null) == "https://github.com/$REPO" && $(g config remote.origin.promisor) == true && $(g config remote.origin.partialclonefilter) == blob:none &&
     $(g rev-parse --is-shallow-repository 2> /dev/null) == false && $(g symbolic-ref -q HEAD) == refs/heads/main && ! -e $WS/.git/index ]] || return 1
  WHY="a credential, a redirection or a hook in it"
  c=$(g config --local --name-only --list) || return 1
  ! grep -qiE 'extraheader|credential|insteadof|include|hookspath|sshcommand|proxy|fsmonitor' <<< "$c" && ! grep -qiE 'authorization|x-access-token|://[^/]*@' "$WS/.git/config" || return 1
  [[ -z $(find "$WS/.git/hooks" -type f ! -name '*.sample' 2> /dev/null) ]] || return 1
  WHY="main, its tree or its history cannot be read"
  g rev-parse -q --verify "$REF^{commit}" > /dev/null 2>&1 && GT=90 g ls-tree -r -t --full-tree "$REF" > /dev/null 2>&1 && GT=150 g rev-list --first-parent --count "$REF" > /dev/null 2>&1
}

# (one file out of a zip of over 4 GB, its checksum checked at the end)
export UNZIP='import shutil, sys, zipfile
shutil.copyfileobj(zipfile.ZipFile(sys.argv[1]).open("ws.tar.zst"), sys.stdout.buffer, 1 << 22)'
left() { rm -rf -- "${RUNNER_TEMP:?}/$NAME.zip" "${WS:?}.art"; }
# GitHub stops a step (its time is over, a cancel) with SIGINT to its first process alone, SIGTERM 7.5 s later, and the end
# of all of them 2.5 s after that. Bash runs no trap while it waits for a command in front, so the work is done behind: at the
# signal it is stopped first, then every process under it, and up to 13 GB are removed at once. (The workflows "exec" this
# file: that first process is this one.) The parents are listed before their children, and all are killed in one go
under() { local p; for p in $(pgrep -P "$1"); do echo "$p"; under "$p"; done; }
stopped() {
  trap '' INT TERM HUP
  if [[ -n ${WORK:-} ]] && kill -STOP "$WORK" 2> /dev/null; then kill -KILL "$WORK" $(under "$WORK") 2> /dev/null; wait "$WORK" 2> /dev/null; fi
  left; say "stopped: nothing of it left"; exit 143
}
take() {
  WORK=""; trap stopped INT TERM HUP; trap left EXIT
  take_ & WORK=$!
  wait "$WORK"; WORK=""; return 0
}
take_() {
  local got id size at run z=$RUNNER_TEMP/$NAME.zip tried=0 took=0 free t0 to=$WS
  trap - EXIT INT TERM HUP; END=$(( SECONDS + ${TAKE_BUDGET:-1740} ))   # (the step has 32 minutes)
  got=$(list) || { say "no artifact, or the list could not be read"; return 0; }
  while read -r id size at run; do
    (( ++tried <= 6 )) || break
    ours "$run" done || { say "artifact $id not used: run $run is not a finished main-clone.yml on main"; continue; }
    # (room for the archive in $RUNNER_TEMP and for the clone out of it, about 1.4 times as big, beside $WS: each on its
    # own disk, or both on one. The cache's restore needs the same)
    free=$(df -PB1 "$RUNNER_TEMP" "$(dirname "$to")" | awk -v s="$size" 'NR == 2 { d = $1; a = $4 } NR == 3 { print ($1 == d ? a > s * 2.5 : a > s * 1.05 && $4 > s * 1.5) ? "ok" : a " and " $4 }')
    [[ $free == ok ]] || { say "artifact $id not used: ${free:-unknown} bytes free for one of $size"; return 0; }
    # (beside $WS, moved there only once it is whole: a step cut off here leaves nothing for the cache's restore to mix with.
    # A download or an archive cut short: Python, zstd and tar each refuse it)
    # (a second one only with the time for it: not after a download of over 12 minutes)
    (( ++took == 1 || END - SECONDS >= 1000 )) || { say "artifact $id not tried: $(( END - SECONDS ))s left"; return 0; }
    t0=$(date +%s); WS=$to.art; WHY="it could not be downloaded"; rm -rf "${to:?}.art"; mkdir -p "$to.art"
    if timeout -k 10 "$(( $(cap 1200) > 300 ? $(cap 1200) - 300 : 1 ))" gh api "repos/$REPO/actions/artifacts/$id/zip" > "$z" && WHY="its digest is not GitHub's" && same "$id" "$z" && WHY="it could not be unpacked" &&
       timeout -k 10 "$(cap 240)" bash -o pipefail -c 'python3 -I -c "$UNZIP" "$1" | zstd -dq | tar --no-same-owner -xf - -C "$2"' _ "$z" "$to.art" &&
       intact && WHY="its main is not an ancestor of main's tip, or GitHub did not say" && on_main "$(g rev-parse -q --verify "$REF^{commit}")" &&
       WHY="it could not be moved into place" && rm -rf "${to:?}" && mv -T "$to.art" "$to"; then
      rm -f "$z"; out "restored=oma-ws-v1-$(date -u -d "@$at" +%Y%m%d)"; out ok=1
      say "from artifact $id, $size bytes, made $(date -u -d "@$at" +%FT%TZ) by run $run, in $(( $(date +%s) - t0 ))s"; return 0
    fi
    rm -rf "$z" "${to:?}.art"; echo "::warning title=main's clone::artifact $id not used: $WHY"
    WS=$to; (( took < 2 )) || return 0
  done <<< "$got"
  say "no usable artifact"
}

# wait until START (epoch, given by the run before), or until someone asks for a clone now: another run of this workflow
# waits behind this one (not a scheduled one: one may come every half hour, and would end every wait). Then due=1, but for a
# scheduled run when the last clone is under 45 minutes old
pause() {
  local now others got id at run
  now=$(date +%s)
  if [[ ${START:-} =~ ^[0-9]{10}$ ]] && (( START - now <= 10800 )); then
    while now=$(date +%s); (( now < START )); do
      others=$(timeout 60 gh api "repos/$REPO/actions/workflows/main-clone.yml/runs?per_page=10" --jq "[.workflow_runs[] | select(.id != $RUN_ID and .event != \"schedule\" and (.status == \"pending\" or .status == \"queued\"))] | length") || others=0
      if [[ $others =~ ^[1-9] ]]; then say "another run waits behind this one: no more waiting"; break; fi
      sleep "$(( START - now < 180 ? START - now : 180 ))"
    done
  elif [[ $EVENT == schedule ]] && got=$(list); then
    while read -r id _ at run; do
      (( now - at < 2700 )) || break
      if ours "$run" done; then say "artifact $id is $(( (now - at) / 60 )) min old: none due"; return 0; fi
    done <<< "$got"
  fi
  out due=1
}

goal() {
  local t k
  for k in 1 2 3; do
    t=$(timeout 60 gh api "repos/$REPO/git/ref/heads/main" --jq .object.sha) && [[ $t =~ ^[0-9a-f]{40}$ ]] && { out "tip=$t"; say "main is at $t"; return 0; }
    sleep $(( k * 20 ))
  done
  echo "::error title=main-clone::main's tip could not be read"; return 1
}

steps() {
  local at cur sha step=21600 misses=0 end=$(( SECONDS + 1500 )) tips
  at=$(g log -1 --format=%ct "$REF") || return 0
  # (GitHub's list of the last day's pushes to main: every "after" is a commit main was at)
  tips=$(timeout 180 gh api --paginate "repos/$REPO/activity?ref=refs/heads/main&time_period=day&per_page=100" --jq \
    '.[] | "\(.timestamp | sub("\\.[0-9]+"; "") | fromdateiso8601) \(.after)"' | grep -E '^[0-9]{10} [0-9a-f]{40}$' | sort -n) || return 0
  while (( SECONDS < end && misses < 6 )); do
    cur=""; sha=""; read -r cur sha < <(awk -v a="$at" -v s="$step" '$1 > a && (!n || $1 <= a + s) { n = 1; r = $0 } END { print r }' <<< "$tips")
    [[ -n $sha ]] || break
    if timeout -k 20 600 git -C "$WS" -c gc.auto=0 -c maintenance.auto=false -c protocol.version=2 fetch -q --no-tags --no-write-fetch-head \
         --negotiation-tip="$REF" origin "$sha:$REF"; then
      at=$cur; misses=0; say "a step to $sha, main of $(date -u -d "@$cur" +%FT%TZ)"
    else
      misses=$(( misses + 1 )); step=$(( step > 3600 ? step / 2 : 3600 )); say "a step refused ($misses): the next one is $(( step / 60 )) min of main"; sleep $(( 45 + RANDOM % 30 ))
    fi
  done
}

# the packs of the refreshes in one (each adds a pack; ws_cache_fetch.sh refuses a clone of more than 30): the biggest stays
fold() {
  local small n f
  small=$(find "$P" -maxdepth 1 -name '*.pack' -printf '%s %f\n' | sort -nr | sed 1d | cut -d' ' -f2)
  n=$(GT=900 g pack-objects -q --stdin-packs --window-memory=256m "$P/pack" <<< "$small") && [[ $n =~ ^[0-9a-f]{40}$ && -s $P/pack-$n.idx ]] || return 1
  : > "$P/pack-$n.promisor"   # (what a blob-less clone's pack lacks is GitHub's to give)
  while read -r f; do
    f=${f%.pack}; [[ $f =~ ^pack-[0-9a-f]{40}$ && $f != "pack-$n" ]] || continue
    rm -f -- "${P:?}/$f".{idx,rev,promisor,pack}
  done <<< "$small"
  rm -f -- "${P:?}/multi-pack-index"; say "$(wc -l <<< "$small") packs folded into one"
}

check() {
  local n r; WHY=""
  [[ ${TIP:-} =~ ^[0-9a-f]{40}$ ]] || { echo "::error title=main-clone::no tip to check against"; return 1; }
  find "$P" -maxdepth 1 -name 'tmp_*' -delete 2> /dev/null   # (what a fetch cut off leaves: up to a whole pack)
  n=$(npacks); (( n <= ${FOLD_OVER:-12} )) || fold || say "the packs could not be folded"
  intact || { echo "::error title=main-clone::not given out: $WHY"; return 1; }
  for r in refs/heads/main "$REF"; do
    GT=120 g merge-base --is-ancestor "$TIP" "$r" 2> /dev/null || { echo "::error title=main-clone::not given out: $r does not hold $TIP, where main was before the fetch"; return 1; }
  done
  n=$(npacks); (( n <= 20 )) || { echo "::error title=main-clone::not given out: $n packs"; return 1; }
  say "whole, main at $(g rev-parse refs/heads/main), $n packs, $(du -sb "$WS/.git" | cut -f1) bytes"; out ok=1
}

tar_() {
  local t0; t0=$(date +%s)
  timeout -k 10 900 bash -o pipefail -c 'tar -C "$1" -cf - .git | zstd -T0 -q -c > "$2"' _ "$WS" "$OUT" && zstd -tq "$OUT" || { echo "::error title=main-clone::the archive could not be made"; return 1; }
  say "$(stat -c %s "$OUT") bytes in $(( $(date +%s) - t0 ))s"
}

drop() {
  local got="" k id run n=0 kept="" newer=1
  for k in 1 2 3; do got=$(list) && grep -q " $RUN_ID\$" <<< "$got" && break; got=""; sleep 10; done
  [[ -n $got ]] || { echo "::warning title=main-clone::this run's artifact is not listed: nothing dropped"; return 0; }
  while read -r id _ _ run; do
    [[ $run != "$RUN_ID" ]] && ours "$run" done && { kept=$id; break; }
  done <<< "$got"
  [[ -n $kept ]] || { say "this run's artifact is listed; no usable one before it: nothing dropped"; return 0; }
  # (older than the last usable one: every one of this workflow's; newer: those of runs that failed or were cancelled.
  # Never another workflow's)
  while read -r id _ _ run; do
    [[ $id != "$kept" ]] || { newer=0; continue; }
    [[ $run != "$RUN_ID" ]] || continue
    if (( newer )); then ours "$run" failed; else ours "$run"; fi || continue
    timeout 30 gh api -X DELETE "repos/$REPO/actions/artifacts/$id" > /dev/null 2>&1 && n=$(( n + 1 ))
  done <<< "$got"
  say "this run's artifact is listed; older ones dropped: $n"
}

# The caches' save, for a job without an artifact (MAIN_CLONE_ARTIFACT=0, GitHub's artifacts down): the jobs save none while
# they start from artifacts, and tools/ws_cache_fetch.sh refuses one over 2 days old. A new one when none of today or
# yesterday is there: the last one is then in its last day, or over. Two do not fit in the caches' 10 GB, so it is dropped
# first, but only when the new one fits after that; it is made just after an artifact was given out, and tried again two
# hours later. The size is the artifact's: the same files, compressed the same way. The limit and what may go (CodeQL's caches,
# the least used first, then those saves) are batch-pr.yml's, "Room for main's cached clone"
caches() { timeout -k 10 90 gh api --paginate "repos/$REPO/actions/caches?per_page=100" --jq '.actions_caches[] | "\(.id) \(.size_in_bytes) \(.last_accessed_at) \(.ref) \(.key)"'; }
total() { awk 'NF == 0 { next } NF != 5 || $1 !~ /^[0-9]+$/ || $2 !~ /^[0-9]+$/ { bad = 1 } { s += $2 } END { if (bad) exit 1; printf "%.0f\n", s }'; }
day() {
  local today since max got used size old id sz n=0; today=$(date -u +%Y%m%d); since=$(date -u -d "$today -1 day" +%Y%m%d)
  [[ ${MAX_GB:-} =~ ^[0-9]{1,3}([.][0-9]{1,9})?$ ]] || MAX_GB=9.5
  max=$(awk -v gb="$MAX_GB" 'BEGIN { printf "%.0f\n", gb * 1000000000 }')
  size=$(stat -c %s "$OUT") && (( size > 0 )) && got=$(caches) && used=$(total <<< "$got") || { say "no save of the day: the caches or the size could not be read"; return 0; }
  size=$(( size + 1048576 ))
  if awk -v k="oma-ws-v1-$since" '$4 == "refs/heads/main" && $5 ~ /^oma-ws-v1-[0-9]{8}$/ && $5 >= k { f = 1 } END { exit !f }' <<< "$got"; then say "the caches' save is of today or yesterday: none due"; return 0; fi
  if (( used + size > max )); then
    old=$({ awk 'tolower($5) ~ /^codeql/' <<< "$got" | sort -k3,3; awk '$4 == "refs/heads/main" && $5 ~ /^oma-ws-v1-[0-9]{8}$/' <<< "$got" | sort -k5,5; })
    if (( used - $(total <<< "$old") + size > max )); then
      echo "::warning title=main-clone::no save of the day: $size bytes do not fit in $MAX_GB GB (the caches hold $used, $(total <<< "$old") of them could go): nothing dropped"; return 0
    fi
    while read -r id sz _; do
      (( used + size > max )) || break
      timeout -k 5 30 gh api -X DELETE "repos/$REPO/actions/caches/$id" > /dev/null 2>&1 || { say "no save of the day: a cache could not be dropped"; return 0; }
      used=$(( used - sz )); n=$(( n + 1 ))
    done <<< "$old"
  fi
  rm -f -- "$OUT"   # (given out already: its room is for the save's own archive)
  out "key=oma-ws-v1-$today"; say "a save of the day is due: $size bytes at most, caches dropped for it: $n"
}

case ${1:-} in take|pause|goal|steps|check|drop|day) "$1" ;; clean) left; rm -rf -- "${WS:?}" ;; tar) tar_ ;; *) echo "usage: main_clone.sh take|clean|pause|goal|steps|check|tar|drop|day" >&2; exit 2 ;; esac
