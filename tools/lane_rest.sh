# The batch lanes' reads of this repository when GitHub refuses its Git reads (HTTP 429). Sourced by tools/batch_pr.sh
# and by batch-pr.yml after tools/batch_lib.sh, never run; reads the caller's WS, REPO and GH_TOKEN at call time.
#
# 22 Dec, run 51102720973, 329 refusals in six shards: "cannot fetch main and the pull request's head" 267 times, and a
# refused read of missing files held a shard for 20 minutes each time. So each read is made with Git, and at a refusal
# from GitHub's REST API (tools/api_commits.py), which then goes first for LANE_GIT_PAUSE (300) s. No read waits for a refusal
# to pass, and what neither gives is unknown, as before: the batch is left for later, never rejected or landed on it.
#
# Off: LANES_REST=0, or the file .github/lanes-rest-off on main (any content): from the lanes' next read of main on, with Git
# or over REST. Once it is off, only Git reads main, so the file's removal is seen when Git next answers. A job that started
# with the file stays off. Whether the file is there is asked of every main that this clone may be working from; a clone
# where that cannot be read is off too.

lane_rest_on() {
  [[ ${LANES_REST:-1} == 1 && -n ${REPO:-} && -r ${ROOT:-}/tools/api_commits.py && -r ${ROOT:-}/tools/api_objects.py ]] &&
    command -v gh > /dev/null 2>&1 && command -v python3 > /dev/null 2>&1 && [[ ! -e $ROOT/.github/lanes-rest-off ]] || return 1
  local -x GIT_NO_LAZY_FETCH=1
  local r at seen main="" refs=()
  # (the newest main that Git gave: refs/batch/main is not there before the lane's first read, or in a run for one batch)
  for r in "${BATCH_MAIN_REF:-refs/batch/main}" refs/batch/main refs/remotes/origin/main; do
    if ! at=$(git -C "$WS" rev-parse -q --verify "$r^{commit}" 2>/dev/null); then
      if git -C "$WS" rev-parse -q --verify "$r" > /dev/null 2>&1; then return 1; fi   # (there, its commit is not)
      continue
    fi
    if [[ -z $main ]] || git -C "$WS" merge-base --is-ancestor "$main" "$at" 2>/dev/null; then main=$at refs=("$at")
    elif ! git -C "$WS" merge-base --is-ancestor "$at" "$main" 2>/dev/null; then refs+=("$at"); fi   # (which is newer is not known: both)
  done
  [[ -n $main ]] || return 1
  # (the last main read over REST, while Git has brought none since: lane_take)
  for r in "${refs[@]}"; do
    if git -C "$WS" merge-base --is-ancestor "$r" refs/oma/lane-start 2>/dev/null; then refs+=(refs/oma/lane-start); break; fi
  done
  for r in "${refs[@]}"; do
    seen=$(git -C "$WS" ls-tree --name-only "$r" -- .github/lanes-rest-off 2>/dev/null) && [[ -z $seen ]] || return 1
  done
}
lane_notes() {  # LANE_NOTES: what the lane's reads share (the hour's calls, the time to wait, the last refusal of Git)
  LANE_NOTES=$(git -C "$WS" rev-parse --absolute-git-dir 2>/dev/null)/oma-lane && mkdir -p "$LANE_NOTES" 2>/dev/null
}
lane_git_refused() {  # Git was refused less than LANE_GIT_PAUSE s ago
  local at=0 p=${LANE_GIT_PAUSE:-300}
  [[ $p =~ ^[0-9]{1,4}$ ]] || p=300
  read -r at 2>/dev/null < "$LANE_NOTES/git-refused" || return 1
  [[ $at =~ ^[0-9]{9,11}$ ]] && (( $(date +%s) - at < 10#$p ))
}
lane_git() {  # $1 seconds, then git's arguments: one read; a refusal is noted
  local s=$1 err rc=0; shift
  err=$(mktemp "$LANE_NOTES/err.XXXXXX") || return 1
  timeout -k 5 "$s" git -C "$WS" "$@" 2> "$err" || rc=$?
  if (( rc )); then
    grep -v '^[[:space:]]*$' "$err" | head -n 4 >&2
    if grep -qE 'error: 429|HTTP 429|rate-limited' "$err"; then date +%s > "$LANE_NOTES/git-refused"; fi
  fi
  rm -f -- "$err"; return "$rc"
}
lane_api() {  # $1 seconds in all, then the arguments of tools/api_commits.py after the git directory's place: "<what> [...]"
  local s=$1 what=$2; shift 2
  (( s >= 3 )) || return 1
  OMA_LANE_NOTES=$LANE_NOTES OMA_API_OBJECT_WAIT=$LANE_NOTES/api-wait OMA_API_OBJECT_FLOOR=${LANE_API_FLOOR:-3000} \
    timeout -k 5 "$s" python3 -I "$ROOT/tools/api_commits.py" "$what" "$(git -C "$WS" rev-parse --absolute-git-dir)" "$@" $(( s > 40 ? s - 20 : s ))
}

# lane_take <pull request> <head>: main now and the head. LANE_START is the commit to check on, LANE_MAIN main's own on
# GitHub, refs/batch/head the head. 1: not read, nothing known.
#
# With Git the two are the same, refs/batch/main. Over REST LANE_START is a commit of this clone alone: main's files now,
# its parent the last main that Git gave, and refs/batch/main stays that one. Everything else that reads main here (the open
# batches' map, a landing, the credit, the site's claims) so finds what Git gave, whole (tools/api_commits.py says why).
lane_take() {
  local pr=$1 head=$2 said skipped=0 specs=("+refs/heads/main:refs/batch/main" "+refs/pull/$1/head:refs/batch/head")
  LANE_START="" LANE_MAIN=""
  _lane_took() { LANE_START=$(git -C "$WS" rev-parse -q --verify "refs/batch/main^{commit}") && LANE_MAIN=$LANE_START; }
  if ! lane_rest_on || ! lane_notes; then git -C "$WS" fetch -q --no-tags origin "${specs[@]}" && _lane_took; return; fi
  if lane_git_refused; then skipped=1
  elif lane_git "${LANE_GIT_SECONDS:-300}" fetch -q --no-tags origin "${specs[@]}"; then _lane_took; return; fi
  if said=$(lane_mains | lane_api "${LANE_API_SECONDS:-120}" take "$pr" "$head") && _lane_made "$said" "$head"; then
    if lane_rest_on; then echo "$(date -u +%H:%M:%S) #$pr: main ${LANE_MAIN:0:12} and the head read over REST" >&2; return 0; fi
    LANE_START="" LANE_MAIN=""; echo "$(date -u +%H:%M:%S) #$pr: main has .github/lanes-rest-off: Git alone" >&2
  fi
  (( skipped )) || return 1
  lane_git "${LANE_GIT_SECONDS:-300}" fetch -q --no-tags origin "${specs[@]}" && _lane_took
}
_lane_made() {  # "<main> <its top folder> <the main here> <head>", <head>: the commit to check on
  local o='([0-9a-f]{40})' main top from made
  [[ $1 =~ ^$o\ $o\ $o\ $2$ ]] || return 1
  main=${BASH_REMATCH[1]} top=${BASH_REMATCH[2]} from=${BASH_REMATCH[3]} made=$main
  if [[ $main != "$from" ]]; then
    made=$(git -C "$WS" -c user.name=batch -c user.email=batch@localhost commit-tree "$top" -p "$from" -m "main $main, its files over REST: this clone's own commit") || return 1
    git -C "$WS" update-ref refs/oma/lane-start "$made" || return 1
  fi
  git -C "$WS" update-ref refs/batch/head "$2" || return 1
  LANE_START=$made LANE_MAIN=$main
  printf '%s %s\n' "$main" "$made" > "$LANE_NOTES/start" || true   # (the next read starts from there: a few calls, not all the way again)
}
lane_mains() {  # the mains here, for a REST read to start from
  local r
  for r in refs/batch/main refs/remotes/origin/main; do
    GIT_NO_LAZY_FETCH=1 git -C "$WS" rev-parse -q --verify "$r^{commit}" 2>/dev/null
  done | awk '!s[$0]++'
  [[ ! -s $LANE_NOTES/start ]] || head -n 1 "$LANE_NOTES/start"
}

# lane_blobs < "<blob>\t<commit>\t<path>": those files here, asked for in one read. 1: one of them is not.
lane_blobs() {
  local rows ids skipped=0 n
  rows=$(cat)
  _lane_absent() {  # rows: only those whose blob is not here
    [[ -n $rows ]] || return 0
    # (a list that cannot be read: all of them count as absent)
    local got; got=$(cut -f1 <<< "$rows" | sort -u | GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file --batch-check='%(objectname)') || { ids=$(cut -f1 <<< "$rows" | sort -u); return 0; }
    ids=$(awk '$2 == "missing" { print $1 }' <<< "$got")
    rows=$(awk -F'\t' 'FILENAME == ARGV[1] { if (NF) m[$1] = 1; next } ($1 in m) && !s[$1]++' <(printf '%s\n' "$ids") <(printf '%s\n' "$rows"))
  }
  _lane_ask() {
    lane_git "${LANE_GIT_SECONDS:-300}" -c fetch.negotiationAlgorithm=noop fetch -q --no-tags --no-write-fetch-head \
      --recurse-submodules=no --filter=blob:none --stdin origin <<< "$ids"
  }
  _lane_absent; [[ -n $rows ]] || return 0
  lane_rest_on && lane_notes || return 1
  if lane_git_refused; then skipped=1; elif _lane_ask; then _lane_absent; fi
  [[ -n $rows ]] || return 0
  n=$(grep -c . <<< "$rows")
  if (( n <= ${LANE_BLOBS_MAX:-500} )); then
    lane_api "${LANE_API_SECONDS:-120}" blobs <<< "$rows" > /dev/null || true; _lane_absent
    [[ -n $rows ]] || { echo "$(date -u +%H:%M:%S) $n files read over REST" >&2; return 0; }
  fi
  if (( skipped )) && _lane_ask; then _lane_absent; fi
  [[ -z $rows ]]
}

# lane_checkout <commit> <main> [paths]: the work tree at <commit>, main with some files of the batch. Its files that are not
# here are asked for first, in one read, with main's own version of <paths> (a shorter proof is compared with it).
# The checkout itself reads nothing; only when that fails does it ask Git.
lane_checkout() {
  local to=$1 main=$2 dirs at; shift 2
  at=$main; [[ $main != "${LANE_START:-}" ]] || at=${LANE_MAIN:-$main}   # (the commit that GitHub has)
  if lane_rest_on; then
    dirs=$(git -C "$WS" sparse-checkout list 2>/dev/null) || dirs=""
    {
      (( $# == 0 )) || GIT_NO_LAZY_FETCH=1 git -C "$WS" --literal-pathspecs -c core.quotePath=false ls-tree "$main" -- "$@" 2>/dev/null |
        awk -F'\t' -v main="$at" '{ split($1, m, " "); if (m[2] == "blob") print m[3] "\t" main "\t" $2 }'
      GIT_NO_LAZY_FETCH=1 git -C "$WS" -c core.quotePath=false diff-tree -r --no-renames HEAD "$to" 2>/dev/null |
        awk -F'\t' -v main="$at" -v dirs="$dirs" '
        BEGIN { k = split(dirs, d, "\n"); for (i = 1; i <= k; i++) if (d[i] != "") { in_[d[i]] = 1; some = 1 } }
        { split($1, m, " "); top = $2; if (!sub(/\/.*/, "", top)) top = ""
          if (m[4] !~ /^0+$/ && (!some || top == "" || (top in in_))) print m[4] "\t" main "\t" $2 }'
    } | lane_blobs || true
    GIT_NO_LAZY_FETCH=1 git -C "$WS" checkout -q -f --detach "$to" 2>/dev/null && return 0
    timeout -k 5 "${LANE_GIT_SECONDS:-300}" git -C "$WS" checkout -q -f --detach "$to"; return
  fi
  git -C "$WS" checkout -q -f --detach "$to"
}

# lane_tree <commit of main>: a job's first work tree, main's files (~93,000) in the folders of its sparse checkout. Asked for
# by name in one Git read; refused, or not done in LANE_TREE_GIT (600) s: GitHub's archive of the commit, one call, its files
# proved by the commit's own folder id (.github/read_tree.sh fill). 1: not all here, no work tree: the caller asks again.
lane_tree() {
  local at rows dirs left
  at=$(git -C "$WS" rev-parse -q --verify "$1^{commit}") || return 1
  mapfile -t dirs < <(git -C "$WS" sparse-checkout list 2>/dev/null)
  if ! BATCH_MAIN_REF=$1 lane_rest_on || ! lane_notes || (( ${#dirs[@]} == 0 )) || [[ ! -r $ROOT/.github/read_tree.sh ]]; then git -C "$WS" checkout -q "$1"; return; fi
  # (the files at the top as well: a sparse checkout writes them too)
  rows=$( { GIT_NO_LAZY_FETCH=1 git -C "$WS" -c core.quotePath=false ls-tree "$at"
            GIT_NO_LAZY_FETCH=1 git -C "$WS" -c core.quotePath=false ls-tree -r "$at" -- "${dirs[@]/%//}"; } |
    awk -F'\t' -v c="$at" '{ split($1, m, " "); if (m[2] == "blob" && !s[m[3]]++) print m[3] "\t" c "\t" $2 }') && [[ -n $rows ]] || return 1
  if lane_git_refused || ! LANE_GIT_SECONDS=${LANE_TREE_GIT:-600} LANE_BLOBS_MAX=0 lane_blobs <<< "$rows"; then
    left=$(cut -f1 <<< "$rows" | GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file --batch-check='%(objectname)' | grep -c ' missing$')
    (( left <= ${LANE_BLOBS_MAX:-500} )) || GITHUB_SHA=$at bash "$ROOT/.github/read_tree.sh" fill "$WS" >&2 || true
    lane_blobs <<< "$rows" || return 1
  fi
  GIT_NO_LAZY_FETCH=1 git -C "$WS" checkout -q "$1"
}
