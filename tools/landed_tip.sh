#!/usr/bin/env bash
# The main this runner's last group landed (22 Dec: 15 of 240 reviews took a turn and waited about 3 minutes for a group,
# only to end as "already on main"). The leader of a group notes the commit it landed and the repository that holds it;
# a review of a new file asks that commit's own tree, on this disk: no API call and no read from GitHub.
#
# A listing counts only on a main that was live during the review that asks, as tools/verdict_one.sh's early check
# always required (a file an older main lists may have been removed since, 13 Dec): the commit is the live main this
# review read itself, or its push began after this review did. Any doubt (no note, a repository gone, a tree that is not
# complete) answers no, and the review takes the usual path.
# Off: "off" in .github/merger-landed-tip on main (read from the runner's base), or MERGER_LANDED_TIP=0.
LANDED_NOTE=${OMA_LANDED_NOTE:-/tmp/oma-merge-spool/landed}
landed_tip_note() {  # $1 the repository holding the commit, $2 the commit landed, $3 when its push began (unix time)
  [[ $1 == /* && $1 != *[[:space:]]* && $2 =~ ^[0-9a-f]{40}$ && $3 =~ ^[1-9][0-9]{9}$ ]] || return 1
  GIT_NO_LAZY_FETCH=1 git --git-dir="$1" cat-file -e "$2^{tree}" 2>/dev/null || return 1
  printf '%s %s %s\n' "$2" "$3" "$1" > "$LANDED_NOTE.$$" && mv -f -- "$LANDED_NOTE.$$" "$LANDED_NOTE"
}
landed_tip_has() {  # $1 file, $2 the live main this review read ("": none), $3 when this review began ("": not known)
  local ctl="" at="" dir="" more=""
  LANDED_TIP=""
  [[ ${MERGER_LANDED_TIP:-1} == 1 ]] || return 1
  read -r ctl 2>/dev/null < "${GITHUB_WORKSPACE:-.}/base/.github/merger-landed-tip" || :
  [[ ${ctl,,} != off* ]] || return 1
  read -r LANDED_TIP at dir more 2>/dev/null < "$LANDED_NOTE" || { LANDED_TIP=""; return 1; }
  [[ $LANDED_TIP =~ ^[0-9a-f]{40}$ && $at =~ ^[1-9][0-9]{9}$ && $dir == /* && -z $more ]] || return 1
  [[ $LANDED_TIP == "${2:-}" ]] || { [[ ${3:-} =~ ^[1-9][0-9]{9}$ ]] && (( at > $3 )); } || return 1
  [[ $(GIT_NO_LAZY_FETCH=1 git --git-dir="$dir" ls-tree "$LANDED_TIP" -- "$1" 2>/dev/null) == "100644 blob "*$'\t'"$1" ]]
}
