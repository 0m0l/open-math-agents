#!/usr/bin/env bash
# .github/site-ax-stop.sh: may a site lane use the new checking server (docs/checking-boxes.md, "A new box on one site lane")?
# Used by that lane only (tools/site_lane.sh, tools/site_batch.sh check_only_stop). Two things on GitHub say no:
#   .github/site-ax-lane-stop on main       the stop: written at the server's first wrong verdict, with what happened
#   refs/tags/oma-site-ax/in-use            the hold: made before a run sends its first file, taken away at that run's
#                                           end once no stop is left to write. GitHub makes a ref once only, so one lane
#                                           at a time has it. A stop that could not be written, or a run that died,
#                                           leaves it there: the server stays off until a person deletes it
# and .github/site-ax-replay on main must be there: the replay's summary, these four lines and nothing else:
#   files=<1000 or more>  wrong=0  rerun_alone=<files run again alone after a memory limit>  date=<YYYY-MM-DD>
# GitHub's REST API only, with the job's own token (contents: write, as for the lane's landings): no git fetch.
#   read <seen>               0: may be used. 1: stopped. 3: no good summary. 2: not known, taken as no. (<seen>: the
#                             summary already read, so that it is read once. .github is listed, so that a 404 for want
#                             of access is never read as "no stop")
#   hold <file> <lane>        0: this run has the hold (<file>). 1: it is there already. 2: not known, taken as no
#   write <text>              0: the stop is on main (<text>.saved says so). 1: it is not
#   free <file> <text>        a run's end: writes the stop if <text> is there, then takes the hold away. 0: done. 1: the
#                             stop is not on main (the hold stays). 2: the hold could not be taken away
# (Beside the stop and the summary, not in tools/: a change there makes the merger copy every slot's tools again)
set -uo pipefail
stop=site-ax-lane-stop replay=site-ax-replay tag=oma-site-ax/in-use r=repos/${REPO:-}
nap() { sleep "$(( $1 * ${AX_STOP_PAUSE:-3} ))"; }
api() { timeout -k 5 20 gh api "$@" 2>/dev/null; }
list() { l=$(api "$r/contents/.github?ref=main" --jq '.[] | "\(.sha) \(.name)"') && [[ -n $l ]]; }
has() { [[ $'\n'$l$'\n' =~ $'\n'([0-9a-f]{40})" $1"$'\n' ]]; }   # (its blob: BASH_REMATCH[1])
summary() {   # <file>: the replay's summary, in its one form
  local n a d
  n=$(sed -n '1s/^files=\([1-9][0-9]\{3,6\}\)$/\1/p' "$1"); a=$(sed -n '3s/^rerun_alone=\(0\|[1-9][0-9]\{0,6\}\)$/\1/p' "$1")
  d=$(sed -n '4s/^date=\(20[0-9][0-9]-[0-9][0-9]-[0-9][0-9]\)$/\1/p' "$1")
  [[ -n $n && -n $a && -n $d ]] && (( a <= n )) && [[ $(date -u -d "$d" +%F 2>/dev/null) == "$d" && ! $d > $(date -u +%F) ]] &&
    printf 'files=%s\nwrong=0\nrerun_alone=%s\ndate=%s\n' "$n" "$a" "$d" | cmp -s - "$1"
}
look() {
  local b
  list || return 2
  ! has "$stop" || return 1
  has "$replay" || return 3
  b=${BASH_REMATCH[1]}; [[ $(cat "$1" 2>/dev/null) != "$b" ]] || return 0
  api -H "Accept: application/vnd.github.raw" "$r/git/blobs/$b" > "$1.text" || return 2
  summary "$1.text" || return 3
  printf '%s\n' "$b" > "$1"
}
write() {
  local t
  [[ ! -e $1.saved ]] || return 0
  for t in 1 2 3; do
    if api -X PUT "$r/contents/.github/$stop" -f branch=main -f content="$(base64 -w0 "$1")" \
      -f message="Site lane: stop the new checking server"$'\n\n'"See .github/$stop." > /dev/null ||
      { list && has "$stop"; }; then : > "$1.saved"; return 0; fi   # (refused because it is there already: stopped)
    (( t == 3 )) || nap "$t"
  done
  return 1
}
holder() {   # $h: whose the hold is. 0: read. 1: there is none. 2: not known
  h=$(timeout -k 5 20 gh api "$r/git/ref/tags/$tag" --jq .object.sha 2>&1) && [[ $h =~ ^[0-9a-f]{40}$ ]] && return 0
  [[ $h != *"HTTP 404"* ]] || return 1
  return 2
}
case ${1:-} in
  read) for t in 1 2 3; do look "$2"; c=$?; (( c == 2 && t < 3 )) || exit "$c"; nap "$t"; done ;;
  hold)
    # (a tag object of this run's own, kept in <file>.asked: whose the hold is stays known when an answer is lost)
    s=$(cat "$2.asked" 2>/dev/null)
    for t in 1 2 3; do
      [[ -n $s ]] || s=$(api "$r/git/tags" -f tag="$tag" -f object="${GITHUB_SHA:-}" -f type=commit --jq .sha \
        -f message="Lane $3, run ${GITHUB_RUN_ID:-?} attempt ${GITHUB_RUN_ATTEMPT:-?}, $(date -u +%FT%TZ): this run uses the new checking server. Left here after the run's end: its stop could not be written, or the run died. Read that run's log, then delete this tag (docs/checking-boxes.md).")
      if [[ $s =~ ^[0-9a-f]{40}$ ]]; then
        printf '%s\n' "$s" > "$2.asked" || exit 2
        if api "$r/git/refs" -f ref="refs/tags/$tag" -f sha="$s" > /dev/null; then mv -f "$2.asked" "$2"; exit; fi
        if holder; then
          [[ $h == "$s" ]] || { rm -f "$2.asked"; exit 1; }
          mv -f "$2.asked" "$2"; exit
        fi
      else s=""; fi
      (( t == 3 )) || nap "$t"
    done
    exit 2 ;;
  write) write "$2" ;;
  free)
    [[ ! -e $3 ]] || write "$3" || exit 1
    s=$(cat "$2" "$2.asked" 2>/dev/null | head -1); [[ -n $s ]] || exit 0
    for t in 1 2 3; do   # (never another run's hold)
      holder; c=$?
      if (( c == 0 )) && [[ $h == "$s" ]]; then api -X DELETE "$r/git/refs/tags/$tag" > /dev/null; c=$?; elif (( c < 2 )); then c=0; fi
      (( c )) || { rm -f "$2" "$2.asked"; exit 0; }
      (( t == 3 )) || nap "$t"
    done
    exit 2 ;;
  *) echo "usage: site-ax-stop.sh read <seen> | hold <file> <lane> | write <text> | free <file> <text>" >&2; exit 2 ;;
esac
