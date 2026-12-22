#!/usr/bin/env bash
# tools/ax_stop.sh read | write <text>: the stop of a new checking server's lane (tools/site_lane.sh ax_lane,
# tools/site_batch.sh check_only_stop; docs/checking-boxes.md): the file .github/site-ax-lane-stop on main, written at
# the server's first wrong verdict and taken away by hand only, as .github/land-audit-stop is the land audit's. While it
# is there no lane uses that server. Through GitHub's contents API with the job's own token (contents: write, as for the
# lane's landings): no fetch, no clone, and never a file that is there already replaced.
#   read          0: not stopped; 1: stopped; 2: could not be read (the caller takes it as stopped). The directory is
#                 listed, so that a 404 for want of access is never read as "no stop"
#   write <text>  0: on main (<text>.saved says so, and a second call then does nothing); 1: not written
set -uo pipefail
stop=site-ax-lane-stop api="repos/${REPO:-}/contents/.github"
nap() { sleep "$(( $1 * ${AX_STOP_PAUSE:-3} ))"; }
look() {
  local l; l=$(timeout -k 5 20 gh api "$api?ref=main" --jq '.[].name' 2>/dev/null) && [[ -n $l ]] || return 2
  ! grep -qxF "$stop" <<< "$l"
}
case ${1:-} in
  read)
    for t in 1 2 3; do look; r=$?; (( r == 2 && t < 3 )) || exit "$r"; nap "$t"; done ;;
  write)
    [[ ! -e $2.saved ]] || exit 0
    for t in 1 2 3; do
      if timeout -k 5 20 gh api -X PUT "$api/$stop" -f branch=main -f content="$(base64 -w0 "$2")" \
        -f message="Site lane: stop the new checking server at its first wrong verdict"$'\n\n'"See .github/$stop." > /dev/null 2>&1 ||
        { look; (( $? == 1 )); }; then : > "$2.saved"; exit 0; fi   # (refused because it is there already: stopped)
      (( t == 3 )) || nap "$t"
    done
    exit 1 ;;
  *) echo "usage: ax_stop.sh read | write <text file>" >&2; exit 2 ;;
esac
