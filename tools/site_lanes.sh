#!/usr/bin/env bash
# The site lanes (batch-pr.yml, SITE_LANES site-0 .. site-5; the repository variable SITE_LANE_COUNT, default 2): whether
# a lane is past the count, and when a lane past the first two may clone main.
#   site_lanes.sh past <lane>   exit 0 (and a line saying so) when the lane site-<i> is past the count, else 1. The
#                               count: LANE_COUNT, the variable as this job read it at its start, 1..6; unset or not a
#                               number: 2. (The workflow's token cannot read repository variables, so it is not read
#                               again: a lowered count reaches a lane at its next run's start.) A lane past it ends
#                               before its clone, or is not started again at its restart; never in the middle of a
#                               claim: a claim is landed or reported, never cancelled or abandoned.
#   site_lanes.sh slot <lane>   seconds until the lane's clone slot. Lanes site-2 .. site-5 take turns on the wall clock:
#                               each its own window of 5 steps (STEP: BATCH_STAGGER_SECONDS, 60, at most 120; 0: no
#                               wait) in a cycle of 4 windows (20 min), so lanes restarting at different times never
#                               start their clones together (18 Dec: a clone of main took 25-30 min, and clones started
#                               together drew HTTP 429s). A lane less than half a window into its own goes at once. Any
#                               other lane: 0 (site-0 and site-1 keep their delays from the loop's start, as before).
set -uo pipefail
case ${1:-} in
  past)
    [[ ${2:-} =~ ^site-([0-9])$ ]] || { echo "site_lanes.sh: not a site lane: '${2:-}'" >&2; exit 2; }
    i=${BASH_REMATCH[1]}; n=2; [[ ${LANE_COUNT:-} =~ ^[0-9]{1,3}$ ]] && n=$(( 10#$LANE_COUNT ))
    (( n >= 1 )) || n=1; (( n <= 6 )) || n=6
    if (( i >= n )); then echo "the lane site-$i is past SITE_LANE_COUNT ($n)"; exit 0; fi
    exit 1 ;;
  slot)
    st=60; [[ ${STEP:-} =~ ^[0-9]{1,3}$ ]] && st=$(( 10#$STEP )); (( st <= 120 )) || st=120
    if ! [[ ${2:-} =~ ^site-([2-5])$ ]] || (( st == 0 )); then echo 0; exit 0; fi
    i=${BASH_REMATCH[1]}; w=$(( 5 * st )); cyc=$(( 4 * w )); now=$(date +%s)
    into=$(( (now - (i - 2) * w) % cyc )); (( into >= 0 )) || into=$(( into + cyc ))
    if (( into < w / 2 )); then echo 0; else echo $(( cyc - into )); fi ;;
  *) echo "usage: site_lanes.sh past|slot <lane>" >&2; exit 2 ;;
esac
