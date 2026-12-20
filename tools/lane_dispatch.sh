#!/usr/bin/env bash
# A site lane's run, just dispatched (batch-pr.yml: the loop's shard 0 starting the lanes, a lane starting its next run),
# checked once it has had time to start: GitHub sometimes answers a dispatch with a run that fails before any job
# (conclusion startup_failure, the annotation "An unexpected error has occurred", no check run: 18 Dec, site-1's runs
# 50392479953 and 50361950902), and the lane then stayed down until the loop's next run, the dispatch having "succeeded".
#   lane_dispatch.sh check <lane> <dispatched at, epoch s> [<gh workflow run argument>...]
# Waits until LANE_DISPATCH_CHECK_SECONDS (60) after the dispatch, then reads the runs of batch-pr.yml once (gh run list):
# - a run of the lane ("batch-pr site lane <lane>") created since the dispatch (10 s of slack) that is queued, pending,
#   waiting, in progress or completed with success: started, nothing more;
# - else, a run created since that ended in startup_failure, named for the lane or not named for any lane (a run that
#   failed before its run-name was read): dispatched again ONCE (gh workflow run batch-pr.yml --ref main <arguments>),
#   unless a run of the lane is queued or running by then (another job started it);
# - else (not seen yet, or another conclusion): left as it is (the loop's next run starts the lane).
# Never more than one dispatch again, never a check of that one, a line in the log either way, and always exit 0: the
# runs that cannot be read (the API, a timeout) leave the dispatch as it was, and never fail the job that called it.
# REPO (else GITHUB_REPOSITORY): the repository; RUN_ID: the calling run (never counted as the lane's new run).
set -uo pipefail
log() { echo "lane dispatch check: $*"; }
[[ ${1:-} == check ]] || { echo "usage: lane_dispatch.sh check <lane> <dispatched at> [<gh workflow run argument>...]" >&2; exit 0; }
lane=${2:-}; since=${3:-}; shift 3 2>/dev/null || shift $#
repo=${REPO:-${GITHUB_REPOSITORY:-}}
[[ $lane =~ ^(site-[0-9]+|gate)$ && $since =~ ^[0-9]{9,11}$ && $repo =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] ||
  { log "lane '$lane', time '$since', repository '$repo': not checked"; exit 0; }
self=${RUN_ID:-0}; [[ $self =~ ^[0-9]{1,20}$ ]] || self=0
w=${LANE_DISPATCH_CHECK_SECONDS:-60}; [[ $w =~ ^[0-9]{1,4}$ ]] || w=60
s=$(( since + 10#$w - $(date +%s) )); (( s <= 10#$w )) || s=$(( 10#$w ))
(( s <= 0 )) || sleep "$s"
title="batch-pr site lane $lane"
# "<new: 1 created since the dispatch, else 0>\t<status>\t<conclusion>\t<title>" for each run but this one (an empty
# field "-": tabs are whitespace to read, two in a row would be one)
if ! runs=$(timeout 60 gh run list -R "$repo" -w batch-pr.yml -L 50 --json databaseId,status,conclusion,displayTitle,createdAt --jq \
    ".[] | select(.databaseId != $self) | [(if ((.createdAt // \"\") | fromdateiso8601? // 0) >= $(( since - 10 )) then 1 else 0 end), .status, ((.conclusion // \"\") | if . == \"\" then \"-\" else . end), ((.displayTitle // \"\") | if . == \"\" then \"-\" else . end)] | @tsv" 2>/dev/null); then
  log "$lane: the runs of batch-pr could not be read: the dispatch left as it is"; exit 0
fi
started="" failed="" busy=""
while IFS=$'\t' read -r new st co ti; do
  [[ -n ${new:-} ]] || continue
  [[ $co != - ]] || co=""
  if [[ $ti == "$title" && $st != completed ]]; then busy=$st; fi
  (( new == 1 )) || continue
  if [[ $ti == "$title" ]] && [[ $st != completed || $co == success ]]; then started="$st${co:+ $co}"; fi
  if [[ $co == startup_failure ]] && [[ $ti == "$title" || $ti != "batch-pr site lane "* ]]; then failed="$ti"; fi
done <<< "$runs"
if [[ -n $started ]]; then log "$lane: its new run is $started"; exit 0; fi
if [[ -z $failed ]]; then log "$lane: no run of it seen since the dispatch, none failed to start: left as it is"; exit 0; fi
if [[ -n $busy ]]; then log "$lane: a run failed to start (startup_failure, '$failed'), but a run of the lane is $busy: not dispatched again"; exit 0; fi
log "$lane: its new run failed to start (startup_failure, '$failed'): dispatched again (once)"
if timeout 60 gh workflow run batch-pr.yml -R "$repo" --ref main "$@"; then log "$lane: dispatched again"
else log "$lane: the dispatch again failed: left to the loop's next run"; fi
exit 0
