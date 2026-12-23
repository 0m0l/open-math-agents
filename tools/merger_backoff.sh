#!/usr/bin/env bash
# Back off review admissions while GitHub is failing the workers' reads.
#
# 1 Dec: in four minutes 91 of 96 worker attempts died on their first GitHub read (HTTP 503 and spurious 422
# "too many files changed"), and one of 54 slots retried each at once, adding load while GitHub was failing.
#
# Each worker's outcome is one line in $ROOT/gh-health.tsv: "<epoch> F" when verdict_one.sh failed on a GitHub
# server error, "<epoch> S" when it returned 0. Other failures are not counted. Once a minute the dispatcher reads
# the last three minutes:
#   - at least 8 outcomes and half or more failed: the admission cap halves (never below 4) and new admissions pause
#     (30 s, doubling to 300 s while it lasts);
#   - the cap is on and the last three minutes had a success and no failure, or at least 4 outcomes with fewer than
#     one in five failed (a capped pool of slow workers finishes few): the cap grows by 8 and any pause ends;
#     at the dispatcher's own target the cap is lifted;
#   - anything else changes nothing.
# Running workers are never stopped. Trusted switch on main: .github/merger-github-backoff = "use <expiry epoch>";
# delete it (or let it expire) to turn this off.

GH_BACKOFF_CAP=${GH_BACKOFF_CAP:-0}      # 0: no cap
GH_BACKOFF_UNTIL=${GH_BACKOFF_UNTIL:-0}  # no new admission before this time
GH_BACKOFF_PAUSE=${GH_BACKOFF_PAUSE:-0}
GH_BACKOFF_LAST=${GH_BACKOFF_LAST:-0}
GH_BACKOFF_SINCE=${GH_BACKOFF_SINCE:-0}  # last step-down: outcomes up to it are not counted again (one burst halves once)
GH_FF_PAUSE=${GH_FF_PAUSE:-0}            # 16 Dec: length of the last fail-fast pause (20 s doubling to 240 s)
GH_FF_SINCE=${GH_FF_SINCE:-0}            # newest refusal already acted on
GH_FF_UNTIL=${GH_FF_UNTIL:-0}            # no new admission before this time (separate from GH_BACKOFF_UNTIL)
# 13 Dec: git-backend throttling reads 'gitmon refuses to schedule us: fail-fast:network' (no HTTP code on that line)
GH_BACKOFF_ERRORS='HTTP (5[0-9][0-9]|422|429)|too many files changed|haproxy|Something went wrong|heavy server load|GitHub read failed or timed out|gitmon refuses|fail-fast:network'

github_backoff_on() {  # $1 now
  local control="$ROOT/base/.github/merger-github-backoff" mode expiry extra
  [[ -r $control ]] || return 1
  read -r mode expiry extra < "$control" || return 1
  [[ $mode == use && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ ]] && (( ${1:-$(date -u +%s)} < expiry ))
}

# 13 Dec: under git-backend throttling a worker fails on a git read of its own (head fetch, contents read), or is cut by
# its own 1200 s limit (exit 124, 137 after the kill grace): those count as failed reads. A group's DEFER does not (one
# group failure would be recorded by each of its members, and it also has causes that are not GitHub's).
# 16 Dec: 'refs/pull/<n>/head: unread' is git_merge.sh's head check timing out (23 of 64 failures 06:00-06:20Z).
GH_BACKOFF_GIT_ERRORS='cannot fetch the (confirmed )?head|base64: (error: )?invalid input|group push throttled by GitHub|refs/pull/[0-9]+/head: unread'
# 16 Dec: a gitmon fail-fast refusal is GitHub asking for less load now. Each refusal is one epoch line in
# $ROOT/gh-failfast.tsv, written by the worker the moment its read is refused (verdict_one.sh / git_merge.sh
# note_failfast; that stderr stays out of the log) or, for the other reads, from its log when it ends. The dispatcher checks the file on every pass:
# a refusal of the last 180 s made after the previous pause ended pauses new admissions (20 s; doubled, up to
# 240 s, when it came within GH_FF_QUIET (300) s of that end; refusals during a pause neither extend it nor start
# the next one). Running workers are not stopped and the cap is not changed. Off: .github/merger-git-backoff 'off'
# (ends a running pause at once) or env MERGER_GIT_BACKOFF=0.
GH_FAILFAST_ERRORS='gitmon refuses to schedule us|fail-fast:network|group push throttled by GitHub'
github_backoff_record() {  # $1 exit code of verdict_one.sh, $2 its log (git_merge.log beside it is read too)
  github_backoff_on || return 0
  local mark=S
  # a refusal whose stderr reached the log (reads noted at once keep their stderr out of it), whatever the exit code
  if github_failfast_on &&
     grep -qE "$GH_FAILFAST_ERRORS" "$2" "$(dirname "$2")/git_merge.log" 2>/dev/null; then
    date -u +%s >> "$ROOT/gh-failfast.tsv"
  fi
  if [[ $1 != 0 ]]; then
    [[ $1 == 124 || $1 == 137 ]] || grep -qE "$GH_BACKOFF_ERRORS|$GH_BACKOFF_GIT_ERRORS" "$2" "$(dirname "$2")/git_merge.log" 2>/dev/null || return 0
    mark=F
  fi
  printf '%s %s\n' "$(date -u +%s)" "$mark" >> "$ROOT/gh-health.tsv"
}

github_failfast_on() {
  local mode=""
  read -r mode 2>/dev/null < "$ROOT/base/.github/merger-git-backoff" || :
  [[ ${mode,,} != off* && ${MERGER_GIT_BACKOFF:-1} == 1 ]]
}

github_backoff_update() {  # $1 now, $2 the dispatcher's own target
  local now=$1 target=$2 total=0 failed=0 new_total=0 new_failed=0 t m cap
  if ! github_backoff_on "$now"; then
    GH_BACKOFF_CAP=0; GH_BACKOFF_UNTIL=0; GH_BACKOFF_PAUSE=0
    return 0
  fi
  (( now - GH_BACKOFF_LAST >= 60 )) || return 0
  GH_BACKOFF_LAST=$now
  [[ -s $ROOT/gh-health.tsv ]] || return 0
  while read -r t m; do
    [[ $t =~ ^[1-9][0-9]{9}$ ]] && (( t <= now && now - t <= 180 )) || continue
    total=$(( total + 1 ))
    [[ $m == F ]] && failed=$(( failed + 1 ))
    # a step-down counts only outcomes after the last one (a burst halves once); recovery reads the whole window
    if (( t > GH_BACKOFF_SINCE )); then new_total=$(( new_total + 1 )); [[ $m == F ]] && new_failed=$(( new_failed + 1 )); fi
  done < <(tail -n 400 "$ROOT/gh-health.tsv")
  cap=$(( GH_BACKOFF_CAP > 0 ? GH_BACKOFF_CAP : target ))
  if (( new_total >= 8 && 2 * new_failed >= new_total )); then
    cap=$(( cap / 2 )); (( cap >= 4 )) || cap=4
    GH_BACKOFF_PAUSE=$(( GH_BACKOFF_PAUSE > 0 ? 2 * GH_BACKOFF_PAUSE : 30 ))
    (( GH_BACKOFF_PAUSE <= 300 )) || GH_BACKOFF_PAUSE=300
    GH_BACKOFF_CAP=$cap; GH_BACKOFF_UNTIL=$(( now + GH_BACKOFF_PAUSE )); GH_BACKOFF_SINCE=$now
    echo "$(date -u +%H:%M:%S) github backoff: $new_failed of $new_total worker reads failed in 3 min; cap $cap, admissions paused ${GH_BACKOFF_PAUSE}s" >> "$ROOT/merger_out.txt"
  elif (( GH_BACKOFF_CAP > 0 && total > failed && (failed == 0 || (total >= 4 && 5 * failed < total)) )); then
    GH_BACKOFF_PAUSE=0; GH_BACKOFF_UNTIL=0; cap=$(( cap + 8 ))
    if (( cap >= target )); then
      GH_BACKOFF_CAP=0
      echo "$(date -u +%H:%M:%S) github backoff: lifted ($failed of $total worker reads failed in 3 min)" >> "$ROOT/merger_out.txt"
    else
      GH_BACKOFF_CAP=$cap
      echo "$(date -u +%H:%M:%S) github backoff: cap raised to $cap ($failed of $total worker reads failed in 3 min)" >> "$ROOT/merger_out.txt"
    fi
  fi
  if (( $(wc -l < "$ROOT/gh-health.tsv") > 2000 )); then
    tail -n 400 "$ROOT/gh-health.tsv" > "$ROOT/gh-health.tmp" && mv -f "$ROOT/gh-health.tmp" "$ROOT/gh-health.tsv"
  fi
  return 0
}

github_failfast_update() {  # $1 now; every dispatcher pass (no 60 s gate)
  local now=$1 newest=0 t
  # off: no pause, and refusals noted meanwhile are never acted on later
  if ! github_backoff_on "$now" || ! github_failfast_on; then GH_FF_UNTIL=0; GH_FF_PAUSE=0; GH_FF_SINCE=$now; return 0; fi
  (( now >= GH_FF_UNTIL )) || return 0
  [[ -s $ROOT/gh-failfast.tsv ]] || return 0
  while read -r t; do
    # older than 180 s (a restart, a long-finished burst) is not a reason to pause now
    [[ $t =~ ^[1-9][0-9]{9}$ ]] && (( t <= now && now - t <= 180 && t > newest )) && newest=$t
  done < <(tail -n 50 "$ROOT/gh-failfast.tsv")
  (( newest > GH_FF_SINCE )) || return 0
  if (( GH_FF_UNTIL > 0 && GH_FF_PAUSE > 0 && newest - GH_FF_UNTIL <= ${GH_FF_QUIET:-300} )); then
    GH_FF_PAUSE=$(( 2 * GH_FF_PAUSE )); (( GH_FF_PAUSE <= 240 )) || GH_FF_PAUSE=240
  else
    GH_FF_PAUSE=20
  fi
  # refusals up to this pause's end belong to the burst it answers (from workers already running): not acted on again
  GH_FF_UNTIL=$(( now + GH_FF_PAUSE )); GH_FF_SINCE=$GH_FF_UNTIL
  echo "$(date -u +%H:%M:%S) github backoff: gitmon fail-fast refusal at $(date -u -d "@$newest" +%H:%M:%S 2>/dev/null || echo "$newest"); admissions paused ${GH_FF_PAUSE}s" >> "$ROOT/merger_out.txt"
  if (( $(wc -l < "$ROOT/gh-failfast.tsv") > 1000 )); then
    tail -n 50 "$ROOT/gh-failfast.tsv" > "$ROOT/gh-failfast.tmp" && mv -f "$ROOT/gh-failfast.tmp" "$ROOT/gh-failfast.tsv"
  fi
  return 0
}

github_backoff_admits() {  # $1 now; RUNNING_REVIEWS is the dispatcher's count of running reviews
  (( $1 >= GH_BACKOFF_UNTIL && $1 >= GH_FF_UNTIL )) && (( GH_BACKOFF_CAP == 0 || ${RUNNING_REVIEWS:-0} < GH_BACKOFF_CAP ))
}
