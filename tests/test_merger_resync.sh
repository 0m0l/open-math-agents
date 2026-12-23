#!/usr/bin/env bash
# Slot copies are refreshed only when a tools/ file a review reads changes (review_tools_rev), and slots that stopped
# only to refresh keep the extra-slot grant (resyncing_slots + budget()), so a tools/ push no longer drops the pool
# to SLOTS for 10-12 minutes.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); export ROOT
trap '[[ -z ${LIVE:-} ]] || kill "$LIVE" 2>/dev/null || true; rm -rf "$ROOT"' EXIT
cd "$ROOT"
source "$repo/tools/merger_workers.sh"

# --- review_tools_rev -------------------------------------------------------------------------------------------
R="$ROOT/main"; mkdir -p "$R/tools/__pycache__" "$R/.github"
git -C "$R" init -q; git -C "$R" config user.email t@t; git -C "$R" config user.name t
commit_and_digest() {
  git -C "$R" add -A
  git -C "$R" commit -qm "$1"
  # A failed lookup or an empty result must never count as a changed digest.
  digest=$(review_tools_rev "$R")
  [[ $digest =~ ^[0-9a-f]{40}$ ]] || { echo "$1: invalid review tools digest" >&2; exit 1; }
}
echo lint > "$R/tools/lint.py"; echo v1 > "$R/tools/verdict_one.sh"; echo 1 > "$R/tools/merger_priority.txt"
echo b > "$R/tools/batch_check.sh"; echo p > "$R/tools/physics_run.sh"; echo c > "$R/tools/__pycache__/x.pyc"
echo batch-v1 > "$R/tools/batch_pr.sh"
commit_and_digest base; base=$digest
# The batch PR workflow has its own checkout. Its release must keep ordinary review slots warm.
echo batch-v2 > "$R/tools/batch_pr.sh"; commit_and_digest batch-pr; [[ $digest == "$base" ]]
# exempt files: same digest
echo "2 3" > "$R/tools/merger_priority.txt"; echo b2 > "$R/tools/batch_check.sh"; echo p2 > "$R/tools/physics_run.sh"
touch "$R/tools/"{proof_checkout,pr_ledger,pr_ingest}.py
echo c2 > "$R/tools/__pycache__/x.pyc"; commit_and_digest exempt; [[ $digest == "$base" ]]
# a file a review reads, or any new file: a new digest
echo lint2 > "$R/tools/lint.py"; commit_and_digest lint; [[ $digest != "$base" ]]
previous=$digest
echo n > "$R/tools/new_helper.py"; commit_and_digest new; [[ $digest != "$previous" ]]
# an exempt name elsewhere in the tree is not exempt
previous=$digest
mkdir -p "$R/tools/sub"; echo x > "$R/tools/sub/batch_check.sh"; commit_and_digest sub; [[ $digest != "$previous" ]]
# the switch: the whole tree decides again (the caller falls back to HEAD:tools)
touch "$R/.github/merger-full-tools-refresh"
for tree in "$R" "$ROOT/absent"; do
  rc=0
  { review_tools_rev "$tree" || rc=$?; } > digest.out
  [[ $rc == 1 && -f digest.out && ! -s digest.out ]] || { echo "$tree: expected exit 1 and empty stdout, got exit $rc" >&2; exit 1; }
done

# --- resyncing_slots / resync_occupancy -----------------------------------------------------------------------------
declare -A SPID=() SYNC_PIDS=() SYNCED=()
TOOLS_REV=new; HIGH_SLOT=6
for s in 1 2 3 4 5; do mkdir -p "$ROOT/base_$s/.git"; touch "$ROOT/base_$s/.git/HEAD"; done
sleep 300 & LIVE=$!
SPID[1]=$LIVE; SYNCED[1]=old          # reviewing: not counted
SYNCED[2]=new                         # current copy: not counted
SYNCED[3]=old                         # idle, stale copy: counted
SYNC_PIDS[4]=$LIVE                    # refreshing now: counted
SPID[5]=999999; SYNCED[5]=old         # its worker exited, stale copy: counted
                                      # slot 6: no checkout yet (cold): not counted
[[ $(resyncing_slots) == 3 ]]
now=$(date -u +%s)
echo 3 > resyncing; [[ $(resync_occupancy resyncing "$now") == 3 ]]
touch -d "@$(( now - 120 ))" resyncing; [[ $(resync_occupancy resyncing "$now") == 0 ]]   # stale file
echo junk > resyncing; [[ $(resync_occupancy resyncing "$now") == 0 ]]
rm resyncing; [[ $(resync_occupancy resyncing "$now") == 0 ]]

# --- budget(): refreshing slots keep the grant -----------------------------------------------------------------------
mkdir -p "$ROOT/base/.github"; touch queue.tsv verdicts.log
sed -n '/^budget() {/,/^}/p' "$repo/tools/merger_loop.sh" > budget.sh; source budget.sh
control="$ROOT/base/.github/merger-workers"; NOW=$now; expiry=$(( NOW + 3600 ))
SLOTS=16; MAXS=54; SZ=100; MAX_TRIAL_SLOTS=56; echo "use 54 $expiry" > "$control"
OMA_TOKEN_FILE=none
df() { printf 'heading\nvolume 1 2 90000 4 /\n'; }
gh() { if [[ "${!#}" = .resources.core.limit ]]; then echo 15000; else echo "$rem_value $reset_value 9000 $reset_value 15000"; fi; }
nap() { :; }
rem_value=13000; reset_value=$(( NOW + 1800 ))
sample() { PREV_T=$(( $(date +%s) - 15 )); PREV_RESET=$reset_value; PREV_REM=$1; unset BURN_AVG; budget; }
echo 7 > busy
sample 13010; [[ $(cat slots_cap) == 16 ]]                    # a real drop: the ordinary cap, as before
echo 40 > resyncing; sample 13010; [[ $(cat slots_cap) == 54 && -s extra_slots_until ]]   # a mass refresh: kept
echo 0 > busy; sample 13010; [[ $(cat slots_cap) == 54 ]]
touch -d "@$(( NOW - 120 ))" resyncing; sample 13010; [[ $(cat slots_cap) == 16 ]]   # a stopped dispatcher's file
echo "slot refresh: review tools digest, resync occupancy and kept grant passed."
