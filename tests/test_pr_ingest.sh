#!/usr/bin/env bash
# Dispatcher gate for the PR intake ledger, without GitHub, Git or a database.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
ROOT=$fixture REPO=fixture/repo
export ROOT REPO
mkdir -p "$ROOT/base/.github" "$ROOT/base/tools"
touch "$ROOT/base/tools/pr_ingest.py"
source "$here/tools/merger_backoff.sh"
source "$here/tools/merger_intake.sh"
python3() { printf '%s\n' "$*" >> "$ROOT/calls"; }
eval "real_every() $(declare -f intake_every | tail -n +2)"
intake_every() { echo 60; }
finish() { [[ -z $PR_INGEST_PID ]] || wait "$PR_INGEST_PID"; }
calls() { if [[ -e $ROOT/calls ]]; then echo $(( $(wc -l < "$ROOT/calls") )); else echo 0; fi; }
fail() { echo "FAIL: $*" >&2; exit 1; }
T=1700000000

# off, absent and malformed start nothing
pr_ingest_batch $T; [[ $(calls) == 0 ]] || fail absent
for raw in off shadow 'blobs extra' BLOBS 'use blobs'; do
  printf '%s\n' "$raw" > "$ROOT/base/.github/pr-ingest"
  pr_ingest_batch $((T += 100)); [[ $(calls) == 0 ]] || fail "$raw"
done
# use is refused and said once (blocker 2)
echo use > "$ROOT/base/.github/pr-ingest"
pr_ingest_batch $((T += 100)); pr_ingest_batch $((T += 100))
[[ $(calls) == 0 && $(grep -c "'use' refused" "$ROOT/merger_out.txt") == 1 ]] || fail use
# blobs runs, bounded pages (r6: shadow is the listing ledger's workflow, never the merger's)
printf '\n blobs \n' > "$ROOT/base/.github/pr-ingest"
touch "$ROOT/budget_low"
pr_ingest_batch $((T += 100)); [[ $(calls) == 0 ]] || fail budget_low
rm "$ROOT/budget_low"
GH_FF_UNTIL=$((T + 200)); pr_ingest_batch $((T += 100)); [[ $(calls) == 0 ]] || fail fail-fast pause
GH_FF_UNTIL=0 GH_BACKOFF_UNTIL=$((T + 200)); pr_ingest_batch $((T += 100)); [[ $(calls) == 0 ]] || fail backoff pause
GH_BACKOFF_UNTIL=0
# blocker 9: full review slots under a backoff cap do not stall the listing
GH_BACKOFF_CAP=4 RUNNING_REVIEWS=40
! github_backoff_admits $T || fail 'fixture: the cap should refuse reviews'
pr_ingest_batch $((T += 100)); finish
[[ $(calls) == 1 && $(cat "$ROOT/calls") == *"pr_ingest.py $ROOT fixture/repo --pages 5" ]] || fail "blobs: $(cat "$ROOT/calls")"
pr_ingest_batch $((T + 59)); finish; [[ $(calls) == 1 ]] || fail interval
pr_ingest_batch $((T + 60)); finish; [[ $(calls) == 2 ]] || fail 'next interval'
# off again: nothing, and no marker keeps it running (blocker 3)
echo off > "$ROOT/base/.github/pr-ingest"
pr_ingest_batch $((T += 1000)); [[ $(calls) == 2 && ! -e $ROOT/pr-ingest-used ]] || fail 'off after blobs'
# r3 blocker 2: PR intake's own limits space its runs (pr-ingest-429); the review intake's spacing ignores them
echo "$T" > "$ROOT/pr-ingest-429"
[[ $(real_every "$ROOT" "$T" pr-ingest-429) == 120 && $(real_every "$ROOT" "$T") == 60 ]] || fail 'own 429 file'
grep -q 'intake_every "$ROOT" "$now" pr-ingest-429' "$here/tools/merger_intake.sh" || fail 'batch ignores own 429'
echo 'PR intake dispatcher: ok'
