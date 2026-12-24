#!/usr/bin/env bash
# C1e round 7: a restart in place near the job's end. The checkpoints stop with the pollers, and the new version's
# writer-ownership lookup (configure_durable_writer) gives up at once past END. The restarted version must save the
# state before it exits on that failure; a cold start must not (it has not restored the checkpoint yet). With the
# loop's own code: the real state_save and configure_durable_writer and the start's own failure block, a real state
# branch in a local bare remote, and a failing `git ls-remote` (no network).
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
loop="$repo/tools/merger_loop.sh"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
sed -n '/^state_save() {/,/^LAST_STATE=0/p' "$loop" > "$tmp/state.sh"
source "$tmp/state.sh"
source <(sed -n '/^configure_durable_writer() {/,/^}$/p' "$loop")
iso() { date -u -d "@$1" +%FT%TZ; }
# the start's own handling of a failed ownership lookup (from the call to the end of its block)
start_block=$(awk '/^if ! configure_durable_writer; then$/ { on = 1 } on { print } on && /^fi$/ { exit }' "$loop")
[[ -n $start_block ]] || { echo "the start exits on a failed ownership lookup without saving the state" >&2; exit 1; }
git init -q --bare "$tmp/remote"
export ROOT="$tmp/runner" ORDER_ROWS="$tmp/runner/review-rows" CREDIT_RETRY_FILE="$tmp/runner/credit_retry.txt"
mkdir -p "$ROOT/base/tools" "$ROOT/remerge" "$ROOT/done" "$ORDER_ROWS"
git -C "$ROOT/base" init -q
git -C "$ROOT/base" remote add origin "file://$tmp/remote"
cp "$repo/tools/credit_retries.py" "$repo/tools/merger_turn.py" "$ROOT/base/tools/"
touch "$ROOT/vlog.txt" "$ROOT/merger_out.txt" "$CREDIT_RETRY_FILE"
printf 'row one\nrow two\n' > "$ROOT/queue.tsv"
echo 2 > "$ROOT/remerge/301"
cd "$ROOT"
timeout() {   # every ownership lookup fails (a slow or failing GitHub)
  if [[ " $* " == *" ls-remote "* ]]; then echo lookup >> "$tmp/lookups"; return 124; fi
  command timeout "$@"
}
END=$(( $(date -u +%s) - 30 ))   # the restart came late: past END, one failed lookup ends it

# A cold start: exits 1, saves nothing (its state is not restored yet: a save would replace the checkpoint).
rc=0; ( unset MERGER_RESUME; eval "$start_block" ) > "$tmp/cold.out" 2>&1 || rc=$?
[[ $rc == 1 ]] || { echo "cold start: rc $rc" >&2; exit 1; }
! git -C "$tmp/remote" rev-parse -q --verify refs/heads/merger-state > /dev/null || { echo "a cold start saved the state" >&2; exit 1; }

# Restarted in place: exits 1 after one lookup, with the state saved.
: > "$tmp/lookups"
rc=0; ( MERGER_RESUME=1; eval "$start_block" ) > "$tmp/resume.out" 2>&1 || rc=$?
[[ $rc == 1 ]] || { echo "restart: rc $rc" >&2; cat "$tmp/resume.out" >&2; exit 1; }
[[ $(wc -l < "$tmp/lookups") == 1 ]]
grep -q 'cannot determine previous writer ownership' "$tmp/resume.out"
saved=$(git -C "$tmp/remote" rev-parse -q --verify refs/heads/merger-state) ||
  { echo "the restarted version exited on the ownership lookup without saving the state" >&2; cat "$tmp/resume.out" >&2; exit 1; }
git -C "$tmp/remote" show "$saved:queue.tsv" | cmp - "$ROOT/queue.tsv"
[[ $(git -C "$tmp/remote" show "$saved:remerge.tsv") == $'301\t2' ]]

# Round 8: a failed push is a failed save. state_save returned 0 when its push failed, so no caller's "could not save"
# line ever fired. Now it returns non-zero and logs, and the callers' lines fire (the restart's, the shutdown's, the
# restarted version's before its exit).
source <(sed -n '/^restart_log() {/p' "$loop")
git -C "$ROOT/base" remote set-url origin "file://$tmp/no-such-remote"
: > "$ROOT/merger_out.txt"
rc=0; state_save > "$tmp/fail.out" 2>&1 || rc=$?
[[ $rc != 0 ]] || { echo "state_save returned 0 although its push failed" >&2; exit 1; }
grep -q 'merger: could not save the state (push to merger-state failed)' "$tmp/fail.out"
grep -q 'merger: could not save the state (push to merger-state failed)' "$ROOT/merger_out.txt"
[[ $(git -C "$tmp/remote" rev-parse refs/heads/merger-state) == "$saved" ]]
restart_save=$(grep -m1 '^ *state_save || restart_log "restart: could not save' "$loop" | sed 's/^ *//')
shutdown_save=$(grep -m1 "queue.tsv; state_save" "$loop" | sed 's/^.*queue\.tsv; //')
[[ -n $restart_save && $shutdown_save == "state_save || "* ]] || { echo "a state_save caller does not log a failed save" >&2; exit 1; }
eval "$restart_save" > /dev/null 2>&1
grep -q 'restart: could not save the state before' "$ROOT/merger_out.txt"
eval "$shutdown_save" > /dev/null 2>&1
grep -q 'merger: could not save the state at the shutdown' "$ROOT/merger_out.txt"
rc=0; ( MERGER_RESUME=1; eval "$start_block" ) > "$tmp/resume2.out" 2>&1 || rc=$?
[[ $rc == 1 ]] || { echo "restart after a failed push: rc $rc" >&2; exit 1; }
grep -q 'merger: state save failed' "$tmp/resume2.out"
echo "restart near the end: a failed ownership lookup after the exec still leaves the state saved, a cold start saves nothing, a failed push is a failed save: passed."
