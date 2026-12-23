#!/usr/bin/env bash
# No network. Use an actual state branch to exercise recovery and failed writes.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
sed -n '/^state_save() {/,/^LAST_STATE=0/p' "$repo/tools/merger_loop.sh" > "$tmp/state.sh"
source "$tmp/state.sh"
iso() { date -u -d "@$1" +%FT%TZ; }
git init -q --bare "$tmp/remote"
runner() {
  export ROOT="$tmp/$1" ORDER_ROWS="$tmp/$1/review-rows" CREDIT_RETRY_FILE="$tmp/$1/credit_retry.txt"
  mkdir -p "$ROOT/base/tools" "$ROOT/remerge" "$ROOT/done" "$ORDER_ROWS"
  git -C "$ROOT/base" init -q
  git -C "$ROOT/base" remote add origin "file://$tmp/remote"
  cp "$repo/tools/credit_retries.py" "$repo/tools/merger_turn.py" "$ROOT/base/tools/"
  touch "$ROOT/queue.tsv" "$ROOT/vlog.txt" "$ROOT/merger_out.txt" "$CREDIT_RETRY_FILE"
}
END=$(( $(date +%s) + 600 ))
runner first
state_load                         # a genuine first run has no state branch
printf 'first pending row\nsecond pending row\n' > "$ROOT/queue.tsv"
printf '99\t%040d\t1\thttps://example.invalid/99\t0\tsuccess\tcheck-proof #7\n' 1 >> "$ROOT/queue.tsv"
mkdir -p "$ORDER_ROWS/.credit"
printf '7\t%040d\tproofs/example.lean\t%040d\n' 1 4 > "$ORDER_ROWS/.credit/99.1"
# Only a pending review carries its posted verdict and failed close count to a cold runner.
mkdir -p "$ORDER_ROWS/.close"
printf '98\t%040d\t1\thttps://example.invalid/98\t0\tfailure\tcheck-proof #8\n' 2 > "$ORDER_ROWS/98.1"
printf '8\t%040d\t2\tdoes not compile\n' 2 > "$ORDER_ROWS/.close/98.1"
cp "$ORDER_ROWS/.close/98.1" "$ORDER_ROWS/.close/97.1"
# An invalid close record must neither break the checkpoint nor turn into a fresh comment.
printf '96\t%040d\t1\thttps://example.invalid/96\t0\tfailure\tcheck-proof #9\n' 3 >> "$ROOT/queue.tsv"
printf 'broken\nsecond line\n' > "$ORDER_ROWS/.close/96.1"
touch "$ROOT/done/pr.101.head"; echo 2 > "$ROOT/remerge/102"
echo 101 > "$CREDIT_RETRY_FILE"; echo 103 > "$ROOT/rejected.txt"
printf '104 %040d %040d\n' 3 4 >> "$CREDIT_RETRY_FILE"
printf 'try 101\ntry 101\ntry 999\n' > "$ROOT/credit_attempts.log"   # 999 is not waiting: not carried
printf "%040d\n" 2 > "$ROOT/writer-receipt.cursor"
printf 'id test-backfill\n105 done 0 ok\n106 pending 3 github_unavailable\n' > "$ROOT/credit_backfill.state"
# Concurrent trusted workers record only known prerequisite merges.
source <(sed -n '/^record_publication() (/,/^)/p' "$repo/tools/verdict_one.sh")
export GITHUB_WORKSPACE="$ROOT"
now=$(date -u +%s)
printf '%s\t%040d\tstatements/expired.lean\n' "$((now - 604800))" 1 > "$ROOT/publications.tsv"
printf '%s\t%040d\tstatements/torn.lean' "$now" 1 >> "$ROOT/publications.tsv"
pids=()
for i in {1..12}; do
  FPATH="reductions/p$i.R1.lean" MERGE_SHA=$(printf '%040d' "$i") record_publication &
  pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid"; done
FPATH=proofs/new.lean MERGE_SHA=$(printf '%040d' 14) record_publication
FPATH=statements/unknown.lean MERGE_SHA='' record_publication
# Finish just before the checkpoint lists completed reviews. If it sees
# the completion, it must also carry the corresponding publication.
ls() {
  if [[ "$1" == "$ROOT/done" ]]; then
    FPATH=statements/new.lean MERGE_SHA=$(printf '%040d' 13) record_publication || return 1
    printf '%s\t%040d\tstatements/torn.lean' "$now" 1 >> "$ROOT/publications.tsv"
    touch "$ROOT/done/pr.13.head"
  fi
  command ls "$@"
}
printf '{"7": {"t": "2026-12-22T00:00:00Z"}}' > "$ROOT/review_vote_state.json"
state_save
unset -f ls
unset GITHUB_WORKSPACE
saved=$(git -C "$tmp/remote" rev-parse refs/heads/merger-state)

runner next
timeout() {
  if [[ " $* " == *" fetch "* && ! -e "$tmp/fault-once" ]]; then touch "$tmp/fault-once"; return 124; fi
  command timeout "$@"
}
sleep() { :; }
state_load
cmp "$tmp/first/review_vote_state.json" "$ROOT/review_vote_state.json"   # which review reports were read
cat "$tmp/first/review-rows/98.1" "$tmp/first/queue.tsv" > "$tmp/expected-queue"
cmp "$tmp/expected-queue" "$ROOT/queue.tsv"
cmp "$tmp/first/review-rows/.close/98.1" "$ORDER_ROWS/.close/98.1"
test ! -e "$ORDER_ROWS/.close/97.1"
test "$(cat "$ORDER_ROWS/.close/96.1")" = invalid
cmp "$tmp/first/review-rows/.credit/99.1" "$ORDER_ROWS/.credit/99.1"
for i in {1..12}; do printf '%040d\treductions/p%d.R1.lean\n' "$i" "$i"; done > "$tmp/expected"
printf '%040d\tstatements/new.lean\n' 13 >> "$tmp/expected"
test -f "$ROOT/done/pr.13.head"
diff -u "$tmp/expected" <(cut -f2- "$ROOT/publications.tsv" | sort)
cmp "$tmp/first/rejected.txt" "$ROOT/rejected.txt"
cmp <(sort "$tmp/first/credit_retry.txt") <(sort "$CREDIT_RETRY_FILE")   # the same records, in retry order
test -f "$ROOT/done/pr.101.head" && test "$(cat "$ROOT/remerge/102")" = 2
cmp "$tmp/first/writer-receipt.cursor" "$ROOT/writer-receipt.cursor"
cmp "$tmp/first/credit_backfill.state" "$ROOT/credit_backfill.state"
# Failed tries cross the hand-over (the new runner has no attempt journal): 101 now waits behind untried 104.
test "$(cat "$ROOT/credit_tries.txt")" = "2 101"
test "$(python3 -I "$ROOT/base/tools/credit_retries.py" snapshot)" = "$(printf '104 %040d %040d\n101' 3 4)"
unset -f timeout sleep

# A queue-copy failure or unreadable receipts cannot replace the complete checkpoint.
mv "$ROOT/queue.tsv" "$ROOT/queue-kept"
if state_save; then echo "published without the queue" >&2; exit 1; fi
mv "$ROOT/queue-kept" "$ROOT/queue.tsv"; mv "$ROOT/done" "$ROOT/done-kept"
if state_save; then echo "published without the receipts" >&2; exit 1; fi
test "$(git -C "$tmp/remote" rev-parse refs/heads/merger-state)" = "$saved"
runner outage
timeout() { return 124; }
END=$(date +%s)
if state_load; then echo "started without resolving the saved state" >&2; exit 1; fi
test ! -s "$ROOT/queue.tsv"; unset -f timeout

# A previous-format snapshot may omit optional files, but a listed blob read that
# fails blocks the entire restore, including rows staged successfully before it.
runner partial
git() {
  if [[ " $* " == *":credit_retry.txt "* ]]; then return 1; fi
  command git "$@"
}
if state_load; then echo "loaded an incomplete snapshot" >&2; exit 1; fi
test ! -s "$ROOT/queue.tsv"; test ! -e "$ROOT/done/pr.101.head"
unset -f git
runner legacy
legacy_tree=$(git -C "$tmp/remote" ls-tree "$saved" -- done.list queue.tsv saved | git -C "$tmp/remote" mktree)
legacy=$(git -C "$tmp/remote" -c user.name=test -c user.email=test@localhost commit-tree "$legacy_tree" -m legacy)
git -C "$tmp/remote" update-ref refs/heads/merger-state "$legacy" "$saved"
state_load
cmp "$tmp/expected-queue" "$ROOT/queue.tsv"; test -f "$ROOT/done/pr.101.head"
test ! -s "$ROOT/publications.tsv"
test ! -s "$CREDIT_RETRY_FILE"; test ! -e "$ROOT/writer-receipt.cursor"
test -f "$ROOT/credit_backfill.state"; test ! -s "$ROOT/credit_backfill.state"   # restored as an empty file
test -f "$ROOT/credit_tries.txt"; test ! -s "$ROOT/credit_tries.txt"   # no carried tries: lowest numbers first
echo 'Checkpoint failure, retry and legacy recovery tests passed.'

# Finish exactly after the provisional receipt was listed and before the
# saver reads in-flight rows. A successor needs the row or its PR receipt.
source "$repo/tools/merger_order.sh"
runner finishing
cp "$repo/tools/merger_turn.py" "$ROOT/base/tools/"
head=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
row=$(printf '888\t%s\t1\turl\twhen\tsuccess\tcheck-proof #101' "$head")
touch "$ROOT/done/888.1"; echo "$row" > "$ORDER_ROWS/888.1"
export ORDER_RETRY=0 ORDER_ROW="$ORDER_ROWS/888.1" OMA_ORDER_TICKET="$ROOT/ticket"
mkfifo "$ROOT/listed" "$ROOT/retiring"
exec {listed}<> "$ROOT/listed" {retiring}<> "$ROOT/retiring"
(
  read -r -t 10 -u "$listed" _ || exit 1
  touch "$ROOT/done/pr.101.$head"
  # Signal at the boundary where the worker either takes its shared lock or
  # retires the row on a version without it. The saver is holding the other end.
  flock() { touch "$ROOT/uses-lock"; echo locking >&"$retiring"; command flock "$@"; }
  finish_ordered_review
  [[ -e "$ROOT/uses-lock" ]] || echo retired >&"$retiring"
) & finisher=$!
ls() {
  command ls "$@" || return 1
  if [[ "$1" == "$ROOT/done" ]]; then
    echo listed >&"$listed"; read -r -t 10 -u "$retiring" _ || return 1
  fi
}
state_save; wait "$finisher"; unset -f ls
exec {listed}>&- {retiring}>&-
test -f "$ROOT/done/pr.101.$head"; test ! -e "$ORDER_ROW"
runner recovered
state_load
if [[ ! -e "$ROOT/done/pr.101.$head" ]]; then
  grep -Fxq "$row" "$ROOT/queue.tsv"; test ! -e "$ROOT/done/888.1"
fi
echo 'Recovered a review that finished during checkpoint collection.'

# A younger same-file writer cannot pass an interrupted checked review, even
# on a cold runner. Another file can keep moving.
runner checked
head=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
row=$(printf '900\t%s\t1\turl\twhen\tsuccess\tcheck-proof #103' "$head")
mkdir "$ROOT/writer-turns"
printf '103\tproofs/one.lean\n' > "$ROOT/writer-turns/900.1"
printf '%s\n' "$row" > "$ORDER_ROWS/900.1"
touch "$ROOT/done/900.1"
state_save
runner successor
state_load
grep -Fxq "$row" "$ROOT/queue.tsv"
test ! -e "$ROOT/done/900.1"
cmp "$tmp/checked/writer-turns/900.1" "$ROOT/writer-turns/900.1"
if python3 -I "$ROOT/base/tools/merger_turn.py" writer "$ROOT/writer-turns" 104 proofs/one.lean; then
  echo 'younger same-file writer overtook a saved turn' >&2
  exit 1
fi
python3 -I "$ROOT/base/tools/merger_turn.py" writer "$ROOT/writer-turns" 103 proofs/one.lean
python3 -I "$ROOT/base/tools/merger_turn.py" writer "$ROOT/writer-turns" 104 proofs/two.lean

# The cold runner may checkpoint before the older review gets a slot.
state_save
runner second_successor
state_load
cmp "$tmp/checked/writer-turns/900.1" "$ROOT/writer-turns/900.1"
grep -Fxq "$row" "$ROOT/queue.tsv"

# A cold merger must wait when ownership is unknown, then use normal recovery
# once it has a definitive answer about the owner ref.
source <(sed -n '/^configure_durable_writer() {/,/^}$/p' "$repo/tools/merger_loop.sh")
attempts="$tmp/writer-lookups"
timeout() {
  if [[ " $* " == *" ls-remote "* && $(wc -l < "$attempts") -lt 3 ]]; then
    echo failure >> "$attempts"; return 124
  fi
  command timeout "$@"
}
sleep() { :; }
touch "$attempts"
export OMA_DEDICATED_WRITER_STORE=1
END=$(( $(date +%s) + 60 ))
configure_durable_writer
test "$OMA_DEDICATED_WRITER_STORE" = 0
test "$(wc -l < "$attempts")" -eq 3
unset -f timeout sleep
unset OMA_DEDICATED_WRITER_STORE

runner rollback_source
cp -R "$repo/tools/." "$ROOT/base/tools/"
git -C "$ROOT/base" symbolic-ref HEAD refs/heads/main
git -C "$ROOT/base" add tools
git -C "$ROOT/base" -c user.name=fixture -c user.email=fixture@example.test commit -qm 'Fixture merger'
git -C "$ROOT/base" push -q origin HEAD:refs/heads/main
owner=$(git -C "$ROOT/base" rev-parse HEAD)
git -C "$ROOT/base" push -q origin "$owner:refs/heads/merger-writer-owner"
mkdir "$tmp/rollback-bin"
printf '#!/usr/bin/env bash\nexit 1\n' > "$tmp/rollback-bin/gh"
printf '#!/usr/bin/env bash\ntouch ./unexpected-psql\nexit 1\n' > "$tmp/rollback-bin/psql"
chmod +x "$tmp/rollback-bin/"*
cold_merger() (
  cd "$ROOT"
  env -u GITHUB_RUN_ID -u OMA_APP_ID -u OMA_APP_KEY -u MERGER_RESUME \
    "PATH=$tmp/rollback-bin:$PATH" MERGER_SECONDS=0 GH_TOKEN=fixture REPO=fixture/local \
    "OMA_WRITER_PG_URL=$1" bash base/tools/merger_loop.sh > startup.log 2>&1
)
runner before_retirement
git -C "$ROOT/base" fetch -q origin main
git -C "$ROOT/base" reset -q --hard FETCH_HEAD
if cold_merger ''; then echo 'merger started with an unreconciled owner' >&2; exit 1; fi
grep -q 'durable writer recovery requires the configured store' "$ROOT/startup.log"
git -C "$ROOT/base" push -q "--force-with-lease=refs/heads/merger-writer-owner:$owner" origin :refs/heads/merger-writer-owner
runner after_retirement
git -C "$ROOT/base" fetch -q origin main
git -C "$ROOT/base" reset -q --hard FETCH_HEAD
cold_merger 'postgresql://fixture:fixture@127.0.0.1:1/fixture' || { cat "$ROOT/startup.log"; exit 1; }
grep -q 'merger: resumed the saved state' "$ROOT/startup.log"
grep -Fxq "$row" "$ROOT/queue.tsv"
test ! -e "$ROOT/unexpected-psql"
echo 'A cold merger restored returned reviews after ownership retirement with Postgres unavailable.'
