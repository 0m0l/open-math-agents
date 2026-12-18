#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d)
trap 'rm -rf "$ROOT"' EXIT
export ROOT REPO=fixture/repo GITHUB_WORKSPACE="$ROOT" GH_TOKEN_BASE=fixture
mkdir -p "$ROOT/base/.github" "$ROOT/work_1"
cd "$ROOT/work_1"
sed -n '/^writer_requested() {/,/^}$/p' "$repo/tools/merger_loop.sh" > "$ROOT/functions.sh"
sed -n '/^writer_admission_mode() {/,/^}$/p' "$repo/tools/verdict_one.sh" >> "$ROOT/functions.sh"
source "$ROOT/functions.sh"
declare -F writer_requested writer_admission_mode >/dev/null
control="$ROOT/base/.github/merger-dedicated-writer"
cache="$ROOT/writer-pr-37.until"
GH_BIN="$ROOT/fixture-gh"
cat > "$GH_BIN" <<'SH'
#!/usr/bin/env bash
set -eu
[[ $1 == api && $2 == repos/fixture/repo/pulls/37 && $3 == --jq ]]
echo lookup >> "$ROOT/lookups"
jq -r "$4" "$ROOT/reply"
SH
chmod +x "$GH_BIN"
export OMA_ORDER_TICKET=1 OMA_ORDER_ROW=1 OMA_ORDER_MODE=use OMA_DEDICATED_WRITER_STORE=1
now=$(date +%s)
merged=$((now - 300))
until=$((merged + 3600))
printf 'use 16 pr-37 32\n' > "$control"
echo "$until" > "$ROOT/writer-publisher-ready"
reject() { if "$@"; then echo "unexpected success: $*" >&2; exit 1; fi; }
reply() {
  jq -n --arg base "$1" --argjson merged "$2" --argjson at "$3" \
    '{base:{ref:$base}, merged:$merged, merged_at:($at | todateiso8601)}' > "$ROOT/reply"
}
reject writer_requested 2>/dev/null
reject writer_admission_mode
reply main false "$merged"
reject writer_requested
reply other true "$merged"
reject writer_requested
[[ ! -e $cache ]]
reply main true "$merged"
writer_requested
[[ $(cat "$cache") == "$until" && $(writer_admission_mode) == use ]]
lookups=$(wc -l < "$ROOT/lookups")
writer_requested
[[ $(wc -l < "$ROOT/lookups") == "$lookups" ]]
# A cold runner resolves the same deadline. Elapsed time is never added back.
rm "$cache"
writer_requested
[[ $(cat "$cache") == "$until" ]]
rm "$cache"
reply main true "$((now - 3601))"
reject writer_requested
reject writer_admission_mode
printf 'use 16 %s 32\n' "$until" > "$control"
writer_requested
[[ $(writer_admission_mode) == use ]]
rm "$control"
reject writer_requested
reject writer_admission_mode
echo "One-hour writer trial uses the confirmed main merge time on warm and cold runners."

# Exercise the supervisor with a private source copy, including a failed
# replacement on a full runner. The damaged copy can still drain its requests.
sed -n '/^prepare_writer_checkout() {/,/^}$/p; /^start_durable_writer() {/,/^}$/p' \
  "$repo/tools/merger_loop.sh" > "$ROOT/supervisor.sh"
source "$ROOT/supervisor.sh"
export OMA_WRITER_PG_URL=fixture
ORDER_DIR="$ROOT/order"; END=$until; SZ=1
review_disk_fits() { [[ $disk_ok == yes ]]; }
python3() { printf '%s\n' "$5" > "$ROOT/selected"; }
git -C "$ROOT/base" init -q
echo committed > "$ROOT/base/tracked"
mkdir -p "$ROOT/base/proofs"
echo previous > "$ROOT/base/proofs/previous.lean"
git -C "$ROOT/base" add tracked proofs/previous.lean
git -C "$ROOT/base" -c user.name=Fixture -c user.email=fixture@example.invalid commit -qm 'initial tree'
echo interrupted > "$ROOT/base/tracked"
touch "$ROOT/base/untracked"
echo source-index > "$ROOT/base/.git/index.lock"
echo original > "$ROOT/base/.git/shallow.lock"
disk_ok=yes
start_durable_writer; wait "$WRITER_PID"
original="$ROOT/writer-sparse"
replacement="$ROOT/writer-sparse-recovery"
[[ $(cat "$ROOT/selected") == "$original/base" && ! -e $original/base/.git/shallow.lock ]]
[[ $(cat "$ROOT/base/.git/shallow.lock") == original ]]
[[ ! -e $original/base/.git/index.lock && $(cat "$original/base/tracked") == committed && ! -e $original/base/untracked ]]
[[ ! -e $original/base/proofs/previous.lean && $(git -C "$original/base" show HEAD:proofs/previous.lean) == previous ]]
[[ $(cat "$ROOT/base/proofs/previous.lean") == previous ]]
[[ $(cat "$ROOT/base/.git/index.lock") == source-index && $(cat "$ROOT/base/tracked") == interrupted && -e $ROOT/base/untracked ]]
echo interrupted > "$original/base/.git/shallow.lock"
echo private-index > "$original/base/.git/index.lock"
touch "$original/fetch-lock-seen"
disk_ok=no
start_durable_writer; wait "$WRITER_PID"
[[ $(cat "$ROOT/selected") == "$original/base" && ! -e $replacement ]]
disk_ok=yes
start_durable_writer; wait "$WRITER_PID"
[[ $(cat "$ROOT/selected") == "$replacement/base" && ! -e $replacement/base/.git/shallow.lock ]]
[[ $(cat "$original/base/.git/shallow.lock") == interrupted ]]
[[ $(cat "$original/base/.git/index.lock") == private-index && ! -e $replacement/base/.git/index.lock ]]
[[ $(cat "$replacement/base/tracked") == committed && ! -e $replacement/base/untracked ]]
touch "$replacement/fetch-lock-seen"
start_durable_writer; wait "$WRITER_PID"
[[ $(cat "$ROOT/selected") == "$replacement/base" ]]
echo "Interrupted fetch selects at most one fresh private checkout and preserves the old locks."
