#!/usr/bin/env bash
# tools/merger_workers.sh + merger_loop.sh: a sparse slot copy (new or refreshed) is priced at SPARSE_SZ, not at a
# full copy (SZ); full copies keep SZ; the price is taken again under base.lock; a failed sparse copy never falls back
# to an unpriced full copy. 11 Dec: all 53 slots aged out with 6.8 GB free and SZ ~5 GB; the full-copy check (8 GB)
# let none refresh and the merger stood idle.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); export ROOT
trap 'rm -rf "$ROOT"' EXIT
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
git init -q "$ROOT/base"; mkdir -p "$ROOT/base/.github"
echo x > "$ROOT/base/f"; git -C "$ROOT/base" add f; git -C "$ROOT/base" commit -qm one
source "$repo/tools/merger_workers.sh"
declare -A SYNCED=() SYNCED_AT=() SYNC_RETRY=() SYNC_PIDS=() SYNC_REVS=() SYNC_NEED=()
COLD_SYNC=""; SZ=5000; SLOTS=8; NEW_CHECKOUT=0; TOOLS_REV=first; FREE=6800
NOW=$(date +%s)
df() { printf 'heading\nvolume 1 2 %s 4 /\n' "$FREE"; }
mkdir "$ROOT/bin"; printf '#!/bin/sh\nexit 0\n' > "$ROOT/bin/rsync"; chmod +x "$ROOT/bin/rsync"; PATH="$ROOT/bin:$PATH"
sparse="$ROOT/base/.github/merger-sparse-slots"
echo "use 4 $(( NOW + 100000 ))" > "$sparse"
git clone -q "$ROOT/base" "$ROOT/base_1"; git clone -q "$ROOT/base" "$ROOT/base_6"
stub() { sync_slot() { : > "$ROOT/synced-$1-${2:-none}"; }; }; stub
expect_refusal() {
  local rc=0
  { "$@" || rc=$?; } 2>"$ROOT/refusal.err"
  if [[ $rc != 1 ]]; then
    cat "$ROOT/refusal.err" >&2
    echo "$*: expected refusal (1), got $rc" >&2
    exit 1
  fi
}
start() { NOW=$(( NOW + 1 )); unset REVIEW_DISK_AT; expect_refusal ready_review_slot "$1"; finish_slot_sync wait; }

# 1: without SPARSE_SZ every copy is a full copy: the 11 Dec deadlock (3072 + 5000 > 6800)
[[ $(review_copy_need 1) == 5000 ]]; start 1; [[ ! -e $ROOT/synced-1-5000 && -z ${SYNCED[1]:-} ]]
# 2: with SPARSE_SZ a sparse slot (warm or new) is priced at it and refreshes at 6.8 GB
SPARSE_SZ=1300
[[ $(review_copy_need 1) == 1300 && $(review_copy_need 2) == 1300 ]]
start 1; [[ -e $ROOT/synced-1-1300 && ${SYNCED[1]} == first && -z ${SYNC_NEED[1]:-} ]]
# 3: a slot beyond the sparse limit, an expired policy, no rsync or SPARSE_SZ >= SZ: full price
[[ $(review_copy_need 6) == 5000 ]]; start 6; [[ ! -e $ROOT/synced-6-5000 ]]
echo "use 4 $(( NOW - 100000 ))" > "$sparse"; [[ $(review_copy_need 1) == 5000 ]]
echo "use 4 $(( NOW + 100000 ))" > "$sparse"
SPARSE_SZ=6000; [[ $(review_copy_need 1) == 5000 ]]; SPARSE_SZ=1300
( PATH="$ROOT/no-rsync"; need=$(review_copy_need 1); [[ $need == 5000 ]] )
# 4: copies in flight count at their own price
SYNC_PIDS=([7]=999999 [8]=999998); SYNC_NEED=([7]=1300 [8]=5000); FREE=10000
NOW=$(( NOW + 1 )); unset REVIEW_DISK_AT; expect_refusal can_prepare_review_slot 1     # 3072 + 6300 + 1300 > 10000
SYNC_NEED=([7]=1300 [8]=1300); NOW=$(( NOW + 1 )); unset REVIEW_DISK_AT
can_prepare_review_slot 1; [[ $PREPARED_NEED == 1300 ]]
SYNC_PIDS=(); SYNC_NEED=(); FREE=6800

# 5: sync_slot (merger_loop.sh) prices again under the lock: a policy that expired while waiting needs SZ
eval "$(sed -n '/^sync_slot() {/,/^}/p' "$repo/tools/merger_loop.sh")"
flock() { return 0; }
copy_review_checkout() { : > "$ROOT/copied-$1"; }
echo "use 4 $(( NOW - 100000 ))" > "$sparse"
expect_refusal sync_slot 1 1300; [[ ! -e $ROOT/copied-1 ]]
FREE=20000; expect_refusal sync_slot 1 1300; [[ ! -e $ROOT/copied-1 ]]; FREE=6800   # even when a full copy would fit
expect_refusal sync_slot 6 5000; [[ ! -e $ROOT/copied-6 ]]                          # full price, no room at 6800
FREE=9000; sync_slot 6 5000; [[ -e $ROOT/copied-6 ]]; FREE=6800
echo "use 4 $(( NOW + 100000 ))" > "$sparse"; sync_slot 1 1300; [[ -e $ROOT/copied-1 ]]
unset -f copy_review_checkout; source "$repo/tools/merger_workers.sh"

# 6: a failed sparse rsync falls back to a full copy only when the copy was admitted at the full price
cat > "$ROOT/bin/rsync" <<'STUB'
#!/bin/sh
for a; do
  if [ "$a" = --delete-excluded ]; then echo sparse >> "$ROOT/copies"; exit 23; fi
done
echo full >> "$ROOT/copies"
STUB
FREE=20000; expect_refusal copy_review_checkout 1 1300; [[ $(cat "$ROOT/copies") == sparse ]]
: > "$ROOT/copies"; copy_review_checkout 1 5000 2>/dev/null; [[ $(cat "$ROOT/copies") == $'sparse\nfull' ]]
# 7: a sparse policy that expires after admission never turns a sparse-priced copy into a full one
echo "use 4 $(( NOW - 100000 ))" > "$sparse"; : > "$ROOT/copies"
expect_refusal copy_review_checkout 1 1300; [[ -f $ROOT/copies && ! -s $ROOT/copies ]]
echo "warm refresh: sparse-priced slot copies passed."
