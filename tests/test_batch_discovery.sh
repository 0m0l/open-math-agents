#!/usr/bin/env bash
# Share one exact snapshot. Only the owner derives its own metadata and picks.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
source_repo="$scratch/source"
git init -qb main "$source_repo"
git -C "$source_repo" config user.name Fixture
git -C "$source_repo" config user.email fixture@example.invalid
git -C "$source_repo" config uploadpack.allowFilter true
git -C "$source_repo" commit --allow-empty -qm base
base=$(git -C "$source_repo" rev-parse HEAD)

filing() {
  local pr="$1" file head merge
  shift
  git -C "$source_repo" switch -q --detach "$base"
  for file; do
    mkdir -p "$source_repo/${file%/*}"
    printf '%s\n' "$pr" > "$source_repo/$file"
  done
  git -C "$source_repo" add .
  git -C "$source_repo" commit -qm "#$pr"
  head=$(git -C "$source_repo" rev-parse HEAD)
  merge=$(git -C "$source_repo" commit-tree "$head^{tree}" -p "$base" -p "$head" -m "merge #$pr")
  git -C "$source_repo" update-ref "refs/pull/$pr/head" "$head"
  git -C "$source_repo" update-ref "refs/pull/$pr/merge" "$merge"
}

filing 100 proofs/target.lean
filing 101 proofs/target.lean
filing 102 proofs/target.lean docs/other
filing 103 docs/another
filing 104 proofs/target.lean
git -C "$source_repo" update-ref refs/pull/104/head refs/pull/103/head
git -C "$source_repo" switch -q main
export SHARDS=64 BATCH_CENSUS="$scratch/census"
mkdir "$BATCH_CENSUS"

checkout() {
  git clone -q --depth 1 "file://$source_repo" "$1"
  mkdir "$1/tools"
  cp "$repo/tools/batch_routes.py" "$1/tools/"
}

export WS="$scratch/leader" BC="$scratch/leader-state"
checkout "$WS"
bash "$repo/tools/batch_check.sh" discover /dev/null /dev/null /dev/null "$BATCH_CENSUS/discovery.tsv"
(( $(wc -l < "$BATCH_CENSUS/discovery.tsv") == 4 ))
grep -q $'^102\t.*\t#102$' "$BATCH_CENSUS/discovery.tsv"
grep -q $'^103\t.*\t-$' "$BATCH_CENSUS/discovery.tsv"
[[ $(grep -c 'proofs/target.lean$' "$BATCH_CENSUS/discovery.tsv") == 2 ]]

export WS="$scratch/worker" BC="$scratch/worker-state"
checkout "$WS"
source <(sed '/^case "\$CMD" in/,$d' "$repo/tools/batch_check.sh")
touch "$BC/meta.tsv"
read_open_refs
owner=$(python3 -c 'import zlib; print(zlib.crc32(b"proofs/target.lean") % 64)')
other=$(( (owner + 1) % 64 ))
declare -a LANE_ITEM=()
SHARD=$other
load_worker_routes
describe
! grep -qE '^10[01] ' "$BC/new.txt"
grep -q '^104 ' "$BC/new.txt" # A stale advertised head falls back to local verification.
[[ -z $(pick 2) || $(pick 2) == 102\ * ]]

SHARD=$owner
load_worker_routes
describe
grep -q '^100 ' "$BC/new.txt"
grep -q '^101 ' "$BC/new.txt"
[[ $(pick 0) == 100\ * && $(pick 2) == 100\ * ]]
awk '$1 == 100 {print $1 "\t" $2 "\t1"}' "$BC/open.txt" > "$BC/done.tsv"
[[ $(pick 2) == 101\ * ]]
echo "shared discovery: exact routing, owner verification, staleness and filing order passed."

# A trusted census may recover an omitted head only for an outstanding recheck,
# while the fork and GitHub's merge still agree. No per-worker API calls.
h=$(git -C "$source_repo" rev-parse refs/pull/101/head)
m=$(git -C "$source_repo" rev-parse refs/pull/101/merge)
git -C "$source_repo" update-ref -d refs/pull/101/head
read_open_refs
! grep -q '^101 ' "$BC/open.txt" || exit 1
mkdir "$scratch/bin"
cat > "$scratch/bin/gh" <<'STUB'
#!/usr/bin/env bash
set -eu
echo query >> "$calls"
jq -e --arg m "$m" '.query | contains($m) and contains("files(first:2)")' >/dev/null
jq -n --arg h "$h" --arg m "$m" --arg live "$live" '
  {data:{repository:{nameWithOwner:"a/b",p101:{number:101,state:"OPEN",baseRefName:"main",isDraft:false,
    headRefName:"branch",headRefOid:$h,headRepository:{nameWithOwner:"solver/fork"},
    headRef:{name:"branch",repository:{nameWithOwner:"solver/fork"},target:{oid:$live}},
    files:{totalCount:1,nodes:[{path:"proofs/target.lean"}]}},m101:{oid:$m,parents:{totalCount:2,nodes:[{}, {oid:$h}]}}}}}'
STUB
chmod +x "$scratch/bin/gh"
export h m calls="$scratch/calls" PATH="$scratch/bin:$PATH"
missing() {
  live="$1" python3 -I "$repo/tools/batch_routes.py" missing-heads "$BC/refs.txt" "$BC/recheck.tsv" a/b > "$BATCH_CENSUS/missing-heads.tsv"
}
printf '100\t%s\t1\n' "$h" > "$BC/recheck.tsv"
missing "$h"
[[ ! -e $calls ]]
printf '101\t%s\t1\n101\t%s\t1\n' "$h" "$base" >> "$BC/recheck.tsv"
missing "$base"
[[ ! -s $BATCH_CENSUS/missing-heads.tsv ]]
missing "$h"
[[ $(wc -l < "$calls") == 2 ]]
SHARD=$other; load_worker_routes; read_open_refs
! grep -q '^101 ' "$BC/open.txt" || exit 1
SHARD=$owner; load_worker_routes; read_open_refs
grep -qx "101 $h $m" "$BC/open.txt"
: > "$BC/meta.tsv"
describe
[[ $(pick 2) == "101 $h $m" ]]
git -C "$source_repo" update-ref refs/pull/101/merge refs/pull/100/merge
read_open_refs
! grep -q '^101 ' "$BC/open.txt" || exit 1
git -C "$source_repo" update-ref refs/pull/101/merge "$m"
git -C "$source_repo" update-ref refs/pull/101/head "$base"
read_open_refs
grep -qx "101 $base $m" "$BC/open.txt"
missing "$h"
[[ ! -s $BATCH_CENSUS/missing-heads.tsv && $(wc -l < "$calls") == 2 ]]
