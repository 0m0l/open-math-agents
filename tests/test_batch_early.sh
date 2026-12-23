#!/usr/bin/env bash
# Provisional work uses exact live diffs and has no way to publish a verdict.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export WS="$T/main" BC="$T/batch" OMA_FC="$T/fc" BATCH_EARLY_RESULTS="$T/results" SHARD=0 SHARDS=1
seed="$T/seed"; mkdir -p "$seed/"{census,shard}
git init -qb main "$WS"
git init -q "$OMA_FC"
git -C "$OMA_FC" -c user.name=Fixture -c user.email=test@localhost commit --allow-empty -qm pin
g() { git -C "$WS" -c user.name=Fixture -c user.email=test@localhost "$@"; }
mkdir -p "$WS/"{tools,data}
cp "$repo/tools/batch_routes.py" "$WS/tools/"
cat > "$WS/data/catalog.json" <<'JSON'
{"problems":[{"id":"shared","module":"FormalConjectures.Test"},{"id":"answered","module":"Mathlib"},
             {"id":"invalid","module":"Mathlib"},{"id":"recovery","module":"Mathlib"}]}
JSON
g add .; g commit -qm main; base=$(g rev-parse HEAD)
g remote add origin "file://$WS"

filing() {
  local pr="$1" file head merge
  shift
  g switch -q --detach "$base"
  for file; do
    mkdir -p "$WS/${file%/*}"
    printf '%s\n' "$pr" > "$WS/$file"
  done
  g add .; g commit -qm "#$pr"
  head=$(g rev-parse HEAD)
  merge=$(g commit-tree "$head^{tree}" -p "$base" -p "$head" -m "merge #$pr")
  g update-ref "refs/pull/$pr/head" "$head"
  g update-ref "refs/pull/$pr/merge" "$merge"
}
filing 10 proofs/shared.lean
filing 11 proofs/shared.lean
filing 12 proofs/answered.lean
filing 13 proofs/invalid.lean docs/other
filing 14 proofs/recovery.lean
g switch -q main
head() { g rev-parse "refs/pull/$1/head"; }
merge() { g rev-parse "refs/pull/$1/merge"; }
# Route from an older merge is a hint, as are newer-filing and invalid-diff routes.
printf '%s\t%s\t%s\n' "$base" "$(head 11)" proofs/shared.lean "$base" "$(head 12)" proofs/answered.lean \
  "$base" "$(head 13)" proofs/invalid.lean "$base" "$(head 14)" proofs/recovery.lean > "$seed/shard/routes.tsv"
printf '12\t%s\t1\n' "$(head 12)" > "$seed/shard/done.tsv"
printf '14\t%s\t1\n' "$(head 14)" > "$seed/census/recheck.tsv"
source <(sed '/^case "\$CMD" in/,$d' "$repo/tools/batch_check.sh")
prepare() {
  mkdir -p "$1"
  printf '%s\n' proofs/shared.lean > "$1/file"
  printf '%s\n' '{"ok":true,"type":"proof","imports":"FormalConjectures.Test"}' > "$1/lint.json"
  return 1
}
sandbox() {
  printf '%s\n' '{"ok":true,"verdict":"accepted","file":"proofs/shared.lean","reason":"kernel accepted"}' > "$1/verdict.json"
  echo 'wall=1.00 cpu=0.90 maxrss_mb=12 lint=0.10 lintread=0.00 total=0.80' > "$1/times"
}
# A previous census can save speculative work, but only for the exact revision.
printf '11\t%s\t%s\n' "$(head 11)" "$(date +%s)" > "$seed/census/batch-defer.tsv"
early_check "$seed" "$BATCH_EARLY_RESULTS" > "$T/batch.log"
[[ ! -e "$BATCH_EARLY_RESULTS/11.json" ]]
# Deferring the first known filing must not send a later filing of the same proof to Lean.
cp "$seed/shard/routes.tsv" "$T/initial-routes.tsv"
printf '%s\t%s\t%s\n' "$base" "$(head 10)" proofs/shared.lean >> "$seed/shard/routes.tsv"
printf '10\t%s\t%s\n' "$(head 10)" "$(date +%s)" > "$seed/census/batch-defer.tsv"
early_check "$seed" "$BATCH_EARLY_RESULTS" > "$T/first-deferred.log"
[[ ! -e "$BATCH_EARLY_RESULTS/10.json" && ! -e "$BATCH_EARLY_RESULTS/11.json" ]]
mv "$T/initial-routes.tsv" "$seed/shard/routes.tsv"
rm "$seed/census/batch-defer.tsv"
early_check "$seed" "$BATCH_EARLY_RESULTS" > "$T/early.log"; cat "$T/early.log"
[[ $(ls "$BATCH_EARLY_RESULTS") == 11.json && ! -s "$BC/verdicts.jsonl" && ! -s "$BC/done.tsv" ]]
# each check it compiles logs its times line (tools/batch_check.sh check_times) after its start
[[ $(grep -E ' early shard 0: (starting #|#[0-9]+ [0-9a-f]{10} check times: )' "$T/early.log" | sed -E 's/^[0-9:]+ //') == \
   "early shard 0: starting #11 $(head 11 | cut -c1-10)
early shard 0: #11 $(head 11 | cut -c1-10) check times: wall=1.00 cpu=0.90 maxrss_mb=12 lint=0.10 lintread=0.00 total=0.80" ]]

# The ordinary shard uses its own complete discovery and selects the older PR.
declare -a LANE_ITEM=()
describe
[[ $(pick 2) == 10\ * ]]
printf '10\t%s\t1\n' "$(head 10)" > "$BC/done.tsv"
[[ $(pick 2) == 11\ * ]]
printf '11\t%s\n' "$(head 11)" > "$BC/reviewed.tsv"
[[ $(pick 2) != 11\ * ]]
rm "$BC/reviewed.tsv"

W="$T/current"; prepare "$W" 11 "$(merge 11)" || [[ $? == 1 ]]
! reuse_early_check "$W" 15 "$(head 11)" "$(merge 11)" 0
! reuse_early_check "$W" 11 "$(head 10)" "$(merge 11)" 0
! reuse_early_check "$W" 11 "$(head 11)" "$(merge 10)" 0
gap_head_eligible() { return 1; }
! reuse_early_check "$W" 11 "$(head 11)" "$(merge 11)" 1
[[ ! -e "$W/verdict.json" ]]
reuse_early_check "$W" 11 "$(head 11)" "$(merge 11)" 0
jq -e '.verdict == "accepted"' "$W/verdict.json" >/dev/null
echo change >> "$WS/data/catalog.json"; g add data; g commit -qm 'change inputs'
! reuse_early_check "$W" 11 "$(head 11)" "$(merge 11)" 0
echo 'early shard: accepted matches only, ordinary filing order and exclusive publication'
