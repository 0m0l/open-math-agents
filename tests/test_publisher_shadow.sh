#!/usr/bin/env bash
# PB1 shadow offers (.github/merger-publisher "shadow <expiry>"): every slot, here slot 40, offers its accepted decision
# with `writer_admission.py offer ... --shadow` and logs one line with its latency. The ordinary merge and credit are
# unchanged whatever the offer does, and without a valid control file nothing is offered. No database: the CLI is a stub.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
export ROOT="$fixture" GITHUB_WORKSPACE="$fixture" REPO=fixture/repository
export MERGER_V2=1 MERGER_V3=1 OMA_ORDER_MODE=use
cd "$fixture"
slot=40
B=base_$slot
mkdir -p "$B"/{tools,data,statements,reductions,content/proposals} base/.github done spool remerge batch/b19-check
cp "$repo"/tools/{verdict_one.sh,gh_get.sh,merger_turn.py,merger_spacing.sh,lint.py} "$B"/tools/
: > "$B"/tools/merge_by_git
cat > "$B"/tools/git_merge.sh <<'SCRIPT'
printf '%s %s %s %s\n' "$PR" "$HEAD_SHA" "$FPATH" "$MODE" >> "$ROOT/merged.txt"
printf '%s\n' "${OMA_API_BLOB:-none}" > "$ROOT/api-blob.txt"
printf '%040d\n' 1
SCRIPT
cat > "$B"/tools/credit.sh <<'SCRIPT'
printf '%s\n' "$1" >> "$ROOT/credited.txt"
SCRIPT
# The stub (committed with the trusted tools, as on a runner) records its arguments and the lint base a real offer
# reads, then answers as $ROOT/stub says: ok, fail, "sleep <s>", or real (the repository's CLI, for the database part).
cat > "$B"/tools/writer_admission.py <<'SCRIPT'
import os, runpy, sys, time
root = os.environ['ROOT']
how = open(f'{root}/stub').read().split()
if how[0] == 'real':
    sys.path.insert(0, os.environ['OMA_REAL_TOOLS'])
    runpy.run_path(os.environ['OMA_REAL_TOOLS'] + '/writer_admission.py', run_name='__main__')
    sys.exit(0)
with open(f'{root}/offers.txt', 'a') as log:
    print(' '.join(sys.argv[1:]), file=log)
    print('lint-base', open('writer-lint-base').read().strip(), file=log)
if how[0] == 'sleep':
    time.sleep(int(how[1]))
if how[0] == 'fail':
    sys.exit(1)
print('shadow')
SCRIPT
printf '{"problems":[{"id":"exact","kind":"known","module":"Example","decl":"Example.target"}]}\n' > "$B"/data/catalog.json
touch "$B"/{statements,reductions,content/proposals}/.keep
git init -q -b main "$B"
git -C "$B" config user.name 'Publisher shadow fixture'
git -C "$B" config user.email 'fixture@example.invalid'
git -C "$B" add .
git -C "$B" commit -qm 'fixture main'
main=$(git -C "$B" rev-parse HEAD)
git -C "$B" switch -qc submission
mkdir "$B"/proofs
printf 'import Example\n\ntheorem OMA.solution : type_of%% @Example.target := by\n  exact?\n' > "$B"/proofs/exact.lean
git -C "$B" add proofs/exact.lean
git -C "$B" commit -qm 'fixture submission'
head=$(git -C "$B" rev-parse HEAD)
tree=$(git -C "$B" rev-parse 'HEAD^{tree}')
merge=$(git -C "$B" commit-tree "$tree" -p "$main" -p "$head" -m 'fixture merge ref')
git init -q --bare remote.git
git -C "$B" remote add origin "file://$fixture/remote.git"
git -C "$B" push -q origin "$main:refs/heads/main" "$merge:refs/pull/19/merge"
git -C "$B" switch -q main
printf '19\n' > batch/b19-check/pr.txt
printf '{"verdict":"accepted"}\n' > batch/b19-check/verdict.json
printf '{"number":19,"draft":false,"state":"open","created_at":"2026-12-13T10:00:00Z","base":{"ref":"main"},"head":{"sha":"%s"},"title":"Fixture submission","labels":[]}\n' "$head" > pr.json
# Nothing here may reach a database.
mkdir bin
printf '#!/bin/sh\ntouch "$ROOT/used-database"\nexit 1\n' > bin/psql
chmod +x bin/psql
export PATH="$fixture/bin:$PATH"
gh() {
  [[ $# == 2 && $1 == api && $2 == repos/fixture/repository/pulls/19 ]] || return 1
  cat "$ROOT/pr.json"
}
export -f gh
sed -n '/^tracked_credit_intent() {/,/^refresh   #/{ /^refresh   #/d; p; }' "$repo/tools/merger_loop.sh" > worker.sh
source worker.sh
source "$repo/tools/merger_order.sh"
ORDER_DIR=""; ORDER_SEQ=0; ORDER_ROWS="$ROOT/review-rows"
row=$(printf 'b19-check\t%s\t3\turl\ttime\tsuccess\tbatch #19\tbatch' "$head")
future=$(( $(date -u +%s) + 3600 ))

review() {
  rm -f "done/pr.19.$head" merged.txt credited.txt offers.txt
  : > vlog.txt
  reserve_merger_turn "$row" b19-check.3
  (set +e; ordered_verdict b19-check "$head" 3 url 0 "$slot" success 'batch #19' batch) & worker=$!
  exec {ORDER_FD}>&-
  wait "$worker"
  # Today's path, whatever the shadow offer did.
  [[ -f done/pr.19.$head && ! -e "$ORDER_ROWS/b19-check.3" && ! -e used-database ]]
  [[ $(cat merged.txt) == "19 $head proofs/exact.lean new" && $(cat credited.txt) == 19 ]]
  # The merge step gets the checked file's blob id, for a head left to its group's leader (tools/thin_heads.sh).
  [[ $(cat api-blob.txt) == "$(git -C "$B" rev-parse "$head:proofs/exact.lean")" ]]
}
no_offer() {
  [[ ! -e offers.txt && ! -e "work_$slot/writer-lint-base" ]] && ! grep -q 'shadow offer' vlog.txt
}

# Off: no control file, then malformed, expired, or another mode.
echo ok > stub
review; no_offer
for control in "shadow" "shadow 1700000000" "shadow $future extra" "use $future" "off $future" "shadow pr-1"; do
  printf '%s\n' "$control" > base/.github/merger-publisher
  review; no_offer
done
echo 'Absent, malformed, expired or non-shadow controls: no offer, no lint base, same merge and credit.'

# Shadow on: one offer from slot 40 (no slot limit), its arguments, the PR filing time and a latency line.
printf 'shadow %s\n' "$future" > base/.github/merger-publisher
review
[[ $(grep -c . offers.txt) == 2 ]]
read -r -a args < offers.txt
[[ ${args[0]} == offer && ${args[2]} == "$ROOT/review-rows/b19-check.3" && ${args[3]} == 19 &&
   ${args[4]} == "$head" && ${args[5]} == proofs/exact.lean && ${args[6]} == new &&
   ${args[8]} == --shadow && ${args[9]} == --filing-at=2026-12-13T10:00:00Z && ${#args[@]} == 10 ]]
grep -qx "lint-base $main" offers.txt
[[ $(grep -c 'shadow offer' vlog.txt) == 1 ]]
grep -Eq "^[0-9:]{8} #19 ${head:0:12} shadow offer: shadow [0-9]+ms$" vlog.txt
echo 'Shadow: slot 40 offered once with --shadow and its filing time, and logged the latency.'

# A failing store only logs.
echo fail > stub
review
grep -Eq 'shadow offer: error 1 [0-9]+ms$' vlog.txt
[[ ! -e publisher-shadow.down ]]
# A store slower than the bound is cut off, logged, and skipped for the next minute.
echo 'sleep 5' > stub
start=$(date +%s)
OMA_PUBLISHER_SHADOW_TIMEOUT=1 review
(( $(date +%s) - start < 5 ))
grep -Eq 'shadow offer: error 124 [0-9]+ms$' vlog.txt
[[ -e publisher-shadow.down ]]
review
grep -q 'shadow offer: skipped (store slow or down in the last minute)' vlog.txt
[[ ! -e offers.txt ]]
rm publisher-shadow.down
# Round 3: a store that answers, but slowly (2 s, inside the bound), trips the breaker too: the next minute is skipped.
echo 'sleep 2' > stub
review
grep -Eq 'shadow offer: shadow [0-9]+ms$' vlog.txt
[[ -e publisher-shadow.down ]]
review
grep -q 'shadow offer: skipped (store slow or down in the last minute)' vlog.txt
rm publisher-shadow.down
echo 'Failed and slow shadow offers left the ordinary merge and credit unchanged.'

# With an isolated Postgres fixture carrying migration 035: the real CLI stores one 'shadow' row, never pending.
if [[ ${OMA_TEST_HANDOFF_DB:-0} == 1 ]]; then
  echo real > stub
  export OMA_REAL_TOOLS="$repo/tools"
  export PATH=${PATH#"$fixture/bin:"}
  review
  grep -Eq 'shadow offer: shadow [0-9]+ms$' vlog.txt
  [[ $(psql -XAtq -c "select disposition || ' ' || to_char(filing_at at time zone 'UTC', 'HH24:MI') from merger_handoff.review where lane = 'pr' and ref_key = '19' and head = '$head'") == 'shadow 10:00' ]]
  [[ $(psql -XAtq -c 'select count(*) from merger_handoff.waiting()') == 0 ]]
  review   # The same decision again updates the one shadow row.
  [[ $(psql -XAtq -c "select count(*) from merger_handoff.review where disposition = 'shadow'") == 1 ]]
  echo 'The real CLI stored one shadow row with the PR filing time; nothing became pending.'
fi
