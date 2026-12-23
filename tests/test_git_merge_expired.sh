#!/usr/bin/env bash
# A request can vanish after selection while its neighbours remain live.
set -euo pipefail
script="$(cd "$(dirname "$0")/.." && pwd)/tools/git_merge.sh"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
sed -n '/^read_build_request() {/,/^}/p; /^main_blob() {/,/^}/p; /^may_replace() {/,/^}/p; /^build_group() {/,/^}/p; /^fetch_group() {/,/^}/p' "$script" > functions.sh
source functions.sh
Q="$PWD/spool"
mkdir -p "$Q/req"
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME=test GIT_AUTHOR_EMAIL=test@example.org
export GIT_COMMITTER_NAME=test GIT_COMMITTER_EMAIL=test@example.org
git init -q base
G="git -C base"
ID=()
IDX="$PWD/index"
main=$($G mktree </dev/null | xargs git -C base commit-tree -m base)
request() {
  printf '%s\t%s\tproofs/%s.lean\tnew\t%s\tbXNn\t-\n' "$1" "$2" "$1" "${3:-$$}"
}
for n in 1 2; do
  mkdir -p base/proofs
  echo "proof $n" > "base/proofs/$n.lean"
  $G read-tree "$main"
  $G add "proofs/$n.lean"
  h=$($G commit-tree "$($G write-tree)" -p "$main" -m "head $n")
  request "$n" "$h" > "$Q/req/live$n"
done
cp "$Q/req/live1" "$Q/req/duplicate"
cp "$Q/req/live1" "$Q/req/vanished"
printf '%s' "$(request 3 "$h")" > "$Q/req/partial"
request 4 "$h" 999999999 > "$Q/req/dead"
printf '5\t%s\n' "$h" > "$Q/req/short"
request 6 invalid > "$Q/req/badhead"
request 7 "$h" | sed 's/new/invalid/' > "$Q/req/badmode"
request 8 "$h" | cut -f1-6 > "$Q/req/nosource"
REQS=(absent live1 vanished partial dead short duplicate badhead badmode nosource live2)
rm "$Q/req/vanished"
TIP=$main
build_group
awk -F '\t' '{print $1, $2}' gm_results > actual
diff -u - actual <<'EXPECTED'
absent DEFER
live1 OK
vanished DEFER
partial DEFER
dead DEFER
short DEFER
duplicate DEFER
badhead DEFER
badmode DEFER
nosource DEFER
live2 OK
EXPECTED
[[ $($G rev-list --first-parent --count "$main..$TIP") == 2 ]]
[[ $($G rev-parse "$TIP^2") == "$(cut -f2 "$Q/req/live2")" ]]
[[ $($G rev-parse "$TIP^1^2") == "$(cut -f2 "$Q/req/live1")" ]]
[[ $($G ls-tree -r --name-only "$TIP") == $'proofs/1.lean\nproofs/2.lean' ]]
# Legitimate new-file duplicates still follow the existing rule.
REQS=(live1)
build_group
grep -Fxq $'live1\tRULE\talready on main' gm_results
# No stale SHA is probed on the fetch path. Keep Git offline.
REQS=(absent live1 vanished partial dead short badhead badmode nosource live2)
G=probe
transfer_note=""
group_builder_enabled() { return 1; }
gm_count() { :; }
probe() {
  if [[ $1 == --no-lazy-fetch ]]; then return 0; fi
  [[ $1 == cat-file && $2 == -e ]] || exit 1
  echo "$3" >> probes
}
fetch_group "$main"
[[ $MAIN == "$main" && $(wc -l < probes) -eq 2 ]]
echo "Vanished, truncated and expired requests deferred. Two live submissions kept."
