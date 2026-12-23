#!/usr/bin/env bash
# No network, push or shared locks. Only the post-push decision and real API
# response validator run, with the merger's Git and gh reads stubbed.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
root=$(mktemp -d)
trap 'rm -rf -- "$root"' EXIT
cd "$root"
export GITHUB_WORKSPACE=$PWD OMA_TOKEN_FILE=$PWD/token REPO=fixture/repo OMA_WRITER_SPACING=1
unset GH_HOST MERGER_LANDED_ANCESTOR
mkdir -p base/.github work_1
echo token > token
echo 'use 1 4102444800' > base/.github/merger-pr-reads
touch base/.github/merger-step-reads
ROOT=$PWD
source "$repo/tools/merger_step_read.sh"
grant() {
  local now=${EPOCHSECONDS:-$(date +%s)}
  step_read_budget "$now" 9900 10000 "$((now+3600))" 100
}
grant
cd work_1
git init -q base
git -C base remote add origin "https://github.com/$REPO.git"
mkdir base/tools
cp "$repo/tools/merger_step_read.sh" base/tools/
sed -n '/^shared_tip_via_api() {/,/^}/p; /^shared_push_landed() {/,/^}/p' "$repo/tools/git_merge.sh" > decide.sh
source ./decide.sh
MAIN=$(printf '%040x' 1)
TIP=$(printf '%040x' 2)
other=$(printf '%040x' 3)
jq -cn --arg oid "$TIP" '{data:{repository:{nameWithOwner:"fixture/repo",ref:{name:"main",prefix:"refs/heads/",target:{__typename:"Commit",oid:$oid}}}}}' > exact
cp exact reply
gh() {
  echo call >> calls
  [[ $1 == api && $2 == graphql && $GH_HOST == github.com && " $* " == *' owner=fixture '* &&
     " $* " == *' repo=repo '* ]] || return 1
  # A field can follow a nested selection. A name followed by a colon is an argument or alias.
  local arg field pattern query=''
  for arg; do [[ $arg != query=* ]] || query=${arg#query=}; done
  [[ $query =~ qualifiedName[[:space:]]*:[[:space:]]*'"refs/heads/main"' ]] || return 1
  for field in repository nameWithOwner ref name prefix target __typename oid; do
    pattern="[[:space:]{},]${field}([{}(]|[[:space:],]+[^[:space:],:])"
    [[ $query =~ $pattern ]] || return 1
  done
  cat reply
  return "${GH_RC:-0}"
}
export -f gh
sleep() { echo "$1" >> pauses; }
landed_in_main() { echo ancestor >> checks; return "${ancestor_status:-1}"; }
shared_group_main() {
  echo read >> probes
  local index
  index=$(wc -l < probes)
  case ${answers[index-1]} in
    absent) return 1 ;;
    *) echo "${answers[index-1]}" ;;
  esac
}
check() { # status, Git reads, API reads, final Git evidence, optional ancestor probe
  local status=0 last_observed_main=stale
  : > calls; : > probes; : > pauses; : > checks
  shared_push_landed 2> diagnostic || status=$?
  [[ $status == "$1" && $last_observed_main == "$4" ]]
  (( $(wc -l < probes) == $2 && $(wc -l < calls) == $3 ))
  [[ $(<checks) == "${5:-}" ]]
  if (( $2 == 3 || $3 > 0 )); then [[ $(<pauses) == $'4\n8' ]]; fi
}
answers=(absent absent absent)
check 0 2 1 ''
grep -q 'exact main tip' diagnostic
for bad in '.errors=[{}]' '.data.repository.nameWithOwner="wrong/repo"' '.data.repository.ref.prefix="refs/tags/"' \
   '.data.repository.ref.name="main-old"' '.data.repository.ref.target.__typename="Tree"' \
   '.data.repository.ref.target.oid="missing"' '.data.repository.ref=null'; do
  jq "$bad" exact > reply
  check 1 3 1 ''
done
cat exact exact > reply; check 1 3 1 ''
echo '{' > reply; check 1 3 1 ''
jq --arg main "$MAIN" '.data.repository.ref.target.oid=$main' exact > reply
check 1 3 1 ''  # API MAIN cannot release the group for another attempt.
jq --arg other "$other" '.data.repository.ref.target.oid=$other' exact > reply
check 1 3 1 ''
answers=(absent absent "$TIP"); check 0 3 1 "$TIP"
answers=(absent absent "$MAIN"); check 1 3 1 "$MAIN"
cp exact reply
answers=("$TIP"); check 0 1 0 "$TIP"
answers=(absent "$TIP"); check 0 2 0 "$TIP"
answers=("$MAIN" absent absent); check 1 3 0 ''
# Only a different Git tip can trigger an ancestor probe. A clear answer stops polling.
answers=(absent "$other" "$TIP")
ancestor_status=0 check 0 2 0 "$other" ancestor
ancestor_status=1 check 1 2 0 "$other" ancestor
ancestor_status=2 check 0 3 0 "$TIP" ancestor
MERGER_LANDED_ANCESTOR=0 check 0 3 0 "$TIP"
answers=(absent absent absent)
export GH_RC=1; check 1 3 1 ''; unset GH_RC
touch "$ROOT/budget_low"; check 1 3 0 ''; rm "$ROOT/budget_low"
echo 'shadow 1 4102444800' > "$ROOT/base/.github/merger-pr-reads"; check 1 3 0 ''
echo 'use 1 4102444800' > "$ROOT/base/.github/merger-pr-reads"
grant
git -C base remote set-url origin https://github.com/wrong/repo; check 1 3 0 ''
git -C base remote set-url origin "https://github.com/$REPO.git"
GH_HOST=example.org check 1 3 0 ''
OMA_WRITER_SPACING=0 check 1 3 0 ''
rm "$ROOT/step-read-until"; check 1 3 0 ''
echo 'ok: exact post-push confirmation, budget, spacing, ambiguity, final Git probe'
