#!/usr/bin/env bash
# A physics problem's file (OMA_CATALOGUE_PIN names its content/physics/problems file) under the paced writer
# (OMA_WRITER_SPACING=1): it waits for the turn and lands in the group's one push, only on a main whose catalogue files
# are those its lint read (tools/git_merge.sh pin_requests). Until 24 Dec it went alone at once, met the writer
# cooldown (180 s after each push) or one refused read of its head, and its whole review was done again: 14 pull
# requests, none landed. Run: bash tests/test_git_merge_physics_pin.sh
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d)
Q=/tmp/oma-merge-spool
cleanup() { rm -rf "$fixture" "$Q"; }
trap cleanup EXIT
real_git=$(command -v git)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GITHUB_WORKSPACE OMA_WRITER_SPACING OMA_MERGE_ALONE LAND_AUDIT_REMOTE OMA_CATALOGUE_PIN || :
fails=0; fail() { echo "FAIL: $*" >&2; fails=$((fails + 1)); }
contract=content/physics/problems/p11.json

# With $fixture/race: the first push to main finds that the contract has just changed there.
mkdir -p "$fixture/bin"
cat > "$fixture/bin/git" <<EOF
#!/usr/bin/env bash
for a in "\$@"; do
  if [[ \$a == push ]] && rm "$fixture/race" 2>/dev/null; then
    "$real_git" -C "$fixture/other" push -q "file://$fixture/origin.git" HEAD:refs/heads/main; break
  fi
done
exec "$real_git" "\$@"
EOF
chmod +x "$fixture/bin/git"

setup() {
  rm -rf "$fixture"/origin.git "$fixture"/seed "$fixture"/other "$fixture"/work_* "$fixture"/ws "$fixture"/race "$fixture"/clock* "$Q"
  git init -q --bare -b main "$fixture/origin.git"
  git init -q -b main "$fixture/seed"
  mkdir -p "$fixture/seed/tools" "$fixture/seed/.github" "$fixture/seed/statements" "$fixture/seed/content/physics/problems"
  cp "$here/tools/merger_spacing.sh" "$here/tools/verify_writer_head.py" "$fixture/seed/tools/"
  printf '180\n' > "$fixture/seed/.github/merger-push-gap"
  mkdir -p "$fixture/seed/proofs"; echo base > "$fixture/seed/proofs/base.lean"
  echo '{"verify":"lean"}' > "$fixture/seed/$contract"
  git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm base
  git -C "$fixture/seed" push -q "file://$fixture/origin.git" main
  local pr
  for pr in 11 12; do
    git -C "$fixture/seed" checkout -q -b "pr$pr" main
    mkdir -p "$fixture/seed/statements"
    echo "theorem t$pr : True" > "$fixture/seed/statements/p$pr.lean"
    git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm "p$pr"
    git -C "$fixture/seed" push -q "file://$fixture/origin.git" "HEAD:refs/pull/$pr/head"
    git -C "$fixture/seed" checkout -q main
  done
  git clone -q "file://$fixture/origin.git" "$fixture/other"
  echo '{"verify":"certified"}' > "$fixture/other/$contract"
  git -C "$fixture/other" commit -qam "contract changed"
  for pr in 1 2; do mkdir -p "$fixture/work_$pr"; git clone -q "file://$fixture/origin.git" "$fixture/work_$pr/base"; done
  mkdir -p "$fixture/ws"; git clone -q "file://$fixture/origin.git" "$fixture/ws/base"; : > "$fixture/ws/merger_out.txt"
  PIN="content/proposals/p11.json=- $contract=$(git -C "$fixture/seed" rev-parse "main:$contract")"
  echo "$(( $(date +%s) - 180 + ${1:-6} ))" > "$fixture/clock"   # the last push: the next turn opens in $1 s
}
merge() {  # slot pr [env...]
  local slot=$1 pr=$2 rc=0; shift 2
  ( cd "$fixture/work_$slot" && env PATH="$fixture/bin:$PATH" GITHUB_WORKSPACE="$fixture/ws" OMA_WRITER_SPACING=1 \
      OMA_WRITER_CLOCK="$fixture/clock" OMA_VERDICT_T0="$(date +%s)" REPO=o/r PR="$pr" \
      HEAD_SHA="$(git -C "$fixture/seed" rev-parse "pr$pr")" FPATH="statements/p$pr.lean" MODE=new TITLE="p$pr" "$@" \
      timeout -k 5 90 bash "$here/tools/git_merge.sh" > out 2> gm.log ) || rc=$?
  echo "$rc" > "$fixture/rc$pr"
}
# Both requests are in the spool before one of them leads.
pair() {
  local n
  exec 8> /tmp/oma-git-merge-main.lock; flock 8
  merge 1 11 "OMA_CATALOGUE_PIN=$PIN" 8>&- & merge 2 12 8>&- &
  for n in {1..60}; do
    names=$(grep -lE $'^1[12]\t' "$Q"/req/[0-9]* "$Q"/req/.[0-9]* 2>/dev/null) || :
    [[ $(grep -c . <<< "$names") != 2 ]] || break
    sleep 0.1
  done
  flock -u 8; wait
}
log() { git --git-dir="$fixture/origin.git" log --format=%H main -- "$1" | grep -c . || :; }
said() { cat "$fixture"/work_*/gm.log; }

# 1. It waits for the turn and lands with the other request, in one push, once.
setup
pair
[[ $(cat "$fixture/rc11") == 0 && $(cat "$fixture/rc12") == 0 ]] || fail "1: exit $(cat "$fixture/rc11")/$(cat "$fixture/rc12"): $(said)"
[[ $(log statements/p11.lean) == 1 && $(log statements/p12.lean) == 1 ]] || fail "1: not landed once each"
[[ $(said | grep -c '^group commit: 2 merges in one push') == 1 ]] || fail "1: not one push for both"
# (the name: a leader of an older version, which does not make the check, takes no request with it)
grep -qE '/\.[0-9]+\.11\.[0-9]+\.pin$' <<< "$names" || fail "1: request name: $names"
[[ -z $(ls -A "$Q/req") ]] || fail "1: left in the spool: $(ls -A "$Q/req")"

# 2. The contract changed on main since the lint: sent back for a review (exit 3), the rest of the group lands.
setup
git -C "$fixture/other" push -q origin HEAD:main
pair
[[ $(cat "$fixture/rc11") == 3 && $(log statements/p11.lean) == 0 ]] || fail "2: landed on another contract: exit $(cat "$fixture/rc11")"
grep -q "catalogue file changed on main since the lint" "$fixture/work_1/gm.log" || fail "2: not said: $(said)"
[[ $(cat "$fixture/rc12") == 0 && $(log statements/p12.lean) == 1 ]] || fail "2: the rest did not land: $(said)"

# 3. The contract changes between the check and the push: the push is refused, the check is made again on the new main.
setup; : > "$fixture/race"
pair
[[ ! -e $fixture/race ]] || fail "3: the race was not staged"
[[ $(cat "$fixture/rc11") == 3 && $(log statements/p11.lean) == 0 ]] || fail "3: landed on another contract: exit $(cat "$fixture/rc11")"
[[ $(cat "$fixture/rc12") == 0 && $(log statements/p12.lean) == 1 ]] || fail "3: the rest did not land: $(said)"

# 4. As before: a pin that could not be read never lands, and with a writer hand-off or receipts it goes alone.
setup 0
merge 1 11 OMA_CATALOGUE_PIN=unknown
[[ $(cat "$fixture/rc11") == 3 && $(log statements/p11.lean) == 0 ]] || fail "4: an unread pin landed"
for control in merger-writer-handoff merger-writer-receipts; do
  setup 100; : > "$fixture/ws/base/.github/$control"
  merge 1 11 "OMA_CATALOGUE_PIN=$PIN"
  [[ $(cat "$fixture/rc11") == 3 ]] && grep -q 'writer cooldown' "$fixture/work_1/gm.log" || fail "4: $control: not alone: $(said)"
done

# 5. pin_requests alone: a request whose worker is gone (no pin any more) leaves the chain; others are not asked.
setup; mkdir -p "$Q/req" "$Q/res"
eval "$(sed -n '/^catalogue_pin_ok() {/,/^}/p; /^pin_requests() {/,/^}/p' "$here/tools/git_merge.sh")"
( cd "$fixture"; G="git -C seed"; MAIN=$(git -C seed rev-parse main); push_context=(); push_env=()
  printf '.1.11.1.pin\tOK\tx\n1.12.1\tOK\tx\n' > gm_results
  echo "$PIN" > "$Q/req/.pin..1.11.1.pin"; ! pin_requests || exit 1
  rm "$Q/req/.pin..1.11.1.pin"; pin_requests 2>/dev/null && [[ $(ls -A "$Q/res") == .1.11.1.pin ]] ) || fail "5: pin_requests"

if (( fails )); then echo "test_git_merge_physics_pin: $fails FAILED"; exit 1; fi
echo "test_git_merge_physics_pin: ok"
