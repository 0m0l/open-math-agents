#!/usr/bin/env bash
# The land audit's stop at the final push (Phase C C1a, round 2): tools/git_merge.sh never pushes a checking server's
# accept (LAND_AUDIT_REMOTE: its message names it) on a main that has .github/land-audit-stop. Alone (merge_alone) or in
# a group (the leader, land_hold_requests), it exits 4 (tools/verdict_one.sh land_audit_hold keeps the review), and the
# rest of the group lands. Any other merge, and every merge without the stop, is as before.
# Run: bash tests/test_git_merge_land_hold.sh
set -euo pipefail
# (git log | grep reads to the end, no -q: with pipefail, a grep that stops at its match can end git log on SIGPIPE)
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d)
Q=/tmp/oma-merge-spool
cleanup() { rm -rf "$fixture" "$Q"; }
trap cleanup EXIT
rm -rf "$Q"
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GITHUB_WORKSPACE OMA_WRITER_SPACING OMA_MERGE_ALONE LAND_AUDIT_REMOTE || :
sleep() { :; }; export -f sleep
ENV=$(printf 'e%.0s' {1..40})

setup() {  # $1 1: the stop on main
  rm -rf "$fixture"/origin.git "$fixture"/seed "$fixture"/work_* "$Q"
  git init -q --bare -b main "$fixture/origin.git"
  git init -q -b main "$fixture/seed"
  mkdir -p "$fixture/seed/tools" "$fixture/seed/.github" "$fixture/seed/proofs"
  cp "$here/tools/merger_spacing.sh" "$fixture/seed/tools/"
  printf '0\n' > "$fixture/seed/.github/merger-push-gap"
  echo base > "$fixture/seed/proofs/base.lean"
  [[ $1 == 0 ]] || echo "stop 1 x y site" > "$fixture/seed/.github/land-audit-stop"
  git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm base
  git -C "$fixture/seed" push -q "file://$fixture/origin.git" main
  local pr
  for pr in 11 12; do
    git -C "$fixture/seed" checkout -q -b "pr$pr" main
    echo "theorem t$pr : True := trivial" > "$fixture/seed/proofs/p$pr.lean"
    git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm "p$pr"
    git -C "$fixture/seed" push -q "file://$fixture/origin.git" "HEAD:refs/pull/$pr/head"
    git -C "$fixture/seed" checkout -q main
  done
  for slot in 1 2; do mkdir -p "$fixture/work_$slot"; git clone -q "file://$fixture/origin.git" "$fixture/work_$slot/base"; done
  MAIN0=$(git --git-dir="$fixture/origin.git" rev-parse main)
}
merge() {  # slot pr [env...]: prints the exit status
  local slot=$1 pr=$2 head rc=0; shift 2
  head=$(git -C "$fixture/seed" rev-parse "pr$pr")
  ( cd "$fixture/work_$slot" && env REPO=o/r PR=$pr HEAD_SHA=$head FPATH=proofs/p$pr.lean \
      MODE=new TITLE="p$pr" "$@" timeout -k 5 60 bash "$here/tools/git_merge.sh" > /dev/null 2> "$fixture/work_$slot/gm.log" ) || rc=$?
  echo "$rc"
}
main_has() { git --git-dir="$fixture/origin.git" cat-file -e "main:$1" 2>/dev/null; }
fails=0; fail() { echo "FAIL: $*" >&2; fails=$((fails + 1)); }

# 1. Alone, the stop on main: the checking server's accept is held (exit 4), nothing pushed; a stock accept lands
setup 1
rc=$(merge 1 11 OMA_MERGE_ALONE=1 LAND_AUDIT_REMOTE=$ENV)
[[ $rc == 4 ]] || fail "1: exit $rc (want 4): $(tail -2 "$fixture/work_1/gm.log")"
[[ $(git --git-dir="$fixture/origin.git" rev-parse main) == "$MAIN0" ]] || fail "1: pushed under the stop"
grep -q "held: the land audit stop is on main" "$fixture/work_1/gm.log" || fail "1: not said"
rc=$(merge 2 12 OMA_MERGE_ALONE=1)
[[ $rc == 0 ]] && main_has proofs/p12.lean || fail "1: a stock accept did not land under the stop: exit $rc"

# 2. Alone, no stop: lands, its message names it
setup 0
rc=$(merge 1 11 OMA_MERGE_ALONE=1 LAND_AUDIT_REMOTE=$ENV)
[[ $rc == 0 ]] && main_has proofs/p11.lean || fail "2: exit $rc: $(tail -2 "$fixture/work_1/gm.log")"
git --git-dir="$fixture/origin.git" log -1 --format=%B main | grep -x "Land-audit: leanfast proofs/p11.lean $ENV" > /dev/null || fail "2: no Land-audit line"

# Hold the writer lock until both requests are visible. Always release it and reap
# both workers, even if a request never arrives.
run_pair() {
  local a b ready=0
  flock 8
  merge 1 11 LAND_AUDIT_REMOTE=$ENV OMA_GM_TICKS=ticks 8>&- > "$fixture/rc11" & a=$!
  merge 2 12 OMA_GM_TICKS=ticks 8>&- > "$fixture/rc12" & b=$!
  for _ in {1..100}; do
    if grep -q $'^11\t' "$Q"/req/* 2>/dev/null && grep -q $'^12\t' "$Q"/req/* 2>/dev/null; then
      ready=1; break
    fi
    command sleep 0.1
  done
  flock -u 8
  wait "$a" || fail "worker 11 failed"
  wait "$b" || fail "worker 12 failed"
  (( ready )) || fail "both requests did not queue before unlock"
}

# 3. A group, the stop on main: the server's accept held by the leader (exit 4), the rest of the group lands
setup 1
exec 8> /tmp/oma-git-merge-main.lock
run_pair
grep -qx '#gmleadreqs 2' "$fixture"/work_*/ticks || fail "3: leader did not take both requests"
grep -q "group: #11 held, the land audit stop is on main" "$fixture"/work_*/gm.log || fail "3: not held by the group leader"
[[ $(cat "$fixture/rc11") == 4 ]] || fail "3: the held request exit $(cat "$fixture/rc11") (want 4): $(tail -3 "$fixture/work_1/gm.log")"
[[ $(cat "$fixture/rc12") == 0 ]] && main_has proofs/p12.lean || fail "3: the rest of the group did not land: exit $(cat "$fixture/rc12")"
! main_has proofs/p11.lean || fail "3: the server's accept pushed under the stop"
messages=$(git --git-dir="$fixture/origin.git" log --format=%B "$MAIN0..main")
[[ $messages != *Land-audit:* ]] || fail "3: a Land-audit line pushed under the stop"

# 4. A group, no stop: both land, the server's accept named
setup 0
run_pair
awk '/^group commit: / { pushes++ }
     /^group commit: 2 merges in one push .* requests=2$/ { paired++ }
     END { exit !(pushes == 1 && paired == 1) }' "$fixture"/work_*/gm.log || fail "4: expected one push of both requests"
[[ $(cat "$fixture/rc11") == 0 && $(cat "$fixture/rc12") == 0 ]] && main_has proofs/p11.lean && main_has proofs/p12.lean ||
  fail "4: exit $(cat "$fixture/rc11")/$(cat "$fixture/rc12")"
git --git-dir="$fixture/origin.git" log --format=%B "$MAIN0..main" | grep -x "Land-audit: leanfast proofs/p11.lean $ENV" > /dev/null || fail "4: no Land-audit line"

# 5. (round 3) The stop read for a slot-objects group build: its stage holds only refs, and main's objects are reached
# through push_env (GIT_ALTERNATE_OBJECT_DIRECTORIES). land_stop_on reads with them: the stop on main is seen with the
# switch off too (no "unreadable, so not stopped"), and a main without it is read as such with the switch on
setup 1
src=$(awk '/^land_stop_on\(\) \{/{p=1} p{print} p && /^}$/{exit}' "$here/tools/git_merge.sh")
stage="$fixture/stage.git"; rm -rf "$stage"; git init -q --bare "$stage"   # (no objects of its own)
mkdir -p "$fixture/gw/base/.github"
for sw in off on; do
  echo "$sw" > "$fixture/gw/base/.github/land-audit"
  rc=0; ( G=git; GITHUB_WORKSPACE="$fixture/gw"; eval "$src"
          push_context=(--no-lazy-fetch --git-dir="$stage"); push_env=("GIT_ALTERNATE_OBJECT_DIRECTORIES=$fixture/origin.git/objects")
          land_stop_on "$MAIN0" "${push_context[@]}" ) || rc=$?
  [[ $rc == 0 ]] || fail "5 ($sw): the stop on a slot-objects stage's main not seen"
done
git -C "$fixture/seed" rm -q .github/land-audit-stop && git -C "$fixture/seed" commit -qm "no stop" && MAIN1=$(git -C "$fixture/seed" rev-parse HEAD)
git -C "$fixture/seed" push -q "file://$fixture/origin.git" main
rc=0; ( G=git; GITHUB_WORKSPACE="$fixture/gw"; eval "$src"
        push_context=(--no-lazy-fetch --git-dir="$stage"); push_env=("GIT_ALTERNATE_OBJECT_DIRECTORIES=$fixture/origin.git/objects")
        land_stop_on "$MAIN1" "${push_context[@]}" ) || rc=$?
[[ $rc == 1 ]] || fail "5 (on): a slot-objects stage's main without the stop read as stopped (exit $rc)"

if (( fails )); then echo "test_git_merge_land_hold: $fails FAILED"; exit 1; fi
echo "test_git_merge_land_hold: ok"
