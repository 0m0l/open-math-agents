#!/usr/bin/env bash
# The final reservation read again right before the push (the a4ebb677 review, P1 4): tools/verdict_one.sh reserves the
# path before tools/git_merge.sh (a 2700 s lease) and git_merge.sh never checked again at push time, alone or in a group.
# Now, while .github/path-reserve is on on the main pushed onto, every path is reserved again right before the push
# (tools/path_reserve.sh; the site's answer from OMA_PATH_RESERVE_ANSWER): a path the site holds for a receipt credited
# at acceptance is held (exit 5: verdict_one.sh keeps the review), the rest of the group lands; no answer: every request
# held, nothing pushed (hold on doubt); the switch off: nothing asked, as before.
# Run: bash tests/test_git_merge_reserve.sh
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d)
Q=/tmp/oma-merge-spool
cleanup() { rm -rf "$fixture" "$Q"; }
trap cleanup EXIT
rm -rf "$Q"
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GITHUB_WORKSPACE OMA_WRITER_SPACING OMA_MERGE_ALONE LAND_AUDIT_REMOTE OMA_PATH_RESERVE_ANSWER || :
export OMA_PATH_RESERVE_LOG="$fixture/reserve.log" OMA_PATH_RESERVE_RETRY_SLEEP=0
sleep() { :; }; export -f sleep
ENV=$(printf 'e%.0s' {1..40})

setup() {  # $1 1: .github/path-reserve on on main
  rm -rf "$fixture"/origin.git "$fixture"/seed "$fixture"/work_* "$Q"
  git init -q --bare -b main "$fixture/origin.git"
  git init -q -b main "$fixture/seed"
  mkdir -p "$fixture/seed/tools" "$fixture/seed/.github" "$fixture/seed/proofs"
  cp "$here/tools/merger_spacing.sh" "$here/tools/path_reserve.sh" "$fixture/seed/tools/"
  printf '0\n' > "$fixture/seed/.github/merger-push-gap"
  echo base > "$fixture/seed/proofs/base.lean"
  [[ $1 == 0 ]] || echo on > "$fixture/seed/.github/path-reserve"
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
      MODE=new TITLE="p$pr" "$@" bash "$here/tools/git_merge.sh" > /dev/null 2> "$fixture/work_$slot/gm.log" ) || rc=$?
  echo "$rc"
}
main_has() { git --git-dir="$fixture/origin.git" cat-file -e "main:$1" 2>/dev/null; }
fails=0; fail() { echo "FAIL: $*" >&2; fails=$((fails + 1)); }

answer() {  # one result per argument "<path>=ok|<by>"
  local r="" a
  for a in "$@"; do
    if [[ ${a#*=} == ok ]]; then r+="\"${a%%=*}\": {\"ok\": true},"; else r+="\"${a%%=*}\": {\"ok\": false, \"by\": \"${a#*=}\"},"; fi
  done
  printf '{"ok": true, "required": true, "reserved": true, "until": "2099-01-01T00:00:00.000Z", "results": {%s}}\n' "${r%,}" > "$fixture/answer.json"
}
pushed() { [[ $(git --git-dir="$fixture/origin.git" rev-parse main) != "$MAIN0" ]]; }

# 1. Alone, the switch on: a path the site holds for a receipt credited at acceptance is held (exit 5), nothing pushed
setup 1; answer proofs/p11.lean="receipt 60"; : > "$OMA_PATH_RESERVE_LOG"
rc=$(merge 1 11 OMA_MERGE_ALONE=1 OMA_PATH_RESERVE_ANSWER="$fixture/answer.json")
[[ $rc == 5 ]] || fail "1: exit $rc (want 5): $(tail -2 "$fixture/work_1/gm.log")"
! pushed || fail "1: pushed a path the site holds"
grep -q "held: site receipt 60 was credited at acceptance for proofs/p11.lean" "$fixture/work_1/gm.log" || fail "1: not said: $(tail -2 "$fixture/work_1/gm.log")"
jq -e '.holder == "merger:11" and .items == [{"path": "proofs/p11.lean"}]' "$OMA_PATH_RESERVE_LOG" > /dev/null || fail "1: request $(cat "$OMA_PATH_RESERVE_LOG")"
# (no answer: held too)
rc=$(merge 1 11 OMA_MERGE_ALONE=1 OMA_PATH_RESERVE_ANSWER="$fixture/no-such-answer.json")
[[ $rc == 5 ]] && ! pushed || fail "1: no answer: exit $rc, or pushed"
# (reserved: lands)
answer proofs/p11.lean=ok
rc=$(merge 1 11 OMA_MERGE_ALONE=1 OMA_PATH_RESERVE_ANSWER="$fixture/answer.json")
[[ $rc == 0 ]] && main_has proofs/p11.lean || fail "1: reserved, exit $rc: $(tail -2 "$fixture/work_1/gm.log")"

# 2. A group, the switch on: #11's path held by a receipt credited at acceptance, #12 lands
setup 1; answer proofs/p11.lean="receipt 61" proofs/p12.lean=ok; : > "$OMA_PATH_RESERVE_LOG"
exec 8> /tmp/oma-git-merge-main.lock
flock 8
merge 1 11 OMA_PATH_RESERVE_ANSWER="$fixture/answer.json" > "$fixture/rc11" & a=$!
merge 2 12 OMA_PATH_RESERVE_ANSWER="$fixture/answer.json" > "$fixture/rc12" & b=$!
for _ in $(seq 100); do [[ $(ls "$Q/req" 2>/dev/null | grep -vc '^\.') == 2 ]] && break; command sleep 0.1; done
flock -u 8
wait "$a"; wait "$b"
grep -q "group: proofs/p11.lean held, the site's receipt 61 holds its final reservation" "$fixture"/work_*/gm.log || fail "2: not held by the group leader"
[[ $(cat "$fixture/rc11") == 5 ]] || fail "2: the held request exit $(cat "$fixture/rc11") (want 5)"
[[ $(cat "$fixture/rc12") == 0 ]] && main_has proofs/p12.lean || fail "2: the rest of the group did not land: exit $(cat "$fixture/rc12")"
! main_has proofs/p11.lean || fail "2: a held path pushed"
grep -q '"holder":"merger:group"' "$OMA_PATH_RESERVE_LOG" || fail "2: the leader did not reserve again: $(cat "$OMA_PATH_RESERVE_LOG")"

# 3. A group, the switch on, no answer from the site: both held, nothing pushed
setup 1
flock 8
merge 1 11 OMA_PATH_RESERVE_ANSWER="$fixture/no-such-answer.json" > "$fixture/rc11" & a=$!
merge 2 12 OMA_PATH_RESERVE_ANSWER="$fixture/no-such-answer.json" > "$fixture/rc12" & b=$!
for _ in $(seq 100); do [[ $(ls "$Q/req" 2>/dev/null | grep -vc '^\.') == 2 ]] && break; command sleep 0.1; done
flock -u 8
wait "$a"; wait "$b"
[[ $(cat "$fixture/rc11") == 5 && $(cat "$fixture/rc12") == 5 ]] || fail "3: exit $(cat "$fixture/rc11")/$(cat "$fixture/rc12") (want 5/5)"
! pushed || fail "3: pushed without an answer"

# 4. The switch off: nothing asked, both land
setup 0; : > "$OMA_PATH_RESERVE_LOG"
flock 8
merge 1 11 OMA_PATH_RESERVE_ANSWER="$fixture/no-such-answer.json" > "$fixture/rc11" & a=$!
merge 2 12 OMA_PATH_RESERVE_ANSWER="$fixture/no-such-answer.json" > "$fixture/rc12" & b=$!
for _ in $(seq 100); do [[ $(ls "$Q/req" 2>/dev/null | grep -vc '^\.') == 2 ]] && break; command sleep 0.1; done
flock -u 8
wait "$a"; wait "$b"
[[ $(cat "$fixture/rc11") == 0 && $(cat "$fixture/rc12") == 0 ]] && main_has proofs/p11.lean && main_has proofs/p12.lean ||
  fail "4: exit $(cat "$fixture/rc11")/$(cat "$fixture/rc12")"
[[ ! -s $OMA_PATH_RESERVE_LOG ]] || fail "4: the site was asked with the switch off"

if (( fails )); then echo "test_git_merge_reserve: $fails FAILED"; exit 1; fi
echo "test_git_merge_reserve: ok"
