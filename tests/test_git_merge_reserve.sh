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

# 5. (the live-reserve review P2) Alone, the switch on: the two-parent push refused by a rule, the single-parent push
# renews the reservation first: the site now holds the path (the hook swaps the answer): held (exit 5), nothing pushed
setup 1; answer proofs/p11.lean=ok; cp "$fixture/answer.json" "$fixture/answer-ok.json"
answer proofs/p11.lean="receipt 63"; cp "$fixture/answer.json" "$fixture/answer-held.json"; cp "$fixture/answer-ok.json" "$fixture/answer.json"
mkdir -p "$fixture/bin"; printf '#!/bin/sh\nexit 0\n' > "$fixture/bin/gh"; chmod +x "$fixture/bin/gh"
cat > "$fixture/origin.git/hooks/pre-receive" <<HOOK
#!/usr/bin/env bash
while read -r old new ref; do
  if (( \$(git rev-list --parents -n 1 "\$new" | wc -w) > 2 )); then
    cp "$fixture/answer-held.json" "$fixture/answer.json"; echo "merge commits are not allowed here" >&2; exit 1
  fi
done
HOOK
chmod +x "$fixture/origin.git/hooks/pre-receive"
rc=$(merge 1 11 OMA_MERGE_ALONE=1 OMA_PATH_RESERVE_ANSWER="$fixture/answer.json" PATH="$fixture/bin:$PATH")
[[ $rc == 5 ]] || fail "5: exit $rc (want 5): $(tail -2 "$fixture/work_1/gm.log")"
! pushed || fail "5: the single-parent push did not renew the reservation"
grep -q "held: site receipt 63 was credited at acceptance for proofs/p11.lean" "$fixture/work_1/gm.log" || fail "5: not said: $(tail -2 "$fixture/work_1/gm.log")"
# (still reserved: the single-parent push lands)
cp "$fixture/answer-ok.json" "$fixture/answer-held.json"; cp "$fixture/answer-ok.json" "$fixture/answer.json"
rc=$(merge 1 11 OMA_MERGE_ALONE=1 OMA_PATH_RESERVE_ANSWER="$fixture/answer.json" PATH="$fixture/bin:$PATH")
[[ $rc == 0 ]] && main_has proofs/p11.lean || fail "5: reserved, exit $rc: $(tail -2 "$fixture/work_1/gm.log")"

# 6. (the live-reserve review P2) The group's final reservation over more than 200 paths: in calls of 200; the switch
# off: nothing asked, pushed (it was held whole, the switch off or not)
g6() {  # $1 switch on (1) or off (0); then answer args: prints reserve_hold_requests' status
  local d="$fixture/g6" i rc=0
  rm -rf "$d"; mkdir -p "$d/q/req" "$d/q/res" "$d/base/tools"; cp "$here/tools/path_reserve.sh" "$d/base/tools/"
  git init -q -b main "$d/m"; mkdir -p "$d/m/.github"; [[ $1 == 0 ]] && echo off > "$d/m/.github/path-reserve" || echo on > "$d/m/.github/path-reserve"
  git -C "$d/m" add -A && git -C "$d/m" commit -qm m; shift
  : > "$d/gm_results"
  for i in $(seq 1 450); do printf 'R%s\tOK\t-\n' "$i" >> "$d/gm_results"; printf '%s\t%s\tproofs/q%s.lean\tx\t1\tb\ts\n' "$i" "$ENV" "$i" > "$d/q/req/R$i"; done
  ( cd "$d" && G="git -C $d/m" Q="$d/q" MAIN=$(git -C "$d/m" rev-parse HEAD) \
      bash -c "$(awk '/^(reserve_recheck|reserve_paths|reserve_hold_requests)\(\) \{/,/^\}/' "$here/tools/git_merge.sh"); reserve_hold_requests" 2> "$d/log" ) || rc=$?
  echo "$rc"
}
: > "$OMA_PATH_RESERVE_LOG"
[[ $(g6 0) == 1 ]] || fail "6: the switch off, 450 paths: not pushed (status $(g6 0); want 1): $(tail -2 "$fixture/g6/log")"
[[ ! -s $OMA_PATH_RESERVE_LOG ]] || fail "6: the site asked with the switch off"
args=(); for i in $(seq 1 450); do args+=("proofs/q$i.lean=ok"); done; answer "${args[@]}"
rc6=$(OMA_PATH_RESERVE_ANSWER="$fixture/answer.json" g6 1)
[[ $rc6 == 1 ]] || fail "6: the switch on, 450 reserved: status $rc6 (want 1): $(tail -2 "$fixture/g6/log")"
[[ $(grep -c . "$OMA_PATH_RESERVE_LOG") == 3 ]] || fail "6: $(grep -c . "$OMA_PATH_RESERVE_LOG") calls (want 3 of at most 200)"
args[400]="proofs/q401.lean=receipt 64"; answer "${args[@]}"
rc6=$(OMA_PATH_RESERVE_ANSWER="$fixture/answer.json" g6 1)
[[ $rc6 == 0 && $(cut -f1 "$fixture/g6/q/res/R401") == RHOLD && ! -e $fixture/g6/q/req/R401 && -e $fixture/g6/q/req/R400 ]] ||
  fail "6: a path of the third call held: status $rc6 (want 0, R401 RHOLD alone)"

if (( fails )); then echo "test_git_merge_reserve: $fails FAILED"; exit 1; fi
echo "test_git_merge_reserve: ok"
