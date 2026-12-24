#!/usr/bin/env bash
# What was proved since a review: tools/git_merge.sh asks again on the main it pushes on (tools/proved_ahead.py). A step
# proof or reduction whose target or ancestor is proved there exits 3 (reviewed again) and is not pushed, alone or in a
# group; the rest of the group lands. When it cannot be told, nothing is pushed. Run: bash tests/test_git_merge_proved_ahead.sh
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); GMS=${AHEAD_GIT_MERGE:-$here/tools/git_merge.sh}
fixture=$(mktemp -d); Q=/tmp/oma-merge-spool
trap 'rm -rf "$fixture" "$Q"' EXIT
rm -rf "$Q"
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GITHUB_WORKSPACE OMA_WRITER_SPACING OMA_MERGE_ALONE LAND_AUDIT_REMOTE || :
sleep() { :; }; export -f sleep
declare -A FILE=([11]=proofs/x.R1.H1.lean [12]=proofs/y.lean [13]=reductions/x.R1.H1.R2.lean [14]=proofs/x.lean [15]=proofs/x.R3.H1.lean)

setup() {  # the slots copy main; then x is proved on it when $1 is 1, as after their lint
  local pr slot
  rm -rf "$fixture"/origin.git "$fixture"/seed "$fixture"/work_* "$Q"
  git init -q --bare -b main "$fixture/origin.git"; git init -q -b main "$fixture/seed"
  mkdir -p "$fixture/seed"/{tools,.github,proofs,reductions}
  cp "$here/tools/merger_spacing.sh" "$fixture/seed/tools/"
  printf '0\n' > "$fixture/seed/.github/merger-push-gap"
  echo base > "$fixture/seed/proofs/base.lean"; echo r > "$fixture/seed/reductions/x.R1.lean"
  git -C "$fixture/seed" add -A; git -C "$fixture/seed" commit -qm base; git -C "$fixture/seed" push -q "file://$fixture/origin.git" main
  for pr in "${!FILE[@]}"; do
    git -C "$fixture/seed" checkout -q -b "pr$pr" main; echo "theorem t$pr : True := trivial" > "$fixture/seed/${FILE[$pr]}"
    git -C "$fixture/seed" add -A; git -C "$fixture/seed" commit -qm "p$pr"
    git -C "$fixture/seed" push -q "file://$fixture/origin.git" "HEAD:refs/pull/$pr/head"; git -C "$fixture/seed" checkout -q main
  done
  for slot in 1 2 3; do mkdir -p "$fixture/work_$slot"; git clone -q "file://$fixture/origin.git" "$fixture/work_$slot/base"; done
  if [[ $1 == 1 ]]; then
    echo proof > "$fixture/seed/proofs/x.lean"; git -C "$fixture/seed" add -A; git -C "$fixture/seed" commit -qm "x is proved"
    git -C "$fixture/seed" push -q "file://$fixture/origin.git" main
  fi
  MAIN0=$(git --git-dir="$fixture/origin.git" rev-parse main)
}
merge() {  # slot pr [env...]: prints the exit status
  local slot=$1 pr=$2 rc=0; shift 2
  ( cd "$fixture/work_$slot" && env REPO=o/r PR="$pr" HEAD_SHA="$(git -C "$fixture/seed" rev-parse "pr$pr")" FPATH="${FILE[$pr]}" \
      MODE=new TITLE="p$pr" "$@" bash "$GMS" > /dev/null 2> "$fixture/work_$slot/gm.log" ) || rc=$?
  echo "$rc"
}
declare -A R=()
group() {  # pull requests, in the order they ask: one group; R[pr] is each one's exit status
  local slot=0 pr; local -a pids=()
  exec 8> /tmp/oma-git-merge-main.lock; flock 8
  for pr in "$@"; do
    slot=$((slot + 1)); merge "$slot" "$pr" > "$fixture/rc$pr" 8>&- & pids+=($!)
    for _ in $(seq 150); do [[ $(ls "$Q/req" 2>/dev/null | grep -vc '^\.') == "$slot" ]] && break; command sleep 0.1; done
  done
  flock -u 8; wait "${pids[@]}"; for pr in "$@"; do R[$pr]=$(< "$fixture/rc$pr"); done
}
has() { git --git-dir="$fixture/origin.git" cat-file -e "main:${FILE[$1]}" 2>/dev/null; }
fails=0; fail() { echo "FAIL: $*" >&2; tail -n 4 "$fixture"/work_*/gm.log >&2 || :; fails=$((fails + 1)); }

# 1. Alone: the step of a target proved meanwhile is not pushed, and says why; an unrelated proof lands
setup 1
[[ $(merge 1 11 OMA_MERGE_ALONE=1) == 3 ]] && ! has 11 || fail "1: a step proof landed under a proved target"
grep -q '^proved meanwhile: proofs/x.lean is on main' "$fixture/work_1/gm.log" || fail "1: not said"
[[ $(git --git-dir="$fixture/origin.git" rev-parse main) == "$MAIN0" ]] || fail "1: something was pushed"
[[ $(merge 2 12 OMA_MERGE_ALONE=1) == 0 ]] && has 12 || fail "1: an unrelated proof did not land"
setup 0
[[ $(merge 1 11 OMA_MERGE_ALONE=1) == 0 ]] && has 11 || fail "1: a step of an open target did not land"

# 2. A group: the two under x are sent back, each told its reason; the third lands
setup 1; group 11 12 13
[[ ${R[11]} == 3 && ${R[13]} == 3 && ${R[12]} == 0 ]] && has 12 && ! has 11 && ! has 13 || fail "2: exit ${R[11]} ${R[12]} ${R[13]}"
grep -q '^proved meanwhile: proofs/x.lean' "$fixture/work_1/gm.log" && grep -q '^proved meanwhile: proofs/x.lean' "$fixture/work_3/gm.log" ||
  fail "2: not said to its own review"
! grep -q '^proved meanwhile' "$fixture/work_2/gm.log" || fail "2: said to the wrong review"
[[ $(git --git-dir="$fixture/origin.git" rev-list --count --first-parent "$MAIN0..main") == 1 ]] || fail "2: more than one commit"

# 3. Nothing proved: the whole group lands, a step first and its target after it too
setup 0; group 11 12 14
[[ ${R[11]}${R[12]}${R[14]} == 000 ]] && has 11 && has 12 && has 14 || fail "3: exit ${R[11]} ${R[12]} ${R[14]}"
# ... and a newer target that asks first takes nothing from an older step
setup 0; group 14 11 12
[[ ${R[14]}${R[11]}${R[12]} == 000 ]] && has 14 && has 11 && has 12 || fail "3: exit ${R[14]} ${R[11]} ${R[12]}"
# ... but a step newer than the target before it goes back
setup 0; group 14 15 12
[[ ${R[14]}${R[15]}${R[12]} == 030 ]] && has 14 && ! has 15 && has 12 || fail "3: exit ${R[14]} ${R[15]} ${R[12]}"

# 4. No answer: nothing is pushed, alone or in a group
for broken in data/twins.json tools/proved_ahead.py; do
  rm -rf "$fixture/own"; mkdir -p "$fixture/own"/{tools,data}; cp "$GMS" "$here/tools/proved_ahead.py" "$fixture/own/tools/"
  cp "$here/data/twins.json" "$fixture/own/data/"; rm "$fixture/own/$broken"; was=$GMS; GMS=$fixture/own/tools/${GMS##*/}
  setup 0; group 11 12
  [[ ${R[11]}${R[12]} == 33 && $(git --git-dir="$fixture/origin.git" rev-parse main) == "$MAIN0" ]] || fail "4 ($broken): exit ${R[11]} ${R[12]}"
  [[ $(merge 3 12 OMA_MERGE_ALONE=1) == 3 ]] || fail "4 ($broken): pushed alone without an answer"
  GMS=$was
done

# 5. The way back: "off" on the dispatcher's main
setup 1; mkdir -p "$fixture/gw/base/.github"; echo off > "$fixture/gw/base/.github/merger-proved-ahead"
[[ $(merge 1 11 OMA_MERGE_ALONE=1 GITHUB_WORKSPACE="$fixture/gw") == 0 ]] && has 11 || fail "5: off did not turn it off"

if (( fails )); then echo "test_git_merge_proved_ahead: $fails FAILED"; exit 1; fi
echo "test_git_merge_proved_ahead: ok"
