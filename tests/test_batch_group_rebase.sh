#!/usr/bin/env bash
# tools/batch_lib.sh group_rebase, group_open_same, group_tried, group_took_late (tools/batch_pr.sh --land-group plans first, then waits for the
# merger's turn): a planned chain is made again on a newer main when main's change touches none of what the plan read
# (the landed files, their prerequisites, the review files): same files, same heads as second parents, same messages;
# else 1 (planned again). group_open_same: 1 when a member was closed, moved or retargeted; group_tried/group_took_late: a
# push whose answer was lost, found on main later, restores what it pushed
set -uo pipefail
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf -- "$fx"' EXIT
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$(( FAILS + 1 )); }
source "$here/tools/batch_lib.sh" 2>/dev/null || { echo "cannot source batch_lib.sh" >&2; exit 2; }
declare -F group_rebase > /dev/null && declare -F group_open_same > /dev/null && declare -F group_took_late > /dev/null || { echo "functions missing" >&2; exit 2; }
git init -q --bare -b main "$fx/o.git"; git init -q -b main "$fx/s"; cd "$fx/s" || exit 2
mkdir -p statements proofs content
echo s1 > statements/a.lean; echo s2 > statements/b.lean; echo '{}' > content/open_review.json
git add -A && git commit -qm base && git push -q "file://$fx/o.git" main 2>/dev/null
# two pull request heads (second parents), pushed as refs/pull/N/head
git checkout -q -b h7 && echo p7 > proofs/a.lean && git add -A && git commit -qm h7 && h7=$(git rev-parse HEAD)
git checkout -q main && git checkout -q -b h8 && echo s8 > statements/c.lean && git add -A && git commit -qm h8 && h8=$(git rev-parse HEAD)
git push -q "file://$fx/o.git" "$h7:refs/pull/7/head" "$h8:refs/pull/8/head" 2>/dev/null
git checkout -q main
git clone -q "file://$fx/o.git" "$fx/w" 2>/dev/null; WS="$fx/w"; BC="$fx/bc"; G=(git -C "$WS")
git -C "$WS" fetch -q origin "$h7" "$h8" 2>/dev/null
mkcommit() {  # $1 parent, $2 head, $3 path, $4 content, $5 message: a [batch] commit as batch_commit makes it
  local idx tree b; idx=$(mktemp); b=$(printf '%s\n' "$4" | git -C "$WS" hash-object -w --stdin)
  GIT_INDEX_FILE=$idx git -C "$WS" read-tree "$1"; GIT_INDEX_FILE=$idx git -C "$WS" update-index --add --cacheinfo "100644,$b,$3"
  tree=$(GIT_INDEX_FILE=$idx git -C "$WS" write-tree); rm -f "$idx"
  git -C "$WS" -c user.name=bot -c user.email=b@x commit-tree "$tree" -p "$1" -p "$2" -m "$5"
}
plan() {  # the chain on main $1: #7 lands proofs/a.lean, #8 statements/c.lean
  local m=$1 c7 c8
  c7=$(mkcommit "$m" "$h7" proofs/a.lean p7 "[batch] 1 files from @x (#7)"); c8=$(mkcommit "$c7" "$h8" statements/c.lean s8 "[batch] 1 files from @y (#8)")
  members=("7:$c7" "8:$c8"); tip=$c8; chainf="$fx/chain"; printf 'proofs/a.lean\nstatements/c.lean\n' > "$chainf"
}
move() {  # main moves on the origin: $1 path, $2 content (empty: deleted)
  ( cd "$fx/s" && git pull -q "file://$fx/o.git" main 2>/dev/null; if [[ -n $2 ]]; then mkdir -p "$(dirname "$1")"; echo "$2" > "$1"; else git rm -q "$1"; fi
    git add -A && git commit -qm "move $1" && git push -q "file://$fx/o.git" main 2>/dev/null )
  git -C "$WS" fetch -q origin main 2>/dev/null; git -C "$WS" rev-parse FETCH_HEAD
}
m0=$(git -C "$WS" rev-parse origin/main)
# (1) an unrelated proof landed meanwhile: the chain again on the new main, same files, heads and messages
plan "$m0"; m1=$(move proofs/other.lean other)
group_rebase "$m0" "$m1" 2> /dev/null || fail "1: not made again on an unrelated change"
[[ $(git -C "$WS" rev-parse "$tip^1^1") == "$m1" ]] || fail "1: the chain is not on the new main"
[[ $(git -C "$WS" rev-parse "${members[0]#*:}^2") == "$h7" && $(git -C "$WS" rev-parse "${members[1]#*:}^2") == "$h8" ]] || fail "1: second parents changed"
[[ ${members[0]%%:*} == 7 && ${members[1]%%:*} == 8 && $tip == "${members[1]#*:}" ]] || fail "1: members: ${members[*]} tip $tip"
[[ $(git -C "$WS" show "$tip:proofs/a.lean") == p7 && $(git -C "$WS" show "$tip:statements/c.lean") == s8 && $(git -C "$WS" show "$tip:proofs/other.lean") == other ]] || fail "1: the tree"
[[ $(git -C "$WS" log -1 --format=%s "${members[0]#*:}") == "[batch] 1 files from @x (#7)" ]] || fail "1: the message"
[[ $(git -C "$WS" diff --name-only "$m1" "$tip" | sort | tr '\n' ' ') == "proofs/a.lean statements/c.lean " ]] || fail "1: the chain's diff on the new main"
# (2) main touched a landed file, its prerequisite, a review file, or deleted the prerequisite: planned again
for chg in "proofs/a.lean other-a" "statements/a.lean s1-changed" "content/open_review.json {\"flagged\":{}}" "statements/a.lean "; do
  plan "$m1"; read -r p v <<< "$chg"; m2=$(move "$p" "$v")
  group_rebase "$m1" "$m2" 2> /dev/null && fail "2: made again although main changed $p"
  [[ $tip == "${members[1]#*:}" && $(git -C "$WS" rev-parse "$tip^1^1") == "$m1" ]] || fail "2: members changed on a refusal ($p)"
  m1=$m2
done
# (3) main went back (not a descendant): planned again
plan "$m1"; group_rebase "$m1" "$m0" 2> /dev/null && fail "3: made again on an older main"
# (4) group_open_same: every member open, on main, at the head it was checked at (GitHub's API, here a fake gh); one
# closed, moved or retargeted: 1 (planned again); unreadable: 2 (the plan kept)
mkdir -p "$fx/bin"; cat > "$fx/bin/gh" <<'GH'
#!/usr/bin/env bash
[[ -n ${FX_SLEEP:-} ]] && sleep "$FX_SLEEP"
f="$FX/pr${2##*/}.json"; [[ -f $f ]] || { echo "HTTP 404" >&2; exit 1; }; cat "$f"
GH
chmod +x "$fx/bin/gh"; export PATH="$fx/bin:$PATH" FX="$fx" REPO=o/r ROOT="$here" GH_GET_PAUSE=0
pr() { jq -n --arg h "$2" --arg s "${3:-open}" --arg b "${4:-main}" '{number: 1, state: $s, head: {sha: $h}, base: {ref: $b}}' > "$fx/pr$1.json"; }
gos() { local rc=0; group_open_same || rc=$?; echo "$rc"; }
plan "$m1"; pr 7 "$h7"; pr 8 "$h8"
group_open_same || fail "4: all open at their heads, but 1"
pr 8 "$h8" closed; group_open_same && fail "4: #8 closed, but 0"
pr 8 "$h7"; group_open_same && fail "4: #8's head moved, but 0"
pr 8 "$h8" closed; [[ $(gos) == 1 ]] || fail "4: #8 closed: not 1 (planned again)"
pr 8 "$h8" open other; [[ $(gos) == 1 ]] || fail "4: #8 retargeted: not 1"
jq -n --arg h "$h8" '{state: "open", head: {sha: $h}}' > "$fx/pr8.json"; [[ $(gos) == 1 ]] || fail "4: #8 without a base: not 1"
rm -f "$fx/pr8.json"; [[ $(gos) == 2 ]] || fail "4: #8 unreadable: not 2 (the plan kept)"
# the members read at once, each read cut at BATCH_OPEN_READ_S
pr 8 "$h8"; t0=$(date +%s); FX_SLEEP=2 group_open_same || fail "4: slow reads, but 1"
(( $(date +%s) - t0 < 4 )) || fail "4: reads one after another ($(( $(date +%s) - t0 ))s for two 2 s reads)"
t0=$(date +%s); rc=0; FX_SLEEP=5 BATCH_OPEN_READ_S=1 group_open_same || rc=$?
(( rc == 2 && $(date +%s) - t0 < 4 )) || fail "4: a read past BATCH_OPEN_READ_S not cut (rc $rc, $(( $(date +%s) - t0 ))s)"
pr 7 "$h7" closed; rm -f "$fx/pr8.json"; [[ $(gos) == 1 ]] || fail "4: #7 closed, #8 unreadable: not 1"
pr 7 "$h7"; pr 8 "$h8"; m_keep=("${members[@]}"); members=("${members[0]}" "8:0000000000000000000000000000000000000001")
[[ $(gos) == 1 ]] || fail "4: a member's head not readable here: not 1"; members=("${m_keep[@]}")
ls -d "$BC".open.* > /dev/null 2>&1 && fail "4: answers left behind"
members=(); group_open_same && fail "4: no members, but 0"
# (5) a member's change that cannot be read: planned again, nothing changed
plan "$m1"; m3=$(move proofs/unrelated.lean u); members=("7:${members[0]#*:}" "8:0000000000000000000000000000000000000001")
t0=$tip; group_rebase "$m1" "$m3" 2> /dev/null && fail "5: made again with an unreadable member"
[[ $tip == "$t0" ]] || fail "5: tip changed on a refusal"
plan "$m1"; : > "$chainf"; group_rebase "$m1" "$m3" 2> /dev/null && fail "5: made again with an empty chain file"
# (6) group_tried / group_took_late: a push tried, then planned again (new members and records), then the tried push
# found on main: its members and records restored
mkdir -p "$BC.7" "$BC.8"; tried=()
plan "$m3"; echo 'VERDICT=(a)' > "$BC.7/land.try.sh"; echo 'VERDICT=(b)' > "$BC.8/land.try.sh"
t_old=$tip; m_old=("${members[@]}"); group_tried "$tip"
plan "$m3"; members=("7:${members[0]#*:}"); tip=${members[0]#*:}; echo 'VERDICT=(changed)' > "$BC.7/land.try.sh"
group_took_late "$m3" 2> /dev/null && fail "6: a push not on main taken as landed"
( cd "$fx/s" && git fetch -q "file://$fx/o.git" main ) ; git -C "$WS" push -q "file://$fx/o.git" "$t_old:refs/heads/main" 2>/dev/null || fail "6: setup push"
group_took_late "$t_old" 2> /dev/null || fail "6: the tried push on main not found"
[[ "${members[*]}" == "${m_old[*]}" && $tip == "$t_old" && $(cat "$BC.7/land.try.sh") == 'VERDICT=(a)' ]] || fail "6: not restored: ${members[*]} / $tip / $(cat "$BC.7/land.try.sh")"
# a member without records when tried: a newer plan's records for it are removed on restore
plan "$m3"; tried=(); rm -f "$BC.8/land.try.sh"; t_b=$tip; m_b=("${members[@]}"); group_tried "$tip" || fail "6: note not written"
[[ -f $BC.tried.0/none.8 && -f $BC.tried.0/whole ]] || fail "6: no 'none' note for a member without records"
echo 'VERDICT=(newer)' > "$BC.8/land.try.sh"
group_took_late "$t_b" 2> /dev/null || fail "6: second tried push not found"
[[ ! -e $BC.8/land.try.sh && "${members[*]}" == "${m_b[*]}" ]] || fail "6: a newer plan's records kept for a member that had none"
# a note not whole (its writing failed): not restored, 2, nothing changed
plan "$m3"; tried=(); group_tried "$tip"; rm -f "$BC.tried.0/whole"; t_c=$tip
echo 'VERDICT=(now)' > "$BC.7/land.try.sh"; members=("7:x"); tip=other
rc=0; group_took_late "$t_c" 2> /dev/null || rc=$?
[[ $rc == 2 && "${members[*]}" == "7:x" && $tip == other && $(cat "$BC.7/land.try.sh") == 'VERDICT=(now)' ]] || fail "6: a partial note restored (rc $rc)"
# writing the note fails: 1 (not pushed)
plan "$m3"; tried=(); rm -rf "$BC.tried.0"
if [[ $(id -u) != 0 ]]; then chmod 500 "$(dirname "$BC")"; group_tried "$tip" 2> /dev/null && fail "6: note written in a read-only place"; chmod 700 "$(dirname "$BC")"; fi
(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "batch group rebase: all checks passed"
