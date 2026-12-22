#!/usr/bin/env bash
# A review of a new file that main already has ends without waiting for a group (tools/landed_tip.sh): the leader of a
# group notes the commit it landed, and reviews ask that commit's own tree on this disk. Only a main that was live
# during the review counts, never for a replacement, and a result already written always wins.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
D=$(mktemp -d); Q=/tmp/oma-merge-spool; holder=""
trap '[[ -z $holder ]] || kill "$holder" 2>/dev/null || :; rm -rf "$D" "$Q"' EXIT
rm -rf "$Q"; mkdir -p "$Q"
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GITHUB_WORKSPACE OMA_WRITER_SPACING OMA_MERGE_ALONE OMA_VERDICT_T0 || :
fail() { echo "FAIL: $*" >&2; exit 1; }
is() { [[ $2 == "$3" ]] || fail "$1: got '$2', expected '$3'"; }

git init -q --bare -b main "$D/origin.git"
git init -q -b main "$D/seed"
mkdir -p "$D/seed/tools" "$D/seed/.github" "$D/seed/proofs"
cp "$here/tools/merger_spacing.sh" "$here/tools/prooflen.py" "$here/tools/landed_tip.sh" "$D/seed/tools/"
printf '0\n' > "$D/seed/.github/merger-push-gap"
echo base > "$D/seed/proofs/base.lean"
git -C "$D/seed" add -A; git -C "$D/seed" commit -qm base
git -C "$D/seed" push -q "file://$D/origin.git" main
pull() {  # $1 number, $2 file, $3 text
  git -C "$D/seed" checkout -q -B "pr$1" main; printf '%s\n' "$3" > "$D/seed/$2"
  git -C "$D/seed" add -A; git -C "$D/seed" commit -qm "p$1"
  git -C "$D/seed" push -q "file://$D/origin.git" "HEAD:refs/pull/$1/head"; git -C "$D/seed" rev-parse HEAD
}
long=$'theorem t11 : True := by\n  have longer_intermediate_proof : True := trivial\n  exact longer_intermediate_proof'
h11=$(pull 11 proofs/p11.lean "$long"); h12=$(pull 12 proofs/p11.lean "theorem t11 : True := by trivial")
h13=$(pull 13 proofs/p13.lean "theorem t13 : True := trivial"); h14=$(pull 14 proofs/p14.lean "theorem t14 : True := trivial")
for n in 1 2 3 4; do mkdir -p "$D/work_$n"; git clone -q "file://$D/origin.git" "$D/work_$n/base"; done
run() {  # $1 slot, $2 PR, $3 head, $4 file, $5 mode, $6 when the review began
  rm -f "$D/rc$1"
  ( set +e; cd "$D/work_$1"; rm -f ticks
    REPO=o/r PR=$2 HEAD_SHA=$3 FPATH=$4 MODE=$5 TITLE="p$2" OMA_VERDICT_T0=$6 OMA_GM_TICKS="$PWD/ticks" \
      bash "$here/tools/git_merge.sh" > "$D/out$1" 2> "$D/err$1"; echo $? > "$D/rc$1" ) &
}
ended() {  # $1 slot, $2 seconds
  local i; for (( i = 0; i < $2 * 10; i++ )); do [[ ! -e $D/rc$1 ]] || return 0; command sleep 0.1; done; return 1
}
requested() { local i; for (( i = 0; i < 100; i++ )); do [[ -z $(ls "$Q/req" 2>/dev/null) ]] || return 0; command sleep 0.1; done; fail "no request"; }
hold() { ( exec 8> /tmp/oma-git-merge-main.lock; flock 8; exec sleep 90 ) & holder=$!; command sleep 1; }
free() { kill "$holder" 2>/dev/null || :; wait "$holder" 2>/dev/null || :; holder=""; }
now() { date +%s; }

# 1. The leader notes the commit it landed, when its push began, and a repository that can read its tree.
t0=$(now); run 1 11 "$h11" proofs/p11.lean new "$t0"; ended 1 60 || fail "the first merge did not end: $(tail -3 "$D/err1")"
is "first merge" "$(cat "$D/rc1")" 0
tip=$(git --git-dir="$D/origin.git" rev-parse main)
[[ -s $Q/landed ]] || fail "the landed commit was not noted"
read -r ntip nat ndir < "$Q/landed"
is "noted commit" "$ntip" "$tip"; (( nat >= t0 && nat <= $(now) )) || fail "noted time $nat"
is "its tree" "$(git --git-dir="$ndir" ls-tree --name-only "$ntip" -- proofs/p11.lean)" proofs/p11.lean

# 2. What the note answers.
source "$here/tools/landed_tip.sh"
has() { if landed_tip_has "$@"; then echo yes; else echo no; fi; }
before=$(( nat - 60 )) after=$(( nat + 60 )) other=$(printf '%040x' 7)
is "landed during the review" "$(has proofs/p11.lean "" "$before")" yes
landed_tip_has proofs/p11.lean "" "$before"; is "its commit" "$LANDED_TIP" "$tip"
is "the live main it read" "$(has proofs/p11.lean "$tip" "$after")" yes
is "landed before the review, another live main" "$(has proofs/p11.lean "$other" "$after")" no
is "in the same second" "$(has proofs/p11.lean "" "$nat")" no
is "start unknown" "$(has proofs/p11.lean "" "")" no
is "another file" "$(has proofs/p13.lean "$tip" "$before")" no
is "a directory" "$(has proofs "$tip" "$before")" no
is "part of a name" "$(has proofs/p1 "$tip" "$before")" no
is "MERGER_LANDED_TIP=0" "$(MERGER_LANDED_TIP=0 has proofs/p11.lean "$tip" "$before")" no
mkdir -p "$D/ws/base/.github"; echo " Off" > "$D/ws/base/.github/merger-landed-tip"
is "switched off on main" "$(GITHUB_WORKSPACE="$D/ws" has proofs/p11.lean "$tip" "$before")" no
echo on > "$D/ws/base/.github/merger-landed-tip"
is "not switched off" "$(GITHUB_WORKSPACE="$D/ws" has proofs/p11.lean "$tip" "$before")" yes
cp "$Q/landed" "$D/note"
for bad in "$tip $nat" "$tip $nat relative/dir" "$tip x $ndir" "$tip $nat $D/gone" "$other $nat $ndir" "$tip $nat $ndir more" ""; do
  printf '%s\n' "$bad" > "$Q/landed"; is "note '$bad'" "$(has proofs/p11.lean "$tip" "$before")" no
done
rm "$Q/landed"; is "no note" "$(has proofs/p11.lean "$tip" "$before")" no
! landed_tip_note "$ndir" "$other" "$nat" || fail "a commit this repository does not have was noted"
! landed_tip_note "" "$tip" "$nat" || fail "noted without a repository"
[[ ! -e $Q/landed ]] || fail "a refused note was written"
# an incomplete tree (its proofs directory missing here) is no answer, and nothing is fetched for it
git init -q --bare "$D/part.git"
for o in "$tip" "$tip^{tree}"; do
  oid=$(git --git-dir="$ndir" rev-parse "$o"); kind=$(git --git-dir="$ndir" cat-file -t "$oid")
  git --git-dir="$ndir" cat-file "$kind" "$oid" | git --git-dir="$D/part.git" hash-object -t "$kind" --literally -w --stdin > /dev/null
done
landed_tip_note "$D/part.git" "$tip" "$nat"
is "incomplete tree" "$(has proofs/p11.lean "$tip" "$before")" no
cp "$D/note" "$Q/landed"

# 3. Another proof of the same file, checked while the first landed: it ends at once with the usual outcome, though
#    another leader holds the lock, and leaves nothing in the queue.
hold; start=$(now); run 2 12 "$h12" proofs/p11.lean new "$before"
ended 2 15 || fail "the second proof still waits for its group"
is "second proof" "$(cat "$D/rc2")" 2; grep -qx 'already on main' "$D/err2" || fail "second proof: $(cat "$D/err2")"
[[ -z $(ls "$Q/req") ]] || fail "it left a request behind"
grep -q gmlanded "$D/work_2/ticks" || fail "no tick: $(cat "$D/work_2/ticks")"
# 4. The file lands while the request already waits.
rm "$Q/landed"; run 2 12 "$h12" proofs/p11.lean new "$before"; requested
! ended 2 2 || fail "ended without a note: $(cat "$D/err2")"
cp "$D/note" "$Q/landed"; ended 2 15 || fail "still waits after the landing"
is "landed while waiting" "$(cat "$D/rc2")" 2
# 5. A shorter proof keeps its turn, and so does a review that began after that landing (main may have changed since).
run 2 12 "$h12" proofs/p11.lean replace "$before"; run 3 12 "$h12" proofs/p11.lean new "$after"
! ended 2 12 || fail "a replacement was ended early: $(cat "$D/err2")"
[[ ! -e $D/rc3 ]] || fail "ended on a main older than the review: $(cat "$D/err3")"
free; ended 2 90 && ended 3 90 || fail "the two did not end"
is "shorter proof" "$(cat "$D/rc2")" 0
is "its bytes are on main" "$(git --git-dir="$D/origin.git" rev-parse main:proofs/p11.lean)" "$(git -C "$D/seed" rev-parse "$h12:proofs/p11.lean")"
is "the other one, by its group as before" "$(cat "$D/rc3")" 2
# 6. A result already written is the answer, even where the file is on the landed main.
rm -f "$Q/landed"; hold; run 4 12 "$h12" proofs/p11.lean new "$before"; requested
req=$(ls "$Q/req" | head -1); printf 'OK\t%s\n' "$other" > "$Q/res/$req"; rm -f "$Q/req/$req"; cp "$D/note" "$Q/landed"
ended 4 15 || fail "its result was not read"; is "own landing" "$(cat "$D/rc4") $(cat "$D/out4")" "0 $other"
free
# 7. A group whose push GitHub refuses is not noted.
rm -f "$Q/landed"
printf '#!/bin/sh\necho refused by a rule >&2; exit 1\n' > "$D/origin.git/hooks/pre-receive"; chmod +x "$D/origin.git/hooks/pre-receive"
run 1 13 "$h13" proofs/p13.lean new "$(now)"; ended 1 100 || fail "the refused merge did not end"
[[ $(cat "$D/rc1") != 0 && ! -e $Q/landed ]] || fail "a refused group was noted: rc $(cat "$D/rc1"), $(cat "$Q/landed" 2>/dev/null)"
rm "$D/origin.git/hooks/pre-receive"

# 8. The review itself (tools/verdict_one.sh): before the file-order wait, and after it.
v="$here/tools/verdict_one.sh"
awk '/^    EARLY_ON_MAIN=0$/{f=1} f && /tick orderstart/{exit} f{print}' "$v" | sed '$d' > "$D/early.sh"
awk '/# Whatever the wait was for, a group may have landed/{f=1} f && /# Waited behind an earlier review/{exit} f{print}' "$v" > "$D/post.sh"
grep -q 'early_on_landed earlylanded' "$D/early.sh" && grep -q 'early_on_landed orderlanded' "$D/post.sh" || fail "verdict_one.sh: blocks not found"
cp "$D/note" "$Q/landed"; recent=$(git -C "$D/work_3/base" rev-list --max-parents=0 main | tail -1)
review() {  # VAR=value…: what the review decides before the wait, and on which main
  ( cd "$D/work_3"; rm -f ticket.path; ticks=""; tick() { ticks+=" $1"; }
    FPATH=proofs/p11.lean MODE=new WRITER_ADMISSION="" T0=$before OMA_ORDER_TICKET="$PWD/ticket" OMA_ORDER_MODE=wait
    lint_main=$recent lint_main_live=0 review_live_main="" NOTE=now
    for kv in "$@"; do printf -v "${kv%%=*}" '%s' "${kv#*=}"; done
    [[ $NOTE == now ]] || mv "$Q/landed" "$D/later"
    live_main_api() { return 1; }  # isolate the local decision from the API fallback tested in test_merger_early_on_main.sh
    source "$D/early.sh"
    [[ $NOTE == now ]] || mv "$D/later" "$Q/landed"
    (( EARLY_ON_MAIN )) || source "$D/post.sh"   # (the wait is skipped for one decided early)
    printf '%s %s %s%s\n' "$EARLY_ON_MAIN" "$lint_main" "$(cat ticket.path 2>/dev/null || echo -)" "$ticks" )
}
is "landed during the review" "$(review)" "1 $tip none earlylanded"
is "live main read, landed before" "$(review T0="$after" review_live_main="$tip")" "1 $tip none earlylanded"
is "landed during the order wait" "$(review NOTE=later)" "1 $tip none orderlanded"
is "order only observed" "$(review NOTE=later OMA_ORDER_MODE=observe)" "0 $recent -"
for no in T0="$after" MODE=replace FPATH=proofs/p14.lean WRITER_ADMISSION=use MERGER_EARLY_ON_MAIN=0; do
  is "$no" "$(review "$no")" "0 $recent -"
done
# (live main's own tree, whose files could not all be put in place for the lint)
git -C "$D/work_3/base" fetch -q origin main; live=$(git -C "$D/work_3/base" rev-parse FETCH_HEAD); rm "$Q/landed"
is "tree of the live main read" "$(review lint_main="$live" review_live_main="$live")" "1 $live none earlylanded"
is "tree of a recent main" "$(review lint_main="$live" review_live_main="$other")" "0 $live -"
echo "test_landed_tip: ok"
