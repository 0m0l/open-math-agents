#!/usr/bin/env bash
# A review of a new file that main already has ends without waiting for a group (tools/landed_tip.sh): the leader of a
# group notes the commit it landed, and reviews ask that commit's own tree on this disk. Only a main that was live
# during the review counts, never for a replacement, and a result already written always wins.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
D=$(mktemp -d); Q=/tmp/oma-merge-spool
trap 'rm -rf "$D" "$Q"' EXIT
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
      bash "$here/tools/git_merge.sh" > "$D/out$1" 2> "$D/err$1"; echo $? > "$D/rc$1" ) 8>&- &
}
ended() {  # $1 slot, $2 seconds
  local i; for (( i = 0; i < $2 * 10; i++ )); do [[ ! -s $D/rc$1 ]] || return 0; command sleep 0.1; done; return 1
}
requested() { local i; for (( i = 0; i < 100; i++ )); do [[ -z $(ls "$Q/req" 2>/dev/null) ]] || return 0; command sleep 0.1; done; fail "no request"; }
# The test owns the lock synchronously. Each worker closes its copy in run().
exec 8> /tmp/oma-git-merge-main.lock
hold() { flock -w 10 8 || fail "main lock unavailable"; }
free() { flock -u 8; }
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
prior=$(git --git-dir="$D/origin.git" rev-parse main)
printf '#!/bin/sh\necho refused by a rule >&2; exit 1\n' > "$D/origin.git/hooks/pre-receive"; chmod +x "$D/origin.git/hooks/pre-receive"
run 1 13 "$h13" proofs/p13.lean new "$(now)"; ended 1 100 || fail "the refused merge did not end"
is "refused push" "$(cat "$D/rc1")" 1
grep -q 'group push refused:.*refused by a rule' "$D/err1" || fail "missing hook refusal: $(tail -5 "$D/err1")"
is "main after refusal" "$(git --git-dir="$D/origin.git" rev-parse main)" "$prior"
[[ ! -e $Q/landed ]] || fail "a refused group was noted"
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

# 9. Listed in a tree here, but on no main known to be live (landed_tip_ask): one read of that file at live main, through
#    the exported gh wrapper. Nothing is asked for a file no tree here lists, nor twice in a review.
cp "$D/note" "$Q/landed"; old=$recent; mkdir -p "$D/ask/base/.github"
ask() {  # as review(), with GitHub's answer: ANSWER for proofs/p11.lean at LIVE, MAINREF for main itself
  rm -f "$D/asked"
  ( export D ANSWER="file proofs/p11.lean" LIVE=$other MAINREF="" REPO=o/r GITHUB_WORKSPACE="$D/ask"
    for kv in "$@"; do case $kv in ANSWER=*|LIVE=*|MAINREF=*|MERGER_*) export "${kv?}" ;; esac; done
    gh() { echo "$*" >> "$D/asked"; [[ $2 == "repos/o/r/contents/proofs/p11.lean?ref=$LIVE" && -n $ANSWER ]] && echo "$ANSWER"; }
    export -f gh
    verified_lint_main() { echo main >> "$D/asked"; [[ -n $MAINREF ]] && printf '%s\trefs/heads/main\n' "$MAINREF"; }
    review T0="$after" review_live_main="$other" "$@" )
}
asked() { cat "$D/asked" 2>/dev/null | wc -l | tr -d ' '; }
is "landed long before, live main read" "$(ask)" "1 $other none landedasked earlylanded"; is "calls" "$(asked)" 1
is "listed by the lint's own main only" "$(rm "$Q/landed"; ask lint_main="$live")" "1 $other none landedasked earlylanded"
is "no tree here lists it" "$(ask)" "0 $old -"; is "calls" "$(asked)" 0
cp "$D/note" "$Q/landed"
is "live main not read before" "$(ask review_live_main= MAINREF="$other")" "1 $other none landedasked earlylanded"; is "calls" "$(asked)" 2
is "live main unreadable" "$(ask review_live_main=)" "0 $old -"; is "calls, once per review" "$(asked)" 1
is "live main answers nonsense" "$(ask review_live_main= MAINREF=zz)" "0 $old -"; is "calls" "$(asked)" 1
is "gone from live main, or refused" "$(ask ANSWER=)" "0 $old -"; is "calls, once per review" "$(asked)" 1
is "a directory there" "$(ask ANSWER="dir proofs/p11.lean")" "0 $old -"
is "another file" "$(ask ANSWER="file proofs/p12.lean")" "0 $old -"
is "another commit's answer" "$(ask LIVE="$tip")" "0 $old -"
is "during the order wait" "$(ask NOTE=later)" "1 $other none landedasked orderlanded"
is "order only observed" "$(ask NOTE=later OMA_ORDER_MODE=observe)" "0 $old -"; is "calls" "$(asked)" 0
for no in MODE=replace FPATH=proofs/p14.lean WRITER_ADMISSION=use MERGER_EARLY_ON_MAIN=0 MERGER_LANDED_ASK=0 MERGER_LANDED_TIP=0; do
  is "$no" "$(ask "$no")" "0 $old -"; is "$no: calls" "$(asked)" 0
done
for word in off local; do
  echo "$word" > "$D/ask/base/.github/merger-landed-tip"; is "switch $word" "$(ask)" "0 $old -"; is "calls" "$(asked)" 0
done
is "local still uses the note" "$(ask T0="$before")" "1 $tip none earlylanded"
rm "$D/ask/base/.github/merger-landed-tip"; touch "$D/ask/budget_low"; is "budget low" "$(ask)" "0 $old -"; is "calls" "$(asked)" 0
rm "$D/ask/budget_low"
# (the intake's main is read through its own git command, tools/verdict_one.sh LINT_GIT)
is "the lint's git command" "$(rm "$Q/landed"; cd "$D/work_3"; source "$here/tools/landed_tip.sh"; export REPO=o/r
  gh() { echo "file proofs/p11.lean"; }; export -f gh
  landed_tip_ask proofs/p11.lean "$other" env GIT_ALTERNATE_OBJECT_DIRECTORIES="$D/origin.git/objects" git -C "$D/part.git" "$tip" && echo "$LANDED_TIP")" "$other"

# 10. "Already on main", but whose landing? (tools/verdict_one.sh, own_landing_rest) A pull request's own grouped push can
#     land without its confirmation. Git refused or in doubt: REST answers; no answer from either: the row is kept.
v=$here/tools/verdict_one.sh
sed -n '/^main_graph() {/,/^}/p; /^own_landing_on() {/,/^}/p; /^own_landing_rest() {/,/^}/p' "$v" > "$D/own.fn"
awk '/^      if \[ "\$MERGED" = 0 \] && \[ "\$GMRC" = 2 \]; then$/{f=1} f{print} f && /^      fi$/{exit}' "$v" > "$D/own.sh"
grep -q '^own_landing_rest() {' "$D/own.fn" && grep -q 'own_landing_rest ||' "$D/own.sh" || { echo "FAIL: own-landing block not found"; exit 1; }
O=$D/own; mkdir -p "$O"; git init -q -b main "$O/origin.git"; g() { git -C "$O/origin.git" -c user.name=t -c user.email=t@t "$@"; }
git -C "$O/origin.git" config uploadpack.allowAnySHA1InWant true; git -C "$O/origin.git" config uploadpack.allowFilter true
mkdir -p "$O/origin.git/proofs"; g commit -q --allow-empty -m start
land() {  # $1 number, $2 file, $3 subject's prefix: a merge commit with the head as second parent; prints "<merge> <head>"
  local h
  g checkout -q -b "h$1"; echo "$1" > "$O/origin.git/proofs/$2"; g add proofs; g commit -q -m "contributor's own title"; h=$(g rev-parse HEAD)
  g checkout -q main; g merge -q --no-ff -m "${3:-}p$1 (#$1)" "h$1"; echo "$(g rev-parse HEAD) $h"
}
read -r m7 h7 <<< "$(land 7 a.lean)"; read -r m8 h8 <<< "$(land 8 b.lean)"; read -r m9 h9 <<< "$(land 9 c.lean "[batch] ")"
o40=$(printf '%040x' 99)
own() {  # PR, HEAD_SHA, FPATH, then GIT=ok|refused|graph, PULL=, COMMIT=, BASE=. Prints LANDED (or -), the exit code, calls
  ( rm -rf "$O/slot"; mkdir -p "$O/slot"; cd "$O/slot"; rm -f "$O/calls"; git clone -q "file://$O/origin.git" base 2>/dev/null
    export PR=$1 HEAD_SHA=$2 FPATH=$3 REPO=o/r GITHUB_WORKSPACE=$O/slot O; shift 3; export GIT=ok PULL="" COMMIT="" BASE=""
    MERGED=0 GMRC=2 MERGE_SHA="" LANDED=""; for kv in "$@"; do export "${kv?}"; done; tick() { :; }
    [[ -z ${CTL:-} ]] || { mkdir -p base/.github; echo "$CTL" > base/.github/merger-landed-tip; }; [[ -z ${LOW:-} ]] || : > budget_low
    [[ $GIT != refused ]] || git -C base remote set-url origin "$O/none.git"
    gh() { echo "$2" >> "$O/calls"; case $2 in
      "repos/o/r/pulls/$PR") [[ -n $PULL ]] && printf '%b\n' "$PULL" ;;
      "repos/o/r/commits/${PULL#true\\t}") [[ -n $COMMIT ]] && printf '%b\n' "$COMMIT" ;;
      "repos/o/r/compare/$HEAD_SHA...main?per_page=1&page=2") [[ -n $BASE ]] && echo "$BASE" ;; *) false ;; esac; }
    export -f gh; source "$D/own.fn"
    [[ $GIT != graph ]] || main_graph() { return 1; }
    trap 'rc=$?; echo "${LANDED:--} $MERGED $rc $(cat "$O/calls" 2>/dev/null | wc -l | tr -d " ")" >&3' EXIT
    exec 3>&1; set +eu; source "$D/own.sh" > "$O/out" 2>&1; exit 0 )
}
ok="$o40 $h7\\tproofs/a.lean\\tp7 (#7)"
is "git: own landing" "$(own 7 "$h7" proofs/a.lean)" "$m7 1 0 0"
is "git: someone else's" "$(own 5 "$o40" proofs/a.lean)" "- 0 0 0"
is "git: a batch job's" "$(own 9 "$h9" proofs/c.lean)" "- 0 0 0"
for how in refused graph; do
  is "$how, REST: own landing" "$(own 7 "$h7" proofs/a.lean GIT=$how PULL="true\\t$m7" COMMIT="$ok")" "$m7 1 0 2"
  is "$how, REST: another pull request, same head" "$(own 5 "$h7" proofs/a.lean GIT=$how PULL="true\\t$m7" COMMIT="$ok")" "- 0 0 2"
  is "$how, REST: someone else's" "$(own 5 "$o40" proofs/a.lean GIT=$how PULL="false\\t$o40" BASE="$m8")" "- 0 0 2"
  is "$how, REST: a batch job's" "$(own 9 "$h9" proofs/c.lean GIT=$how PULL="true\\t$m9" COMMIT="$o40 $h9\\tproofs/c.lean\\t[batch] p9 (#9)")" "- 0 0 2"
  is "$how, head on main, not marked merged yet: later" "$(own 7 "$h7" proofs/a.lean GIT=$how PULL="false\\t$o40" BASE="$h7")" "- 0 1 2"
  is "$how, REST refused: later" "$(own 7 "$h7" proofs/a.lean GIT=$how)" "- 0 1 1"
  is "$how, commit unreadable: later" "$(own 7 "$h7" proofs/a.lean GIT=$how PULL="true\\t$m7")" "- 0 1 2"
  is "$how, compare refused: later" "$(own 7 "$h7" proofs/a.lean GIT=$how PULL="false\\t-")" "- 0 1 2"
  is "$how, another file too: later" "$(own 7 "$h7" proofs/a.lean GIT=$how PULL="true\\t$m7" COMMIT="$o40 $h7\\tproofs/a.lean|x\\tp7 (#7)")" "- 0 1 2"
  is "$how, another head: later" "$(own 7 "$h7" proofs/a.lean GIT=$how PULL="true\\t$m7" COMMIT="$o40 $h8\\tproofs/a.lean\\tp7 (#7)")" "- 0 1 2"
done
# Switched off, or with the API budget low, nothing is asked over REST and the row waits: it is not known whose landing it was.
for how in refused graph; do
  for off in MERGER_EARLY_ON_MAIN=0 MERGER_LANDED_TIP=0 MERGER_LANDED_ASK=0 CTL=off CTL=local; do is "$how, $off" "$(own 7 "$h7" proofs/a.lean GIT=$how "$off" PULL="true\\t$m7" COMMIT="$ok")" "- 0 1 0"; done
  is "$how, budget low: later" "$(own 7 "$h7" proofs/a.lean GIT=$how LOW=1 PULL="true\\t$m7" COMMIT="$ok")" "- 0 1 0"
done
is "switched off, git: own landing" "$(own 7 "$h7" proofs/a.lean CTL=off)" "$m7 1 0 0"
is "git: titled so, but another file: REST decides" "$(own 7 "$h7" proofs/z.lean)" "- 0 1 1"
echo "test_landed_tip: ok"
