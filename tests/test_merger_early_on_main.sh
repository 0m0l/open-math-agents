#!/usr/bin/env bash
# An accepted new file that the main read for lint already lists ends as "already on main" without the file-order
# wait or a group turn (tools/verdict_one.sh, EARLY_ON_MAIN). Only an exact listing counts; a replacement, a missing
# tree, a durable-writer offer or MERGER_EARLY_ON_MAIN=0 takes the usual path.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
awk '/^    EARLY_ON_MAIN=0$/{f=1} f && /tick orderstart/{exit} f{print}' "$root/tools/verdict_one.sh" | sed '$d' > "$D/block.sh"
grep -q 'tick earlyonmain' "$D/block.sh"
git init -q -b main "$D/base"; mkdir -p "$D/base/proofs"
echo a > "$D/base/proofs/on.lean"; git -C "$D/base" add -A; git -C "$D/base" commit -qm one
main=$(git -C "$D/base" rev-parse HEAD)
live_main_api() { return 1; }   # (the live main is asked in the second part below)
early() {  # $1 FPATH; remaining args: VAR=value overrides. Prints EARLY_ON_MAIN and what the ticket published.
  ( cd "$D"; rm -f ticket.path; ticks=""
    tick() { ticks+=" $1"; }
    FPATH=$1; shift
    MODE=new lint_main=$main lint_main_live=1 WRITER_ADMISSION="" OMA_ORDER_TICKET="$D/ticket" GITHUB_WORKSPACE="$D/ws"
    for kv in "$@"; do eval "$kv"; done
    source "$D/block.sh"
    printf '%s %s%s\n' "$EARLY_ON_MAIN" "$(cat ticket.path 2>/dev/null || echo -)" "$ticks" )
}
mkdir -p "$D/ws"
[[ $(early proofs/on.lean) == "1 none earlyonmain" ]]
[[ $(early proofs/off.lean) == "0 -" ]]
[[ $(early proofs/o.lean) == "0 -" ]]
[[ $(early proofs/on.lean MODE=replace) == "0 -" ]]
[[ $(early proofs/on.lean lint_main=) == "0 -" ]]
# the runner's recent (not live) main: a file it lists may have left main since (13 Dec)
[[ $(early proofs/on.lean lint_main_live=0) == "0 -" ]]
[[ $(early proofs/on.lean WRITER_ADMISSION=use) == "0 -" ]]
[[ $(early proofs/on.lean MERGER_EARLY_ON_MAIN=0) == "0 -" ]]
[[ $(early proofs/on.lean lint_main=$(printf '%040x' 7)) == "0 -" ]]
touch "$D/ws/writer-block-main"
[[ $(early proofs/on.lean OMA_DEDICATED_WRITER_STORE=1) == "0 -" ]]
[[ $(early proofs/on.lean) == "1 none earlyonmain" ]]
rm "$D/ws/writer-block-main"
# Without an order ticket it still decides early.
[[ $(early proofs/on.lean OMA_ORDER_TICKET=) == "1 - earlyonmain" ]]
# A main that is not live lists the file: the live main is asked (its commit from the API, never through Git), and only
# "file <path>" at that exact commit decides. Any doubt, or a switch off: the usual path.
sed -n '/^live_main_api() {/,/^}/p' "$root/tools/verdict_one.sh" > "$D/api.sh"
live=$(printf '%040x' 42)
mkdir -p "$D/ws/base/.github" "$D/base/tools"; echo on > "$D/ws/base/.github/merger-api-refs"
cat > "$D/base/tools/verify_writer_head.py" <<'PY'
import os, sys
assert sys.argv[1:] == ["--api-refs", "refs/heads/main"]
open("api.log", "a").close()
if not os.environ["ROW"]: sys.exit(1)
print(os.environ["ROW"])
PY
recent() {  # as early, on the runner's recent main; prints EARLY_ON_MAIN, lint_main (R: unchanged), the ticket, ticks
  ( cd "$D"; rm -f ticket.path gh.log api.log; ticks=""
    tick() { ticks+=" $1"; }
    gh() { echo "$*" >> gh.log; [[ $2 == "repos/o/r/contents/$ENC?ref=$live" && -n $ANSWER ]] && printf '%s\n' "$ANSWER"; }
    export -f gh; source "$D/api.sh"
    main_graph() { [[ $1 == "$live" && $GRAPH == ok ]]; }   # its commits: the pull request's own landing is found there
    FPATH=$1; shift
    export live ENC=$FPATH ANSWER="file $FPATH" ROW="$live"$'\t'refs/heads/main GRAPH=ok
    MODE=new lint_main=$main lint_main_live=0 WRITER_ADMISSION="" REPO=o/r OMA_ORDER_TICKET="$D/ticket" GITHUB_WORKSPACE="$D/ws"
    LINT_GIT=(git)
    for kv in "$@"; do printf -v "${kv%%=*}" '%s' "${kv#*=}"; done
    source "$D/block.sh"
    [[ $lint_main != "$main" ]] || lint_main=R
    printf '%s %s %s%s\n' "$EARLY_ON_MAIN" "$lint_main" "$(cat ticket.path 2>/dev/null || echo -)" "$ticks" )
}
asked() { if [[ -s $D/gh.log ]]; then echo yes; else echo no; fi; }
# A local listing at the live commit this review read wins before either remote lookup.
[[ $(recent proofs/on.lean review_live_main="$main") == "1 R none earlylanded" && ! -e $D/api.log && $(asked) == no ]]
[[ $(recent proofs/on.lean) == "1 $live none earlyliveonmain" ]]
[[ $(recent proofs/on.lean ANSWER=) == "0 R -" && $(asked) == yes ]]                        # gone from the live main, or no answer
[[ $(recent proofs/on.lean ANSWER="dir proofs/on.lean") == "0 R -" ]]
[[ $(recent proofs/on.lean ANSWER="file proofs/other.lean") == "0 R -" ]]
[[ $(recent proofs/on.lean GRAPH=unreadable) == "0 R -" ]]       # its own landing could not be ruled out
[[ $(recent proofs/on.lean ROW=) == "0 R -" && $(asked) == no ]]                            # live main unreadable
[[ $(recent proofs/on.lean ROW="zz"$'\t'refs/heads/main) == "0 R -" && $(asked) == no ]]
[[ $(recent proofs/off.lean) == "0 R -" && $(asked) == no ]]                                # not listed: nothing is asked
for skip in MODE=replace WRITER_ADMISSION=use MERGER_EARLY_ON_MAIN=0 lint_main=; do
  [[ $(recent proofs/on.lean "$skip") == "0 "*"-" && $(asked) == no ]] || { echo "skip $skip"; exit 1; }
done
touch "$D/ws/budget_low"; [[ $(recent proofs/on.lean) == "0 R -" && $(asked) == no ]]; rm "$D/ws/budget_low"
touch "$D/ws/writer-block-main"; [[ $(recent proofs/on.lean OMA_DEDICATED_WRITER_STORE=1) == "0 R -" && $(asked) == no ]]; rm "$D/ws/writer-block-main"
echo off > "$D/ws/base/.github/merger-post-order-on-main"; [[ $(recent proofs/on.lean) == "0 R -" && $(asked) == no ]]; rm "$D/ws/base/.github/merger-post-order-on-main"
echo off > "$D/ws/base/.github/merger-api-refs"; [[ $(recent proofs/on.lean) == "0 R -" && $(asked) == no ]]; echo on > "$D/ws/base/.github/merger-api-refs"
# landed_tip_ask already tried the exact path. A refusal must not trigger a second live lookup.
cp "$root/tools/landed_tip.sh" "$D/base/tools/"
[[ $(recent proofs/on.lean OMA_LANDED_NOTE="$D/no-note" review_live_main="$live" ANSWER=) == "0 R -" ]]
[[ ! -e $D/api.log && $(grep -c 'contents/' "$D/gh.log") == 1 ]]
# The rest of the review: no order wait, no writer guard, no git merge; the rule outcome "already on main".
v="$root/tools/verdict_one.sh"
grep -q '^    if (( ! ${EARLY_ON_MAIN:-0} )) && \[\[ -n ${OMA_ORDER_TICKET:-} && ${OMA_ORDER_MODE:-off} != off \]\]; then$' "$v"
grep -q '^    if (( ! ${EARLY_ON_MAIN:-0} )) && \[\[ ${PUBLISHER_MODE:-} != use && -n ${OMA_WRITER_TURN:-}' "$v"
grep -q '^      (( ! ${EARLY_ON_MAIN:-0} )) || GMRC=2$' "$v"
grep -A2 '^        if (( ${EARLY_ON_MAIN:-0} )); then$' "$v" | grep -q 'elif GM="$(gitmerge)"'
# The early answer still has to distinguish another author's landing from our own.
sed -n '/^      if \[ "\$MERGED" = 0 \] && \[ "\$GMRC" = 2 \]; then$/,/^      fi$/p' "$v" > "$D/landing.sh"
landing() (
  cd "$D"; rm -f rest
  fault=$1 EARLY_ON_MAIN=1 lint_main=$live GMRC=2 MERGED=0 PR=12 HEAD_SHA=$main FPATH=proofs/on.lean HEAD_GRAPH=graph
  own_landing_on() { return 0; }
  own_landing_rest() { touch rest; return 2; }
  main_graph() { [[ $1 == "$live" && $fault != graph ]]; }
  timeout() {
    if [[ " $* " == *" ls-remote "* ]]; then printf '%s\trefs/heads/main\n' "$live"; return; fi
    [[ " $* " == *" fetch "* && $fault != fetch ]]
  }
  git() {
    case " $* " in
      *" log "*)
        if [[ $fault == other ]]; then echo "another PR"; return; fi
        printf '%s\t%s %s\tproof (#12)\n' "$live" "$main" "$HEAD_SHA"
        [[ $fault != log ]] ;;   # even partial output cannot authorize a verdict
      *" diff "*)
        [[ $fault != diff ]] || return 128
        if [[ $fault == wrong_path ]]; then echo proofs/other.lean; else echo "$FPATH"; fi ;;
      *) return 128 ;;
    esac
  }
  source "$D/landing.sh"
  echo "merged=$MERGED"
)
[[ $(landing ok) == *"merged=1" && $(landing other) == *"merged=0" ]]
for error in diff wrong_path log graph fetch; do
  rc=0; landing "$error" > "$D/result" 2>&1 || rc=$?
  [[ $rc == 1 && -f $D/rest ]] || { echo "expected a retry for $error"; cat "$D/result"; exit 1; }
done
echo "test_merger_early_on_main: ok"
