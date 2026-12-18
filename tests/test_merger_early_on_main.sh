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
# The rest of the review: no order wait, no writer guard, no git merge; the rule outcome "already on main".
v="$root/tools/verdict_one.sh"
grep -q '^    if (( ! ${EARLY_ON_MAIN:-0} )) && \[\[ -n ${OMA_ORDER_TICKET:-} && ${OMA_ORDER_MODE:-off} != off \]\]; then$' "$v"
grep -q '^    if (( ! ${EARLY_ON_MAIN:-0} )) && \[\[ ${PUBLISHER_MODE:-} != use && -n ${OMA_WRITER_TURN:-}' "$v"
grep -q '^      (( ! ${EARLY_ON_MAIN:-0} )) || GMRC=2$' "$v"
grep -A2 '^        if (( ${EARLY_ON_MAIN:-0} )); then$' "$v" | grep -q 'elif GM="$(gitmerge)"'
echo "test_merger_early_on_main: ok"
