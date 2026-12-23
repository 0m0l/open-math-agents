#!/usr/bin/env bash
# Main's cached clone (batch-pr.yml "Main's clone from the cache", the loop's shards and the site lanes): the clone a job
# restored from the cache oma-ws-v1-*, checked, then brought up to main with an incremental fetch.
#   WS=<clone> URL=https://github.com/<repository> RESTORED=<matched key> TODAY=<UTC day> GITHUB_OUTPUT=<file> \
#     bash tools/ws_cache_fetch.sh
# Two separate questions (19 Dec, run 50524798446: both under one condition, so every fetch refused with a 429 threw a
# good clone away, and the full clones started instead timed out twice under the same 429s, exit 124):
# 1. Is it the clone the next step makes, and intact? URL as its origin, a blob-less partial clone of main alone, not
#    shallow, HEAD on main, no index; at most 2 days old (a skipped day's save leaves an old entry pinned) and at most 30
#    packs (gc is off, each day's save adds one); main's tip a commit with its whole tree readable, main's first-parent history
#    read end to end, all with no network (GIT_NO_LAZY_FETCH: a commit or tree missing from a blob-less clone is damage,
#    never fetched one object at a time). If not: no output, and the next step removes it and clones afresh.
# 2. Main's new commits: an incremental fetch (protocol v2, the clone's own blob:none filter, main alone, no tags,
#    --negotiation-tip=refs/remotes/origin/main). A failed fetch (an HTTP 429 "heavy server load", a 5xx, a timeout,
#    anything) NEVER means a new clone: tried again after 60, 120 and 240 s (each up to half more, at random, or what GitHub
#    asks for: git_wait, tools/batch_lib.sh) while WS_FETCH_BUDGET (540) s from the start last, each try cut off after
#    WS_FETCH_TIMEOUT (180) s or at the budget's end; no try starts with under 30 s of it left. If none goes through,
#    the clone is KEPT as it is, at most 2 days behind (ok=1 and stale=1): what reads or lands on main fetches main
#    itself already (tools/batch_lib.sh build_open_paths' fetch, then main as already fetched here; a landing's fetch by
#    id), and a stale clone is far cheaper than a 30-minute clone that ends in a timeout. Its main is not saved to the
#    cache under today's key (batch-pr.yml "Room for main's cached clone": not after stale=1).
# Exactly one line "ws-cache=<case>" in the log, to count them: fetch-ok (the first try), fetch-retried-ok, stale-kept,
# damaged (the clone not intact: cloned again), unusable (nothing restored, too old, too many packs, not that clone:
# cloned again). Never fails the step (exit 0).
set -uo pipefail
source "${BASH_SOURCE[0]%/*}/batch_lib.sh"   # (git_told, git_wait)
say() { echo "main's cached clone (${RESTORED:-?}): ws-cache=$*"; }
out() { [[ -n ${GITHUB_OUTPUT:-} ]] && echo "$1" >> "$GITHUB_OUTPUT"; return 0; }
num() { [[ ${1:-} =~ ^[0-9]{1,10}$ ]] && echo $(( 10#$1 )) || echo "$2"; }
# (one line of git's error for the log: its last non-empty line, no control characters, no workflow command)
oneline() { grep -v '^[[:space:]]*$' "$1" 2>/dev/null | tail -1 | tr -d '\000-\037' | sed 's/::/: :/g' | cut -c1-200; }
unusable() { echo "::notice title=batch-pr::main's cached clone (${RESTORED:-?}): $1: cloned again"; say "unusable ($1)"; exit 0; }
damaged() { echo "::warning title=batch-pr::main's cached clone (${RESTORED:-?}) is damaged ($1): cloned again"; say "damaged ($1)"; exit 0; }
WS=${WS:-}; URL=${URL:-}
[[ -n $WS && -d $WS/.git ]] || unusable "nothing restored"
[[ $URL =~ ^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] || unusable "no repository URL ('$URL')"
day=${RESTORED#oma-ws-v1-}; d0=0; d1=0
[[ $day =~ ^[0-9]{8}$ ]] && d0=$(date -u -d "$day" +%s 2>/dev/null) && d1=$(date -u -d "${TODAY:-}" +%s 2>/dev/null) || d0=0
(( d0 != 0 && d1 - d0 <= 2 * 86400 )) || unusable "over 2 days old"
packs=$(find "$WS/.git/objects/pack" -maxdepth 1 -name '*.pack' 2>/dev/null | wc -l) || packs=999
(( packs <= 30 )) || unusable "$packs packs"
# (every read and ref update of the clone itself: local only, never a lazy fetch from GitHub, and bounded)
g() { GIT_NO_LAZY_FETCH=1 timeout -k 10 60 git -C "$WS" -c gc.auto=0 -c maintenance.auto=false "$@"; }
[[ $(g remote get-url origin 2>/dev/null) == "$URL" && $(g config remote.origin.promisor) == true &&
   $(g config remote.origin.partialclonefilter) == blob:none && $(g rev-parse --is-shallow-repository 2>/dev/null) == false &&
   $(g symbolic-ref -q HEAD) == refs/heads/main && ! -e $WS/.git/index ]] ||
  damaged "not the clone the next step makes: origin, filter, shallow, HEAD or index"
# 1. intact, with no network
old=$(g rev-parse -q --verify 'refs/remotes/origin/main^{commit}' 2>/dev/null) || damaged "refs/remotes/origin/main is not a commit"
# (main's whole tree, every subtree read: a blob-less clone holds them all; blobs are listed, never read)
GIT_NO_LAZY_FETCH=1 timeout -k 10 90 git -C "$WS" ls-tree -r -t --full-tree "$old" > /dev/null 2>&1 || damaged "the tree of $old cannot be read"
history() { GIT_NO_LAZY_FETCH=1 timeout -k 10 150 git -C "$WS" rev-list --first-parent --count "$1" 2>/dev/null; }
n=$(history "$old") && [[ $n =~ ^[0-9]+$ ]] || damaged "the history of $old cannot be read"
# 2. main's new commits
t0=$(date +%s); deadline=$(( t0 + $(num "${WS_FETCH_BUDGET:-}" 540) ))
cap=$(num "${WS_FETCH_TIMEOUT:-}" 180); (( cap >= 30 )) || cap=30
err=$(mktemp); trap 'rm -f "$err"' EXIT
tries=4; t=0; line=""
while :; do
  t=$(( t + 1 )); l=$(( deadline - $(date +%s) )); ft=$cap; (( l < ft )) && ft=$l; (( ft >= 30 )) || ft=30
  rc=0; : > "$err"
  git_told "$err" timeout -k 20 "$ft" git -C "$WS" -c gc.auto=0 -c maintenance.auto=false -c protocol.version=2 fetch -q --no-tags \
    --negotiation-tip=refs/remotes/origin/main origin "+refs/heads/main:refs/remotes/origin/main" 2> /dev/null || rc=$?
  (( rc == 0 )) && break
  line=$(oneline "$err"); [[ -n $line ]] || line="no message"
  (( rc == 124 || rc == 137 )) && line="cut off after ${ft}s; $line"
  (( t < tries )) || break
  s=$(git_wait "$t" "$err" 60 "$(( deadline - 25 ))") || break
  l=$(( deadline - $(date +%s) ))
  echo "main's cached clone (${RESTORED:-?}): fetch try $t failed (exit $rc: $line); try $(( t + 1 )) in ${s}s (${l}s of the budget left)"
  sleep "$s"
done
if (( rc != 0 )); then
  # (kept as it is: main where the cache left it, read end to end above)
  g update-ref refs/heads/main "$old" || damaged "main cannot be set to $old"
  out stale=1; out ok=1   # (stale first: a step killed between the two never leaves ok=1 alone, saved as today's)
  echo "::warning title=batch-pr::main's cached clone ($RESTORED) kept STALE at $old ($n first-parent commits): main could not be fetched in $t tries over $(( $(date +%s) - t0 ))s (last: exit $rc, $line)"
  say "stale-kept ($t tries)"; exit 0
fi
tip=$(g rev-parse -q --verify 'refs/remotes/origin/main^{commit}') && g update-ref refs/heads/main "$tip" || damaged "main's fetched tip cannot be read"
n=$(history refs/heads/main) && [[ $n =~ ^[0-9]+$ ]] || damaged "the history of $tip cannot be read"
out ok=1
echo "main's cached clone ($RESTORED): fetched to $tip ($n first-parent commits, $packs packs, fetch try $t)"
if (( t == 1 )); then say "fetch-ok"; else say "fetch-retried-ok ($t tries)"; fi
