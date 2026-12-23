#!/usr/bin/env bash
# The kept file lists of the open batches' map (tools/batch_lib.sh) when GitHub refuses Git: a new job, whose clone has
# main only, uses those that are right for the head whatever main it is read on, with the switch
# .github/batch-map-rest-main on, off or absent. Offline: local repositories, REST replaced by a function.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_AUTHOR_DATE=2026-12-01T00:00:00Z GIT_COMMITTER_DATE=2026-12-01T00:00:00Z
export REPO=o/r BATCH_MAP_MAIN_TRIES=1 BATCH_MAP_RETRY_SLEEP=0 BATCH_HEADS_SHARE=0 BATCH_MAP_REST=0
unset ROOT GITHUB_TOKEN GH_TOKEN BATCH_MAP_REST_MAIN_JOB BATCH_MAIN_REF GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_NO_LAZY_FETCH
export KEPT_REAL_GIT=${KEPT_REAL_GIT:-$(command -v git)} FETCHES=$T/fetches
mkdir -p "$T/bin" "$T/src/.github"
cat > "$T/bin/git" <<'W'
#!/usr/bin/env bash
if [[ " $* " == *' fetch '* ]]; then
  [[ " $* " == *refs/pull/* ]] && kind=heads || kind=main
  echo "$kind" >> "$FETCHES"
  if [[ " ${REFUSE:-} " == *" $kind "* ]]; then echo 'fatal: The requested URL returned error: 429' >&2; exit 128; fi
fi
exec "$KEPT_REAL_GIT" "$@"
W
printf '#!/bin/sh\nexit 99\n' > "$T/bin/gh"; cp "$T/bin/gh" "$T/bin/curl"; chmod +x "$T/bin/"*; export PATH="$T/bin:$PATH"
fail() { echo "FAIL kept lists (switch ${KEPT_SWITCH:-on}): $*" >&2; exit 1; }
g() { "$KEPT_REAL_GIT" -C "$T/src" "$@"; }
c() { g add -A; g commit -qm "$1"; }
head_of() { g update-ref "refs/pull/$1/head" HEAD; echo "$1 u$1 2026-12-01T00:00:00Z" >> "$T/q"; }
g init -qb main
case ${KEPT_SWITCH:-on} in on|off) echo "${KEPT_SWITCH:-on}" > "$T/src/.github/batch-map-rest-main" ;; esac
echo X > "$T/src/p"; c A; A=$(g rev-parse HEAD); echo b > "$T/src/b"; c B
for n in 101 102 103; do g checkout -qb "b$n" "$A"; echo "$n" > "$T/src/f$n"; c "$n"; head_of "$n"; done      # one commit
g checkout -qb b104 "$A"; echo s > "$T/src/s104"; c s; echo r > "$T/src/r104"; c r; head_of 104                 # two, each its file
g checkout -qb C "$A"; g rm -q p; echo q > "$T/src/q"; c C                                                       # p removed,
g checkout -qb b105 C; echo X > "$T/src/p"; c restore; head_of 105                                               # then put back
g checkout -q main

source "$here/tools/batch_lib.sh"
_open_heads_publish() { :; }; _open_map_publish() { :; }
_bop_rest_on() { [[ ${REST_HEADS:-0} == 1 ]]; }
_bop_rest() {  # as the real reader: the commit (its trees not all here) and the list that gives the head's own tree
  local directory=$2 main=$3 objects=$4 files=$5 n sha mb
  while read -r n sha; do
    g cat-file commit "$sha" | GIT_OBJECT_DIRECTORY="$objects" git -C "$directory" hash-object -t commit -w --stdin > /dev/null
    mb=$(g merge-base "$main" "$sha"); { echo "$mb"; g diff --name-only --no-renames "$mb" "$sha"; } > "$files/$sha"
    rn=$((rn + 1)); rcalls=$((rcalls + 1))
  done
}
job() { "$KEPT_REAL_GIT" clone -q --no-local --single-branch "$T/src" "$T/$1"; }   # a job's clone: main, no head
map() {  # <clone> <keep> [VAR=value ...]
  local w=$1 k=$2; shift 2; : > "$FETCHES"
  (for x in "$@"; do export "${x?}"; done; export WS=$T/$w BATCH_MAP_KEEP=$T/$k; build_open_paths "$T/q" "$T/m" ${NEEDED:+"$NEEDED"}) > /dev/null 2> "$T/err" || { cat "$T/err" >&2; fail "map $w"; }
}
held() { cut -f1,2 "$T/m" | LC_ALL=C sort | tr '\t' : | paste -sd' ' -; }
unread() { sort -un "$T/m.missing" | paste -sd' ' -; }
said() { grep -qF -- "$1" "$T/err" || { cat "$T/err" >&2; fail "$2"; }; }
sha() { g rev-parse "refs/pull/$1/head"; }
v3() {  # the keep as the version before this one leaves it: version 3, .exact without a main, no .whole
  local f; rm -f "$T/$1/.whole"
  for f in "$T/$1"/[0-9a-f]*; do sed -i '1s/^oma-open-map 5 \([0-9a-f]* [0-9]* [0-9]*\) .*/oma-open-map 3 \1/' "$f"; done
  cut -d' ' -f1,2 "$T/$1/.exact" > "$T/x"; mv "$T/x" "$T/$1/.exact"
}
all='f101:101 f102:102 f103:103 p:105 q:105 r104:104 s104:104'
most='f101:101 f102:102 f103:103 r104:104 s104:104'

# the fresh map (105's list is q alone: p is as on its merge-base), then a new job where Git refuses main and heads
job w1; map w1 keep; [[ $(held) == "f101:101 f102:102 f103:103 q:105 r104:104 s104:104" && -z $(unread) ]] || fail "fresh: $(held) / $(unread)"
[[ $(grep -c . "$T/keep/.whole") == 2 ]] || fail ".whole: $(cat "$T/keep/.whole")"
grep -qx "$(_bop_whole_record "$T/keep" "$(sha 104)" "$A" yes)" "$T/keep/.whole" &&
  grep -qx "$(_bop_whole_record "$T/keep" "$(sha 105)" "$A" no)" "$T/keep/.whole" || fail ".whole: $(cat "$T/keep/.whole")"
job w2; map w2 keep "REFUSE=main heads"
[[ $(held) == "$most" && $(unread) == 105 ]] || fail "refused: $(held) / $(unread)"
said '4 heads from the kept file lists, 0 read now' 'refused: not from the kept lists'
# main alone refused: 105 read with every path of its commits
rm -f "$T/keep/.throttled"; map w2 keep "REFUSE=main"; [[ $(held) == "$all" && -z $(unread) ]] || fail "main refused: $(held) / $(unread)"
echo 'kept lists: used for a new job while Git refuses main and heads; a hidden restore stays unread, or is read whole'

# the lists of the version before: used as they are; those of several commits checked on the next fresh map, in one fetch
cp -a "$T/keep" "$T/old"; map w1 old; v3 old; cp -a "$T/old" "$T/old2"; cp -a "$T/old" "$T/old3"; cp -a "$T/old" "$T/old4"
job w3; map w3 old "REFUSE=main heads"; [[ $(held) == 'f101:101 f102:102 f103:103' && $(unread) == '104 105' ]] || fail "version 3, refused: $(held) / $(unread)"
job w4; map w4 old2 BATCH_MAP_WHOLE_MAX=0
said '5 heads from the kept file lists, 0 read now' 'version 3 read again on a fetched main'; ! grep -q heads "$FETCHES" || fail 'heads fetched with BATCH_MAP_WHOLE_MAX=0'
map w4 old2; said '5 heads from the kept file lists, 0 read now' 'version 3 read again'
[[ $(grep -c heads "$FETCHES") == 1 && $(grep -c . "$T/old2/.whole") == 2 ]] || fail "not checked in one fetch: $(cat "$FETCHES" "$T/old2/.whole")"
map w4 old2; ! grep -q heads "$FETCHES" || fail 'checked twice'
job w5; map w5 old2 "REFUSE=main heads"; [[ $(held) == "$most" && $(unread) == 105 ]] || fail "version 3 checked, refused: $(held) / $(unread)"
# that fetch refused: this map is whole all the same, and the pause begins
job w6; map w6 old3 "REFUSE=heads"; [[ -z $(unread) && $(cut -f2 "$T/m" | sort -u | wc -l) == 5 && ! -e $T/m.partial ]] || fail "the check refused: $(held) / $(unread)"
[[ -s $T/old3/.throttled ]] || fail 'the refusal not noted'
map w6 old3; ! grep -q heads "$FETCHES" || fail 'fetched during the pause'
# a site claim (its files as the third argument) has its deadline: nothing asked for beside its map
echo proofs/z.lean > "$T/needed"; job w7; map w7 old4 NEEDED="$T/needed"
[[ -z $(unread) ]] && ! grep -q heads "$FETCHES" || fail "a site claim: $(unread) / $(cat "$FETCHES")"
echo 'kept lists of the version before: used, checked once, in one fetch, never while Git refuses'

# damaged or foreign lines certify nothing
printf '%s %s\n%s\n%s %s x\n' "$(sha 104)" "$(sha 105)" "$(sha 104)" "$(sha 105)" "$A" > "$T/old/.whole"
rm -f "$T/old/.throttled"; job w8; map w8 old "REFUSE=main heads"; [[ $(unread) == '104 105' ]] || fail "a damaged .whole: $(unread)"
(WS=$T/w5 BATCH_MAP_KEEP=$T/old2 prune_open_map > /dev/null); [[ -s $T/old2/.whole ]] || fail 'pruned'

# the switch turned the other way: no head read again
g checkout -q main
mkdir -p "$T/src/.github"
if [[ ${KEPT_SWITCH:-on} == on ]]; then g rm -q .github/batch-map-rest-main; else echo on > "$T/src/.github/batch-map-rest-main"; fi; c switch
map w1 keep; map w1 keep; cp -a "$T/keep" "$T/keep2"
mkdir -p "$T/src/.github"
if [[ ${KEPT_SWITCH:-on} == on ]]; then echo on > "$T/src/.github/batch-map-rest-main"; else g rm -q .github/batch-map-rest-main; fi; c back
map w1 keep; said '5 heads from the kept file lists, 0 read now' 'switch turned: heads read again'
echo 'switch turned on or off: the kept lists stay'

# a head read over REST on a main not fetched: one commit, so its list is used and kept; no tree of it is here
printf '107 u107 2026-12-01T00:00:00Z\n' > "$T/q"; g checkout -qb b107 "$A"; echo z > "$T/src/z"; c z; g update-ref refs/pull/107/head HEAD; g checkout -q main
job w9; map w9 rest "REFUSE=main heads" REST_HEADS=1; [[ $(held) == z:107 && -z $(unread) ]] || { cat "$T/err"; fail "over REST: $(held) / $(unread)"; }
job w10; rm -f "$T/rest/.throttled"; map w10 rest "REFUSE=main heads"; [[ $(held) == z:107 ]] || fail "over REST, kept: $(held) / $(unread)"
# landed: main has its commit, so its kept list is not used
g merge -q --no-ff -m land b107; job w11; map w11 rest "REFUSE=main heads"; [[ -z $(held) ]] || fail "landed: $(held)"
echo "kept lists on a main not fetched: all checks passed (switch ${KEPT_SWITCH:-on})"
if [[ ${KEPT_SWITCH:-on} == on ]]; then KEPT_SWITCH=off bash "$0"; KEPT_SWITCH=absent bash "$0"; fi
