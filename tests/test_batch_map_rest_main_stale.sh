#!/usr/bin/env bash
# Offline stale-main regressions: local repositories and file-backed head REST.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_AUTHOR_DATE=2026-12-01T00:00:00Z GIT_COMMITTER_DATE=2026-12-01T00:00:00Z
export REPO=o/r BATCH_MAP_MAIN_TRIES=1 BATCH_MAP_RETRY_SLEEP=0 BATCH_HEADS_SHARE=0 BATCH_MAP_REST=0
export BATCH_MAP_REST_MAIN_SECONDS=5
unset ROOT GITHUB_TOKEN GH_TOKEN BATCH_MAP_REST_MAIN_JOB BATCH_MAIN_REF GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_NO_LAZY_FETCH
export STALE_FIXTURE=$T STALE_REAL_GIT=${STALE_REAL_GIT:-$(command -v git)}
mkdir -p "$T/bin" "$T/src"
cat > "$T/bin/git" <<'WRAP'
#!/usr/bin/env bash
case " $* " in
  *https:*|*http:*) echo 'network forbidden in stale fixture' >&2; exit 99 ;;
  *' fetch '*'+refs/heads/main:'*)
    [[ ${STALE_MAIN_FAIL:-1} == 0 ]] || { echo 'fatal: main unavailable (fixture)' >&2; exit 128; } ;;
  *' fetch '*refs/pull/103/head*)
    [[ ${STALE_HEAD_FAIL:-0} == 0 ]] || { echo 'fatal: head unavailable (fixture)' >&2; exit 128; } ;;
esac
exec "$STALE_REAL_GIT" "$@"
WRAP
cat > "$T/bin/gh" <<'WRAP'
#!/usr/bin/env bash
echo 'unexpected gh in stale fixture' >&2
exit 99
WRAP
cp "$T/bin/gh" "$T/bin/curl"
chmod +x "$T/bin/"*; export PATH="$T/bin:$PATH"
fail() { echo "FAIL stale main: $*" >&2; exit 1; }
g() { "$STALE_REAL_GIT" -C "$T/src" "$@"; }
commit() { g add -A; g commit -qm "$1"; }
g init -qb main
mkdir -p "$T/src/.github"
case ${STALE_SWITCH:-on} in
  on|off) printf '%s\n' "${STALE_SWITCH:-on}" > "$T/src/.github/batch-map-rest-main" ;;
  absent) : ;;
esac
printf 'X\n' > "$T/src/p"; commit A; A=$(g rev-parse HEAD)
printf 'o\n' > "$T/src/o"; commit O; O=$(g rev-parse HEAD)
"$STALE_REAL_GIT" clone -q --no-local "$T/src" "$T/seed"
g checkout -qb C "$A"; g rm -q p; printf 'q\n' > "$T/src/q"; commit C; C=$(g rev-parse HEAD)
g checkout -qb B1 "$C"; printf 'X\n' > "$T/src/p"; commit B1; B1=$(g rev-parse HEAD)
g checkout -qb B2 "$C"; printf 'X\n' > "$T/src/p"; commit B2; B2=$(g rev-parse HEAD)
g update-ref refs/pull/101/head "$B1"; g update-ref refs/pull/102/head "$B2"
printf '101 alice 2026-12-01T00:00:00Z\n102 bob 2026-12-02T00:00:00Z\n' > "$T/q"
source "$here/tools/batch_lib.sh"
_open_heads_publish() { :; }
_open_map_publish() { printf '%s\n' "$1" >> "$T/published"; }
_bop_rest_on() { [[ ${STALE_REST_HEADS:-0} == 1 ]]; }
_bop_rest() {
  [[ $1 == files ]] || fail 'unexpected REST heads lookup'
  local directory=$2 main=$3 objects=$4 files=$5 n sha
  while read -r n sha; do
    printf '%s %s\n' "$sha" "$main" >> "$T/rest-head-reads"
    # The same verified raw commit the real head reader would retain; its tree
    # need not be here when this head is rejected on mb == stale main.
    g cat-file commit "$sha" | GIT_OBJECT_DIRECTORY="$objects" git -C "$directory" hash-object -t commit -w --stdin > /dev/null
    printf '%s\nr\n' "$O" > "$files/$sha"
    rn=$((rn + 1)); rcalls=$((rcalls + 1))
  done
}
new() { cp -a "$T/seed" "$T/$1"; mkdir -p "$T/$1.keep" "$T/$1.out"; }
map() {
  local label=$1
  (export WS=$T/$label BATCH_MAP_KEEP=$T/$label.keep; build_open_paths "$T/q" "$T/$label.out/map") > "$T/$label.stdout" 2> "$T/$label.stderr"
}
paths() { cut -f1 "$T/$1.out/map" | LC_ALL=C sort -u | paste -sd' ' -; }

# Warm the REAL exact cache on O before C lands. A certificate for (B1,A,O)
# still says only q after remote main merges C, even while known == map main == O.
g checkout -q main
new warm
STALE_MAIN_FAIL=0 map warm || fail 'warm O map'
[[ $(paths warm) == q ]] || fail 'warm exact counterexample must initially hide p'
[[ -s $T/warm.keep/.exact ]] || fail 'warm exact cache not certified'
[[ $(WS=$T/warm _bop_main_known "$O") == "$O" ]] || fail 'warm known main is not O'
g merge -q --no-ff -m N "$C"; N=$(g rev-parse HEAD)
rm -f "$T/published"
map warm || fail 'warm exact stale fallback'
[[ $(WS=$T/warm _bop_main_known "$O") == "$O" ]] || fail 'counterexample learned newer main'
[[ $(paths warm) == 'p q' && ! -e $T/published ]] || fail 'warm exact entry bypassed union'
[[ $(WS=$T/warm open_blocker_first "$T/warm.out/map" p 101 102) == 101 ]] || fail 'warm-cache B2 passed B1'
[[ $(head -n1 "$T/warm.keep/$B1") == "oma-open-map 5 $A 1 2 $O union" ]] || fail 'warm exact not replaced with union'

# The pre-upgrade endpoint entry hides p; its unkeyed .exact must not rescue it.
new setup
(WS=$T/src; _open_map_entry "$T/setup.keep" "$B1" "$A" q)
printf '%s %s\n' "$B1" "$A" > "$T/setup.keep/.exact"
map setup || fail "setup fallback: $(cat "$T/setup.stderr")"
[[ $(paths setup) == 'p q' && ! -s $T/setup.out/map.missing ]] || fail 'merge-stacked stale union missed p'
[[ $(cat "$T/setup.out/map.main") == "$O" ]] || fail 'setup map lost pin'
[[ ! -e $T/published ]] || fail 'setup stale map published'
[[ $(WS=$T/setup open_blocker_first "$T/setup.out/map" p 101 102) == 101 ]] || fail 'B2 did not wait behind B1'
for h in "$B1" "$B2"; do
  [[ $(head -n1 "$T/setup.keep/$h") == "oma-open-map 5 $A 1 2 $O union" ]] || fail 'stale union provenance missing'
done
map setup || fail 'warm stale map failed'
grep -q '2 heads from the kept file lists' "$T/setup.stderr" || fail 'warm union not reused'
[[ $(paths setup) == 'p q' && ! -e $T/published ]] || fail 'warm stale map changed or published'

# BUILD 5b union entries used -c and rename folding. Even a well-formed entry
# keyed to this exact stale main must be rebuilt under the new cache version.
new old_union
printf 'oma-open-map 4 %s 1 1 %s union\nroots %s\nq\noma-open-map end\n' "$A" "$O" "$C" > "$T/old_union.keep/$B1"
map old_union || fail 'old union upgrade'
[[ $(WS=$T/old_union open_blocker_first "$T/old_union.out/map" p 101 102) == 101 ]] || fail 'old incomplete union reused'
[[ $(head -n1 "$T/old_union.keep/$B1") == "oma-open-map 5 $A 1 2 $O union" ]] || fail 'old union not upgraded'

# A current main removes side-branch q from the exact cache and binds .exact to N.
STALE_MAIN_FAIL=0 map setup || fail 'fresh N map'
[[ $(paths setup) == p ]] || fail 'stale q was promoted to exact'
[[ -s $T/published ]] || fail 'fresh map publication unexpectedly suppressed'
[[ $(wc -l < "$T/setup.keep/.exact") == 2 ]] || fail 'exact heads not certified'
if [[ ${STALE_SWITCH:-on} == on ]]; then
  awk -v main="$N" 'NF != 3 || $3 != main { bad=1 } END { exit bad }' "$T/setup.keep/.exact" || fail '.exact not keyed by N'
  for h in "$B1" "$B2"; do
    [[ $(head -n1 "$T/setup.keep/$h") == "oma-open-map 5 $C 1 1 $N exact" ]] || fail 'fresh exact header'
  done
else
  # Fresh OFF retains the baseline cache bytes, which can never certify stale reuse.
  for h in "$B1" "$B2"; do
    [[ $(head -n1 "$T/setup.keep/$h") == "oma-open-map 3 $C 1 1" ]] || fail 'fresh OFF cache changed'
  done
fi
cp "$T/setup.keep/.exact" "$T/prelanding.exact"

# Every stale selection suppresses publication, including a successful older Git
# answer when origin/main already supplies a newer known main.
rm "$T/published"
new old
git -C "$T/old" update-ref refs/batch/main "$O"
map old || fail 'old batch-main fallback'
[[ $(paths old) == 'p q' && ! -e $T/published ]] || fail 'old batch main published or missed p'
new known
"$STALE_REAL_GIT" -C "$T/known" fetch -q origin "$N"
git -C "$T/known" update-ref refs/remotes/origin/main "$N"
g update-ref refs/heads/main "$O"
STALE_MAIN_FAIL=0 map known || fail 'older successful Git map'
g update-ref refs/heads/main "$N"
[[ $(paths known) == 'p q' && ! -e $T/published ]] || fail 'known-newer main did not make map stale'
# (the fetch writes its own ref only, --refmap=: origin/main is moved back here, so that only the remembered main tells)
[[ $(git -C "$T/known" rev-parse refs/remotes/origin/main) == "$N" ]] || fail 'the fetch of main wrote origin/main'
git -C "$T/known" update-ref refs/remotes/origin/main "$O"
[[ $(WS=$T/known _bop_main_known "$O") == "$N" ]] || fail 'newest pre-fetch main forgotten'
map known || fail 'repeated older main fallback'
[[ $(paths known) == 'p q' && ! -e $T/published ]] || fail 'remembered main lost across passes'
printf '101\t%s\n' "$A" > "$T/known.out/map.tagged"
printf '101\t%s\tls\n' "$B1" > "$T/known.out/map.recheck"
rc=0; WS=$T/known _open_blocker_has "$T/known.out/map" 101 q || rc=$?
[[ $rc == 1 ]] || fail 'recheck forgot newest main after refs moved backwards'


# A prelanding certificate must not continue holding B1 once main contains it.
g checkout -q main; g merge -q --no-ff -m L "$B1"; L=$(g rev-parse HEAD)
STALE_MAIN_FAIL=0 map setup || fail 'landed B1 map'
! awk -F'\t' '$2 == 101 { found=1 } END { exit !found }' "$T/setup.out/map" || fail 'prelanding exact entry survived landing'
! cmp -s "$T/prelanding.exact" "$T/setup.keep/.exact" || fail 'prelanding certificate not invalidated'
if [[ ${STALE_SWITCH:-on} == on ]]; then
  awk -v main="$L" 'NF != 3 || $3 != main { bad=1 } END { exit bad }' "$T/setup.keep/.exact" || fail 'postlanding .exact has old main'
fi
echo 'stale maps: merge-stacked p retained; B2 waits; unions never become exact; main-keyed certificates invalidate after landing; no stale publication'

# A REST-read head based on the stale main is unread. Cache that verified outcome
# by head + main so subsequent passes do not pay to rediscover the same result.
g checkout -qb H "$O"; printf 'r\n' > "$T/src/r"; commit H; H=$(g rev-parse HEAD)
g update-ref refs/pull/103/head "$H"; g checkout -q main
printf '103 carol 2026-12-03T00:00:00Z\n' > "$T/q"
new discard
STALE_HEAD_FAIL=1 STALE_REST_HEADS=1 map discard || fail "REST-discard map: $(cat "$T/discard.stderr")"
[[ $(cat "$T/discard.keep/.rest-discarded") == "$H $O" ]] || fail 'REST discard not keyed by head/main'
[[ $(cat "$T/discard.out/map.missing") == 103 && $(cat "$T/discard.out/map.moved") == 103 ]] || fail 'discarded head did not hold broadly'
cp "$T/discard.out/map.missing" "$T/discard.missing"; cp "$T/discard.out/map.moved" "$T/discard.moved"
STALE_HEAD_FAIL=1 STALE_REST_HEADS=1 map discard || fail 'warm REST-discard map'
[[ $(wc -l < "$T/rest-head-reads") == 1 ]] || fail 'discarded REST head read twice on same main'
cmp "$T/discard.missing" "$T/discard.out/map.missing" && cmp "$T/discard.moved" "$T/discard.out/map.moved" || fail 'warm discard result changed'
"$STALE_REAL_GIT" -C "$T/discard" fetch -q origin "$N"
git -C "$T/discard" update-ref refs/remotes/origin/main "$N"
STALE_HEAD_FAIL=1 STALE_REST_HEADS=1 map discard || fail 'discard map on new main'
[[ $(wc -l < "$T/rest-head-reads") == 2 ]] || fail 'new main did not retry discarded head'
cp "$T/discard.out/map.missing" "$T/discard.missing"; cp "$T/discard.out/map.moved" "$T/discard.moved"
STALE_HEAD_FAIL=1 STALE_REST_HEADS=1 map discard || fail 'new-main discard warm pass'
[[ $(wc -l < "$T/rest-head-reads") == 2 ]] || fail 'missing-tree discard re-read on same main'
cmp "$T/discard.missing" "$T/discard.out/map.missing" && cmp "$T/discard.moved" "$T/discard.out/map.moved" || fail 'missing-tree discard changed its hold'
echo 'REST-discarded heads: one read per head/main; missing/moved stable; main changes permit retry'

# Path-limited git log simplifies away C when a merge matches its other parent.
# The recheck must retain the same complete-history union as the map itself.
g checkout -qb D "$A"; printf 'd\n' > "$T/src/d"; commit D; D=$(g rev-parse HEAD)
M=$(printf 'merge restore\n' | g commit-tree "$(g rev-parse "$D^{tree}")" -p "$C" -p "$D")
[[ $(g log -m --no-renames --name-only --format= "$A..$M" | sed '/^$/d' | LC_ALL=C sort -u | paste -sd' ' -) == 'd p q' ]] || fail 'merge simplification fixture union'
[[ -z $(g log -c --name-only --format= "$A..$M" -- ':(literal)p') ]] || fail 'merge simplification fixture did not prune p'
new recheck
"$STALE_REAL_GIT" -C "$T/recheck" fetch -q origin "$M"
git -C "$T/recheck" update-ref refs/batch/main "$O"
printf '%s\n' "$O" > "$T/recheck.out/map.main"
printf '101\t%s\n' "$B1" > "$T/recheck.out/map.tagged"
printf '101\t%s\tls\n' "$M" > "$T/recheck.out/map.recheck"
answer=$(WS=$T/recheck open_blocker_first "$T/recheck.out/map" p 101) || fail 'pinned recheck simplified away restored p'
[[ $answer == 101 ]] || fail 'pinned recheck missed blocker'
echo 'pinned merge recheck: complete-history union retains restored p'
# Neon's ours merge: p matches the first parent, differs from main's parent.
# Combined (-c) output omits p. Per-parent (-m) output must hold p, both in a
# stale map and in a moved-head recheck against a fresh pinned main.
g checkout -qb A1 "$A"; printf 'v1\n' > "$T/src/p"; commit A1; A1=$(g rev-parse HEAD)
OURS=$(printf 'ours merge\n' | g commit-tree "$(g rev-parse "$D^{tree}")" -p "$D" -p "$A1")
[[ $(g diff --name-only "$A1" "$OURS" -- p) == p ]] || fail 'ours merge fixture'
[[ -z $(g log -c --name-only --format= "$A1..$OURS" | sed -n '/^p$/p') ]] || fail 'ours fixture did not expose -c omission'
# Rename source and destination must both hold, even with diff.renames=true.
g checkout -qb rename "$A1"; g mv p renamed; commit rename; RENAME=$(g rev-parse HEAD)
g checkout -qb newer "$A1"; printf 'newer\n' > "$T/src/newer"; commit newer; NEWER=$(g rev-parse HEAD)
g update-ref refs/heads/main "$NEWER"
for spec in "106:$OURS:p" "107:$RENAME:p" "107:$RENAME:renamed"; do
  IFS=: read -r n h p <<< "$spec"
  g update-ref "refs/pull/$n/head" "$h"
  printf '%s alice 2026-12-01T00:00:00Z\n' "$n" > "$T/q"
  label=paths$n$p; new "$label"
  "$STALE_REAL_GIT" -C "$T/$label" fetch -q origin "$NEWER"
  git -C "$T/$label" update-ref refs/batch/main "$NEWER"
  git -C "$T/$label" update-ref refs/remotes/origin/main "$NEWER"
  git -C "$T/$label" config diff.renames true
  rm -f "$T/published"
  map "$label" || fail "path-union map $spec"
  grep -q "^$p"$'\t' "$T/$label.out/map" || fail "stale union omitted $spec"
  [[ ! -e $T/published ]] || fail 'path-union stale map published'
  # This pin is a current (fetched) snapshot, not a stale-map-only check.
  printf '%s\n' "$NEWER" > "$T/$label.out/map.main"
  printf '%s\t%s\n' "$n" "$A1" > "$T/$label.out/map.tagged"
  printf '%s\t%s\tls\n' "$n" "$h" > "$T/$label.out/map.recheck"
  answer=$(WS=$T/$label open_blocker_first "$T/$label.out/map" "$p" "$n") || fail "pinned recheck omitted $spec"
  [[ $answer == "$n" ]] || fail "pinned recheck missed $spec"
done
echo "batch map stale-main regressions: all checks passed (switch ${STALE_SWITCH:-on})"
if [[ ${STALE_SWITCH:-on} == on ]]; then
  STALE_SWITCH=off bash "$0"
  STALE_SWITCH=absent bash "$0"
fi
