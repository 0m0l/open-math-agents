#!/usr/bin/env bash
# Offline kept-list regression: 20 batches, both Git transports refused, REST
# main succeeds. Kept lists come from real earlier maps (OFF/v3 and ON/v5).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0 GIT_ALLOW_PROTOCOL=file
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_AUTHOR_DATE=2026-12-01T00:00:00Z GIT_COMMITTER_DATE=2026-12-01T00:00:00Z
export REPO=o/r GITHUB_TOKEN=ghs_job_fixture GH_TOKEN=ghp_personal_fixture
export BATCH_MAP_MAIN_TRIES=1 BATCH_MAP_RETRY_SLEEP=0 BATCH_HEADS_SHARE=0 BATCH_MAP_SHARE=0
export BATCH_MAP_REST_MAIN_SECONDS=30 BATCH_MAP_REST_MAIN_BUDGET_DIR=$T/budget
export REST_FIXTURE=$T REST_REAL_GIT=$(command -v git)
unset ROOT BATCH_MAIN_REF BATCH_MAP_REST_MAIN_JOB GIT_NO_LAZY_FETCH GIT_ALTERNATE_OBJECT_DIRECTORIES LANES_REST SHARD
fail() { echo "FAIL kept lists: $*" >&2; exit 1; }
g() { "$REST_REAL_GIT" -C "$T/src" "$@"; }
commit() { g add -A; g commit -qm "$1"; }
mkdir -p "$T/src" "$T/bin"
cp "$here/tests/mock_batch_map_rest_main.py" "$T/bin/curl"; chmod +x "$T/bin/curl"
cat > "$T/bin/git" <<'WRAP'
#!/usr/bin/env bash
case " $* " in
  *http:*|*https:*) exit 99 ;;
  *' fetch '*'+refs/heads/main:'*)
    if [[ ${KEEP_FAIL:-0} == 1 ]]; then echo main >> "$REST_FIXTURE/refused"; echo 'fatal: HTTP 429 (fixture)' >&2; exit 128; fi ;;
  *' fetch '*refs/pull/*)
    echo heads >> "$REST_FIXTURE/head-fetches"
    if [[ ${KEEP_FAIL:-0} == 1 ]]; then echo heads >> "$REST_FIXTURE/refused"; echo 'fatal: HTTP 429 (fixture)' >&2; exit 128; fi ;;
  *' rev-list --count '*..*)
    [[ ${KEEP_EXPIRE_AFTER_COUNT:-0} != 1 ]] || touch "$REST_FIXTURE/count-expired" ;;
  *' log -m '*|*' diff --name-only '*)
    echo "$*" >> "$REST_FIXTURE/path-reads"
    [[ ${KEEP_NO_PATH_READS:-0} == 0 ]] || exit 99 ;;
esac
exec "$REST_REAL_GIT" "$@"
WRAP
chmod +x "$T/bin/git"; export PATH="$T/bin:$PATH"
printf '{}\n' > "$T/settings"
g init -qb main; mkdir -p "$T/src/.github"
printf 'off\n' > "$T/src/.github/batch-map-rest-main"
printf 'X\n' > "$T/src/p"; commit A; A=$(g rev-parse HEAD)
printf 'old\n' > "$T/src/main-file"; commit K; K=$(g rev-parse HEAD)
"$REST_REAL_GIT" clone -q --no-local "$T/src" "$T/seed-off"
for ((n=101; n<=120; n++)); do
  g checkout -qb "head$n" "$A"
  printf 'first\n' > "$T/src/file$n"; commit "root$n"
  printf '%s\n' "$(g rev-parse HEAD)" >> "$T/roots"
  printf 'second\n' >> "$T/src/file$n"; commit "head$n"
  g update-ref "refs/pull/$n/head" HEAD
  printf '%s alice 2026-12-01T00:00:00Z\n' "$n" >> "$T/q"
done
g checkout -q main
source "$here/tools/batch_lib.sh"
_open_heads_publish() { :; }
_open_map_publish() { :; }
_bop_rest_on() { return 0; }
_bop_rest() { cat >> "$T/rest-head-reads"; }
map() {
  local label=$1
  rm -rf "$T/budget"
  (export WS=$T/$label BATCH_MAP_KEEP=$T/$label.keep; build_open_paths "$T/q" "$T/$label.out/map" ${KEEP_NEED:+"$KEEP_NEED"}) > "$T/$label.stdout" 2> "$T/$label.stderr"
}
new() { cp -a "$T/$2" "$T/$1"; mkdir -p "$T/$1.keep" "$T/$1.out"; }
new warm3 seed-off
map warm3 || fail "warm v3: $(cat "$T/warm3.stderr")"
[[ ! -s $T/warm3.out/map.missing ]] || fail 'warm v3 unread'
g checkout -q main; printf 'on\n' > "$T/src/.github/batch-map-rest-main"; commit O; O=$(g rev-parse HEAD)
"$REST_REAL_GIT" clone -q --single-branch --no-local "$T/src" "$T/seed-on"
export ROOT=$T/seed-on
printf 'new\n' >> "$T/src/main-file"; commit N; N=$(g rev-parse HEAD)
new warm5 seed-on
map warm5 || fail "warm v5: $(cat "$T/warm5.stderr")"
[[ ! -s $T/warm5.out/map.missing ]] || fail 'warm v5 unread'
# OFF writes legacy lists without coverage work. An ON pass can add coverage to
# those v3 lists; keep that proof for the guarded cold-clone checks below.
new upgrade3 seed-on
cp -a "$T/warm3.keep/." "$T/upgrade3.keep/"
map upgrade3 || fail 'ON coverage upgrade of v3 lists'
cp "$T/upgrade3.keep/.whole" "$T/warm3.keep/.whole"
# Old and new main share the same merge-base with every head. Cache provenance
# being newer than the REST answer must not force a head download either.
for kind in 3 5; do
  for tip in "$O" "$N"; do
    label=fresh$kind${tip:0:8}; new "$label" seed-on
    cp -a "$T/warm$kind.keep/." "$T/$label.keep/"
    g update-ref refs/heads/main "$tip"
    # No head (nor root) objects here: graph membership against complete main
    # is enough to validate these fresh exact entries without reading heads.
    h=$(g rev-parse refs/pull/101/head)
    ! "$REST_REAL_GIT" -C "$T/$label" cat-file -e "$h" 2>/dev/null || fail 'cold fixture has head'
    : > "$T/refused"; : > "$T/rest-head-reads"; : > "$T/path-reads"
    KEEP_FAIL=1 KEEP_NO_PATH_READS=1 map "$label" || fail "REST v$kind: $(cat "$T/$label.stderr")"
    [[ $(cat "$T/$label.out/map.main") == "$tip" ]] || fail 'REST main not selected'
    [[ ! -s $T/$label.out/map.missing && ! -e $T/$label.out/map.partial && $(wc -l < "$T/$label.out/map") == 20 ]] || fail "REST v$kind left batches unread"
    grep -q '20 heads from the kept file lists, 0 read now' "$T/$label.stderr" || fail 'kept lists reread'
    [[ $(cat "$T/refused") == main && ! -s $T/rest-head-reads && ! -s $T/path-reads ]] || fail 'ON reread kept heads'
    diff -u "$T/warm$kind.out/map" "$T/$label.out/map" || fail 'kept map changed'
  done
done
# Overlap 1 / switch OFF: a landing moved origin/main beyond the map fetch.
# The older successful Git answer must retain all kept lists, even v5 entries.
for kind in 3 5; do
  label=overlap$kind; new "$label" seed-off
  cp -a "$T/warm$kind.keep/." "$T/$label.keep/"
  "$REST_REAL_GIT" -C "$T/$label" fetch -q origin "$N"
  "$REST_REAL_GIT" -C "$T/$label" update-ref refs/remotes/origin/main "$N"
  g update-ref refs/heads/main "$K"
  : > "$T/head-fetches"; : > "$T/path-reads"; : > "$T/rest-head-reads"
  KEEP_NO_PATH_READS=1 GITHUB_TOKEN= map "$label" || fail 'OFF overlap map'
  [[ ! -e $T/$label.out/map.main && ! -s $T/$label.out/map.missing && $(wc -l < "$T/$label.out/map") == 20 ]] || fail 'OFF overlap lost legacy map or kept lists'
  [[ $("$REST_REAL_GIT" -C "$T/$label" rev-parse refs/remotes/origin/main) == "$N" ]] || fail 'OFF overlap regressed origin/main'
  grep -q '20 heads from the kept file lists, 0 read now' "$T/$label.stderr" || fail 'OFF overlap rebuilt lists'
  [[ ! -s $T/head-fetches && ! -s $T/path-reads && ! -s $T/rest-head-reads ]] || fail 'OFF overlap reread heads'
  g update-ref refs/heads/main "$N"
done
# A stale fallback uses persisted coverage, including in a new main-only job.
# Without that proof, complete local history can still prove coverage; a clone
# missing both the proof and history must hold, never infer it from .exact.
for kind in 3 5; do
  label=stale$kind; new "$label" "warm$kind"
  cp -a "$T/warm$kind.keep/." "$T/$label.keep/"
  : > "$T/rest-head-reads"; : > "$T/path-reads"
  KEEP_FAIL=1 GITHUB_TOKEN= map "$label" || fail "stale v$kind map"
  [[ ! -s $T/$label.out/map.missing && $(wc -l < "$T/$label.out/map") == 20 ]] || fail 'safe stale kept lists unread'
  grep -q '20 heads from the kept file lists, 0 read now' "$T/$label.stderr" || fail 'stale covered lists rebuilt'
  [[ ! -s $T/rest-head-reads ]] || fail 'stale kept heads fetched over REST'
  cmp "$T/warm$kind.keep/.exact" "$T/$label.keep/.exact" || fail 'stale reuse wrote exact certificates'
  # The persisted proof keeps all 20 readable in a new main-only job too.
  label=cold$kind; new "$label" seed-on
  cp -a "$T/warm$kind.keep/." "$T/$label.keep/"
  : > "$T/path-reads"; : > "$T/rest-head-reads"
  KEEP_FAIL=1 KEEP_NO_PATH_READS=1 GITHUB_TOKEN= map "$label" || fail 'cold coverage map'
  [[ ! -s $T/$label.out/map.missing && $(wc -l < "$T/$label.out/map") == 20 && ! -s $T/path-reads && ! -s $T/rest-head-reads ]] || fail 'persisted coverage reread heads'
  # Removing .whole restores the round-1 missing-history hold.
  label=missing$kind; new "$label" seed-on
  cp -a "$T/warm$kind.keep/." "$T/$label.keep/"
  rm -f "$T/$label.keep/.whole"
  KEEP_FAIL=1 GITHUB_TOKEN= map "$label" || fail 'missing-history map'
  [[ $(wc -l < "$T/$label.out/map.missing") == 20 ]] || fail 'missing history falsely proved coverage'
done
# A stale claim expires during the new commit-count check: no subsequent path
# read, even though its earlier per-command timeout was still positive.
new count_expired warm5
printf 'file101\n' > "$T/needed"; : > "$T/path-reads"
(
  eval "$(declare -f _heads_left | sed '1s/_heads_left/_kept_heads_left/')"
  _heads_left() { [[ ! -e $T/count-expired ]] || return 1; _kept_heads_left "$@"; }
  KEEP_FAIL=1 KEEP_EXPIRE_AFTER_COUNT=1 KEEP_NEED=$T/needed GITHUB_TOKEN= map count_expired || fail 'claim expiry map'
)
[[ -e $T/count-expired && ! -s $T/path-reads && $(wc -l < "$T/count_expired.out/map.missing") == 20 ]] || fail 'path read after commit-count deadline'
rm -f "$T/count-expired"
# Restore across a merged side branch: endpoint q omits p, so even a warmed
# .exact certificate must not rescue it. Exercise both legacy and guarded caches.
g checkout -qb side "$A"; g rm -q p; printf 'q\n' > "$T/src/q"; commit C; C=$(g rev-parse HEAD)
g checkout -qb restore; printf 'X\n' > "$T/src/p"; commit H; H=$(g rev-parse HEAD)
g update-ref refs/pull/201/head "$H"
printf '201 alice 2026-12-01T00:00:00Z\n' > "$T/q"
for kind in 3 5; do
  label=unsafe$kind; new "$label" "seed-$([[ $kind == 3 ]] && echo off || echo on)"
  g checkout -q --detach "$H"
  g update-ref refs/heads/main "$([[ $kind == 3 ]] && echo "$K" || echo "$N")"
  map "$label" || fail 'warm restore cache'
  [[ $(cut -f1 "$T/$label.out/map") == q ]] || fail 'restore fixture endpoint'
  cp "$T/$label.keep/.exact" "$T/$label.exact-before"
  g checkout -q main; g merge -q --no-ff -m land-C "$C"
  # Both formats exercise ON's guarded stale acceptance. OFF's endpoint reuse
  # is compared directly with main in test_batch_map_kept_off.sh.
  "$REST_REAL_GIT" -C "$T/$label" fetch -q origin "$O"
  "$REST_REAL_GIT" -C "$T/$label" update-ref refs/batch/main "$O"
  KEEP_FAIL=1 GITHUB_TOKEN= map "$label" || fail 'stale restore map'
  [[ $(cut -f1 "$T/$label.out/map" | sort | paste -sd' ' -) == 'p q' ]] || fail 'kept endpoint hid restore'
  grep -q '0 heads from the kept file lists' "$T/$label.stderr" || fail 'unsafe exact kept list accepted'
  [[ $(head -n1 "$T/$label.keep/$H") == *' union' ]] || fail 'restore union certified exact'
  cmp "$T/$label.exact-before" "$T/$label.keep/.exact" || fail 'stale restore wrote certificate'
done
echo 'kept lists: 20/20 reused with refused Git and REST main; ON does not reread heads; stale coverage proven, restore/missing-history fail closed'
