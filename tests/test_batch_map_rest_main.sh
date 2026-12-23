#!/usr/bin/env bash
# Offline BUILD 6: file-backed curl, local Git only; no sockets or GitHub access.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
python3 -I "$here/tests/test_batch_map_rest_main_backoff.py"
bash "$here/tests/test_batch_map_kept.sh"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export REPO=o/r GITHUB_TOKEN=ghs_job_fixture GH_TOKEN=ghp_personal_fixture
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_AUTHOR_DATE=2026-12-01T00:00:00Z
export GIT_COMMITTER_DATE=$GIT_AUTHOR_DATE
export BATCH_MAP_MAIN_TRIES=1 BATCH_MAP_RETRY_SLEEP=0 BATCH_MAP_REST=0 BATCH_HEADS_SHARE=0 BATCH_MAP_SHARE=0
export BATCH_MAP_REST_MAIN_SECONDS=30 REST_FIXTURE=$T REST_REAL_GIT=$(command -v git)
export BATCH_MAP_REST_MAIN_BUDGET_DIR=$T/budget
export RUNNER_NAME=fixture-runner
unset BATCH_MAIN_REF GIT_NO_LAZY_FETCH GIT_ALTERNATE_OBJECT_DIRECTORIES LANES_REST ROOT BATCH_MAP_REST_MAIN_JOB SHARD
fail() { echo "FAIL: $*" >&2; exit 1; }
g() { "$REST_REAL_GIT" -C "$T/src" "$@"; }
commit() { g add -A; g commit -qm "$1"; }
mkdir -p "$T/bin" "$T/src"
cp "$here/tests/mock_batch_map_rest_main.py" "$T/bin/curl"; chmod +x "$T/bin/curl"
cat > "$T/bin/git" <<'WRAP'
#!/usr/bin/env bash
if [[ -n ${VALIDATION_EXPIRE:-} ]]; then
  [[ ! -e $REST_FIXTURE/validation-expired ]] || echo "$*" >> "$REST_FIXTURE/after-expiry"
  case "$VALIDATION_EXPIRE $*" in
    newest*read.git*' merge-base --is-ancestor '*|revlist*blocker.git*' rev-list --count '*|base*blocker.git*' merge-base --all '*)
      touch "$REST_FIXTURE/validation-expired" ;;
  esac
fi
case " $* " in
  *https:*|*http:*) echo 'unexpected network git' >&2; exit 99 ;;
  *' fetch '*'+refs/heads/main:'*)
    echo "$*" >> "$REST_FIXTURE/fetches"
    [[ " $* " == *' --refmap= '* ]] || { echo 'main fetch lacks --refmap=' >&2; exit 99; }
    if (( ${MAIN_FAIL_TRIES:-0} > 0 && $(wc -l < "$REST_FIXTURE/fetches") <= MAIN_FAIL_TRIES )); then
      echo 'fatal: HTTP 429 (retry fixture)' >&2; exit 128
    fi
    if [[ ${MAIN_FAIL:-0} == 1 ]]; then
      [[ ${MAIN_EXPIRE:-0} != 1 ]] || touch "$REST_FIXTURE/expired"
      if [[ -n ${MOVE_MAIN:-} ]]; then "$REST_REAL_GIT" -C "$2" update-ref refs/batch/main "$MOVE_MAIN"; fi
      echo 'fatal: HTTP 429 (fixture)' >&2; exit 128
    fi ;;
  *' fetch '*refs/pull/104/head*|*' fetch '*refs/pull/105/head*)
    echo "$*" >> "$REST_FIXTURE/head-fetches"
    [[ ${HEADS_WORK:-0} == 1 ]] || { echo 'fatal: head unavailable (fixture)' >&2; exit 128; } ;;
esac
exec "$REST_REAL_GIT" "$@"
WRAP
chmod +x "$T/bin/git"; export PATH="$T/bin:$PATH"
echo '{}' > "$T/settings"
g init -q -b main
mkdir -p "$T/src/.github" "$T/src/files"
printf 'on\n' > "$T/src/.github/batch-map-rest-main"
echo old > "$T/src/files/old"; echo base > "$T/src/README"; commit base
base=$(g rev-parse HEAD)
"$REST_REAL_GIT" clone -q --no-local "$T/src" "$T/seed"
git -C "$T/seed" config core.quotePath false
export ROOT=$T/seed   # the job's own main checkout, independent of its cached WS
g checkout -qb p101; echo taken > "$T/src/files/taken"; commit taken; taken=$(g rev-parse HEAD)
echo own > "$T/src/files/own"; commit own; h101=$(g rev-parse HEAD)
g checkout -q main; g merge -q --no-ff -m land "$taken"; mid=$(g rev-parse HEAD)
g checkout -qb p102; g mv files/old files/renamed; echo changed > "$T/src/files/renamed"
echo unicode > "$T/src/files/é"; commit rename; h102=$(g rev-parse HEAD)
g checkout -qb side "$base"; echo side > "$T/src/files/side"; commit side; side=$(g rev-parse HEAD)
mkdir -p "$T/src/proofs"; echo big > "$T/src/proofs/unread"
echo two > "$T/src/files/two"; commit two; h105=$(g rev-parse HEAD)
g checkout -q main; g merge -q --no-ff -m side side
# This main and the side branch are absent from the batch heads and the seed clone.
echo latest > "$T/src/README"; echo newer > "$T/src/proofs/unread"; echo control > "$T/src/.github/readme"; commit latest; main=$(g rev-parse HEAD)
g checkout -q --orphan unrelated; g rm -qrf .; echo orphan > "$T/src/orphan"; commit orphan; h103=$(g rev-parse HEAD)
g checkout -qb p104 "$base"; echo missing > "$T/src/files/missing"; commit missing; h104=$(g rev-parse HEAD)
g checkout -q main
for n in 101 102 103 104 105; do var=h$n; g update-ref "refs/pull/$n/head" "${!var}"; done
printf '101 alice 2026-12-01T00:00:00Z\n102 bob 2026-12-02T00:00:00Z\n103 carol 2026-12-03T00:00:00Z\n104 dave 2026-12-04T00:00:00Z\n105 erin 2026-12-05T00:00:00Z\n' > "$T/q"
source "$here/tools/batch_lib.sh"
new() {
  cp -a "$T/seed" "$T/$1"; mkdir -p "$T/$1.keep" "$T/$1.out"
  # One stale cache entry: main has taken the head's first commit since it was made.
  (WS=$T/src; _open_map_entry "$T/$1.keep" "$h101" "$base" "$(g diff --name-only --no-renames "$base" "$h101")")
}
map() {
  local label=$1
  rm -rf "$T/budget"   # production hourly persistence is tested explicitly below
  (export WS=$T/$label BATCH_MAP_KEEP=$T/$label.keep; [[ -z ${MAP_LIB:-} ]] || source "$MAP_LIB"; build_open_paths "$T/q" "$T/$label.out/map" "${MAP_NEED:-}") > "$T/$label.stdout" 2> "$T/$label.stderr"
}

new git; MAIN_FAIL=0 map git || fail "Git map: $(cat "$T/git.stderr")"
: > "$T/calls"
new rest; MAIN_FAIL=1 map rest || fail "REST map: $(cat "$T/rest.stderr")"
diff -ru "$T/git.out" "$T/rest.out" || fail 'Git/REST map bytes differ'
for h in "$h101" "$h102" "$h105"; do cmp "$T/git.keep/$h" "$T/rest.keep/$h" || fail 'cache entry differs'; done
[[ $(cut -f1 "$T/rest.out/map" | LC_ALL=C sort | xargs) == 'files/old files/own files/renamed files/é' ]] || fail 'stale cache survived or paths lost'
[[ $(cat "$T/rest.out/map.nohead") == 103 && $(cat "$T/rest.out/map.missing") == 104 ]] || fail 'unrelated/unread classification'
[[ $(open_unread_firsts "$T/rest.out/map" "$T/q") == '104 dave 0' ]] || fail 'filing order'
[[ $(open_unread_firsts "$T/rest.out/map" "$T/q") == "$(open_unread_firsts "$T/git.out/map" "$T/q")" ]] || fail 'filing order differs'
! grep -q 'main could not be fetched' "$T/rest.stderr" || fail 'whole map unread'
[[ $(cat "$T/rest.out/map.main") == "$main" ]] || fail 'map not pinned'
store=$T/rest/.git/oma-map-rest-main/read.git
[[ $(git -C "$store" rev-parse refs/oma/main-rest) == "$main" ]] || fail 'REST ref'
WS=$T/git BATCH_MAIN_REF=$main map_guard=1 map_main=$main main_known=$main _open_map_valid "$T/git.keep" "$T/git.out/map.heads" > "$T/git.valid"
WS=$store BATCH_MAIN_REF=$main map_guard=1 map_main=$main main_known=$main _open_map_valid "$T/rest.keep" "$T/rest.out/map.heads" > "$T/rest.valid"
cmp "$T/git.valid" "$T/rest.valid" || fail 'cache-validity answers differ'
[[ $(grep -cE '^[0-9a-f]{40}$' "$T/git.valid") == 3 ]] || fail 'versioned cache not validated'
for ref in refs/batch/main refs/oma/main-git refs/oma/main-rest; do
  ! git -C "$T/rest" rev-parse --verify "$ref" > /dev/null 2>&1 || fail "source ref written: $ref"
done
! GIT_NO_LAZY_FETCH=1 git -C "$T/rest" cat-file -e "$main" 2>/dev/null || fail 'REST main in Git store'
[[ ! -e $T/rest/.git/objects/info/alternates ]] || fail 'reverse alternate'
! grep -q 'main-rest\|negotiation-tip=[0-9a-f]' "$T/fetches" || fail 'REST fetch negotiation'
# Reuse and revalidate identical entries with both main transports.
MAIN_FAIL=0 map git || fail 'warm Git map'; MAIN_FAIL=1 map rest || fail 'warm REST map'
diff -ru "$T/git.out" "$T/rest.out" || fail 'warm map bytes differ'
grep -q '3 heads from the kept file lists' "$T/rest.stderr" || fail 'cache validity against REST main'
# Only main's tip root and .github may be fetched, never proofs or a history tree.
root_tree=$(g rev-parse "$main^{tree}"); github_tree=$(g rev-parse "$main:.github")
while IFS= read -r call; do
  case $call in
    git/trees/*) [[ $call == "git/trees/$root_tree?" || $call == "git/trees/$github_tree?" ]] || fail "history/subtree fetch: $call" ;;
  esac
done < "$T/calls"
[[ $(grep -c "^git/trees/$root_tree?" "$T/calls") == 1 && $(grep -c "^git/trees/$github_tree?" "$T/calls") == 1 ]] || fail 'tip controls did not use one tree call per level'
! GIT_NO_LAZY_FETCH=1 git -C "$store" cat-file -e "$main:proofs" 2>/dev/null || fail 'main proofs tree downloaded'
! GIT_NO_LAZY_FETCH=1 git -C "$store" cat-file -e "$h105^{tree}" 2>/dev/null || fail 'history tree downloaded'
! GIT_NO_LAZY_FETCH=1 git -C "$T/rest" cat-file -e "$h105" 2>/dev/null || fail 'REST-only head promoted'
[[ -f $T/rest.keep/$h105 && $(sed -n '1p' "$T/rest.keep/$h105") == "oma-open-map 5 $h105 0 0 $main exact" ]] || fail 'contained REST-only head not empty'
echo "same-SHA equality: $main; all map files, cache entries, warm cache, unread filing order identical"
# Exercise the actual batch_pr callers that retain a good map or mark all unread.
eval "$(sed -n '/^    keep_last_map() {/,/^    }/p' "$here/tools/batch_pr.sh")"
eval "$(sed -n '/^    no_map() {/,/^    }/p' "$here/tools/batch_pr.sh")"
BC=$T/caller
for suffix in '' .missing .nohead .heads .main; do cp "$T/rest.out/map$suffix" "$BC.open-paths.good$suffix"; done
cp "$T/q" "$BC.queue"; cp "$T/q" "$BC.open-paths.good.queue"
cp "$T/rest.out/map.heads" "$BC.open-paths.heads"; : > "$BC.open-paths.unheard"
keep_last_map || fail 'caller lost good map'
[[ $(cat "$BC.open-paths.main") == "$main" ]] || fail 'caller lost pinned main'
no_map || fail 'caller no_map'
[[ ! -e $BC.open-paths.main && $(open_unread_firsts "$BC.open-paths" "$T/q") == '101 alice 102' ]] || fail 'caller no_map semantics'
# Moved shared head: recheck must use the pinned map main, not a missing/older Git ref.
g checkout -qb moved "$mid"; echo rechecked > "$T/src/files/rechecked"; commit rechecked; moved=$(g rev-parse HEAD)
g update-ref refs/pull/102/head "$moved"; g checkout -q main
for label in git rest; do
  printf '102\t%s\n' "$h102" > "$T/$label.out/map.tagged"
  WS=$T/$label open_blocker_first "$T/$label.out/map" files/rechecked 102 > "$T/$label.answer" || fail 'shared recheck unread'
done
cmp "$T/git.answer" "$T/rest.answer" || fail 'shared recheck differs'
[[ $(cat "$T/rest.answer") == 102 ]] || fail 'shared recheck answer'
g update-ref refs/pull/102/head "$h102"
# Main X contains p; Y deletes p; a repush on Y restores X's exact bytes.
# The map pin stays X, but both directions must choose the newest of pin and Git main.
g checkout -qb freshness "$main"; echo original > "$T/src/files/p"; commit X; x=$(g rev-parse HEAD)
g rm -q files/p; commit Y; y=$(g rev-parse HEAD)
echo original > "$T/src/files/p"; commit restore; restored=$(g rev-parse HEAD)
g update-ref refs/pull/102/head "$restored"; g checkout -q main
new recheck; git -C "$T/recheck" fetch -q origin refs/pull/102/head
for direction in git pin; do
  if [[ $direction == git ]]; then latest=$y; pinned=$x; else latest=$x; pinned=$y; fi
  git -C "$T/recheck" update-ref refs/batch/main "$latest"
  printf '%s\n' "$pinned" > "$T/recheck.out/map.main"
  printf '102\t%s\n' "$h102" > "$T/recheck.out/map.tagged"
  printf '102\t%s\tls\n' "$restored" > "$T/recheck.out/map.recheck"
  rc=0; WS=$T/recheck open_blocker_first "$T/recheck.out/map" files/p 102 > "$T/answer" || rc=$?
  [[ $rc == 2 && $(cat "$T/answer") == 102 ]] || fail "recheck ($direction) did not hold at last known main"
done
# Once a newer known main leaves that merge-base behind, the restored path is read.
g checkout -qb after-y "$y"; echo after > "$T/src/files/after-y"; commit after-y; z=$(g rev-parse HEAD)
g checkout -q main; git -C "$T/recheck" fetch -q origin "$z"
git -C "$T/recheck" update-ref refs/batch/main "$z"
printf '%s\n' "$x" > "$T/recheck.out/map.main"
WS=$T/recheck open_blocker_first "$T/recheck.out/map" files/p 102 > "$T/answer" || fail 'newest main missed restored path'
# Divergence and missing ancestry hold instead of answering an empty diff.
for pinned in "$h101" 0000000000000000000000000000000000000001; do
  printf '%s\n' "$pinned" > "$T/recheck.out/map.main"
  git -C "$T/recheck" fetch -q origin refs/pull/101/head
  rc=0; WS=$T/recheck open_blocker_first "$T/recheck.out/map" files/p 102 > "$T/answer" || rc=$?
  [[ $rc == 2 && $(cat "$T/answer") == 102 ]] || fail 'uncertain recheck did not hold'
done
# Killed read-store initialization must not replace the working clone's object view.
incomplete=$T/recheck/.git/oma-map-rest-main/read.git
mkdir -p "$incomplete"; git -C "$incomplete" init -q --bare --template=
printf '%s\n' "$x" > "$T/recheck.out/map.main"
git -C "$T/recheck" update-ref refs/batch/main "$z"
WS=$T/recheck open_blocker_first "$T/recheck.out/map" files/p 102 > "$T/answer" || fail 'half-initialized read store selected'
# A ready marker without the matching alternates file is insufficient too.
printf '%s\n' "$T/recheck/.git/objects" > "$incomplete/oma-ready"
WS=$T/recheck open_blocker_first "$T/recheck.out/map" files/p 102 > "$T/answer" || fail 'unmatched read-store marker selected'
# Exercise the actual site reuse function, including cleanup of a stale destination pin.
eval "$(sed -n '/^reuse_open_paths() {/,/^}/p' "$here/tools/site_batch.sh")"
log() { :; }
BC=$T/site; mkdir -p "$BC"
cp "$T/recheck.out/map.main" "$T/rest.out/map.main"
: > "$T/rest.out/map.partial"; rm "$T/rest.out/map.partial"
SITE_MAP_REUSE_SECONDS=60 OPEN_FROM_LOOP=1 BATCH_OPEN_PATHS=$T/rest.out/map BATCH_OPEN_PATHS_AT=$(date +%s)
printf 'stale\n' > "$BC/open-paths.main"
reuse_open_paths || fail 'site reuse failed'
cmp "$T/rest.out/map.main" "$BC/open-paths.main" || fail 'site reuse lost main'
rm "$T/rest.out/map.main"
reuse_open_paths || fail 'legacy site reuse failed'
[[ ! -e $BC/open-paths.main ]] || fail 'site retained a stale destination pin'
printf '102\t%s\tls\n' "$restored" > "$BC/open-paths.recheck"
rc=0; WS=$T/recheck open_blocker_first "$BC/open-paths" files/p 102 > "$T/answer" || rc=$?
[[ $rc == 0 && $(cat "$T/answer") == 102 ]] || fail 'unpinned site reuse did not recheck Git main'
printf '%s\n' "$main" > "$T/rest.out/map.main"
g update-ref refs/pull/102/head "$h102"
echo 'fresh rechecks: newest Git/pin in either direction; divergent/unread history holds; site pin and initialization preserved'
# Ref moved during the failed main fetch: only a compatible, older main is accepted.
new moved; git -C "$T/moved" update-ref refs/batch/main "$base"
# Use an already-local different commit as the moved value.
git -C "$T/moved" fetch -q origin refs/pull/101/head
MAIN_FAIL=1 MOVE_MAIN=$taken map moved || fail 'main moved during fetch'
[[ $(git -C "$T/moved" rev-parse refs/batch/main) == "$taken" ]] || fail 'moved Git ref overwritten'
# Entire queue readable (unrelated head holds nothing): no blanket unread hold.
cp "$T/q" "$T/q.full"; head -n 3 "$T/q.full" > "$T/q"
new allread; MAIN_FAIL=1 map allread || fail 'pass unread'
[[ -s $T/allread.out/map && ! -s $T/allread.out/map.missing && ! -e $T/allread.out/map.partial ]] || fail 'pass still unread'
[[ -z $(open_unread_firsts "$T/allread.out/map" "$T/q") ]] || fail 'all batches held'
mv "$T/q.full" "$T/q"
# Controls are committed on cached main, never a checkout file. Exact bytes only.
control() {
  local label=$1 value=$2 kill=${3:-0} tree blob c
  new "$label"
  (
    export GIT_INDEX_FILE=$T/control-index
    g read-tree "$base"
    blob=$(printf '%s' "$value" | g hash-object -w --stdin)
    g update-index --add --cacheinfo "100644,$blob,.github/batch-map-rest-main"
    if [[ $kill == 1 ]]; then g update-index --add --cacheinfo "100644,$blob,.github/lanes-rest-off"; fi
    tree=$(g write-tree); c=$(echo control | g commit-tree "$tree" -p "$base")
    git -C "$T/$label" fetch -q origin "$c"
    git -C "$T/$label" update-ref refs/remotes/origin/main "$c"
  )
}
calls() { if [[ -f $T/calls ]]; then wc -l < "$T/calls"; else echo 0; fi; }
# #342327: REST is reached once, only after all three Git-main tries; a
# successful third try never probes REST or updates origin/main implicitly.
(
  eval "$(declare -f _bop_main_rest | sed '1s/_bop_main_rest/_saved_retry_rest/')"
  _bop_main_rest() {
    [[ $(wc -l < "$T/fetches") == 3 ]] || return 1
    echo probe >> "$T/retry-probes"
    _saved_retry_rest "$@"
  }
  new retry_rest; : > "$T/fetches"
  MAIN_FAIL=1 BATCH_MAP_MAIN_TRIES=3 map retry_rest || fail 'three-try REST fallback'
  [[ $(wc -l < "$T/fetches") == 3 && $(wc -l < "$T/retry-probes") == 1 &&
     $(cat "$T/retry_rest.out/map.main") == "$main" ]] || fail 'REST before/after the terminal failure'
  new retry_git; : > "$T/fetches"; before=$(calls)
  MAIN_FAIL=0 MAIN_FAIL_TRIES=2 BATCH_MAP_MAIN_TRIES=3 map retry_git || fail 'third Git try success'
  [[ $(wc -l < "$T/fetches") == 3 && $(wc -l < "$T/retry-probes") == 1 && $(calls) == "$before" ]] || fail 'REST after successful retry'
  [[ $(git -C "$T/retry_git" rev-parse refs/remotes/origin/main) == "$base" ]] || fail 'named fetch updated origin/main'
)
# Map-main controls and post-read validation share the absolute bound too,
# including five seconds for timeout's kill grace after slow upstream retries.
(
  fixed=$(command date +%s); end=$(( fixed + 10 ))
  date() { if [[ $* == +%s ]]; then [[ ! -e $T/main-expired ]] && echo "$fixed" || echo "$end"; else command date "$@"; fi; }
  timeout() {
    [[ $1 == -k && $2 == 5 && $3 == 5 ]] || return 99
    printf '%s\n' "$*" >> "$T/main-timeouts"
    touch "$T/main-expired"
    echo "$main"
  }
  # Isolate the actual REST wrapper's deadline behavior from fixture setup.
  _bop_git() { echo "$T"; }
  _bop_main_job_dir() { echo "$T"; }
  _bop_main_control() { _bop_blocker_run 60 git rev-parse HEAD; }
  if SITE_DEADLINE=$end WS=$T/rest _bop_main_rest 0; then fail 'main accepted after deadline'; fi
  [[ $(wc -l < "$T/main-timeouts") == 1 ]] || fail 'post-main validation ran past deadline'
)
# The workflow's actual token opt-in now reaches site lanes and their claims too.
grep -qx '          export BATCH_MAP_REST_MAIN_JOB=1' "$here/.github/workflows/batch-pr.yml" || fail 'site lanes still gated out'
sed -n '/^  site_claim:/,/^  site_renew:/p' "$here/.github/workflows/batch-pr.yml" > "$T/split-job"
grep -q "BATCH_MAP_REST_MAIN_JOB: '1'" "$T/split-job" || fail 'split site token opt-in missing'
grep -qF 'SHARD: ${{ inputs.lane }}' "$T/split-job" || fail 'split site lane id missing'
printf 'files/own\n' > "$T/needed"
new siteclaim
GITHUB_TOKEN= GH_TOKEN=ghs_job_fixture BATCH_MAP_REST_MAIN_JOB=1 SHARD=site-0 MAIN_FAIL=1 MAP_NEED=$T/needed map siteclaim || fail 'site REST main'
[[ $(cat "$T/siteclaim.out/map.main") == "$main" ]] || fail 'site main not pinned'
cmp "$T/git.out/map" "$T/siteclaim.out/map" || fail 'site claim file map differs'
grep -q 'main .* verified for readers' "$T/siteclaim.stderr" || fail 'site skipped REST main'
# Expiring the claim's hdl/mdl during the refused Git-main fetch leaves no REST time.
new siteexpired; git -C "$T/siteexpired" update-ref refs/batch/main "$base"
fixed=$(date +%s)
date() {
  if [[ $* == +%s ]]; then
    if [[ -f $T/expired ]]; then echo "$(( fixed + 61 ))"; else echo "$fixed"; fi
  else command date "$@"; fi
}
before=$(calls)
MAIN_FAIL=1 MAIN_EXPIRE=1 SITE_HEADS_READ_SECONDS=60 MAP_NEED=$T/needed map siteexpired || fail 'expired claim lost cached main'
[[ $(calls) == "$before" && -s $T/siteexpired.out/map.main ]] || fail 'site REST ran past heads deadline'
unset -f date; rm -f "$T/expired"
# A future heads deadline never overrides an expired lease, even with heads bounds disabled.
for hsecs in 60 0; do
  new lease$hsecs; git -C "$T/lease$hsecs" update-ref refs/batch/main "$base"
  lease_until() { echo "$(( $(date +%s) - 10 ))"; }
  hold_until() { echo "$(( $(date +%s) + 600 ))"; }
  before=$(calls)
  MAIN_FAIL=1 SITE_HEADS_READ_SECONDS=$hsecs SITE_DEADLINE=$(( $(date +%s) + 900 )) MAP_NEED=$T/needed map lease$hsecs || fail 'expired lease lost Git fallback'
  [[ $(calls) == "$before" && -s $T/lease$hsecs.out/map.main ]] || fail 'site REST ran past lease'
  unset -f lease_until hold_until
done
# Every supported bound can win; deadline retains its name and caller value.
(
  now=$(date +%s); want=$(( now + 20 ))
  for name in hdl mdl SITE_DEADLINE BATCH_PR_DEADLINE hold_until lease_until land_until r_until deadline; do
    got=$(declare "$name=$want"; _bop_rest_bound "$(( now + 900 ))")
    [[ $got == "$want" ]] || fail "deadline bound ignored: $name"
  done
  hold_until() { echo "$want"; }; lease_until() { echo "$(( want + 100 ))"; }
  [[ $(_bop_rest_bound "$(( now + 900 ))") == "$want" ]] || fail 'hold function ignored'
)
# A moved shared head refused by Git: complete REST list, reused for other paths.
new blocker; MAIN_FAIL=1 map blocker || fail 'blocker map'
bm=$T/blocker.out/map
printf '104\t%s\n' "$h101" > "$bm.tagged"
before=$(calls)
WS=$T/blocker GITHUB_TOKEN= GH_TOKEN=ghs_job_fixture BATCH_MAP_REST_MAIN_JOB=1 _open_blocker_has "$bm" 104 files/missing || fail 'REST blocker has'
[[ $(calls) -gt $before && $(sed -n '2p' "$bm.recheck.rest.104") == files/missing ]] || fail 'REST list not saved'
[[ $(head -n 1 "$bm.recheck.rest.104") == "oma-rest-recheck 2 $h104 $main $base 1" ]] || fail 'REST cache identity missing'
tail -n +$((before + 1)) "$T/calls" > "$T/blocker.calls"
[[ $(grep -c '^git/ref/heads/main' "$T/blocker.calls") == 1 ]] || fail 'blocker omitted first remote control probe'
before=$(calls); rc=0
WS=$T/blocker _open_blocker_has "$bm" 104 files/own || rc=$?
[[ $rc == 1 && $(calls) == "$before" ]] || fail 'REST absent/cache'
! GIT_NO_LAZY_FETCH=1 git -C "$T/blocker" cat-file -e "$h104" 2>/dev/null || fail 'REST head entered Git fetch store'
bs=$T/blocker/.git/oma-map-rest-main
! GIT_NO_LAZY_FETCH=1 git -C "$bs/read.git" cat-file -e "$h104" 2>/dev/null || fail 'REST blocker poisoned main store'
git -C "$bs/blocker.git" cat-file -e "$h104" || fail 'blocker commit not isolated'
[[ $(git -C "$bs/read.git" rev-parse refs/oma/main-rest) == "$main" ]] || fail 'blocker changed REST main'
[[ -z $(git -C "$bs/blocker.git" for-each-ref) ]] || fail 'blocker created a main ref'
# No prefix, omitted path, missing marker or failed read can prove absence.
cp "$bm.recheck.rest.104" "$T/complete-entry"
for damage in header path count marker; do
  case $damage in
    header) head -n 1 "$T/complete-entry" > "$bm.recheck.rest.104" ;;
    path) sed '2d' "$T/complete-entry" > "$bm.recheck.rest.104" ;;
    count) sed '1s/ 1$/ 0/' "$T/complete-entry" > "$bm.recheck.rest.104" ;;
    marker) head -n 2 "$T/complete-entry" > "$bm.recheck.rest.104" ;;
  esac
  rc=0; WS=$T/blocker _open_blocker_has "$bm" 104 files/missing || rc=$?
  [[ $rc == 2 ]] || fail "damaged cache proved absence: $damage"
done
cp "$T/complete-entry" "$bm.recheck.rest.104"
(
  # Inject the read error after the shell's readability check. Previously a
  # failing tail piped into grep returned 1 even with pipefail enabled.
  _bop_blocker_run() {
    shift
    [[ $* != *--blocker-entry* ]] || rm -f "$bm.recheck.rest.104"
    "$@"
  }
  rc=0; WS=$T/blocker _open_blocker_has "$bm" 104 files/absent || rc=$?
  [[ $rc == 2 ]] || fail 'cache read error became absence'
)
cp "$T/complete-entry" "$bm.recheck.rest.104"
# A hit uses no REST, but still has to fit every earliest deadline.
for name in hdl mdl SITE_DEADLINE BATCH_PR_DEADLINE hold_until lease_until land_until r_until deadline; do
  rc=0
  (hdl=$(( $(date +%s) + 900 )); declare "$name=$(( $(date +%s) - 1 ))"
   WS=$T/blocker _open_blocker_has "$bm" 104 files/absent) || rc=$?
  [[ $rc == 2 && $(calls) == "$before" ]] || fail "expired cache hit ignored $name"
done
for kind in hold lease; do
  rc=0
  (hdl=$(( $(date +%s) + 900 ))
   hold_until() { if [[ $kind == hold ]]; then echo 1; else echo "$hdl"; fi; }
   lease_until() { if [[ $kind == lease ]]; then echo 1; else echo "$hdl"; fi; }
   WS=$T/blocker _open_blocker_has "$bm" 104 files/absent) || rc=$?
  [[ $rc == 2 && $(calls) == "$before" ]] || fail "expired cache hit ignored $kind function"
done
for phase in newest revlist base; do
  rm -f "$T/validation-expired" "$T/after-expiry"
  rc=0
  (end=$(( $(command date +%s) + 30 ))
   date() { if [[ $1 == +%s && -f $T/validation-expired ]]; then echo "$end"; else command date "$@"; fi; }
   WS=$T/blocker deadline=$end VALIDATION_EXPIRE=$phase _open_blocker_has "$bm" 104 files/absent) || rc=$?
  [[ $rc == 2 && -e $T/validation-expired && ! -e $T/after-expiry && $(calls) == "$before" ]] || fail "validation ran past deadline: $phase"
done
rm -f "$T/validation-expired"
(
  # A REST read that uses the remaining time cannot authorize its just-written
  # list through post-REST validation. Keep the successful read's real wrapper.
  eval "$(declare -f _bop_main_rest | sed '1s/_bop_main_rest/_saved_main_rest/')"
  _bop_main_rest() { _saved_main_rest "$@" || return; touch "$T/validation-expired"; }
  end=$(( $(command date +%s) + 60 ))
  date() { if [[ $1 == +%s && -f $T/validation-expired ]]; then echo "$end"; else command date "$@"; fi; }
  rc=0; WS=$T/blocker deadline=$end _open_blocker_rest "$T/postrest" 104 files/absent || rc=$?
  [[ $rc == 2 && -s $T/postrest.recheck.rest.104 ]] || fail 'post-REST validation ignored exhausted deadline'
)
rm -f "$T/validation-expired"
(
  # A real stalled command is killed within the remainder, not its 60s cap.
  start=$(date +%s); _bop_validation_until=$(( start + 6 )); rc=0
  _bop_blocker_run 60 sh -c 'sleep 30' || rc=$?
  [[ $rc == 124 && $(( $(date +%s) - start )) -le 6 ]] || fail 'validation command escaped remaining deadline'
)
echo 'fix1: complete blocker cache required; read errors hold; cache and ancestry validation obey earliest deadline'
# The next REST-main map must still read the head. Also seed the old polluted
# read.git state: the defensive here[] gate must recover existing checkouts.
for route in git rest; do
  label=afterblocker$route
  new "$label"; MAIN_FAIL=1 map "$label" || fail 'post-blocker initial map'
  am=$T/$label.out/map
  printf '104\t%s\n' "$h101" > "$am.tagged"
  WS=$T/$label _open_blocker_has "$am" 104 files/missing || fail 'post-blocker REST recheck'
  if [[ $route == rest ]]; then
    g cat-file commit "$h104" | git -C "$T/$label/.git/oma-map-rest-main/read.git" hash-object -t commit -w --stdin > /dev/null
    (
      _bop_rest_on() { return 0; }
      _bop_rest() {
        [[ $1 == files ]] || fail 'unexpected head REST operation'
        local n sha
        while read -r n sha; do
          echo "$n" >> "$T/normal-rest-heads"
          g cat-file commit "$sha" | GIT_OBJECT_DIRECTORY="$4" git -C "$2" hash-object -t commit -w --stdin > /dev/null
          { g merge-base "$3" "$sha"; g diff --name-only --no-renames "$3...$sha"; } > "$5/$sha"
          rn=$(( rn + 1 )); rcalls=$(( rcalls + 1 ))
        done
      }
      MAIN_FAIL=1 map "$label" || fail 'post-blocker REST-head map'
    )
    grep -qx 104 "$T/normal-rest-heads" || fail 'polluted store skipped REST head read'
  else
    : > "$T/head-fetches"
    HEADS_WORK=1 MAIN_FAIL=1 map "$label" || fail 'post-blocker Git-head map'
    grep -q refs/pull/104/head "$T/head-fetches" || fail 'blocker store skipped Git head fetch'
  fi
  grep -q $'files/missing\t104\t' "$am" || fail "next REST-main map lost blocker via $route"
  ! grep -qx 104 "$am.missing" || fail "next REST-main map left blocker unread via $route"
done
echo 'fix1: blocker recheck followed by REST-main map reads head through Git/REST; old polluted store recovers'
# A known SHA from ls-remote, but no Git object, uses the same fallback.
rm -f "$bm.recheck" "$bm.recheck.rest."*
WS=$T/blocker BATCH_HEADS_RECHECK_MAX=0 _open_blocker_has "$bm" 104 files/missing || fail 'listed unread head not rechecked'
# Renamed-away and Unicode paths, plus a verified empty list, keep exact Git semantics.
for target in "$h102" "$base"; do
  g update-ref refs/pull/104/head "$target"
  rm -f "$bm.recheck" "$bm.recheck.rest."*
  rc=0; WS=$T/blocker _open_blocker_has "$bm" 104 files/old || rc=$?
  if [[ $target == "$h102" ]]; then
    [[ $rc == 0 ]] || fail 'REST omitted renamed-away path'
    WS=$T/blocker _open_blocker_has "$bm" 104 files/é || fail 'REST omitted Unicode path'
  else [[ $rc == 1 && $(wc -l < "$bm.recheck.rest.104") == 2 ]] || fail 'verified empty list'; fi
done
g update-ref refs/pull/104/head "$h104"
# An incomplete comparison/commit, full response or REST failure never proves absence.
# Each failure is attempted once per map, including after a fresh process sources the library.
for setting in '{"omit_file":true}' '{"bad_head_commit":true}' '{"full_files":true}' '{"status":429}'; do
  rm -f "$bm.recheck" "$bm.recheck.rest."*; rm -rf "$T/budget"
  echo "$setting" > "$T/settings"; before=$(calls); rc=0
  WS=$T/blocker _open_blocker_has "$bm" 104 files/missing || rc=$?
  [[ $rc == 2 && $(calls) -gt $before ]] || fail "incomplete blocker accepted: $setting"
  grep -qx $'104\trestfail\trest' "$bm.recheck" || fail 'missing per-map restfail'
  [[ ! -e $bm.recheck.rest.104 ]] || fail 'incomplete list published'
  before=$(calls); rc=0
  (source "$here/tools/batch_lib.sh"; WS=$T/blocker _open_blocker_has "$bm" 104 files/own) || rc=$?
  [[ $rc == 2 && $(calls) == "$before" ]] || fail 'failed REST repeated for another file'
done
echo '{}' > "$T/settings"; rm -rf "$T/budget"
# Blockers share the main reader's hard hourly budget; no separate head allowance.
rm -f "$bm.recheck" "$bm.recheck.rest."*; before=$(calls); rc=0
WS=$T/blocker BATCH_MAP_REST_MAIN_HOUR=1 _open_blocker_has "$bm" 104 files/missing || rc=$?
[[ $rc == 2 && $(calls) == $((before + 1)) ]] || fail 'blocker bypassed main budget'
MAIN_FAIL=1 map blocker || fail 'next blocker map'
[[ ! -e $bm.recheck && ! -e $bm.recheck.rest.104 ]] || fail 'recheck cache survived next map'
# Deadlines apply before a batch sets deadline, and before every blocker REST read.
for name in hdl mdl SITE_DEADLINE BATCH_PR_DEADLINE hold_until lease_until land_until r_until deadline; do
  rm -f "$bm.recheck" "$bm.recheck.rest."*
  printf '104\t%s\n' "$h101" > "$bm.tagged"
  before=$(calls); rc=0
  (hdl=$(( $(date +%s) + 900 )); declare "$name=$(( $(date +%s) - 10 ))"
   WS=$T/blocker _open_blocker_has "$bm" 104 files/missing) || rc=$?
  [[ $rc == 2 && $(calls) == "$before" ]] || fail "expired blocker bound ignored: $name"
done
for kind in lease hold; do
  rm -f "$bm.recheck" "$bm.recheck.rest."*
  before=$(calls); rc=0
  (hdl=$(( $(date +%s) + 900 ))
   lease_until() { if [[ $kind == lease ]]; then echo "$(( $(date +%s) - 10 ))"; else echo "$hdl"; fi; }
   hold_until() { if [[ $kind == hold ]]; then echo "$(( $(date +%s) - 10 ))"; else echo "$hdl"; fi; }
   WS=$T/blocker _open_blocker_has "$bm" 104 files/missing) || rc=$?
  [[ $rc == 2 && $(calls) == "$before" ]] || fail "expired blocker $kind function ignored"
done
# Three blockers exhaust the map's attempt cap, also across fresh shell processes.
rm -f "$bm.recheck" "$bm.recheck.rest."*; rm -rf "$T/budget"
for n in 104 106 107 108; do
  g update-ref "refs/pull/$n/head" "$h104"
  printf '%s\t%s\n' "$n" "$h101" >> "$bm.tagged"
  printf '%s\tunknown\tfetch\n' "$n" >> "$bm.recheck"
  before=$(calls); rc=0
  (source "$here/tools/batch_lib.sh"; WS=$T/blocker _open_blocker_has "$bm" "$n" files/missing) || rc=$?
  if [[ $n == 108 ]]; then
    [[ $rc == 2 && $(calls) == "$before" ]] || fail 'fourth blocker exceeded map cap'
  else
    expected=2; [[ $n != 104 ]] || expected=3
    [[ $rc == 0 && $(calls) == $((before + expected)) ]] || fail 'blocker did not reuse verified controls'
  fi
done
[[ $(cat "$bm.recheck.rest.count") == 3 ]] || fail 'map cap not persisted'
for n in 106 107 108; do g update-ref -d "refs/pull/$n/head"; done
# X/Y/H now obeys the stale rule: last-known-main bases hold, and a history
# union includes p even when H restores X's bytes. A later main invalidates it.
new restfresh; rm -rf "$T/budget"
g checkout -qb rest-main-view "$x"; echo view > "$T/src/files/view"; commit xview; xview=$(g rev-parse HEAD)
g merge -q --no-ff -m yview "$y"; yview=$(g rev-parse HEAD)
g checkout -q main
# Fetch only X's view; Y's missing history tree must be reconstructed over REST.
git -C "$T/restfresh" fetch -q origin "$xview"
git -C "$T/restfresh" update-ref refs/batch/main "$xview"
g update-ref refs/heads/main "$xview"; g update-ref refs/pull/104/head "$restored"
fm=$T/restfresh.out/map
printf '%s\n' "$xview" > "$fm.main"
printf '104\t%s\n106\t%s\n' "$h101" "$h101" > "$fm.tagged"
WS=$T/restfresh _bop_main_rest 0 > /dev/null || fail 'X view main read'
rc=0; WS=$T/restfresh _open_blocker_has "$fm" 104 files/own || rc=$?
[[ $rc == 1 && $(head -n 1 "$fm.recheck.rest.104") == "oma-rest-recheck 2 $restored $xview $x 1" ]] || fail 'X/H history cache fixture'
WS=$T/restfresh _open_blocker_has "$fm" 104 files/p || fail 'history union missed restored path'
g update-ref refs/heads/main "$yview"; g update-ref refs/pull/106/head "$restored"
WS=$T/restfresh _bop_main_rest 0 > /dev/null || fail 'Y view main read'
printf '106\tunknown\tfetch\n' >> "$fm.recheck"
WS=$T/restfresh _open_blocker_has "$fm" 106 files/p || fail 'new recheck missed H adding p against Y'
before=$(calls); rc=0
WS=$T/restfresh _open_blocker_has "$fm" 104 files/own || rc=$?
[[ $rc == 2 && $(calls) == "$before" ]] || fail 'cached REST absence survived advancing main'
# Unknown identity and unknown/divergent newest-main ancestry also hold.
cp "$fm.recheck.rest.106" "$T/rest-entry"
for invalid in 'files/p' "oma-rest-recheck 2 unknown $yview $y" "oma-rest-recheck 2 $restored $yview unknown" \
  "oma-rest-recheck 2 0000000000000000000000000000000000000001 $yview $y" "oma-rest-recheck 2 $restored $yview $x"; do
  printf '%s\n' "$invalid" > "$fm.recheck.rest.106"
  rc=0; WS=$T/restfresh _open_blocker_has "$fm" 106 files/absent || rc=$?
  [[ $rc == 2 ]] || fail 'unknown REST cache identity accepted'
done
cp "$T/rest-entry" "$fm.recheck.rest.106"
for pin in "$h101" 0000000000000000000000000000000000000001; do
  printf '%s\n' "$pin" > "$fm.main"
  rc=0; WS=$T/restfresh _open_blocker_has "$fm" 106 files/absent || rc=$?
  [[ $rc == 2 ]] || fail 'unknown/divergent newest main accepted from REST cache'
done
g update-ref refs/heads/main "$main"; g update-ref refs/pull/104/head "$h104"; g update-ref -d refs/pull/106/head
# Both batch map fallbacks remove REST entries and their per-map attempt counter.
(
  eval "$(sed -n '/^    keep_last_map() {/,/^    }/p' "$here/tools/batch_pr.sh")"
  eval "$(sed -n '/^    no_map() {/,/^    }/p' "$here/tools/batch_pr.sh")"
  BC=$T/cleanup
  for suffix in queue open-paths.heads open-paths.unheard open-paths.good.heads open-paths.good.missing open-paths.good.queue open-paths.good open-paths.good.nohead; do : > "$BC.$suffix"; done
  for action in keep_last_map no_map; do
    touch "$BC.open-paths.recheck.rest.104" "$BC.open-paths.recheck.rest.count"
    "$action" || fail "$action cleanup fixture"
    ! compgen -G "$BC.open-paths.recheck.rest.*" > /dev/null || fail "$action retained REST state"
  done
)
echo 'fix round 1: X/Y/H cache invalidation; all deadline/lease bounds; three blockers/map; verified controls reuse; fallback cleanup'
# Switch off: identical unknown-head return, metadata and logs to BUILD 5; no REST calls.
control blockoff $'off\n'; before=$(calls)
for version in old new; do
  om=$T/blockoff.out/$version
  printf '104\t%s\n' "$h101" > "$om.tagged"
  lib=$here/tools/batch_lib.sh; [[ $version != old ]] || lib=${BATCH_MAP_BASE_LIB:-$lib}
  rc=0; (source "$lib"; WS=$T/blockoff _open_blocker_has "$om" 104 files/missing) > "$om.stdout" 2> "$om.stderr" || rc=$?
  [[ $rc == 2 && ! -e $om.recheck.rest.104 ]] || fail 'disabled blocker changed'
done
for suffix in recheck stdout stderr; do cmp "$T/blockoff.out/old.$suffix" "$T/blockoff.out/new.$suffix" || fail "disabled blocker $suffix differs"; done
[[ $(calls) == "$before" ]] || fail 'disabled blocker called REST'
echo 'BUILD 6: site REST main/deadline; verified blocker has/absent/empty; restfail once; shared budget; switch-off parity'
for value in on $'on\n\n' $'off\n'; do
  label=off$RANDOM; control "$label" "$value"; before=$(calls)
  MAIN_FAIL=1 map "$label" || fail 'disabled setup fallback'
  [[ $(calls) == "$before" ]] || fail 'off made a REST call'
  grep -q "read on main as the job's setup left it" "$T/$label.stderr" || fail 'off fallback changed'
  [[ -s $T/$label.out/map.main ]] || fail 'stale OFF map lost pin'
done
control killed $'on\n' 1; before=$(calls)
MAIN_FAIL=1 map killed || fail 'kill-file setup fallback'
[[ $(calls) == "$before" ]] || fail 'kill switch made a call'
# ROOT's exact committed ON is required, independently of cached WS controls.
g update-ref refs/remotes/origin/main "$main"
new legacy_on
WS=$T/legacy_on ROOT=$T/src _bop_main_rest_on || fail 'newer code main unavailable'
"$REST_REAL_GIT" clone -q --depth=1 "file://$T/src" "$T/shallowroot"
WS=$T/git ROOT=$T/shallowroot _bop_main_rest_on || fail 'shallow ROOT rejected despite complete local ancestry'
WS=$T/legacy_on ROOT=$T/shallowroot _bop_main_rest_on || fail 'shallow ROOT required missing ancestry'
! GIT_NO_LAZY_FETCH=1 git -C "$T/legacy_on" cat-file -e "$main" 2>/dev/null || fail 'stale WS fixture has ROOT main'
! GIT_NO_LAZY_FETCH=1 git -C "$T/shallowroot" cat-file -e "$main^" 2>/dev/null || fail 'ROOT fixture has parent history'
new shallow_on; MAIN_FAIL=1 ROOT=$T/shallowroot map shallow_on || fail 'shallow ROOT with stale ON cache lost REST fallback'
if WS=$T/legacy_on ROOT= _bop_main_rest_on; then fail 'missing ROOT enabled REST'; fi
control legacy $'off\n'; before=$(calls)
ROOT=$T/src MAIN_FAIL=1 map legacy || fail 'legacy setup fallback'
[[ $(calls) == "$before" ]] || fail 'diverging mains made REST calls'
g checkout -q p101; before=$(calls)
ROOT=$T/src MAIN_FAIL=1 map legacy_on || fail 'PR-root setup fallback'
[[ $(calls) == "$before" ]] || fail 'PR checkout enabled REST'
g checkout -q main
# An OFF job checkout rejects stale ON caches, even with an uncommitted ON file.
for mode in off kill absent; do
  control root$mode $'off\n'
  git -C "$T/root$mode" checkout -q --detach refs/remotes/origin/main
  if [[ $mode == kill ]]; then
    printf 'on\n' > "$T/root$mode/.github/batch-map-rest-main"; touch "$T/root$mode/.github/lanes-rest-off"
  elif [[ $mode == absent ]]; then rm "$T/root$mode/.github/batch-map-rest-main"; fi
  git -C "$T/root$mode" add -A; git -C "$T/root$mode" commit --allow-empty -qm "ROOT $mode"
  git -C "$T/root$mode" update-ref refs/remotes/origin/main HEAD
  printf 'on\n' > "$T/root$mode/.github/batch-map-rest-main"
  before=$(calls)
  ROOT=$T/root$mode MAIN_FAIL=1 map legacy_on || fail "ROOT $mode setup fallback"
  [[ $(calls) == "$before" ]] || fail "ROOT $mode made REST calls"
done
# An OFF in either newer WS ref beats an older ROOT whose HEAD is its origin/main.
g checkout -qb control_newer "$main"; printf 'off\n' > "$T/src/.github/batch-map-rest-main"; commit newer-off; newer_off=$(g rev-parse HEAD)
g checkout -q main
for ref in refs/batch/main refs/remotes/origin/main; do
  label=newer$RANDOM; new "$label"; git -C "$T/$label" fetch -q origin "$newer_off"
  git -C "$T/$label" update-ref "$ref" "$newer_off"
  before=$(calls)
  if WS=$T/$label ROOT=$T/src _bop_main_rest_on; then fail 'old ROOT overrode newer OFF'; fi
  MAIN_FAIL=1 ROOT=$T/src map "$label" || true
  [[ $(calls) == "$before" ]] || fail 'newer OFF made REST calls'
done
# Missing on-blob is locally OFF, but a successful Git map can still pin its tree.
# Copy loose objects so removing exactly this blob does not remove any history/tree.
git init -q "$T/blobless"; git -C "$T/blobless" config remote.origin.url "$T/src"
while read -r oid kind; do
  [[ $kind != blob ]] || continue
  "$REST_REAL_GIT" -C "$T/src" cat-file "$kind" "$oid" | "$REST_REAL_GIT" -C "$T/blobless" hash-object -w -t "$kind" --stdin > /dev/null
done < <(g cat-file --batch-all-objects --batch-check='%(objectname) %(objecttype)')
git -C "$T/blobless" update-ref refs/batch/main "$main"
if WS=$T/blobless _bop_main_rest_on; then fail 'missing switch blob enabled REST'; fi
WS=$T/blobless _bop_main_switch "$T/blobless" "$main" tree-only || fail 'blobless Git snapshot could not be pinned'
git -C "$T/blobless" update-ref refs/remotes/origin/main "$main"; git -C "$T/blobless" update-ref HEAD "$main"
ROOT=$T/blobless WS=$T/legacy_on _bop_main_rest_on || fail 'ROOT switch required its blob instead of its tree entry'
mkdir -p "$T/blobless.keep" "$T/blobless.out"
MAIN_FAIL=0 map blobless || fail 'blobless Git map'
[[ $(cat "$T/blobless.out/map.main") == "$main" ]] || fail 'blobless Git map unpinned'
# A missing tree needed by a head diff is unread; neither REST nor Git may fill it.
missing_tree=$(g rev-parse "$h102:files")
git init -q "$T/missingtree"; git -C "$T/missingtree" config remote.origin.url "$T/src"
while read -r oid kind; do
  [[ $oid != "$missing_tree" && ( $kind != blob || $oid == b3d86404ab540b6e27a80c1e6db0d9c0113e2ddd ) ]] || continue
  "$REST_REAL_GIT" -C "$T/src" cat-file "$kind" "$oid" | "$REST_REAL_GIT" -C "$T/missingtree" hash-object -w -t "$kind" --stdin > /dev/null
done < <(g cat-file --batch-all-objects --batch-check='%(objectname) %(objecttype)')
git -C "$T/missingtree" update-ref refs/batch/main "$main"
mkdir -p "$T/missingtree.keep" "$T/missingtree.out"
before=$(calls)
MAIN_FAIL=1 map missingtree || fail 'missing-tree map failed as a whole'
grep -qx 102 "$T/missingtree.out/map.missing" || fail 'missing head tree was not unread'
! GIT_NO_LAZY_FETCH=1 git -C "$T/missingtree" cat-file -e "$missing_tree" 2>/dev/null || fail 'diff lazily fetched its tree'
tail -n +$((before + 1)) "$T/calls" > "$T/missingtree.calls"
! grep -q '^git/trees/' "$T/missingtree.calls" || fail 'missing diff tree fetched via REST'
# The workflow token alias is accepted only explicitly, and does not export GITHUB_TOKEN.
new scoped
(GITHUB_TOKEN= GH_TOKEN=ghs_job_fixture BATCH_MAP_REST_MAIN_JOB=1 MAIN_FAIL=1 map scoped) || fail 'scoped workflow token unavailable'
! grep -q 'export GITHUB_TOKEN' "$here/.github/workflows/batch-pr.yml" || fail 'step-wide GITHUB_TOKEN export'
new no_token; before=$(calls)
GITHUB_TOKEN= MAIN_FAIL=1 map no_token || fail 'missing-token setup fallback'
[[ $(calls) == "$before" ]] || fail 'GH_TOKEN used'
new env_off; before=$(calls)
LANES_REST=0 MAIN_FAIL=1 map env_off || fail 'lanes-off setup fallback'
[[ $(calls) == "$before" ]] || fail 'disabled lanes called REST'
# Failure keeps precisely the original map/return result, with a diagnostic for REST.
new failed; rm -rf "$T/budget"; echo '{"status":503}' > "$T/settings"
MAIN_FAIL=1 map failed || fail 'failed REST lost setup fallback'
new baseline; GITHUB_TOKEN= MAIN_FAIL=1 map baseline || fail 'setup fallback without token'
diff -ru "$T/baseline.out" "$T/failed.out" || fail 'REST failure output changed'
grep -q "read on main as the job's setup left it" "$T/failed.stderr" || fail 'failure fallback changed'
[[ ! -f $T/failed/.git/oma-map-rest-main/read.git/refs/oma/main-rest ]] || fail 'failed REST published ref'
# An unchanged old Git main still uses the pre-existing fallback after REST fails.
new stale_old; new stale_new
for label in stale_old stale_new; do git -C "$T/$label" update-ref refs/batch/main "$base"; done
GITHUB_TOKEN= MAIN_FAIL=1 map stale_old || fail 'original cached-main fallback'
MAIN_FAIL=1 map stale_new || fail 'cached-main fallback lost'
diff -ru "$T/stale_old.out" "$T/stale_new.out" || fail 'failed REST changed cached-main fallback'
# OFF stale fallback is intentionally different from main's #341618: pin,
# conservative path union, no exact reuse, no publication. Tested separately by
# test_batch_map_rest_main_stale.sh with ON, OFF, and an absent switch.
fixed=$(date +%s)
# Disabled successful Git reads also keep the original bytes (freeze only shell timings).
g checkout -q main; printf 'off\n' > "$T/src/.github/batch-map-rest-main"; commit disabled
new gitoff_old; new gitoff_new
fixed=$(date +%s)
date() { if [[ $* == +%s ]]; then echo "$fixed"; else command date "$@"; fi; }
MAIN_FAIL=0 MAP_LIB=${BATCH_MAP_BASE_LIB:-$here/tools/batch_lib.sh} map gitoff_old || fail 'disabled baseline Git'
MAIN_FAIL=0 map gitoff_new || fail 'disabled Git'
diff -ru "$T/gitoff_old.out" "$T/gitoff_new.out" || fail 'disabled successful map differs'
diff -ru "$T/gitoff_old.keep" "$T/gitoff_new.keep" || fail 'disabled successful cache differs'
[[ ! -e $T/gitoff_new/.git/oma-map-rest-main/known-main ]] || fail 'fresh OFF wrote guard metadata'
cmp "$T/gitoff_old.stdout" "$T/gitoff_new.stdout"; cmp "$T/gitoff_old.stderr" "$T/gitoff_new.stderr"
unset -f date
# Switch-OFF maps keep the legacy recheck even in a shallow clone: a moved head
# already contained in main holds nothing (1), not an unread ancestry hold (2).
"$REST_REAL_GIT" clone -q --depth=2 --branch main "file://$T/src" "$T/shallowoff"
mkdir -p "$T/shallowoff.keep" "$T/shallowoff.out"
before=$(calls)
MAIN_FAIL=0 map shallowoff || fail 'shallow switch-OFF map'
[[ ! -e $T/shallowoff.out/map.main ]] || fail 'shallow switch-OFF map pinned'
[[ $(calls) == "$before" ]] || fail 'shallow switch-OFF map called REST'
[[ $(git -C "$T/shallowoff" show refs/batch/main:.github/batch-map-rest-main) == off ]] || fail 'shallow fixture switch is not OFF'
printf '102\t%s\n' "$h102" > "$T/shallowoff.out/map.tagged"
g update-ref refs/pull/102/head "$main"
rc=0; WS=$T/shallowoff _open_blocker_has "$T/shallowoff.out/map" 102 files/renamed || rc=$?
[[ $rc == 1 ]] || fail "shallow unpinned contained head returned $rc, expected legacy 1"
[[ $(git -C "$T/shallowoff" rev-parse --is-shallow-repository) == true ]] || fail 'recheck fixture lost its shallow boundary'
[[ $(git -C "$T/shallowoff" merge-base refs/batch/main "$main") == "$main" ]] || fail 'moved head not contained in main'
if [[ -n ${BATCH_MAP_BASE_LIB:-} ]]; then
  rc=0; (source "$BATCH_MAP_BASE_LIB"; WS=$T/shallowoff _open_blocker_has "$T/shallowoff.out/map" 102 files/renamed) || rc=$?
  [[ $rc == 1 ]] || fail 'baseline shallow unpinned recheck differs'
fi
g update-ref refs/pull/102/head "$h102"
echo 'shallow switch-OFF unpinned recheck: contained moved head returns legacy 1'
# Switch-OFF reuse clears pins; an enabled historical map retains its snapshot.
# A warm exact entry becomes a conservative union after REST fails; rechecks use newest known main.
cp "$T/q" "$T/q.full"; printf '102 bob 2026-12-02T00:00:00Z\n' > "$T/q"
for mode in off failure; do
  new site$mode
  if [[ $mode == off ]]; then MAIN_FAIL=0 map site$mode || fail 'site OFF map'
  else
    g reset -q --hard "$main"
    MAIN_FAIL=0 map site$mode || fail 'site fresh cache seed'
    MAIN_FAIL=1 map site$mode || fail 'site failed-REST map'
  fi
  if [[ $mode == off ]]; then [[ ! -e $T/site$mode.out/map.main ]] || fail "site OFF source pinned"
  else [[ $(cat "$T/site$mode.out/map.main") == "$main" ]] || fail "historical source lost pin"; fi
  printf '102\t%s\n' "$h102" > "$T/site$mode.out/map.tagged"
  BATCH_OPEN_PATHS=$T/site$mode.out/map BATCH_OPEN_PATHS_AT=$(date +%s)
  printf 'stale\n' > "$BC/open-paths.main"
  reuse_open_paths || fail "site $mode reuse"
  if [[ $mode == off ]]; then [[ ! -e $BC/open-paths.main ]] || fail "site OFF retained pin"
  else cmp "$T/site$mode.out/map.main" "$BC/open-paths.main" || fail "site historical pin lost"; fi
  git -C "$T/site$mode" fetch -q origin "$main"
  git -C "$T/site$mode" update-ref refs/batch/main "$main"
  g update-ref refs/pull/102/head "$moved"
  rc=0; WS=$T/site$mode open_blocker_first "$BC/open-paths" files/rechecked 102 > "$T/answer" || rc=$?
  [[ $rc == 0 && $(cat "$T/answer") == 102 ]] || fail "site $mode moved head not rechecked against Git main"
  rc=0; WS=$T/site$mode open_blocker_first "$BC/open-paths" files/renamed 102 > "$T/answer" || rc=$?
  [[ $rc == 1 && ! -s $T/answer ]] || fail "site $mode removed path still held"
  g update-ref refs/pull/102/head "$h102"
done
mv "$T/q.full" "$T/q"; g reset -q --hard "$main"
echo 'fresh switch-OFF files/stdout/stderr byte-identical to main; stale fallback uses unconditional safety fixes'
# Direct reader tests exercise the same isolated transport, without repeating head reads.
reader() { python3 -I "$here/.github/batch_map_rest_main.py" "$T/$1/.git" 30 > "$T/reader.out" 2> "$T/reader.err"; }
for setting in '{"bad_commit":true}' '{"bad_parent":true}' '{"bad_tree":true}' '{"truncated":true}' '{"status":302}' '{"headerless":true}'; do
  label=bad$RANDOM; new "$label"; rm -rf "$T/budget"; echo "$setting" > "$T/settings"
  if reader "$label"; then fail "unverified main: $setting"; fi
  [[ ! -s $T/reader.out ]] || fail 'failure printed main'
done
# A direct reader may fetch only the exact ON blob, and stores it for subsequent local controls.
for mode in good bad; do
  cp -a "$T/blobless" "$T/blob$mode"; rm -rf "$T/blob$mode/.git/oma-map-rest-main" "$T/budget"
  # blobless was built without blobs; ensure its switch did not arrive during the Git-map fixture.
  onpath=$T/blob$mode/.git/objects/b3/d86404ab540b6e27a80c1e6db0d9c0113e2ddd
  rm -f "$onpath"
  if GIT_NO_LAZY_FETCH=1 git -C "$T/blob$mode" cat-file -e b3d86404ab540b6e27a80c1e6db0d9c0113e2ddd 2>/dev/null; then fail 'blob fixture unexpectedly packed'; fi
  if [[ $mode == bad ]]; then echo '{"bad_blob":true}' > "$T/settings"; else echo '{}' > "$T/settings"; fi
  before=$(calls)
  if reader blob$mode; then [[ $mode == good ]] || fail 'bad switch blob accepted'
  else [[ $mode == bad ]] || fail 'valid switch blob rejected'; fi
  tail -n +$((before + 1)) "$T/calls" > "$T/blob.calls"
  [[ $(grep -c '^git/blobs/' "$T/blob.calls") == 1 ]] || fail 'exact ON blob was not fetched once'
  if [[ $mode == good ]]; then WS=$T/blobgood _bop_main_rest_on || fail 'verified ON blob not locally reusable'; fi
done
# Floor, cap and Retry-After persist across processes and separate read caches.
for setting in '{"remaining":3999}' '{"status":429,"retry":"120"}' '{"status":403,"retry":"Wed, 01 Jan 2099 00:00:00 GMT"}'; do
  label=rate$RANDOM; new "$label"; rm -rf "$T/budget"; echo "$setting" > "$T/settings"
  if reader "$label"; then fail 'rate refusal accepted'; fi
  before=$(calls); echo '{}' > "$T/settings"; other=rate$RANDOM; new "$other"
  if SHARD=other-site reader "$other"; then fail 'shared runner rate refusal ignored'; fi
  [[ $(calls) == "$before" ]] || fail 'call made while rate limited'
done
rm -rf "$T/budget"; new cap; before=$(calls)
if BATCH_MAP_REST_MAIN_HOUR=1 reader cap; then fail 'hour cap ignored'; fi
[[ $(calls) == $((before + 1)) ]] || fail 'hour cap exceeded'
if BATCH_MAP_REST_MAIN_HOUR=1 reader cap; then fail 'cap reset by new process'; fi
[[ $(calls) == $((before + 1)) ]] || fail 'hour cap not persistent'
rm -rf "$T/budget"; new passcap; before=$(calls)
if BATCH_MAP_REST_MAIN_CALLS=2 reader passcap; then fail 'per-pass cap ignored'; fi
[[ $(calls) == $((before + 2)) ]] || fail 'per-pass cap exceeded'
# Catch up 611 commits in seven commit-list pages, without a call per commit.
new catchup
"$REST_REAL_GIT" -C "$T/catchup" fetch -q origin "$main"
"$REST_REAL_GIT" -C "$T/catchup" update-ref refs/remotes/origin/main "$main"
g checkout -qb long "$main"
for (( i=0; i<611; i++ )); do g commit --allow-empty -qm "history $i"; done
long=$(g rev-parse HEAD); g update-ref refs/heads/main "$long"; g checkout -q main
rm -rf "$T/budget"; before=$(calls)
reader catchup || fail "611-behind reader: $(cat "$T/reader.err")"
[[ $(cat "$T/reader.out") == "$long" ]] || fail '611-behind wrong main'
tail -n +$((before + 1)) "$T/calls" > "$T/catchup.calls"
[[ $(grep -c '^commits?' "$T/catchup.calls") == 7 ]] || fail '611-behind did not use seven list pages'
[[ $(grep -c '^compare/' "$T/catchup.calls") == 1 ]] || fail 'comparison is not just one ancestry preflight'
[[ $(grep -c '^git/commits/' "$T/catchup.calls") == 1 ]] || fail 'history read one commit at a time'
[[ $(wc -l < "$T/catchup.calls") -le 13 ]] || fail '611-behind exceeded 13 calls'
[[ $(git -C "$T/catchup/.git/oma-map-rest-main/read.git" rev-list --count "$main..$long") == 611 ]] || fail 'incomplete catch-up graph'
! GIT_NO_LAZY_FETCH=1 git -C "$T/catchup" cat-file -e "$long" 2>/dev/null || fail 'catch-up promoted objects'
# Every list page uses the immutable tip. Corrupt/cut/repeated pages and a
# genuinely missing graph parent fail even if the endpoint omits it consistently.
for setting in '{"bad_list":true}' '{"bad_list_parent":true}' '{"duplicate_list":true}' '{"truncated_list":true}' '{"changed_list_page":true}' '{"missing_list_parent":true}'; do
  label=page$RANDOM; new "$label"
  "$REST_REAL_GIT" -C "$T/$label" fetch -q origin "$main"
  "$REST_REAL_GIT" -C "$T/$label" update-ref refs/remotes/origin/main "$main"
  rm -rf "$T/budget"; echo "$setting" > "$T/settings"
  if reader "$label"; then fail "invalid commit list accepted: $setting"; fi
  [[ ! -s $T/reader.out ]] || fail 'bad commit list printed main'
  ! git -C "$T/$label/.git/oma-map-rest-main/read.git" rev-parse --verify refs/oma/main-rest > /dev/null 2>&1 || fail 'bad commit list published ref'
done
echo '{}' > "$T/settings"
echo 'catch-up: 611 commits, seven commit-list pages, at most 13 calls; malformed pages and missing parents rejected'
# The mock must cap Compare at 250 across pages, though production only uses
# its first page for an early status check and never consumes its commits.
REST_QUERY_HAVE=$main REST_QUERY_HEAD=$long python3 - "$T/bin/curl" <<'PYCAP'
import os, runpy, sys
from unittest.mock import patch
root = os.environ["REST_FIXTURE"]
argv = [sys.argv[1], "-q", "-K", "-", "--dump-header", root + "/cap.headers", "--output", root + "/cap.body",
        "https://api.github.com/repos/o/r/compare/" + os.environ["REST_QUERY_HAVE"] + "..." + os.environ["REST_QUERY_HEAD"] + "?per_page=100&page=3"]
import io, json
with patch.object(sys, "argv", argv), patch.object(sys, "stdin", io.StringIO("Authorization: Bearer ghs_job_fixture")):
    try:
        runpy.run_path(argv[0])
    except SystemExit as e:
        assert e.code == 0
with open(root + "/cap.body") as f:
    body = json.load(f)
assert body["total_commits"] == 611 and len(body["commits"]) == 50
PYCAP
# Behind, divergent and disconnected tips stop before any history-list calls.
for mode in behind diverged unrelated; do
  label=early$mode; new "$label"
  "$REST_REAL_GIT" -C "$T/$label" fetch -q origin "$main"
  "$REST_REAL_GIT" -C "$T/$label" update-ref refs/remotes/origin/main "$main"
  case $mode in
    behind) remote=$base ;;
    diverged) remote=$h104 ;;
    unrelated) remote=$h103 ;;
  esac
  # These branch tips all contain the switch except the unrelated root; graft
  # the control-bearing tree onto an orphan to exercise the ancestry preflight.
  if [[ $mode == unrelated ]]; then remote=$(echo disconnected | g commit-tree "$(g rev-parse "$main^{tree}")"); fi
  g update-ref refs/heads/main "$remote"
  rm -rf "$T/budget"; before=$(calls)
  if reader "$label"; then fail "accepted $mode main"; fi
  tail -n +$((before + 1)) "$T/calls" > "$T/early.calls"
  ! grep -q '^commits?' "$T/early.calls" || fail "$mode main paged history"
  [[ $(grep -c '^compare/' "$T/early.calls" || true) -le 1 ]] || fail "$mode preflight paged Compare"
done
g update-ref refs/heads/main "$long"
# A signature absent from the list payload must fail closed, even if the tip's
# git/commits payload is sufficient to reconstruct it. No unverified ref appears.
signed=$(g cat-file commit "$long" | python3 -c 'import sys; h, b = sys.stdin.buffer.read().split(b"\n\n", 1); sys.stdout.buffer.write(h + b"\ngpgsig fixture signature\n continuation\n\n" + b)' | g hash-object -t commit -w --stdin)
g update-ref refs/heads/main "$signed"
for mode in full missing; do
  label=signed$mode; new "$label"
  "$REST_REAL_GIT" -C "$T/$label" fetch -q origin "$main"
  "$REST_REAL_GIT" -C "$T/$label" update-ref refs/remotes/origin/main "$main"
  rm -rf "$T/budget"; echo '{}' > "$T/settings"
  [[ $mode == full ]] || echo '{"missing_list_signature":true}' > "$T/settings"
  if reader "$label"; then [[ $mode == full ]] || fail 'missing signature accepted from list'
  else [[ $mode == missing ]] || fail "signed payload rejected: $(cat "$T/reader.err")"; fi
  if [[ $mode == missing ]]; then
    [[ ! -s $T/reader.out ]] || fail 'missing signature printed main'
    ! git -C "$T/$label/.git/oma-map-rest-main/read.git" rev-parse --verify refs/oma/main-rest > /dev/null 2>&1 || fail 'missing signature published ref'
  fi
done
echo '{}' > "$T/settings"; g update-ref refs/heads/main "$long"
echo 'history preflight: non-forward tips stop early; unavailable signature bytes fail closed'
# Paging makes the old 40-call exhaustion history unnecessary. Exercise the
# actual reservation path directly: environment overrides cannot raise 40/60.
rm -rf "$T/budget"; new hardcap
python3 - "$here/.github/batch_map_rest_main.py" "$T" <<'PYCAPS' > "$T/caps.out" 2> "$T/caps.err"
import importlib.util, os, pathlib, sys
spec = importlib.util.spec_from_file_location("reader", sys.argv[1])
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
os.environ["BATCH_MAP_REST_MAIN_CALLS"] = "999"
os.environ["BATCH_MAP_REST_MAIN_HOUR"] = "999"
for expected in (40, 20):
    reader = mod.Reader(sys.argv[2] + "/hardcap/.git", pathlib.Path(sys.argv[2]), 30)
    assert reader.pass_cap == 40 and reader.cap == 60
    for i in range(expected):
        reader.get("git/ref/heads/main")
    try:
        reader.get("git/ref/heads/main")
    except mod.obj.NoAnswer:
        pass
    else:
        raise AssertionError("hard call cap ignored")
    assert reader.made == expected
PYCAPS
# Other shards share this runner/repository allowance; a new runner has its own.
new shardcap; before=$(calls)
if SHARD=site-1 BATCH_MAP_REST_MAIN_CALLS=1 reader shardcap; then fail 'shared runner cap ignored'; fi
[[ $(calls) == "$before" ]] || fail 'another shard bypassed runner allowance'
if RUNNER_NAME=another-runner BATCH_MAP_REST_MAIN_CALLS=1 reader shardcap; then fail 'runner pass cap ignored'; fi
[[ $(calls) == $((before + 1)) ]] || fail 'new runner allocation not independent'
g reset -q --hard "$main"
echo 'load bounds: no history/proofs trees; 40 calls per pass and 60 per runner/repository per hour enforced'
# The hard history bound and rolling-hour accounting cannot be raised/reset by env/window changes.
python3 - "$here/.github/batch_map_rest_main.py" "$T" <<'PYTEST'
import importlib.util, json, os, pathlib, sys, time
spec = importlib.util.spec_from_file_location("reader", sys.argv[1])
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
os.environ["BATCH_MAP_REST_MAIN_HISTORY_MAX"] = "999999"
os.environ["BATCH_MAP_REST_MAIN_BUDGET_DIR"] = sys.argv[2] + "/rolling"
reader = mod.Reader(sys.argv[2] + "/hardcap/.git", pathlib.Path(sys.argv[2]), 30)
assert reader.history_cap == 1000 and reader.floor == 4000
now = time.time()
reader.state_path.write_text(json.dumps({"calls": [now - 3599] * 60, "window_started": now - 7200}))
reader.load_budget()
assert reader.state["used"] == 60
try:
    reader.get("git/ref/heads/main")
except mod.obj.NoAnswer:
    pass
else:
    raise AssertionError("rolling hour reset at an old fixed boundary")
reader.state_path.write_text(json.dumps({"calls": [now - 3601] * 60}))
reader.load_budget()
assert reader.state["used"] == 0
PYTEST
rm -rf "$T/budget"; new history
if BATCH_MAP_REST_MAIN_HISTORY_MAX=1 reader history; then fail 'history cap ignored'; fi
# Mid-job OFF: both ROOT and WS still say ON. The very first calls verify only
# the remote tip/control trees, with no parent-history read, then latch per job.
oldmain=$main
for mode in kill off absent; do
  g checkout -q main
  for (( i=0; i<3; i++ )); do g commit --allow-empty -qm "unread parent $mode $i"; done
  if [[ $mode == kill ]]; then echo no > "$T/src/.github/lanes-rest-off"
  elif [[ $mode == off ]]; then g rm -q .github/lanes-rest-off; printf 'off\n' > "$T/src/.github/batch-map-rest-main"
  else g rm -qr .github; fi
  commit "$mode"; new fresh$mode; new job$mode; rm -rf "$T/budget"
  remote_off=$(g rev-parse main)
  ROOT=$T/job$mode WS=$T/fresh$mode _bop_main_rest_on || fail 'mid-job ON fixture disabled too soon'
  # A blocker is the first REST consumer in this job. It must discover OFF
  # before any pull ref/comparison, then latch across maps and WS checkouts.
  new blockjob$mode; new blockws$mode
  om=$T/blockws$mode.out/map
  printf '104\t%s\n' "$h101" > "$om.tagged"
  before=$(calls); rc=0
  ROOT=$T/blockjob$mode WS=$T/blockws$mode _open_blocker_has "$om" 104 files/missing > "$T/block-off.out" 2> "$T/block-off.err" || rc=$?
  [[ $rc == 2 ]] || fail 'remote OFF blocker accepted'
  tail -n +$((before + 1)) "$T/calls" > "$T/block-off.calls"
  [[ $(grep -c '^git/ref/heads/main' "$T/block-off.calls") == 1 ]] || fail 'blocker skipped remote OFF probe'
  ! grep -qE '^git/ref/pull/|^compare/|^commits\?' "$T/block-off.calls" || fail 'OFF blocker read heads/history'
  job=$(ROOT=$T/blockjob$mode _bop_main_job_dir)
  [[ $(cat "$job/off") == "$remote_off" ]] || fail 'blocker did not latch OFF'
  before=$(calls)
  for n in 104 105; do
    printf '%s\t%s\n' "$n" "$h101" >> "$om.tagged"
    rc=0; ROOT=$T/blockjob$mode WS=$T/blockjob$mode _open_blocker_has "$om" "$n" files/own > /dev/null 2>&1 || rc=$?
    [[ $rc == 2 ]] || fail 'OFF blocker latch ignored'
  done
  [[ $(calls) == "$before" ]] || fail 'OFF blocker repeated REST calls'
  before=$(calls)
  if ROOT=$T/job$mode WS=$T/fresh$mode _bop_main_rest 0 > "$T/reader.out" 2> "$T/reader.err"; then fail 'fresh main disabled but published'; fi
  tail -n +$((before + 1)) "$T/calls" > "$T/control.calls"
  {
    echo 'git/ref/heads/main?'
    echo "git/commits/$remote_off?"
    echo "git/trees/$(g rev-parse "$remote_off^{tree}")?"
    [[ $mode == absent ]] || echo "git/trees/$(g rev-parse "$remote_off:.github")?"
  } > "$T/control.expected"
  cmp "$T/control.expected" "$T/control.calls" || fail 'OFF probe walked history or made extra calls'
  ! grep -q '^git/blobs/' "$T/control.calls" || fail 'OFF switch fetched its blob'
  job=$(ROOT=$T/job$mode _bop_main_job_dir)
  [[ $(cat "$job/off") == "$remote_off" ]] || fail 'remote OFF not remembered for job'
  if ROOT=$T/job$mode WS=$T/fresh$mode _bop_main_rest_on; then fail 'last verified REST OFF ignored'; fi
  before=$(calls)
  MAIN_FAIL=1 ROOT=$T/job$mode map fresh$mode || true
  # Even a direct/new-WS reader in the same job respects the latch.
  if ROOT=$T/job$mode WS=$T/job$mode _bop_main_rest 0 > "$T/reader.out" 2> "$T/reader.err"; then fail 'new WS forgot job OFF'; fi
  [[ $(calls) == "$before" ]] || fail 'REST OFF repeated calls'
  GITHUB_RUN_ID=newjob ROOT=$T/job$mode WS=$T/job$mode _bop_main_rest_on || fail 'OFF latch leaked into another job'
done
g update-ref refs/heads/main "$oldmain"
# A shallow clone cannot prove unrelated histories or cache validity.
"$REST_REAL_GIT" clone -q --depth=1 "file://$T/src" "$T/shallow"
rm -rf "$T/budget"; before=$(calls)
if reader shallow; then fail 'shallow ancestry accepted'; fi
[[ $(calls) == "$before" ]] || fail 'shallow reader called REST'
# The cheaper stale-main alternative has the same semantics for either ref, but
# the old comment's "only more paths" claim is not universal: a revert can vanish.
g reset -q --hard "$main"; g checkout -qb revert
printf 'base\n' > "$T/src/README"; commit revert; reverted=$(g rev-parse HEAD)
[[ $(g diff --name-only "$main" "$reverted" -- README) == README ]] || fail 'revert fixture'
[[ -z $(g diff --name-only "$base" "$reverted" -- README) ]] || fail 'stale-main counterexample'
echo 'stale-main alternative: reverting README to the cached version is missed against that older merge-base'
# Verify history unions even with a complete empty endpoint comparison and
# missing intermediate trees. An omitted history change must remain unread.
g checkout -q main; g reset -q --hard "$main"
g checkout -qb transient "$base"; echo transient > "$T/src/files/transient"; commit transient; transient=$(g rev-parse HEAD)
g rm -q files/transient; commit undo-transient; netzero=$(g rev-parse HEAD)
g checkout -q main
new historyblock; git -C "$T/historyblock" fetch -q origin "$main"
git -C "$T/historyblock" update-ref refs/batch/main "$main"
um=$T/historyblock.out/map
printf '%s\n' "$main" > "$um.main"
printf '104\t%s\n' "$h101" > "$um.tagged"
g update-ref refs/pull/104/head "$netzero"
! GIT_NO_LAZY_FETCH=1 git -C "$T/historyblock" cat-file -e "$transient^{tree}" 2>/dev/null || fail 'history tree unexpectedly local'
[[ -z $(g diff --name-only "$base" "$netzero") ]] || fail 'nonempty endpoint fixture'
rm -rf "$T/budget"; before=$(calls)
WS=$T/historyblock _open_blocker_has "$um" 104 files/transient || fail 'empty endpoint hid changed-and-restored path'
[[ $(sed -n 2p  "$um.recheck.rest.104") == files/transient ]] || fail 'wrong history union'
tail -n +$((before + 1)) "$T/calls" > "$T/historyblock.calls"
grep -qF "compare/$base...$transient?" "$T/historyblock.calls" || fail 'missing history tree not reconstructed'
rm -f "$um.recheck" "$um.recheck.rest."*; echo '{"omit_file":true}' > "$T/settings"
rc=0; WS=$T/historyblock _open_blocker_has "$um" 104 files/transient || rc=$?
[[ $rc == 2 && ! -e $um.recheck.rest.104 ]] || fail 'incomplete history proved absence'
echo '{}' > "$T/settings"
# The REST path follows the last-known-main hold rule, including an empty head.
for target in "$main" descendant; do
  if [[ $target == descendant ]]; then
    g checkout -qb lastknown "$main"; echo future > "$T/src/files/future"; commit future; target=$(g rev-parse HEAD); g checkout -q main
  fi
  g update-ref refs/pull/104/head "$target"
  rm -f "$um.recheck" "$um.recheck.rest."*
  rc=0; WS=$T/historyblock _open_blocker_has "$um" 104 files/future || rc=$?
  [[ $rc == 2 && ! -e $um.recheck.rest.104 ]] || fail 'REST answered at last known main'
done
# An ours merge changes old only relative to its second parent. Combined log
# output omits it; the per-parent union must agree with the pinned Git recheck.
g checkout -qb rest-d "$base"; echo d > "$T/src/files/d"; commit D; d=$(g rev-parse HEAD)
g checkout -qb rest-a1 "$base"; echo v1 > "$T/src/files/old"; commit A1; a1=$(g rev-parse HEAD)
ours=$(printf 'ours merge\n' | g commit-tree "$(g rev-parse "$d^{tree}")" -p "$d" -p "$a1")
echo newer > "$T/src/files/newer"; commit newermain; newer=$(g rev-parse HEAD)
g checkout -q main; g update-ref refs/heads/main "$newer"; g update-ref refs/pull/104/head "$ours"
[[ -z $(g log -c --name-only --format= "$a1..$ours" | sed -n '/^files\/old$/p') ]] || fail 'ours merge fixture'
new mergeblock; git -C "$T/mergeblock" fetch -q origin "$newer"
git -C "$T/mergeblock" update-ref refs/batch/main "$newer"
mm=$T/mergeblock.out/map
printf '%s\n' "$newer" > "$mm.main"; printf '104\t%s\n' "$h101" > "$mm.tagged"
rm -rf "$T/budget"
WS=$T/mergeblock _open_blocker_has "$mm" 104 files/old || fail 'REST per-parent union omitted ours restore'
new mergegit; git -C "$T/mergegit" fetch -q origin "$ours"; git -C "$T/mergegit" fetch -q origin "$newer"
git -C "$T/mergegit" update-ref refs/batch/main "$newer"
gm=$T/mergegit.out/map
printf '%s\n' "$newer" > "$gm.main"; printf '104\t%s\n' "$h101" > "$gm.tagged"; printf '104\t%s\tls\n' "$ours" > "$gm.recheck"
WS=$T/mergegit _open_blocker_has "$gm" 104 files/old || fail 'Git/REST union disagreement'
g update-ref refs/heads/main "$main"; g update-ref refs/pull/104/head "$h104"; g reset -q --hard "$main"
echo 'REST history unions: missing trees rebuilt; incomplete history holds; last-known-main holds; ours merge agrees with Git'

echo 'batch map REST main: all checks passed'

# Stale-main and main-keyed cache regressions use their own independent fixture.
bash "$here/tests/test_batch_map_rest_main_stale.sh"
