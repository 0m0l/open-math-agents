#!/usr/bin/env bash
# The dispatcher's background read of main (tools/merger_loop.sh main_prefetch): a slow read holds neither the dispatcher
# nor base.lock, base then moves in one step, the stamp is when the read began; a failed read backs off and leaves
# nothing; an unchanged main and the switch start no read; a busy base.lock keeps the read for the next try; a main that
# is whole in a worker's copy is taken from it.
set -euo pipefail
ROOT_REPO=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $*"; [[ ! -s $T/root/merger_out.txt ]] || tail -5 "$T/root/merger_out.txt"; exit 1; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
for f in refresh main_prefetch_on main_from_slots main_from_rest main_prefetch_fetch main_prefetch_drop main_prefetch dispatcher_refresh; do
  awk "/^$f\\(\\) \\{/,/^\\}/" "$ROOT_REPO/tools/merger_loop.sh"
done > "$T/fns.sh"
cat >> "$T/fns.sh" <<'S'
review_tools_rev() { return 1; }
use_reviewed_checkout_revision() { :; }
load_held_batch_rows() { :; }
load_manual_pr_holds() { :; }
api_refs_on() { return 0; }
S
# Make the temporary bare repository's HEAD point at the fetch destination.
export GIT_CONFIG_GLOBAL="$T/gitconfig"
git config --file "$GIT_CONFIG_GLOBAL" init.defaultBranch main
git init -q --bare -b main "$T/origin.git"
git init -q "$T/seed"; echo a > "$T/seed/a"; git -C "$T/seed" add a; git -C "$T/seed" commit -qm one
advance() { echo "$1" > "$T/seed/a"; git -C "$T/seed" commit -qam "$1"; git -C "$T/seed" push -q "$T/origin.git" HEAD:main 2>/dev/null; git -C "$T/seed" rev-parse HEAD; }
one=$(advance first)
ROOT=$T/root; mkdir -p "$ROOT"; git clone -q --depth 1 -b main "file://$T/origin.git" "$ROOT/base" 2>/dev/null
mkdir -p "$ROOT/base/tools"; date -u +%s > "$ROOT/base_gc_at"
# the live main, as GitHub's API names it
printf 'import subprocess\nprint(subprocess.check_output(["git","--git-dir","%s","rev-parse","main"],text=True).strip()+"\\trefs/heads/main")\n' "$T/origin.git" > "$T/verify.py"
git -C "$ROOT/base" config core.excludesFile "$T/exclude"; echo tools/ > "$T/exclude"
cp "$T/verify.py" "$ROOT/base/tools/verify_writer_head.py"
# origin answers after $T/delay seconds, or fails ($T/broken); every read of it is counted
mkdir "$T/bin"; real=$(command -v git)
cat > "$T/bin/git" <<S
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "* && ( " \$* " == *"$T/origin.git"* || " \$* " == *" origin "* ) ]]; then
  echo x >> "$T/reads"; sleep "\$(cat "$T/delay")"; [[ ! -e "$T/broken" ]] || { echo "fatal: unable to access 'x-secret': The requested URL returned error: 429" >&2; exit 128; }
fi
exec $real "\$@"
S
chmod +x "$T/bin/git"; export PATH="$T/bin:$PATH"; echo 0 > "$T/delay"; : > "$T/reads"
reads() { wc -l < "$T/reads"; }
source "$T/fns.sh"
declare -F main_from_rest >/dev/null || fail "main_from_rest not found"
REFRESH_RETRY_AT=0 REFRESH_SKIPPED=0 REFRESH_FAILS=0 REFRESH_YIELD=0 LAST_REFRESH=0
MAIN_PREFETCH_PID="" MAIN_PREFETCH_DIR="" MAIN_PREFETCH_AT=0 MAIN_PREFETCHED="" MAIN_PREFETCHED_AT=0
until_done() { for _ in $(seq 100); do NOW=$(date -u +%s); if dispatcher_refresh; then return 0; fi; [[ -n $MAIN_PREFETCH_PID$MAIN_PREFETCHED ]] || return 1; sleep 0.2; done; return 1; }
export MERGER_MAIN_PREFETCH_PAUSE=0
left() { find "$ROOT" -maxdepth 1 -name 'main-prefetch.*' | wc -l; }

two=$(advance two); NOW=$(date -u +%s)
dispatcher_refresh || fail "first read"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$two" && -z $MAIN_PREFETCH_PID ]] || fail "the first read is refresh's own"
echo "ok 1 the job's first read is made at once"

three=$(advance three); echo 3 > "$T/delay"; : > "$T/reads"; NOW=$(date -u +%s); began=$NOW; t0=$SECONDS
if dispatcher_refresh; then fail "a slow read finished at once"; fi
(( SECONDS - t0 <= 1 && REFRESH_RETRY_AT == NOW + 5 )) || fail "the dispatcher waited $(( SECONDS - t0 ))s"
for _ in {1..100}; do [[ -s $T/reads ]] && break; sleep 0.1; done
[[ -s $T/reads ]] || fail "background read never started"
( flock -n 7 ) 7>> "$ROOT/base.lock" || fail "base.lock held during the read"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$two" ]] || fail "base moved early"
until_done || fail "background read not used"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$three" && $(cat "$ROOT/base/a") == three ]] || fail "base not at the main read"
git -C "$ROOT/base" fsck --connectivity-only > /dev/null 2>&1 || fail "base borrows objects that are gone"
read -r at sha < "$ROOT/base_refreshed_at"; [[ $sha == "$three" && $at == "$began" ]] || fail "stamp $at, the read began at $began"
[[ $(left) == 0 ]] || fail "directory left"
echo "ok 2 slow read: dispatcher and lock free, base moved after it, stamped when it began"

n=$(reads); NOW=$(date -u +%s); dispatcher_refresh || fail "unchanged main"
[[ $(reads) == "$n" && -z $MAIN_PREFETCH_PID ]] || fail "read although main had not moved"
echo "ok 3 unchanged main: no read"

four=$(advance four); echo 0 > "$T/delay"; : > "$T/broken"; before=$LAST_REFRESH; n=$(reads)
echo "1 $three" > "$ROOT/base_refreshed_at"   # a rewrite must be visible even within the same second
if until_done; then fail "a failed read counted as a refresh"; fi
(( $(reads) - n == 5 )) || fail "a refused read was asked $(( $(reads) - n )) times, not 5"
(( REFRESH_FAILS == 1 && REFRESH_RETRY_AT >= NOW + 30 && LAST_REFRESH == before )) || fail "backoff $REFRESH_FAILS"
[[ $(left) == 0 && $(git -C "$ROOT/base" rev-parse HEAD) == "$three" ]] || fail "failed read left something"
[[ $(cat "$ROOT/base_refreshed_at") == "1 $three" ]] || fail "failed read changed the stamp"
rm "$T/broken"; until_done || fail "no recovery"; (( REFRESH_FAILS == 0 )) || fail "failures not reset"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$four" ]] || fail "base not at four"
grep -qE 'background read of main failed \(exit 1: error: 429,unable to\), retried in 30s' "$ROOT/merger_out.txt" && ! grep -q secret "$ROOT/merger_out.txt" ||
  fail "why it failed is not in the log"
echo "ok 4 failed read: backoff, its reason logged, then recovery"

# A short budget leaves no room for a second attempt.
MERGER_MAIN_PREFETCH_SECONDS=10; : > "$T/broken"; : > "$T/reads"; five=$(advance five)
if until_done; then fail "short refused read counted as a refresh"; fi
(( $(reads) == 1 && REFRESH_FAILS == 1 )) || fail "short read was not tried exactly once"
rm "$T/broken"; until_done || fail "five"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$five" ]] || fail "base not at five"
six=$(advance six); echo 0 > "$T/delay"; NOW=$(date -u +%s)
if dispatcher_refresh; then fail "six was not prefetched"; fi
# A slow fetch can still be in flight. Let the dispatcher collect it with the lock held.
exec 8>> "$ROOT/base.lock"; flock -s -w 5 8 || fail "could not hold base.lock"
for _ in {1..100}; do
  NOW=$(date -u +%s)
  if dispatcher_refresh; then fail "refreshed under a held lock"; fi
  [[ -n $MAIN_PREFETCH_PID ]] || break
  sleep 0.1
done
[[ -z $MAIN_PREFETCH_PID ]] || fail "background read did not finish"
[[ -n $MAIN_PREFETCHED && $REFRESH_SKIPPED == 1 ]] || fail "read dropped while the lock was busy"
n=$(reads); exec 8>&-; until_done || fail "kept read not used"
[[ $(reads) == "$n" && $(git -C "$ROOT/base" rev-parse HEAD) == "$six" ]] || fail "read again"
echo "ok 5 busy lock: the read is kept for the next try"

seven=$(advance seven); NOW=$(date -u +%s); MERGER_MAIN_PREFETCH=0 dispatcher_refresh || fail "switch off"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$seven" && -z $MAIN_PREFETCH_PID ]] || fail "switch off: not read at once"
echo "ok 6 switched off: read as before"

# main already in a worker's copy (its leader read or pushed it): taken from there, GitHub is not asked for it
mkdir -p "$T/seed/d/e"; printf 'x\n' > "$T/seed/d/e/deep"; printf 'gone\n' > "$T/seed/old"; git -C "$T/seed" add -A
eight=$(advance eight); NOW=$(date -u +%s); until_done || fail "eight"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$eight" ]] || fail "base not at eight"
git -C "$T/seed" rm -q old; printf 'y\n' > "$T/seed/d/e/deep"; printf 'n\n' > "$T/seed/d/new"
git -C "$T/seed" add -A; nine=$(advance nine); mkdir -p "$ROOT/base_3/.git" "$ROOT/base_4/.git/objects"
$real clone -q --depth 1 "file://$T/origin.git" "$T/s3"; rm -rf "$ROOT/base_3/.git"; mv "$T/s3/.git" "$ROOT/base_3/.git"
: > "$T/broken"; n=$(reads); NOW=$(date -u +%s); until_done || fail "main not taken from the slot"
[[ $(reads) == "$n" && $(git -C "$ROOT/base" rev-parse HEAD) == "$nine" && $(cat "$ROOT/base/d/e/deep") == y && -f $ROOT/base/d/new && ! -e $ROOT/base/old ]] ||
  fail "the slot's main: $(( $(reads) - n )) reads"
grep -q 'refresh: main read in the background in [0-9]*s from a slot' "$ROOT/merger_out.txt" || fail "not logged"
git -C "$ROOT/base" fsck --connectivity-only > /dev/null 2>&1 || fail "base borrows the slot's objects"
[[ $(left) == 0 ]] || fail "directory left"
echo "ok 7 a main that is in a slot: read from it, not from GitHub"

# a slot that has the commit but not every object of it: GitHub is asked, base gets a whole main
printf 'z\n' > "$T/seed/d/z"; git -C "$T/seed" add -A; ten=$(advance ten); rm -rf "$ROOT/base_3/.git"
$real clone -q --depth 1 "file://$T/origin.git" "$T/s3b"; mkdir -p "$ROOT/base_3"; mv "$T/s3b/.git" "$ROOT/base_3/.git"
( cd "$ROOT/base_3/.git"; mv objects/pack/*.pack "$T/p"; rm -f objects/pack/*; git unpack-objects -q < "$T/p"
  b=$(git rev-parse HEAD:d/z); rm -f "objects/${b:0:2}/${b:2}" )
rm "$T/broken"; n=$(reads); NOW=$(date -u +%s); until_done || fail "ten"
[[ $(reads) != "$n" && $(git -C "$ROOT/base" rev-parse HEAD) == "$ten" && $(cat "$ROOT/base/d/z") == z ]] || fail "a slot's main that is not whole"
git -C "$ROOT/base" fsck --connectivity-only > /dev/null 2>&1 || fail "base is not whole"
echo "ok 8 a slot without every object: read from GitHub"
echo "all passed"
