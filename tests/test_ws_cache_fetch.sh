#!/usr/bin/env bash
# tools/ws_cache_fetch.sh (batch-pr.yml "Main's clone from the cache"). A real blob-less partial clone of a local
# origin, its origin URL set to https://github.com/o/r as the job's is, and a stub git on PATH: its fetches fail as the
# file $T/fail says ("<count or always> <exit code>", the message in $T/msg; then they reach the local origin), every
# other git call is the real one, never over the network (GIT_ALLOW_PROTOCOL=file), and its sleep takes no time.
# Checks: the first fetch through: ok=1, main at origin's tip, ws-cache=fetch-ok; refused with a 429, a 5xx, cut off:
# tried again after 60, 120, 240 s (up to half more), each with --negotiation-tip, then through: ws-cache=fetch-retried-ok; never
# through (whatever the error, a bad object's included): the clone KEPT, stale=1 then ok=1, main where the cache left it,
# ws-cache=stale-kept, never a clone, within the budget; a clone that is not intact (its tip missing or not a commit,
# a tree or subtree or its history unreadable) or not the job's (another origin, an index): ws-cache=damaged, no
# output, no fetch, never a lazy fetch of the missing object from GitHub, in seconds; nothing
# restored, over 2 days old, too many packs: ws-cache=unusable; exactly one ws-cache= line each time; and batch-pr.yml
# runs the tool, its cache save skips a stale clone, and its clone step clones only when ok is not 1.
# Run: bash tests/test_ws_cache_fetch.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d) || exit 1
trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
REAL=$(command -v git)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_CONFIG_NOSYSTEM=1 HOME="$T/home"
mkdir -p "$T/bin" "$T/home"
cat > "$T/bin/git" <<EOF
#!/usr/bin/env bash
export GIT_ALLOW_PROTOCOL=file
for a in "\$@"; do
  if [[ \$a == fetch ]]; then
    n=\$(( \$(cat "$T/fetches" 2>/dev/null || echo 0) + 1 )); echo "\$n" > "$T/fetches"; echo "\$*" >> "$T/fetch.args"
    read -r k rc < "$T/fail" 2>/dev/null || { k=0; rc=0; }
    if [[ \$k == always ]] || (( n <= k )); then cat "$T/msg" >&2 2>/dev/null; exit "\$rc"; fi
    exec "$REAL" -c "url.file://$T/origin.git.insteadOf=https://github.com/o/r" "\$@"
  fi
  if [[ \$a == clone ]]; then echo "\$*" >> "$T/clones"; exit 0; fi
done
exec "$REAL" "\$@"
EOF
printf '#!/usr/bin/env bash\necho "$1" >> "%s"\n' "$T/slept" > "$T/bin/sleep"
chmod +x "$T/bin/git" "$T/bin/sleep"
G() { GIT_ALLOW_PROTOCOL=file "$REAL" "$@"; }
# origin: main with a few commits; the cached clone made from it, then origin moves on (the fetch has commits to bring)
G init -q --bare -b main "$T/origin.git"; G --git-dir="$T/origin.git" config uploadpack.allowFilter true
G init -q -b main "$T/seed"
for i in 1 2 3; do echo "$i" > "$T/seed/f$i"; G -C "$T/seed" add -A; G -C "$T/seed" commit -qm "c$i"; done
G -C "$T/seed" push -q "file://$T/origin.git" main 2> /dev/null
G clone -q --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$T/origin.git" "$T/cache" 2> /dev/null
G -C "$T/cache" remote set-url origin https://github.com/o/r
OLD=$(G -C "$T/cache" rev-parse refs/remotes/origin/main)
[[ ! -e $T/cache/.git/index && $(G -C "$T/cache" config remote.origin.partialclonefilter) == blob:none ]] || fail "the cached clone is not as the job's"
echo 4 > "$T/seed/f4"; G -C "$T/seed" add -A; G -C "$T/seed" commit -qm c4; G -C "$T/seed" push -q "file://$T/origin.git" main 2> /dev/null
TIP=$(G --git-dir="$T/origin.git" rev-parse main)
TODAY=$(date -u +%Y%m%d)
M429='error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429
fatal: expected flush after ref listing'
# run [VAR=value...]: a fresh copy of the cached clone (PREP run on it first), the tool on it; RC, $T/out, $T/gh
run() {
  rm -rf "$T/ws" "$T/fetches" "$T/fetch.args" "$T/slept" "$T/clones"; cp -a "$T/cache" "$T/ws"; : > "$T/gh"; : > "$T/trace"; RC=0
  [[ -n ${PREP:-} ]] && eval "$PREP"
  local a; a=$(date +%s)
  env PATH="$T/bin:$PATH" WS="$T/ws" URL=https://github.com/o/r RESTORED="oma-ws-v1-$TODAY" TODAY="$TODAY" GITHUB_OUTPUT="$T/gh" \
    GIT_TRACE="$T/trace" "$@" bash "$here/tools/ws_cache_fetch.sh" > "$T/out" 2>&1 || RC=$?
  SECS=$(( $(date +%s) - a ))
}
# (git's own lazy fetch of a missing object, from a promisor clone: a child "git ... fetch" in the trace; never the
#  stub's, so its only trace)
lazy() { grep -c 'run_command:.*fetch' "$T/trace"; }
fetches() { cat "$T/fetches" 2>/dev/null || echo 0; }
sleeps() { paste -sd' ' "$T/slept" 2>/dev/null; }
main_at() { G -C "$T/ws" rev-parse -q --verify refs/heads/main 2>/dev/null; }
case_is() { [[ $(grep -c 'ws-cache=' "$T/out") == 1 ]] && grep -q "): ws-cache=$1\( \|\$\)" "$T/out"; }
gh() { paste -sd' ' "$T/gh"; }

# 1. the first fetch goes through: ok=1, main at origin's tip, no wait; a light fetch (protocol v2, main alone, no tags,
#    its negotiation from the cached main, never shallow), never a clone
echo "0 0" > "$T/fail"; run
(( RC == 0 )) && [[ $(gh) == ok=1 && $(main_at) == "$TIP" && $(fetches) == 1 && -z $(sleeps) && ! -e $T/clones ]] && case_is fetch-ok ||
  fail "1: rc $RC, $(fetches) fetches, '$(gh)' ($(cat "$T/out"))"
grep -q -- '-c protocol.version=2 fetch -q --no-tags --negotiation-tip=refs/remotes/origin/main origin +refs/heads/main:refs/remotes/origin/main' "$T/fetch.args" &&
  ! grep -qE -- '--depth|--unshallow|--refetch' "$T/fetch.args" || fail "1: the fetch: $(cat "$T/fetch.args")"
# 2. refused 3 times with a 429, then through: 4 fetches, each the same light one, after 60, 120, 240 s and up to half more
echo "3 128" > "$T/fail"; printf '%s\n' "$M429" > "$T/msg"; run
read -r s1 s2 s3 s4 <<< "$(sleeps)"
(( RC == 0 )) && [[ $(gh) == ok=1 && $(main_at) == "$TIP" && $(fetches) == 4 && -z ${s4:-} && $(grep -c -- '--negotiation-tip=refs/remotes/origin/main' "$T/fetch.args") == 4 ]] &&
  (( s1 >= 60 && s1 <= 90 && s2 >= 120 && s2 <= 180 && s3 >= 240 && s3 <= 360 )) && case_is 'fetch-retried-ok (4 tries)' ||
  fail "2: rc $RC, $(fetches) fetches, slept '$(sleeps)', '$(gh)' ($(cat "$T/out"))"
grep -q 'fetch try 1 failed (exit 128: fatal: expected flush after ref listing); try 2 in' "$T/out" && ! grep -q '::warning' "$T/out" || fail "2: the log: $(cat "$T/out")"
# (the jitter: 20 runs do not all wait the same)
seen=""; for _ in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do echo "1 128" > "$T/fail"; run; seen="$seen $(sleeps)"; done
(( $(tr ' ' '\n' <<< "$seen" | grep -c .) == 20 && $(tr ' ' '\n' <<< "$seen" | sort -u | grep -c .) > 1 )) || fail "2: no jitter: $seen"
# 2b. a 5xx, "heavy server load", a fetch cut off (timeout's exit 124), a dropped connection, any other error: tried again
for m in "124|" "128|error: RPC failed; HTTP 502 curl 22 The requested URL returned error: 502" "128|remote: GitHub is under heavy server load" \
         "128|fatal: unable to access 'https://github.com/o/r/': Failed to connect to github.com port 443" "128|fatal: something unexpected"; do
  echo "1 ${m%%|*}" > "$T/fail"; printf '%s\n' "${m#*|}" > "$T/msg"; run
  [[ $(gh) == ok=1 && $(fetches) == 2 && $(sleeps) =~ ^[0-9]+$ && $(main_at) == "$TIP" ]] && case_is fetch-retried-ok || fail "2b '$m': $(fetches) fetches, '$(gh)' ($(cat "$T/out"))"
done
# 3. never through: 4 tries (3 waits), then the clone KEPT as it is: ok=1 stale=1, main where the cache left it, a
#    warning, ws-cache=stale-kept, never a clone; whatever the error (a 429, a timeout, a bad object, none); stale=1
#    written before ok=1 (a step killed between the two never leaves ok=1 alone, which would save the stale clone)
for m in "128|$M429" "124|" "128|fatal: bad object refs/remotes/origin/main" "128|"; do
  echo "always ${m%%|*}" > "$T/fail"; printf '%s\n' "${m#*|}" > "$T/msg"; run
  (( RC == 0 )) && [[ $(gh) == "stale=1 ok=1" && $(main_at) == "$OLD" && $(fetches) == 4 && $(sleeps | wc -w) == 3 && ! -e $T/clones ]] &&
    grep -q "::warning title=batch-pr::main's cached clone (oma-ws-v1-$TODAY) kept STALE at $OLD (3 first-parent commits): main could not be fetched in 4 tries" "$T/out" &&
    case_is 'stale-kept (4 tries)' || fail "3 '${m:0:40}': rc $RC, $(fetches) fetches, slept '$(sleeps)', '$(gh)' ($(cat "$T/out"))"
done
# 3b. within the budget: 125 s leave room for the first wait (60 to 90 s, and 30 s for a try) only
echo "always 128" > "$T/fail"; printf '%s\n' "$M429" > "$T/msg"; run WS_FETCH_BUDGET=125
[[ $(gh) == "stale=1 ok=1" && $(fetches) == 2 && $(sleeps | wc -w) == 1 ]] && case_is 'stale-kept (2 tries)' || fail "3b: $(fetches) fetches, slept '$(sleeps)' ($(cat "$T/out"))"
run WS_FETCH_BUDGET=10; [[ $(gh) == "stale=1 ok=1" && $(fetches) == 1 && -z $(sleeps) ]] || fail "3c: $(fetches) fetches ($(cat "$T/out"))"
# 3d. GitHub says how long (its Retry-After, as git 2.54 and later tells it): never sooner; longer than the budget: no other try
echo "1 128" > "$T/fail"; echo "fatal: rate limited by 'https://github.com/o/r/', please try again in 100 seconds" > "$T/msg"; run
[[ $(gh) == ok=1 && $(fetches) == 2 ]] && (( $(sleeps) >= 100 && $(sleeps) < 130 )) || fail "3d: slept '$(sleeps)' ($(cat "$T/out"))"
echo "1 128" > "$T/fail"; run WS_FETCH_BUDGET=120
[[ $(gh) == "stale=1 ok=1" && $(fetches) == 1 && -z $(sleeps) ]] || fail "3d: past the budget: $(fetches) fetches, slept '$(sleeps)'"
# 4. not intact: no output (the next step clones afresh), no fetch, ws-cache=damaged
echo "0 0" > "$T/fail"
PREP='mkdir -p "$T/ws/.git/refs/remotes/origin"; printf "3333333333333333333333333333333333333333\n" > "$T/ws/.git/refs/remotes/origin/main"; rm -f "$T/ws/.git/packed-refs"' run
[[ ! -s $T/gh && $(fetches) == 0 && $(lazy) == 0 ]] && (( SECS < 30 )) && grep -q 'is damaged (refs/remotes/origin/main is not a commit): cloned again' "$T/out" &&
  case_is damaged || fail "4a: a missing tip: $(fetches) fetches, $(lazy) lazy fetches, ${SECS}s ($(cat "$T/out"))"
# (the tip a commit whose tree is missing; one whose parent is missing)
PREP='c=$(printf "tree %s\nauthor t <t@t> 1 +0000\ncommitter t <t@t> 1 +0000\n\nbroken\n" 1111111111111111111111111111111111111111 |
      G -C "$T/ws" hash-object -t commit --literally -w --stdin) && G -C "$T/ws" update-ref refs/remotes/origin/main "$c"' run
[[ ! -s $T/gh && $(fetches) == 0 && $(lazy) == 0 ]] && grep -q 'is damaged (the tree of [0-9a-f]* cannot be read)' "$T/out" && case_is damaged || fail "4b: $(fetches) fetches, $(lazy) lazy ($(cat "$T/out"))"
# (the root tree there, a subtree missing: the whole tree is read)
PREP='r=$(printf "040000 tree 4444444444444444444444444444444444444444\tsub\n" | G -C "$T/ws" mktree --missing) &&
      c=$(G -C "$T/ws" commit-tree "$r" -p "$OLD" -m sub) && G -C "$T/ws" update-ref refs/remotes/origin/main "$c"' run
[[ ! -s $T/gh && $(fetches) == 0 && $(lazy) == 0 ]] && grep -q 'is damaged (the tree of [0-9a-f]* cannot be read)' "$T/out" && case_is damaged || fail "4b2: a subtree missing: $(fetches) fetches, $(lazy) lazy ($(cat "$T/out"))"
PREP='t=$(G -C "$T/ws" rev-parse "refs/remotes/origin/main^{tree}") && c=$(printf "tree %s\nparent %s\nauthor t <t@t> 1 +0000\ncommitter t <t@t> 1 +0000\n\nbroken\n" "$t" 2222222222222222222222222222222222222222 |
      G -C "$T/ws" hash-object -t commit --literally -w --stdin) && G -C "$T/ws" update-ref refs/remotes/origin/main "$c"' run
[[ ! -s $T/gh && $(fetches) == 0 && $(lazy) == 0 ]] && grep -q 'is damaged (the history of [0-9a-f]* cannot be read)' "$T/out" && case_is damaged || fail "4c: $(fetches) fetches, $(lazy) lazy ($(cat "$T/out"))"
# (not the job's clone: another origin, an index, shallow)
PREP='G -C "$T/ws" remote set-url origin https://github.com/o/other' run
[[ ! -s $T/gh && $(fetches) == 0 ]] && grep -q 'is damaged (not the clone the next step makes' "$T/out" && case_is damaged || fail "4d: $(cat "$T/out")"
PREP=': > "$T/ws/.git/index"' run; [[ ! -s $T/gh && $(fetches) == 0 ]] && case_is damaged || fail "4e: an index: $(cat "$T/out")"
PREP='echo "$OLD" > "$T/ws/.git/shallow"' run; [[ ! -s $T/gh && $(fetches) == 0 ]] && case_is damaged || fail "4f: shallow: $(cat "$T/out")"
# 5. unusable: nothing restored, over 2 days old, a key with no day, too many packs: no output, no fetch
PREP='rm -rf "$T/ws"' run; [[ ! -s $T/gh && $(fetches) == 0 ]] && case_is 'unusable (nothing restored)' || fail "5a: $(cat "$T/out")"
run RESTORED=oma-ws-v1-$(date -u -d '3 days ago' +%Y%m%d); [[ ! -s $T/gh && $(fetches) == 0 ]] && case_is 'unusable (over 2 days old)' || fail "5b: $(cat "$T/out")"
run RESTORED=oma-ws-v1-x; [[ ! -s $T/gh && $(fetches) == 0 ]] && case_is unusable || fail "5c: $(cat "$T/out")"
PREP='for i in $(seq 31); do : > "$T/ws/.git/objects/pack/x$i.pack"; done' run
[[ ! -s $T/gh && $(fetches) == 0 ]] && case_is 'unusable (3[0-9] packs)' || fail "5d: $(cat "$T/out")"
# 6. the workflow: the cache step runs the tool within its 17 minutes; the cache save skips a clone kept stale; the
#    clone step clones only when the cache step's ok is not 1
python3 -I - "$here/.github/workflows/batch-pr.yml" "$T" <<'PY' || fail "6: batch-pr.yml"
import re, sys
text = open(sys.argv[1]).read().split("  batch:\n", 1)[1].split("  setup_retry:\n", 1)[0]
# Inspect only this workflow's fixed indentation, as test_batch_setup.sh does; no YAML dependency.
steps = {}
for block in re.split(r"^      - ", text, flags=re.M)[1:]:
    if block.startswith("name: "):
        name, _, rest = block.partition("\n")
        steps[name[6:]] = rest
reuse, clone = steps["Main's clone from the cache"], steps["Main with history, for the checks and the batch commit"]
names = list(steps)
start = names.index("Main's clone from the cache")
assert names[start:start + 4] == ["Main's clone from the cache", "Main from the mirror", "Main from the fallback cache", "Main with history, for the checks and the batch commit"], names
for line in ("id: ws_reuse", "continue-on-error: true", "timeout-minutes: 17", "URL: https://github.com/${{ github.repository }}", "run: bash tools/ws_cache_fetch.sh"):
    assert line in reuse, reuse
assert "REUSED: ${{ (steps.co_mirror.outcome == 'success' && steps.co_mirror.outputs.ok) || steps.co_cache_use.outputs.ws_ok || (steps.mirror.outcome == 'success' && steps.mirror.outputs.ok) || steps.mirror_cache_use.outputs.ws_ok || steps.ws_reuse.outputs.ok }}" in clone
for line in ("SHARD: ${{ matrix.shard }}", "STEP: ${{ vars.BATCH_STAGGER_SECONDS || '60' }}"):
    assert "          " + line + "\n" in clone, line
assert 'if [[ $REUSED != 1 ]]' in clone
assert "steps.ws_reuse.outputs.stale != '1'" in steps["Room for main's cached clone"]
assert "steps.mirror_cache_use.outputs.stale != '1'" in steps["Room for main's cached clone"]
assert "steps.co_cache.outputs.cache-hit != 'true'" in steps["Room for main's cached clone"]
assert "steps.co_cache_use.outputs.stale != '1'" in steps["Room for main's cached clone"]
run = clone.split("        run: |\n", 1)[1]
run = "\n".join(line[10:] for line in run.splitlines() if line.startswith("          "))
open(f"{sys.argv[2]}/clone.sh", "w").write(run.replace("${{ github.repository }}", "o/r"))
PY
# (the tool's budget and its reads fit the step's 17 minutes: 90 + 150 s of reads before the fetches, each cut off with
#  10 s more to die; the fetches within 540 s, no try starting with under 30 s left and none cut off past the budget's
#  end, 20 s more to die; 150 s of reads after)
(( 90 + 10 + 150 + 10 + 540 + 20 + 150 + 10 < 17 * 60 )) || fail "6: the tool's budget past the step's time"
grep -q 'num "${WS_FETCH_BUDGET:-}" 540' "$here/tools/ws_cache_fetch.sh" && grep -q 'timeout -k 10 150 git -C "$WS" rev-list' "$here/tools/ws_cache_fetch.sh" &&
  grep -q 'timeout -k 10 90 git -C "$WS" ls-tree -r -t --full-tree' "$here/tools/ws_cache_fetch.sh" && grep -q '^g() { GIT_NO_LAZY_FETCH=1 timeout -k 10 60 git' "$here/tools/ws_cache_fetch.sh" && grep -q 'timeout -k 20 "$ft" git' "$here/tools/ws_cache_fetch.sh" || fail "6: the tool's times changed"
step() { rm -f "$T/clones"; RC=0; (cd "$here" && env PATH="$T/bin:$PATH" WS="$T/ws" "$@" bash -e "$T/clone.sh") > "$T/out" 2>&1 || RC=$?; }
step REUSED=1; (( RC == 0 )) && [[ ! -e $T/clones ]] || fail "6a: cloned over a reused clone (a stale one too)"
step REUSED=; (( RC == 0 )) && grep -q -- '--filter=blob:none --no-checkout https://github.com/o/r' "$T/clones" || fail "6b: no clone ($(cat "$T/out"))"
if (( FAILS )); then echo "test_ws_cache_fetch: $FAILS failure(s)"; exit 1; fi
echo "test_ws_cache_fetch: all passed"
