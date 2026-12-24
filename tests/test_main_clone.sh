#!/usr/bin/env bash
# Main's clone given out as an artifact (.github/main_clone.sh, main-clone.yml) and taken by batch-pr.yml. Real blob-less
# partial clones of a local origin (its URL set to https://github.com/o/r, as in tests/test_ws_cache_fetch.sh), Git never over
# the network; gh and Git's refusals stubbed; the workflow's own bash blocks run.
# Checks: a clone checked, packed, taken and gone on with by tools/ws_cache_fetch.sh; one that does not hold main's tip,
# holds a credential or a hook, is damaged or has too many packs: not given out; many small packs folded, nothing lost; an
# artifact of another workflow, branch, event, repository, of a run that failed or still runs, expired: never downloaded;
# cut short, not a zip, damaged, no room, GitHub silent: refused, $WS untouched, exit 0; a whole fetch refused: in steps, each
# kept; older artifacts dropped only once the new one is listed, never the last usable one, never another workflow's; the
# wait, never ended by a scheduled run; the second artifact when the first is bad; a take stopped as GitHub stops a step, in
# the middle of a download and of an unpacking: all its processes ended, nothing of it left; the caches' save of the day: when,
# with what room, what is dropped for it. Run: bash tests/test_main_clone.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); S=$here/.github/main_clone.sh
T=$(mktemp -d) && [[ -d $T ]] || exit 1; trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
REAL=$(command -v git); SLEEP=$(command -v sleep); ZSTD=$(command -v zstd)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_CONFIG_NOSYSTEM=1 HOME="$T/home"
mkdir -p "$T/bin" "$T/home" "$T/rt" "$T/art"
# git: fetches written down; $T/refuse "main": those of main refused (HTTP 429), "all": every one; $T/clone-fails: no clone
cat > "$T/bin/git" <<STUB
#!/usr/bin/env bash
export GIT_ALLOW_PROTOCOL=file
L="$REAL -c url.file://$T/origin.git.insteadOf=https://github.com/o/r"
for a in "\$@"; do
  if [[ \$a == fetch ]]; then
    echo "\$*" >> "$T/fetches"; r=\$(cat "$T/refuse" 2>/dev/null)
    if [[ \$r == all || ( \$r == main && "\$*" == *+refs/heads/main:* ) ]]; then echo "fatal: The requested URL returned error: 429" >&2; exit 128; fi
    exec \$L "\$@"
  fi
  if [[ \$a == clone ]]; then echo "\$*" >> "$T/clones"; [[ ! -e $T/clone-fails ]] || exit 128; exec \$L "\$@"; fi
done
exec "$REAL" "\$@"
STUB
printf '#!/usr/bin/env bash\necho "$1" >> "%s"\n' "$T/slept" > "$T/bin/sleep"
# gh: artifacts of $T/list ("<id> <bytes> <made> <run>"), their zips $T/art/<id>.zip, runs of $T/run.<id>
cat > "$T/bin/gh" <<STUB
#!/usr/bin/env bash
echo "\$*" >> "$T/gh.calls"
[[ ! -e $T/gh-down ]] || exit 1
if [[ -e $T/hang-download && "\$*" == *artifacts/*/zip* ]]; then head -c 3000 "$T/art/7.zip"; touch "$T/hung"; $SLEEP 120; exit 1; fi
case "\$*" in
  *DELETE*caches/*) [[ ! -e $T/no-delete ]] || exit 1; a="\$*"; sed -i "/^\${a##*/} /d" "$T/caches" ;;
  *actions/caches\?*) cat "$T/caches" ;;
  *DELETE*artifacts/*) a="\$*"; id=\${a##*/}; sed -i "/^\$id /d" "$T/list" ;;
  *artifacts/*/zip*) a="\$*"; id=\${a%/zip*}; cat "$T/art/\${id##*/}.zip" ;;
  *actions/artifacts\?*) cat "$T/list" ;;
  *actions/artifacts/*) a="\$*"; id=\${a#*actions/artifacts/}; cat "$T/digest" 2>/dev/null || echo "sha256:\$(sha256sum < "$T/art/\${id%% *}.zip" | cut -d' ' -f1)" ;;
  *compare/*) cat "$T/compare" 2>/dev/null || echo ahead ;;
  *workflows/main-clone.yml/runs*) jq -r "\${@: -1}" "$T/runs.json" ;;
  *actions/runs/*) a="\$*"; id=\${a#*actions/runs/}; cat "$T/run.\${id%% *}" ;;
  *git/ref/heads/main*) "$REAL" --git-dir="$T/origin.git" rev-parse main ;;
  *activity*) cat "$T/pushes" ;;
esac
STUB
# zstd: with $T/hang-unpack, a part of what it unpacks, then nothing more
cat > "$T/bin/zstd" <<STUB
#!/usr/bin/env bash
if [[ -e $T/hang-unpack && \$* == -dq ]]; then "$ZSTD" -dq | { head -c 20000; touch "$T/hung"; $SLEEP 120; }; exit 1; fi
exec "$ZSTD" "\$@"
STUB
chmod +x "$T/bin/"*; echo '{"workflow_runs": []}' > "$T/runs.json"
G() { GIT_ALLOW_PROTOCOL=file "$REAL" "$@"; }
G init -q --bare -b main "$T/origin.git"; G --git-dir="$T/origin.git" config uploadpack.allowFilter true; G --git-dir="$T/origin.git" config uploadpack.allowAnySHA1InWant true
G init -q -b main "$T/seed"
NOW=$(date +%s); TODAY=$(date -u +%Y%m%d)
commit() { # <n> <hours ago>
  mkdir -p "$T/seed/d$(( $1 % 3 ))"; echo "$1" > "$T/seed/d$(( $1 % 3 ))/f$1"; G -C "$T/seed" add -A
  GIT_COMMITTER_DATE="@$(( NOW - $2 * 3600 )) +0000" G -C "$T/seed" commit -qm "c$1"; G -C "$T/seed" push -q "file://$T/origin.git" main 2> /dev/null
}
tip() { G --git-dir="$T/origin.git" rev-parse main; }
for i in 1 2 3; do commit "$i" 30; done
G clone -q --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$T/origin.git" "$T/save" 2> /dev/null
G -C "$T/save" remote set-url origin https://github.com/o/r
B=$(G -C "$T/save" rev-parse refs/remotes/origin/main)
env_() { env PATH="$T/bin:$PATH" WS="$T/$J" OUT="$T/$J.tar.zst" URL=https://github.com/o/r REPO=o/r RUN_ID="${RUN_ID:-100}" RUNNER_TEMP="$T/rt" GITHUB_OUTPUT="$T/out.gh" GH_TOKEN=secret-token "$@"; }
J=a
run() { local c=$1; shift; : > "$T/out.gh"; : > "$T/gh.calls"; : > "$T/slept"; RC=0; env_ "$@" bash "$S" "$c" > "$T/out" 2>&1 || RC=$?; }
job() { J=$1; rm -rf "${T:?}/$1"; [[ ${2:-save} == none ]] || cp -a "$T/${2:-save}" "$T/$1"; : > "$T/fetches"; : > "$T/clones"; }
val() { sed -n "s/^$1=//p" "$T/out.gh" | tail -1; }
at() { G -C "$T/$J" rev-parse "${1:-refs/remotes/origin/main}"; }
refresh() { (cd "$here" && env_ RESTORED="${1:-oma-ws-v1-$TODAY}" TODAY="$TODAY" bash tools/ws_cache_fetch.sh) > "$T/out" 2>&1; }
good_run() { echo ".github/workflows/main-clone.yml main workflow_dispatch o/r o/r success" > "$T/run.$1"; }
zipit() { rm -f "$T/art/$1.zip"; cp "$2" "$T/rt/ws.tar.zst"; python3 -I -c 'import sys,zipfile; zipfile.ZipFile(sys.argv[1],"w").write(sys.argv[2],"ws.tar.zst")' "$T/art/$1.zip" "$T/rt/ws.tar.zst"; rm "$T/rt/ws.tar.zst"; }
artifact() { echo "$1 $(stat -c %s "$T/art/$1.zip") $3 $2"; }

# 1. made by one job, taken by another, and gone on with
commit 4 3; TIP=$(tip); job a; run goal; [[ $(val tip) == "$TIP" ]] || fail "1: the tip ($(cat "$T/out"))"
refresh; run check TIP="$TIP"; (( RC == 0 )) && [[ $(val ok) == 1 ]] || fail "1: a good clone refused: $(cat "$T/out")"
run tar; (( RC == 0 )) && [[ -s $T/a.tar.zst ]] || fail "1: tar ($(cat "$T/out"))"
zipit 7 "$T/a.tar.zst"; good_run 70; artifact 7 70 $(( NOW - 3600 )) > "$T/list"; cp "$T/list" "$T/list.good"
job b none; run take; (( RC == 0 )) && [[ $(val ok) == 1 && $(val restored) == "oma-ws-v1-$(date -u -d "@$(( NOW - 3600 ))" +%Y%m%d)" && $(at) == "$TIP" && ! -e $T/b.art && -z $(ls "$T/rt") ]] || fail "1: take ($RC $(cat "$T/out"))"
commit 5 1; refresh "$(val restored)"; grep -q 'ws-cache=fetch-ok' "$T/out" && [[ $(at refs/heads/main) == "$(tip)" ]] || fail "1: the refresh after it: $(cat "$T/out")"
echo all > "$T/refuse"; job b none; run take; refresh "$(val restored)"; grep -q 'ws-cache=stale-kept' "$T/out" && [[ $(at refs/heads/main) == "$TIP" ]] || fail "1: every fetch refused (429): the artifact's main not kept: $(cat "$T/out")"
rm "$T/refuse"
! grep -rqiE 'secret-token|extraheader' "$T/b/.git" || fail "1: a credential in it"

# 2. not fit to be given out
no() { # <what> <in the message> [VAR=value]
  local w=$1 m=$2; shift 2; run check "$@"; (( RC != 0 )) && [[ -z $(val ok) ]] && grep -q "::error title=main-clone::not given out.*$m" "$T/out" || fail "2: $w ($RC $(cat "$T/out"))"
}
TIP=$(tip); job c; no "stale: main's tip is not in it" "does not hold" TIP="$TIP"
job c; refresh; G -C "$T/c" update-ref refs/heads/main "$B"; no "its own main left behind" "refs/heads/main does not hold" TIP="$TIP"
job c; refresh; cp -a "$T/c" "$T/fresh"; echo x > "$T/c/.git/objects/pack/tmp_pack_x"; run check TIP="$TIP"; (( RC == 0 )) && [[ ! -e $T/c/.git/objects/pack/tmp_pack_x ]] || fail "2: a cut-off fetch's pack given out ($(cat "$T/out"))"
run check TIP=; (( RC != 0 )) || fail "2: no tip to check against"
job c fresh; G -C "$T/c" config http.https://github.com/.extraheader "AUTHORIZATION: basic x"; no "a credential" "credential" TIP="$TIP"
job c fresh; G -C "$T/c" remote set-url origin https://x:y@github.com/o/r; no "a credential in the URL" "not that clone" TIP="$TIP"
job c fresh; mkdir -p "$T/c/.git/hooks"; echo x > "$T/c/.git/hooks/post-checkout"; no "a hook" "hook" TIP="$TIP"
job c fresh; touch "$T/c/.git/index"; no "an index" "not that clone" TIP="$TIP"
job c fresh; find "$T/c/.git/objects/pack" -name '*.pack' -exec chmod u+w {} + -exec truncate -s 60 {} +; no "damaged" "cannot be read" TIP="$TIP"

# 3. many refreshes, many packs: folded into one beside the biggest, nothing lost, nothing asked of GitHub
job d; for i in 11 12 13 14 15; do commit "$i" 0; env_ git -C "$T/d" -c fetch.unpackLimit=1 fetch -q --no-tags origin +refs/heads/main:refs/remotes/origin/main; done
refresh; TIP=$(tip); G -C "$T/d" rev-list --objects --missing=allow-any "$TIP" | sort > "$T/before"; : > "$T/fetches"; n=$(find "$T/d" -name '*.pack' | wc -l)
run check TIP="$TIP" FOLD_OVER=3; G -C "$T/d" rev-list --objects --missing=allow-any "$TIP" | sort > "$T/after"
(( RC == 0 && n >= 5 )) && [[ $(find "$T/d" -name '*.pack' | wc -l) == 2 && $(find "$T/d" -name '*.promisor' | wc -l) == 2 && ! -s $T/fetches ]] && cmp -s "$T/before" "$T/after" || fail "3: fold ($n packs, $RC $(cat "$T/out"))"
GIT_NO_LAZY_FETCH=1 G -C "$T/d" fsck --connectivity-only > "$T/fsck" 2>&1 || fail "3: fsck: $(cat "$T/fsck")"

# 4. artifacts that are not to be used
untouched() { # <what> <0: never downloaded>
  J=e; rm -rf "$T/e.art"; mkdir -p "$T/e"; echo mine > "$T/e/kept"; run take
  (( RC == 0 )) && [[ ! -s $T/out.gh && $(cat "$T/e/kept") == mine && ! -e $T/e.art && -z $(ls "$T/rt") ]] || fail "4: $1 ($RC $(cat "$T/out"))"
  [[ ${2:-} != 0 ]] || ! grep -q '/zip' "$T/gh.calls" || fail "4: $1: downloaded"
}
W=.github/workflows
for r in "$W/check-proof.yml main workflow_dispatch o/r o/r success" "$W/main-clone.yml main pull_request o/r evil/r success" "$W/main-clone.yml main push o/r evil/r success" \
         "$W/main-clone.yml side workflow_dispatch o/r o/r success" "$W/main-clone.yml main pull_request_target o/r o/r success" "$W/main-clone.yml main workflow_dispatch o/r o/r failure" \
         "$W/main-clone.yml main workflow_dispatch o/r o/r null" "$W/main-clone.yml@refs/heads/side main push o/r o/r success" "x/$W/main-clone.yml main push o/r o/r success" ""; do
  echo "$r" > "$T/run.70"; untouched "run '$r'" 0
done
: > "$T/list"; untouched "none" 0
cp "$T/list.good" "$T/list"; good_run 70; touch "$T/gh-down"; untouched "GitHub does not answer" 0; rm "$T/gh-down"
grep -q '.expired == false' "$S" || fail "4: expired ones"
bad() { cp "$2" "$T/art/8.zip"; good_run 80; artifact 8 80 "$NOW" > "$T/list"; untouched "$1"; grep -q '::warning' "$T/out" || fail "4: $1: no warning"; }
head -c $(( $(stat -c %s "$T/art/7.zip") * 2 / 3 )) "$T/art/7.zip" > "$T/x"; bad "a download cut short" "$T/x"
echo "not a zip" > "$T/x"; bad "not a zip" "$T/x"
head -c $(( $(stat -c %s "$T/a.tar.zst") / 2 )) "$T/a.tar.zst" > "$T/x"; zipit 9 "$T/x"; bad "a tar cut short" "$T/art/9.zip"
tar --exclude='*.idx' -C "$T/save" -cf - .git | zstd -q > "$T/x"; zipit 9 "$T/x"; bad "a clone without its index" "$T/art/9.zip"
for d in "sha256:$(printf '%064d' 0)" "" null; do echo "$d" > "$T/digest"; bad "digest '$d'" "$T/art/7.zip"; grep -q digest "$T/out" || fail "4: digest '$d': $(cat "$T/out")"; done; rm "$T/digest"
for c in diverged behind ""; do echo "$c" > "$T/compare"; bad "main's tip against it: '$c'" "$T/art/7.zip"; grep -q ancestor "$T/out" || fail "4: compare '$c': $(cat "$T/out")"; done
echo identical > "$T/compare"; job f none; run take; [[ $(val ok) == 1 ]] || fail "4: main's very tip refused: $(cat "$T/out")"; rm "$T/compare"
echo "8 999999999999999 $NOW 80" > "$T/list"; untouched "no room for it" 0
# (a foreign one, newer than ours: passed over, ours taken)
echo "$W/check-proof.yml x pull_request o/r evil/r success" > "$T/run.90"; { echo "9 10 $NOW 90"; cat "$T/list.good"; } > "$T/list"
job f none; run take; [[ $(val ok) == 1 ]] && ! grep -q 'artifacts/9/zip' "$T/gh.calls" || fail "4: ours not taken behind a foreign one: $(cat "$T/out")"
# (a bad one: the one before it, but only once, and only with the time for it)
{ artifact 8 80 "$NOW"; cat "$T/list.good"; } > "$T/list"; good_run 80; echo "not a zip" > "$T/art/8.zip"
job f none; run take; [[ $(val ok) == 1 && $(at) == "$(G -C "$T/b" rev-parse refs/remotes/origin/main)" ]] && grep -q '::warning.*artifact 8 not used' "$T/out" && grep -q 'from artifact 7' "$T/out" || fail "4: the second artifact not taken: $(cat "$T/out")"
grep -q -- '--paginate.*actions/artifacts?' "$T/gh.calls" || fail "4: only the first page of artifacts read"
job f none; run take TAKE_BUDGET=990; [[ -z $(val ok) && $(grep -c '/zip' "$T/gh.calls") == 1 ]] || fail "4: a second one with no time for it: $(cat "$T/out")"
cp "$T/art/8.zip" "$T/art/9.zip"; good_run 90; { artifact 9 90 "$NOW"; cat "$T/list"; } > "$T/x"; cp "$T/x" "$T/list"
job f none; run take; [[ -z $(val ok) && $(grep -c '/zip' "$T/gh.calls") == 2 ]] || fail "4: a third one: $(cat "$T/out")"

# 4b. stopped as GitHub does it: the signal to the step's first process alone ("bash -e <the step's run>")
cp "$T/list.good" "$T/list"; J=s
python3 -I -c 'import sys, yaml
print(next(s for s in yaml.safe_load(open(sys.argv[1]))["jobs"]["batch"]["steps"] if s.get("id") == "ws_art")["run"])' "$here/.github/workflows/batch-pr.yml" > "$T/step.sh"
cat > "$T/stop.py" <<'PY'
import os, signal, subprocess, sys, time
T, sig, here = sys.argv[1], getattr(signal, sys.argv[2]), sys.argv[3]
p = subprocess.Popen(["bash", "-e", f"{T}/step.sh"], cwd=here, start_new_session=True, preexec_fn=lambda: signal.signal(signal.SIGINT, signal.SIG_DFL))
end = time.time() + 60
while not os.path.exists(f"{T}/hung") and time.time() < end: time.sleep(.05)
time.sleep(.3); assert p.poll() is None and os.path.exists(f"{T}/hung"), "not in the middle of it"
held = sum(os.path.getsize(os.path.join(d, f)) for r in (f"{T}/rt", f"{T}/s.art") for d, _, fs in os.walk(r) for f in fs)
t0 = time.time(); os.kill(p.pid, sig)
try: p.wait(7)
except subprocess.TimeoutExpired: print("still there after 7 s")
time.sleep(.2)
left = subprocess.run(["ps", "-o", "stat=,pid=,args=", "-s", str(p.pid)], capture_output=True, text=True).stdout
left = " ".join(x for x in left.splitlines() if x.strip() and not x.startswith("Z"))   # (ended, not yet collected)
print(f"rc={p.returncode} held={held > 0} in={time.time() - t0:.1f}s left=[{left}]")
subprocess.run(["pkill", "-KILL", "-s", str(p.pid)])
PY
for w in download unpack; do for sig in SIGINT SIGTERM; do
  rm -rf "$T/hung" "$T/s" "$T/s.art"; mkdir -p "$T/s"; echo mine > "$T/s/kept"; touch "$T/hang-$w"; : > "$T/out.gh"
  env_ python3 -I "$T/stop.py" "$T" "$sig" "$here" > "$T/out" 2>&1; rm "$T/hang-$w"
  grep -q '^rc=143 held=True .*left=\[\]$' "$T/out" && [[ ! -e $T/s.art && -z $(ls "$T/rt") && ! -s $T/out.gh && $(cat "$T/s/kept") == mine ]] || fail "4b: $sig in the $w: $(cat "$T/out") $(ls "$T/rt" "$T/s.art" 2>&1)"
done; done
mkdir -p "$T/s.art"; echo x > "$T/rt/oma-ws-clone.zip"; run clean; (( RC == 0 )) && [[ ! -e $T/s.art && ! -e $T/s && -z $(ls "$T/rt") ]] || fail "4b: clean ($(cat "$T/out"))"
n=$(sed -n 's/.*{TAKE_BUDGET:-\([0-9]*\)}.*/\1/p' "$S")

# 5. the workflows: main-clone.yml's own blocks, from the day's save, with GitHub refusing
python3 -I - "$here" "$T" "$n" <<'PY' || fail "5: the workflows"
import sys, yaml
here, T, budget = sys.argv[1:]
m = yaml.safe_load(open(f"{here}/.github/workflows/main-clone.yml")); j = m["jobs"]["refresh"]; by = {s.get("name"): s for s in j["steps"]}
assert m["concurrency"] == {"group": "main-clone", "cancel-in-progress": False} and m["permissions"] == {"contents": "read", "actions": "write"}
text = open(f"{here}/.github/workflows/main-clone.yml").read() + open(f"{here}/.github/main_clone.sh").read()
assert "(vars.MAIN_CLONE_ARTIFACT || '1') != '0'" in j["if"]   # (unset is null, and null != '0' is false)
saves = [x for x in j["steps"] if "cache/save" in x.get("uses", "")]; assert len(saves) == 1 and text.count("actions/caches/") == 1
names = [x.get("name") for x in j["steps"]]; k = j["steps"].index(saves[0]); assert names.index("The next one") < names.index("Is a save of the day due?") == k - 1   # (nothing waits for it)
assert saves[0]["if"] == "${{ steps.day.outputs.key != '' }}" and saves[0]["continue-on-error"] is True and j["steps"][k - 1]["continue-on-error"] is True and j["steps"][k - 1]["if"] == "${{ steps.check.outcome == 'success' }}"
ups = [s for s in j["steps"] if "upload-artifact" in s.get("uses", "")]
assert len(ups) == 2 and all(u["with"]["name"] == "oma-ws-clone" and u["with"]["compression-level"] == 0 and u["with"]["retention-days"] == 2 and u["with"]["path"] == j["env"]["OUT"] for u in ups)
assert ups[0]["if"] == "${{ steps.check.outcome == 'success' }}" and "continue-on-error" not in by["Fit to be given out?"] and "continue-on-error" not in ups[1]
assert j["steps"][0]["with"]["persist-credentials"] is False and sum(s.get("timeout-minutes", 2) for s in j["steps"]) - 20 < 10 * 60
for n, f in (("Main's new commits", "new"), ("Or a whole clone", "whole"), ("The next one", "next")):
    open(f"{T}/{f}.sh", "w").write(by[n]["run"])
steps = yaml.safe_load(open(f"{here}/.github/workflows/batch-pr.yml"))["jobs"]["batch"]["steps"]; ids = [s.get("id") for s in steps]; s = dict(zip(ids, steps))
i = ids.index("ws_art"); assert ids[i:i + 7] == ["ws_art", "ws_left", "ws_cache", "ws_reuse", "mirror", "mirror_cache", "mirror_cache_use"], ids[i:i + 7]
assert s["ws_left"]["if"] == "${{ steps.ws_art.outcome != 'skipped' && steps.ws_art.outputs.ok != '1' }}" and s["ws_left"]["run"] == "bash .github/main_clone.sh clean" and s["ws_left"]["continue-on-error"] is True
assert saves[0]["with"]["path"] == s["ws_cache"]["with"]["path"] == s["ws_cache_save"]["with"]["path"] and saves[0]["uses"] == s["ws_cache_save"]["uses"]
for x in (s["ws_art"], by["The last clone given out"]):   # (its own budget, then two minutes to end; the stop signal reaches it)
    assert int(budget) + 120 <= x["timeout-minutes"] * 60 and x["run"].startswith("exec bash ")
assert s["ws_art"]["continue-on-error"] is True and "(vars.MAIN_CLONE_ARTIFACT || '1') != '0'" in s["ws_art"]["if"] and s["ws_art"]["run"].split("  #")[0].rstrip() == "exec bash .github/main_clone.sh take"
assert s["ws_cache"]["if"] == "${{ steps.stagger.outputs.past != '1' && steps.ws_art.outputs.ok != '1' && env.OMA_MIRROR_URL == '' }}"
assert "(env.OMA_MIRROR_URL == '' || steps.co3.outcome != 'failure')" in s["ws_art"]["if"]   # no take without a successful checkout
assert ids.index("co1") < i and "if" not in s["co1"]
assert s["co3"]["continue-on-error"] == "${{ env.OMA_MIRROR_URL != '' }}"
assert ids.index("co3") < ids.index("co_mirror") < ids.index("co_ready") < ids.index("stagger") < i
assert all("steps.ws_reuse.outputs.ok != '1'" in s[k]["if"] for k in ("mirror", "mirror_cache", "mirror_cache_use"))
assert s["ws_reuse"]["if"] == "${{ steps.ws_art.outputs.ok == '1' || steps.ws_cache.outputs.cache-matched-key != '' }}"
assert s["ws_reuse"]["env"]["RESTORED"] == "${{ steps.ws_art.outputs.restored || steps.ws_cache.outputs.cache-matched-key }}"
assert s["ws_room"]["if"].startswith("${{ steps.ws_art.outputs.ok != '1' && ")
PY
mkdir -p "$T/ws5"; ln -s "$here" "$T/ws5/boot"
block() { : > "$T/out.gh"; : > "$T/gh.calls"; : > "$T/slept"; rm -f "$T/rt/try1"; RC=0; (cd "$T/ws5" && env_ "${@:2}" bash -e "$T/$1.sh") > "$T/out" 2>&1 || RC=$?; }
J=g; TIP=$(tip); job g; block new; (( RC == 0 )) && [[ $(val ok) == 1 && -z $(val stale) && $(at) == "$TIP" ]] || fail "5: a refresh ($RC $(cat "$T/out"))"
[[ -z $(find "$T/g/.git/objects" -path '*/??/*' -type f) ]] || fail "5: loose objects"
C=(); while read -r c; do C+=("$c"); done < <(G -C "$T/seed" rev-list --reverse main)
printf '%s %s\n' $(( NOW - 20 * 3600 )) "${C[3]}" $(( NOW - 12 * 3600 )) "${C[4]}" $(( NOW - 7 * 3600 )) "${C[5]}" > "$T/pushes"
echo main > "$T/refuse"; job g; block new; run check TIP="$TIP"
[[ $(at) == "${C[5]}" && $(grep -c 'origin [0-9a-f]*:refs/remotes/origin/main' "$T/fetches") == 3 ]] && (( RC != 0 )) || fail "5: main refused: its steps, and still not given out ($(cat "$T/out"))"
echo all > "$T/refuse"; job g; block new; (( RC == 0 )) && [[ $(val stale) == 1 && $(at) == "$B" && $(grep -c 'origin [0-9a-f]*:refs/remotes/origin/main' "$T/fetches") == 6 ]] || fail "5: all refused ($RC $(cat "$T/out"))"
! grep -qi 'extraheader\|secret-token' "$T/g/.git/config" || fail "5: the token written into the clone"
echo "$NOW $TIP" >> "$T/pushes"; echo main > "$T/refuse"; job g; block new TIP="$TIP"; cp "$T/out" "$T/out.new"; [[ $(val ok) == 1 && $(val stale) == 0 ]] || fail "5: its steps reached main, a whole clone asked for ($(cat "$T/out"))"
run check TIP="$TIP"; (( RC == 0 )) || fail "5: its steps reached main, not given out ($(cat "$T/out.new" "$T/out"))"
rm "$T/refuse"; job g none; block whole; run check TIP="$TIP"; (( RC == 0 )) || fail "5: a whole clone ($(cat "$T/out"))"
touch "$T/clone-fails"; job g none; block whole; (( RC != 0 )) && [[ $(wc -l < "$T/clones") == 3 ]] || fail "5: a clone that fails"; rm "$T/clone-fails"
echo $(( NOW - 600 )) > "$T/rt/began"; block next JOB=success; grep -qx "workflow run main-clone.yml -R o/r --ref main -f start=$(( NOW + 6600 ))" "$T/gh.calls" || fail "5: the next one: $(cat "$T/gh.calls")"
block next JOB=failure; s=$(sed -n 's/.*start=//p' "$T/gh.calls"); (( s >= NOW + 1200 && s < NOW + 1400 )) || fail "5: after a failure: $s"; rm "$T/rt/began"

# 6. the wait, and what is dropped
J=h; run pause EVENT=workflow_dispatch START=; [[ $(val due) == 1 && ! -s $T/slept ]] || fail "6: by hand: waits"
run pause EVENT=workflow_dispatch START=$(( NOW - 5 )); [[ $(val due) == 1 && ! -s $T/slept ]] || fail "6: its time is past"
run pause EVENT=workflow_dispatch START=$(( NOW + 999999 )); [[ $(val due) == 1 && ! -s $T/slept ]] || fail "6: a time too far"
waits() { echo '{"workflow_runs": [{"id": 100, "status": "in_progress", "event": "workflow_dispatch"}, {"id": 101, "status": "'"$2"'", "event": "'"$1"'"}]}' > "$T/runs.json"; }
for e in workflow_dispatch push; do for st in pending queued; do waits "$e" "$st"; run pause EVENT=workflow_dispatch START=$(( NOW + 7000 )); [[ $(val due) == 1 && ! -s $T/slept ]] || fail "6: another run ($e, $st) waits behind it: goes on waiting"; done; done
waits schedule pending; run pause EVENT=workflow_dispatch START=$(( $(date +%s) + 3 )); [[ $(val due) == 1 && -s $T/slept ]] && ! grep -q 'another run' "$T/out" || fail "6: a scheduled run ends the wait"
echo '{"workflow_runs": []}' > "$T/runs.json"
run pause EVENT=workflow_dispatch START=$(( $(date +%s) + 2 )); [[ $(val due) == 1 && -s $T/slept ]] || fail "6: no wait"
good_run 70; echo "7 10 $(( NOW - 600 )) 70" > "$T/list"; run pause EVENT=schedule; [[ -z $(val due) ]] || fail "6: the schedule 10 min after a clone: made again"
echo "7 10 $(( NOW - 6000 )) 70" > "$T/list"; run pause EVENT=schedule; [[ $(val due) == 1 ]] || fail "6: the schedule 100 min after a clone: none"
ids() { cut -d' ' -f1 "$T/list" | sort -n | paste -sd' '; }
echo ".github/workflows/main-clone.yml main workflow_dispatch o/r o/r null" > "$T/run.100"; echo ".github/workflows/main-clone.yml main push o/r o/r failure" > "$T/run.65"
for r in 60 70 80; do good_run "$r"; done; echo ".github/workflows/x.yml y pull_request o/r evil/r success" > "$T/run.90"
L=$(printf '%s\n' "6 1 $(( NOW - 9000 )) 60" "65 1 $(( NOW - 800 )) 65" "7 1 $(( NOW - 6000 )) 70" "8 1 $(( NOW - 3000 )) 80" "9 1 $(( NOW - 9900 )) 90")
echo "$L" > "$T/list"; run drop; [[ $(ids) == "6 7 8 9 65" ]] || fail "6: dropped before the new one is listed: $(ids)"
{ echo "$L"; echo "10 1 $NOW 100"; } > "$T/list"; run drop; [[ $(ids) == "8 9 10" ]] || fail "6: drop: $(ids)"
echo ".github/workflows/main-clone.yml main push o/r o/r cancelled" > "$T/run.66"; echo ".github/workflows/main-clone.yml main push o/r o/r null" > "$T/run.67"
{ echo "$L"; printf '%s\n' "10 1 $NOW 100" "65 1 $(( NOW - 800 )) 65" "66 1 $(( NOW - 700 )) 66" "67 1 $(( NOW - 600 )) 67" "91 1 $(( NOW - 500 )) 90"; } | sort -u > "$T/list"
run drop; [[ $(ids) == "8 9 10 67 91" ]] || fail "6: drop, newer ones of failed and cancelled runs: $(ids)"
printf '%s\n' "10 1 $NOW 100" "65 1 $(( NOW - 800 )) 65" "9 1 $(( NOW - 9900 )) 90" > "$T/list"; run drop; [[ $(ids) == "9 10 65" ]] || fail "6: drop with no usable one before: $(ids)"

# 7. the caches' save of the day (sizes of 23 Dec)
J=i; D() { date -u -d "$TODAY -$1 day" +%Y%m%d; }
c() { echo "$1 $2 2026-12-2${4:-0}T00:00:00Z ${5:-refs/heads/main} $3"; }
day() { cp "$T/caches" "$T/caches.was"; rm -f "$T/i.tar.zst"; truncate -s "${1:-5700000000}" "$T/i.tar.zst"; run day "${@:2}"; (( RC == 0 )) || fail "7: exit $RC"; }
left() { cut -d' ' -f1 "$T/caches" | paste -sd' '; }
{ c 1 5634266583 "oma-ws-v1-$(D 1)"; c 2 3600000000 lean-mnt-v1-x; } > "$T/caches"; day; [[ -z $(val key) && $(left) == "1 2" && -e $T/i.tar.zst ]] || fail "7: yesterday's is there: $(cat "$T/out")"
{ c 1 5634266583 "oma-ws-v1-$(D 2)"; c 2 3600000000 lean-mnt-v1-x; } > "$T/caches"; day; [[ $(val key) == "oma-ws-v1-$TODAY" && $(left) == 2 && ! -e $T/i.tar.zst ]] || fail "7: one in its last day: not renewed: $(cat "$T/out")"
echo > "$T/caches"; day; [[ $(val key) == "oma-ws-v1-$TODAY" ]] || fail "7: none there: $(cat "$T/out")"
{ c 1 5634266583 "oma-ws-v1-$(D 2)"; c 2 3600000000 lean-mnt-v1-x; } > "$T/caches"; day 6000000000; [[ -z $(val key) && $(left) == "1 2" ]] && grep -q '::warning.*do not fit' "$T/out" || fail "7: no room, and yet: $(cat "$T/out")"
day 6000000000 MAX_GB=9.9; [[ -n $(val key) && $(left) == 2 ]] || fail "7: the limit's variable: $(cat "$T/out")"
{ c 1 5634266583 "oma-ws-v1-$(D 3)" 0; c 2 3000000000 lean-mnt-v1-x; c 3 300000000 codeql-a 2; c 4 300000000 codeql-b 1; c 5 5 "oma-ws-v1-$TODAY" 3 refs/heads/side; } > "$T/caches"
day; [[ -n $(val key) && $(left) == "2 5" ]] || fail "7: CodeQL's and the old save: $(left) $(cat "$T/out")"
{ c 1 1000000000 "oma-ws-v1-$(D 3)" 0; c 3 300000000 codeql-a 2; c 4 300000000 codeql-b 1; c 2 2400000000 lean-mnt-v1-x; } > "$T/caches"; day; [[ -n $(val key) && $(left) == "1 3 2" ]] || fail "7: more dropped than needed: $(left)"
{ c 1 5634266583 "oma-ws-v1-$(D 2)"; c 2 3600000000 lean-mnt-v1-x; } > "$T/caches"; touch "$T/no-delete"; day; [[ -z $(val key) ]] || fail "7: the old one could not be dropped, saved beside it"; rm "$T/no-delete"
echo "1 x y" >> "$T/caches"; day; [[ -z $(val key) && $(wc -l < "$T/caches") == 3 ]] || fail "7: a list that cannot be read"
touch "$T/gh-down"; day; [[ -z $(val key) ]] || fail "7: GitHub silent"; rm "$T/gh-down"

if (( FAILS )); then echo "test_main_clone: $FAILS failure(s)"; exit 1; fi
echo "test_main_clone: all passed"
