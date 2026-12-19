#!/usr/bin/env bash
# The lanes' side of the land audit (Phase C, C1a), tools/batch_check.sh: with BATCH_REMOTE=1 the checking server's
# clear accept is kept (remote_check) and its record names it ("checker": "remote", read by tools/land_audit.py from the
# census); with .github/land-audit-stop on the main the file was prepared on, or on the worker's checkout, it is never
# kept (as BATCH_REMOTE=0: checked here), logged once; a tree that cannot be read counts as the stop; a local verdict
# never carries the checker. (tools/site_batch.sh's side: tests/test_site_batch_remote.sh cases 92-94.)
# Run: bash tests/test_land_audit_lanes.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
# the functions under test, from the script itself (its top level needs a whole worker)
for f in log secs land_audit_on land_stopped remote_check record refresh_worker_main; do
  src=$(awk -v f="$f" '$0 ~ "^" f "\\(\\) \\{" { p = 1 } p { print } p && /^}/ { exit }' "$here/tools/batch_check.sh")
  [[ -n $src ]] || { fail "$f not found in tools/batch_check.sh"; continue; }
  eval "$src"
done
declare -F land_stopped remote_check record > /dev/null || { echo "FAIL: functions missing"; exit 1; }

git init -q -b main "$fx/origin"; mkdir -p "$fx/origin/statements"; echo s > "$fx/origin/statements/a.lean"
git -C "$fx/origin" add -A && git -C "$fx/origin" commit -qm main
CB=$(git -C "$fx/origin" rev-parse HEAD)   # (no switch: the auditor absent)
mkdir -p "$fx/origin/.github"; echo on > "$fx/origin/.github/land-audit"
git -C "$fx/origin" add -A && git -C "$fx/origin" commit -qm "land audit on"
C0=$(git -C "$fx/origin" rev-parse HEAD)
echo "stop 1 x y site" > "$fx/origin/.github/land-audit-stop"
git -C "$fx/origin" add -A && git -C "$fx/origin" commit -qm "Land audit stop"
C1=$(git -C "$fx/origin" rev-parse HEAD)
git -C "$fx/origin" rm -q .github/land-audit-stop; echo off > "$fx/origin/.github/land-audit"
git -C "$fx/origin" commit -qam "land audit off"; C2=$(git -C "$fx/origin" rev-parse HEAD)   # (off, no stop)
echo "stop 1 x y site" > "$fx/origin/.github/land-audit-stop"; git -C "$fx/origin" add -A
git -C "$fx/origin" commit -qm "stop, switch off"; C3=$(git -C "$fx/origin" rev-parse HEAD)   # (off, the stop there)
git -C "$fx/origin" branch later "$C3"; git -C "$fx/origin" reset -q --hard "$C1"   # (main at the stop; C2, C3 kept)
export WS="$fx/ws" BC="$fx/bc"; mkdir -p "$BC"
git clone -q "$fx/origin" "$WS"; git -C "$WS" checkout -q "$C0"

F=statements/n1.lean
mkwork() {   # $1 the main the file was prepared on
  W="$fx/w"; rm -rf "$W"; mkdir -p "$W/root/tools"
  printf 'theorem n1 : True := trivial\n' > "$W/submission.lean"; echo "$F" > "$W/file"; echo "$1" > "$W/main_commit"
  jq -nc --arg f "$F" '{ok: true, file: $f, problem: "n1", kind: "statement", polarity: null}' > "$W/lint.json"
  # the checking server: a clear accept of these bytes against the main sent
  cat > "$W/root/tools/leanfast.py" <<'PY'
import hashlib, json, os, sys
f = sys.argv[-1]; c = sys.argv[sys.argv.index("--commit") + 1]
open(os.environ["LF_CALLS"], "a").write(f + "\n")
open(os.environ["LF_CALLS"] + ".url", "a").write(os.environ.get("LEANFAST_URL", "") + "\n")
print(json.dumps({"verdict": "accepted", "id": f, "path": f, "state": "done", "content_sha256": hashlib.sha256(open(f, "rb").read()).hexdigest(),
                  "env_commit": c, "env_pinned": True, "parity": "reviewed", "checks": ["compile"], "timed_out": False}))
PY
}
export CMD=worker BATCH_REMOTE=1 LEANFAST_URL=http://lf LEANFAST_KEY_ID=k LEANFAST_SECRET=s LF_CALLS="$fx/lfcalls"

# 1. No stop: the server's accept is kept, and named in the record
mkwork "$C0"; : > "$fx/lfcalls"
if remote_check "$W"; then
  jq -e '.verdict == "accepted" and .checker == "remote"' "$W/verdict.json" > /dev/null || fail "1: $(cat "$W/verdict.json")"
else fail "1: the server's accept not kept"; fi
[[ $(wc -l < "$fx/lfcalls") == 1 ]] || fail "1: the server not asked"
record "$W" 41 "$C0" "$(printf 'a%.0s' {1..40})" > /dev/null
jq -e 'select(.pr == 41) | .checker == "remote" and .verdict == "accepted"' "$BC/verdicts.jsonl" > /dev/null || fail "1: the record: $(cat "$BC/verdicts.jsonl")"
[[ ! -e $BC/land-stop.logged ]] || fail "1: a stop logged with none on main"

# 2. The stop on the main the file was prepared on: never kept, the server not asked, logged once
mkwork "$C1"; : > "$fx/lfcalls"
out=$(remote_check "$W") && fail "2: kept under the stop"
[[ ! -e $W/verdict.json && ! -s $fx/lfcalls ]] || fail "2: the server asked or a verdict written"
grep -q "land audit stop" <<< "$out" || fail "2: not logged: $out"
out=$(remote_check "$W"); ! grep -q "land audit stop" <<< "$out" || fail "2: logged twice"

# 3. The stop on the worker's checkout only (main refreshed since the file was prepared): never kept
rm -f "$BC/land-stop.logged"; git -C "$WS" checkout -q "$C1"; mkwork "$C0"; : > "$fx/lfcalls"
remote_check "$W" > /dev/null && fail "3: kept with the stop on the worker's main"
git -C "$WS" checkout -q "$C0"

# 4. A main that cannot be read: counted as the stop
mkwork 0123456789012345678901234567890123456789; : > "$fx/lfcalls"
remote_check "$W" > /dev/null && fail "4: kept on an unreadable main"
land_stopped 0123456789012345678901234567890123456789 > /dev/null || fail "4: land_stopped on an unreadable main"
land_stopped "$C0" > /dev/null && fail "4: land_stopped without the stop"

# 5. BATCH_REMOTE=0 (or no key): as before, nothing asked, nothing read
mkwork "$C0"; : > "$fx/lfcalls"
BATCH_REMOTE=0 remote_check "$W" && fail "5: BATCH_REMOTE=0 kept an accept"
[[ ! -s $fx/lfcalls ]] || fail "5: the server asked with BATCH_REMOTE=0"

# 6. A local verdict never carries the checker (a rejection naming it neither)
mkwork "$C0"; echo '{"verdict":"accepted","reason":"kernel accepted","problem":"n1","kind":"statement"}' > "$W/verdict.json"
record "$W" 42 "$C0" "$(printf 'b%.0s' {1..40})" > /dev/null
jq -e 'select(.pr == 42) | has("checker") | not' "$BC/verdicts.jsonl" > /dev/null || fail "6: a local verdict named remote"
echo '{"verdict":"rejected","reason":"x","checker":"remote"}' > "$W/verdict.json"
record "$W" 43 "$C0" "$(printf 'c%.0s' {1..40})" > /dev/null
jq -e 'select(.pr == 43) | has("checker") | not' "$BC/verdicts.jsonl" > /dev/null || fail "6: a rejection named remote"

# ---- round 1 ----
# 7. The stop reaching main while the server checks (the checkout refreshed meanwhile): its accept is not kept
mkwork "$C0"; : > "$fx/lfcalls"; rm -f "$BC/land-stop.logged"
cat >> "$W/root/tools/leanfast.py" <<'PY'
import subprocess
subprocess.run(["git", "-C", os.environ["WS"], "checkout", "-q", os.environ["C1"]])
PY
out=$(C1=$C1 remote_check "$W") && fail "7: kept with the stop reaching main during the check"
[[ $(wc -l < "$fx/lfcalls") == 1 && ! -e $W/verdict.json ]] || fail "7: the server not asked, or a verdict written"
grep -q "the land audit stop holds now" <<< "$out" || fail "7: not said: $out"
git -C "$WS" checkout -q "$C0"

# 8. A refresh of the worker's main that fails counts as the stop until one succeeds
read_extra_lane() { :; }
rm -f "$BC/land-stop.logged"
git -C "$WS" remote set-url origin "$fx/nowhere"
refresh_worker_main && fail "8: a refresh with no origin succeeded"
[[ -e $BC/main-refresh-failed ]] || fail "8: the failed refresh not marked"
mkwork "$C0"; : > "$fx/lfcalls"
remote_check "$W" > /dev/null && fail "8: kept after a failed refresh"
[[ ! -s $fx/lfcalls ]] || fail "8: the server asked after a failed refresh"
git -C "$WS" remote set-url origin "$fx/origin"
git -C "$fx/origin" checkout -q -b side "$C0" 2>/dev/null; git -C "$fx/origin" branch -f main "$C0"
refresh_worker_main || fail "8: the refresh failed"
[[ ! -e $BC/main-refresh-failed ]] || fail "8: a good refresh did not clear the mark"
mkwork "$C0"; : > "$fx/lfcalls"
remote_check "$W" > /dev/null || fail "8: not kept once main was refreshed again"
git -C "$fx/origin" branch -f main "$C1"; git -C "$WS" checkout -q "$C0"

# 9. A remote accept's record names the main the server checked it on (env_commit); the merger side
# (tools/batch_verdicts.sh) carries "checker" and "env_commit" into verdict.json, and nothing else changes
mkwork "$C0"; remote_check "$W" > /dev/null || fail "9: not kept"
record "$W" 44 "$C0" "$(printf 'd%.0s' {1..40})" > /dev/null
jq -e --arg c "$C0" 'select(.pr == 44) | .checker == "remote" and .env_commit == $c' "$BC/verdicts.jsonl" > /dev/null ||
  fail "9: the record: $(grep '"pr": 44' "$BC/verdicts.jsonl")"
R="$fx/merger"; mkdir -p "$R/bin" "$R/base/tools" "$R/batchv/art" "$R/done"; date +%s > "$R/batchv/last_full"
cat > "$R/bin/gh" <<'MOCK'
#!/bin/sh
case "$2" in
  *'actions/artifacts?per_page='*) printf '24\tbv-0\t42\n' ;;
  *'actions/runs/42') echo 'https://github.com/fixture/repo/actions/runs/42' ;;
  *) exit 1 ;;
esac
MOCK
printf '#!/bin/sh\ncat "$ROOT/refs"\n' > "$R/bin/git"; chmod +x "$R/bin/"*
hd=$(printf 'e%.0s' {1..40}); hs=$(printf 'f%.0s' {1..40})
printf '%s\trefs/pull/51/head\n%s\trefs/pull/52/head\n' "$hd" "$hs" > "$R/refs"
{ printf '{"pr":51,"head":"%s","t":1,"verdict":"accepted","problem":"n1","kind":"statement","polarity":null,"reason":"","checker":"remote","env_commit":"%s"}\n' "$hd" "$C0"
  printf '{"pr":52,"head":"%s","t":1,"verdict":"accepted","problem":"n2","kind":"statement","polarity":null,"reason":""}\n' "$hs"; } > "$R/batchv/art/24.jsonl"
( export ROOT=$R START=0 FLOOR=0 REPO=fixture/repo PATH="$R/bin:$PATH"; bash "$here/tools/batch_verdicts.sh" > "$R/rows" ) || fail "9: batch_verdicts.sh failed"
v51="$R/batch/b51-${hd:0:12}/verdict.json"; v52="$R/batch/b52-${hs:0:12}/verdict.json"
jq -e --arg c "$C0" '.checker == "remote" and .env_commit == $c and .verdict == "accepted"' "$v51" > /dev/null 2>&1 || fail "9: the checker not carried: $(cat "$v51" 2>/dev/null)"
[[ $(cat "$v52" 2>/dev/null) == '{"verdict": "accepted", "reason": "", "problem": "n2", "kind": "statement", "polarity": null}' ]] ||
  fail "9: a stock accept's verdict.json changed: $(cat "$v52" 2>/dev/null)"
# (round 2: order.json carries the same keys, so the merger's ticket (pin_batch_verdict: order.json less "batch" must
# equal verdict.json) is a real one for a remote accept, whatever the auditor's switch; a stock accept's is as before)
jq -e --arg c "$C0" '.checker == "remote" and .env_commit == $c' "$R/batch/b51-${hd:0:12}/order.json" > /dev/null 2>&1 ||
  fail "9: order.json does not carry the checker: $(cat "$R/batch/b51-${hd:0:12}/order.json" 2>/dev/null)"
! jq -e 'has("checker")' "$R/batch/b52-${hs:0:12}/order.json" > /dev/null 2>&1 || fail "9: a stock accept's order.json names a checker"
eval "$(sed -n '/^pin_batch_verdict() {/,/^}/p' "$here/tools/merger_loop.sh")"; declare -F pin_batch_verdict > /dev/null || fail "9: pin_batch_verdict not found"
for k in "51 $hd" "52 $hs"; do
  read -r p h <<< "$k"; d="$R/batch/b$p-${h:0:12}"; when=$(jq -r .batch.checked_at "$d/order.json")
  : > "$fx/ticket.$p"; exec {ORDER_FD}>"$fx/ticket.$p"
  pin_batch_verdict "$d" "b$p-${h:0:12}" "$h" "$when" "$p"; exec {ORDER_FD}>&-
  jq -e '.verdict == "accepted" and (.problem | length > 0)' "$fx/ticket.$p" > /dev/null 2>&1 ||
    fail "9: #$p (BATCH_REMOTE on, the auditor off or on) gets an empty queue ticket"
done
jq -e '.checker == "remote"' "$fx/ticket.51" > /dev/null 2>&1 || fail "9: the remote accept's ticket lost its checker"

# 10. tools/verdict_one.sh: a remote accept while the stop is on main is held (no merge, no rejection: kept as a fault
# so the batch checker checks it again with the stock check); without the stop it is named for the landing's message
# (LAND_AUDIT_REMOTE, which tools/git_merge.sh writes as the Land-audit line)
hunk=$(awk '/^# The land audit \(tools\/land_audit.py\): an accept of the checking server/{p=1} /^# The trusted head and one-file diff/{p=0} p' "$here/tools/verdict_one.sh")
[[ -n $hunk ]] || fail "10: the hunk not found in tools/verdict_one.sh"
V="$fx/v1"; mkdir -p "$V/artifact" "$V/base/.github"; cp "$v51" "$V/artifact/verdict.json"
vrun() { ( cd "$V" && prepath_disarm() { :; }; VERDICT=accepted; VERDICT_MODE=${VM-batch}; PR=51; FPATH=statements/n1.lean
           GITHUB_WORKSPACE=$V; OMA_WRITER_TURN="$V/turns/51.3"; unset LAND_AUDIT_REMOTE; eval "$hunk"; echo "LAR=${LAND_AUDIT_REMOTE:-}" ); }
out=$(vrun); [[ ! -e $V/land-hold.flag && $out == "LAR=$C0" ]] || fail "10: no stop: $out"
echo stop > "$V/base/.github/land-audit-stop"
# (round 2: held, never as a fault: exit 1 (the row kept), land-hold.flag (the merger marks done/landhold for the census),
# and the file's turn saved, so no younger review of the same file lands first)
out=$(vrun) && fail "10: under the stop the review ended (exit 0): its row would be dropped"
[[ -e $V/land-hold.flag && ! -e $V/proof-fault.flag && $out == "held: land audit stop"* && $out != *LAR=* ]] || fail "10: under the stop: $out"
[[ $(cat "$V/turns/51.3" 2>/dev/null) == $'51\tstatements/n1.lean' ]] || fail "10: the file's turn not kept: $(cat "$V/turns/51.3" 2>/dev/null)"
python3 -I "$here/tools/merger_turn.py" writer "$V/turns" 60 statements/n1.lean && fail "10: a younger review of the held file may land first"
python3 -I "$here/tools/merger_turn.py" writer "$V/turns" 51 statements/n1.lean || fail "10: the held review blocks its own recheck"
python3 -I "$here/tools/merger_turn.py" writer "$V/turns" 60 statements/n2.lean || fail "10: the hold blocks another file"
rm -rf "$V/land-hold.flag" "$V/turns"; cp "$v52" "$V/artifact/verdict.json"
out=$(vrun); [[ ! -e $V/land-hold.flag && $out == "LAR=" ]] || fail "10: a stock accept under the stop: $out"
# (round 2, item 10: the checker believed only in a batch verdict, never in a check-proof run's own artifact)
cp "$v51" "$V/artifact/verdict.json"
out=$(VM="" vrun); [[ ! -e $V/land-hold.flag && $out == "LAR=" ]] || fail "10: a check-proof artifact's checker believed: $out"
rm -f "$V/base/.github/land-audit-stop"
out=$(VM=check vrun); [[ $out == "LAR=" ]] || fail "10: a non-batch verdict named for the audit: $out"
gmsg=$(awk '/^MSG="\$\{TITLE:-\$FPATH\} \(#\$PR\)"$/{p=1} p{print} p && /^fi$/{exit}' "$here/tools/git_merge.sh")
msg=$(TITLE="Prove n1" FPATH=statements/n1.lean PR=51 LAND_AUDIT_REMOTE=$C0; eval "$gmsg"; printf '%s' "$MSG")
[[ $msg == "Prove n1 (#51)"$'\n\n'"Land-audit: leanfast statements/n1.lean $C0" ]] || fail "10: git_merge.sh message: $msg"
msg=$(TITLE="Prove n1" FPATH=statements/n1.lean PR=51; unset LAND_AUDIT_REMOTE; eval "$gmsg"; printf '%s' "$MSG")
[[ $msg == "Prove n1 (#51)" ]] || fail "10: git_merge.sh message without a remote accept: $msg"

# ---- round 2 ----
# 11. A verdict file that names the checker (as a check's sandbox could write it) is not believed: record reads the
# checker only from remote_check's own mark (remote.accept, outside the sandbox's binds)
mkwork "$C0"; rm -f "$W/remote.accept"
printf '{"verdict":"accepted","reason":"","problem":"n1","kind":"statement","checker":"remote","env_commit":"%s"}\n' "$C0" > "$W/verdict.json"
record "$W" 45 "$C0" "$(printf '1%.0s' {1..40})" > /dev/null
jq -e 'select(.pr == 45) | (has("checker") or has("env_commit")) | not' "$BC/verdicts.jsonl" > /dev/null || fail "11: a forged checker believed"
mkwork "$C0"; echo "$C0" > "$W/remote.accept"; BATCH_REMOTE=0 remote_check "$W" && fail "11: kept with BATCH_REMOTE=0"
[[ ! -e $W/remote.accept ]] || fail "11: a stale remote.accept left by a check made here"

# 12. The auditor's switch off or absent on the worker's main: as main. A failed refresh, or a tree that cannot be read,
# is no stop; a stop file actually in the tree still is
read_extra_lane() { :; }
for c in "$C2" "$CB"; do
  git -C "$WS" checkout -q "$c"; rm -f "$BC/land-stop.logged"; : > "$BC/main-refresh-failed"
  land_stopped "$c" > /dev/null && fail "12 ${c:0:7}: a failed refresh taken as the stop with the switch off"
  land_stopped 0123456789012345678901234567890123456789 > /dev/null && fail "12 ${c:0:7}: an unreadable tree taken as the stop with the switch off"
  mkwork "$c"; : > "$fx/lfcalls"; remote_check "$W" > /dev/null || fail "12 ${c:0:7}: the server's accept not kept with the switch off"
  rm -f "$BC/main-refresh-failed"
done
git -C "$WS" checkout -q "$C3"; land_stopped "$C3" > /dev/null || fail "12: a stop file on main ignored with the switch off"
git -C "$WS" checkout -q "$C0"; : > "$BC/main-refresh-failed"
land_stopped "$C0" > /dev/null || fail "12: a failed refresh not taken as the stop with the switch on"
rm -f "$BC/main-refresh-failed"

# 13. The merger (tools/merger_loop.sh verdict): a review held by the stop (land-hold.flag) keeps its row (ORDER_RETRY=1)
# and marks done/landhold.<pr>.<head> for the census; while the stop is on main as the merger reads it, the row is
# held again with no worker; once the head has its verdict the mark goes
eval "$(sed -n '/^tracked_credit_intent() {/,/^refresh   #/{ /^refresh   #/d; p; }' "$here/tools/merger_loop.sh")"; declare -F verdict > /dev/null || fail "13: verdict() not found"
(
  ROOT="$fx/m13"; mkdir -p "$ROOT/done" "$ROOT/base/.github" "$ROOT/base_1/tools" "$ROOT/batch/b61-aaaaaaaaaaaa"
  h=$(printf 'a%.0s' {1..40}); echo 61 > "$ROOT/batch/b61-aaaaaaaaaaaa/pr.txt"
  echo '{"verdict":"accepted","checker":"remote"}' > "$ROOT/batch/b61-aaaaaaaaaaaa/verdict.json"
  printf '#!/bin/bash\necho run >> "%s/calls"\n[[ -e "%s/hold" ]] || exit 0\ntouch land-hold.flag; exit 1\n' "$ROOT" "$ROOT" > "$ROOT/base_1/tools/verdict_one.sh"
  unset OMA_DEDICATED_WRITER_STORE OMA_ORDER_TICKET; REPO=o/r
  : > "$ROOT/hold"; ORDER_RETRY=0
  verdict b61-aaaaaaaaaaaa "$h" 3 link 0 1 success "batch #61" batch > /dev/null
  (( ORDER_RETRY == 1 )) || echo "13: a held review's row not kept"
  [[ -e $ROOT/done/landhold.61.$h && ! -e $ROOT/done/pr.61.$h ]] || echo "13: the hold not marked for the census"
  echo stop > "$ROOT/base/.github/land-audit-stop"; ORDER_RETRY=0
  verdict b61-aaaaaaaaaaaa "$h" 3 link 0 1 success "batch #61" batch > /dev/null
  (( ORDER_RETRY == 1 )) && [[ $(wc -l < "$ROOT/calls") == 1 ]] || echo "13: held again only with a worker run, or the row dropped"
  grep -q "held: land audit stop still on main" "$ROOT/vlog.txt" || echo "13: the hold again not logged"
  rm -f "$ROOT/base/.github/land-audit-stop" "$ROOT/hold"; ORDER_RETRY=0
  verdict b61-aaaaaaaaaaaa "$h" 3 link 0 1 success "batch #61" batch > /dev/null
  (( ORDER_RETRY == 0 )) && [[ -e $ROOT/done/pr.61.$h && ! -e $ROOT/done/landhold.61.$h ]] || echo "13: the verdict did not retire the hold"
) > "$fx/m13.out" 2>&1
while IFS= read -r line; do [[ $line == 13:* ]] && fail "$line"; done < "$fx/m13.out"

# 14. The merge API fallback (tools/verdict_one.sh): a checking server's accept is merged through it only while the stop
# is not on main as read just before the call (land_api_stopped: the contents API at the live main), and its message
# names it (commit_message for REST, --body for gh pr merge), as tools/git_merge.sh's does
api=$(awk '/^      LAND_API_MSG=\(\); LAND_PR_MSG=\(\)$/{p=1} p{print} p && /^      fi$/{exit}' "$here/tools/verdict_one.sh")
[[ -n $api ]] || fail "14: the merge API hunk not found"
V="$fx/v14"; mkdir -p "$V/artifact" "$V/base/.github" "$V/bin"; cp "$v51" "$V/artifact/verdict.json"
printf '#!/bin/sh\nprintf "%%s\\trefs/heads/main\\n" "%s"\n' "$C0" > "$V/bin/git"
cat > "$V/bin/gh" <<GH
#!/bin/bash
echo "\$*" >> "$V/gh.calls"
case \${GHA:-404} in stop) echo file ;; 404) echo "gh: Not Found (HTTP 404)"; exit 1 ;; *) echo "HTTP 502"; exit 1 ;; esac
GH
chmod +x "$V/bin/git" "$V/bin/gh"
arun() { ( cd "$V" && prepath_disarm() { :; }; VERDICT=rejected; PR=51; FPATH=statements/n1.lean; GITHUB_WORKSPACE=$V; REPO=o/r
           eval "$hunk"; PATH="$V/bin:$PATH"
           LAND_AUDIT_REMOTE=$C0; eval "$api"; printf '%s\n' "${LAND_API_MSG[@]}" "${LAND_PR_MSG[@]}" ); }
echo on > "$V/base/.github/land-audit"
out=$(GHA=404 arun) || fail "14: no stop: held"
[[ $out == "-f"$'\n'"commit_message=Land-audit: leanfast statements/n1.lean $C0"$'\n'"--body"$'\n'"Land-audit: leanfast statements/n1.lean $C0" ]] || fail "14: the API message: $out"
grep -q "contents/.github/land-audit-stop?ref=$C0" "$V/gh.calls" 2>/dev/null || fail "14: the stop not read at the live main"
out=$(GHA=stop arun) && fail "14: merged through the API under the stop"
[[ -e $V/land-hold.flag && $out == "held: land audit stop"* ]] || fail "14: not held under the stop: $out"
rm -f "$V/land-hold.flag"
out=$(GHA=502 arun) && fail "14: an unreadable stop (the switch on) not taken as the stop"
# (the switch off or absent: as main, no read of its own (the stop in the dispatcher's checkout is honoured, case 10))
for sw in off absent; do
  rm -f "$V/land-hold.flag" "$V/gh.calls"; if [[ $sw == off ]]; then echo off > "$V/base/.github/land-audit"; else rm -f "$V/base/.github/land-audit"; fi
  out=$(GHA=stop arun) || fail "14 $sw: the merge API held with the switch $sw"
  [[ ! -e $V/gh.calls ]] || fail "14 $sw: the contents API read with the switch $sw"
done
grep -q 'merge_method=squash -f sha="$HEAD_SHA" "${LAND_API_MSG\[@\]}"' "$here/tools/verdict_one.sh" || fail "14: the REST merge does not carry the message"
[[ $(grep -c -- '--squash --match-head-commit "$HEAD_SHA" "${LAND_PR_MSG\[@\]}"' "$here/tools/verdict_one.sh") == 2 ]] || fail "14: gh pr merge does not carry the message"

# ---- round 3 ----
# 15. The merger (tools/merger_loop.sh verdict): while the stop is on main, a held head's own recheck (the batch
# checker's stock verdict, a new row of the same pull request and head) is not held: a stock accept and a stock rejection
# go to their worker as any verdict does, and settle the hold (the head's verdict, the mark gone). Only the checking
# server's accept is held again without a worker.
(
  ROOT="$fx/m15"; mkdir -p "$ROOT/done" "$ROOT/base/.github" "$ROOT/base_1/tools"
  h=$(printf 'b%.0s' {1..40}); echo stop > "$ROOT/base/.github/land-audit-stop"
  printf '#!/bin/bash\necho "$(jq -c . artifact/verdict.json)" >> "%s/calls"\nexit 0\n' "$ROOT" > "$ROOT/base_1/tools/verdict_one.sh"
  unset OMA_DEDICATED_WRITER_STORE OMA_ORDER_TICKET; REPO=o/r
  row() {  # $1 row id, $2 verdict.json
    mkdir -p "$ROOT/batch/$1"; echo 62 > "$ROOT/batch/$1/pr.txt"; echo "$2" > "$ROOT/batch/$1/verdict.json"
    ORDER_RETRY=0; verdict "$1" "$h" 3 link 0 1 success "batch #62" batch > /dev/null
  }
  for v in '{"verdict":"accepted","reason":""}' '{"verdict":"rejected","reason":"does not compile"}'; do
    rm -f "$ROOT/calls" "$ROOT/done/pr.62.$h"; : > "$ROOT/done/landhold.62.$h"
    row b62-bbbbbbbbbbbb '{"verdict":"accepted","checker":"remote"}'
    (( ORDER_RETRY == 1 )) && [[ ! -e $ROOT/calls ]] || echo "15: the server's accept not held again without a worker"
    row b62-bbbbbbbbbbbb-r1 "$v"
    [[ $(cat "$ROOT/calls" 2>/dev/null) == "$(jq -c . <<< "$v")" ]] || echo "15: the stock recheck ($v) skipped under the stop: $(cat "$ROOT/calls" 2>/dev/null)"
    (( ORDER_RETRY == 0 )) && [[ -e $ROOT/done/pr.62.$h && ! -e $ROOT/done/landhold.62.$h ]] ||
      echo "15: the stock recheck ($v) did not settle the hold"
  done
) > "$fx/m15.out" 2>&1
while IFS= read -r line; do [[ $line == 15:* ]] && fail "$line"; done < "$fx/m15.out"
grep -q '^15:' "$fx/m15.out" || [[ ! -s $fx/m15.out ]] || fail "15: $(head -c 300 "$fx/m15.out")"

# 16. The merge API fallback (tools/verdict_one.sh): the stop is read again before every attempt, not only the first.
# A first attempt refused as a race ("Base branch was modified"), the stop on main by the second: held, never merged
loop=$(awk '/^      MERGE_API_TRIES=2$/{p=1} p{print} p && /^      done$/{exit}' "$here/tools/verdict_one.sh")
[[ -n $loop ]] || fail "16: the merge API loop not found"
V="$fx/v16"; mkdir -p "$V/artifact" "$V/base/.github" "$V/bin"; cp "$v51" "$V/artifact/verdict.json"; echo on > "$V/base/.github/land-audit"
printf '#!/bin/sh\nprintf "%%s\\trefs/heads/main\\n" "%s"\n' "$C0" > "$V/bin/git"
cat > "$V/bin/gh" <<GH
#!/bin/bash
n=\$(( \$(cat "$V/reads" 2>/dev/null || echo 0) + 1 )); echo "\$n" > "$V/reads"
(( n >= \${STOP_FROM:-99} )) && { echo file; exit 0; }
echo "gh: Not Found (HTTP 404)"; exit 1
GH
chmod +x "$V/bin/git" "$V/bin/gh"
lrun() { ( cd "$V" && prepath_disarm() { :; }; VERDICT=rejected; PR=51; FPATH=statements/n1.lean; GITHUB_WORKSPACE=$V; REPO=o/r
           HEAD_SHA=$C0; eval "$hunk"; PATH="$V/bin:$PATH"; sleep() { :; }
           writer_api_merge() { echo "\$*" >> "$V/merges"; echo "Base branch was modified. Review and try the merge again."; return 1; }
           LAND_AUDIT_REMOTE=$C0; eval "$api"; MERGED=0; eval "$loop"; echo "MERGED=$MERGED" ); }
rm -f "$V/reads" "$V/merges" "$V/land-hold.flag"
out=$(STOP_FROM=2 lrun) && fail "16: the second merge API attempt made with the stop on main: $out"
[[ -e $V/land-hold.flag && $out == *"held: land audit stop"* && $(wc -l < "$V/merges") == 1 ]] ||
  fail "16: not held before the second attempt: $out (attempts $(wc -l < "$V/merges" 2>/dev/null))"
rm -f "$V/reads" "$V/merges" "$V/land-hold.flag"
out=$(lrun) || fail "16: held with no stop: $out"
[[ $(wc -l < "$V/merges") == 2 && $(cat "$V/reads") == 2 && $out == *MERGED=0 ]] || fail "16: no stop: $(cat "$V/reads") reads for $(wc -l < "$V/merges") attempts: $out"

# 17. The lanes that read the switch and the stop from their own checkout have .github in it: batch-check.yml's worker
# (both checkouts that run tools/batch_check.sh), and batch-pr.yml's site lanes (the batch job's, and the split's claim
# and land jobs: their checkouts and the main they clone)
python3 -I - "$here/.github/workflows" <<'PY' || fail "17: a lane's checkout leaves out .github"
import sys, yaml
d = sys.argv[1]
bad = []
for name, jobs in (("batch-check.yml", None), ("batch-pr.yml", ("batch", "site_claim", "site_land"))):
    w = yaml.safe_load(open(f"{d}/{name}"))
    for job, spec in w["jobs"].items():
        steps = spec.get("steps") or []
        runs = "\n".join(str(s.get("run", "")) for s in steps)
        if name == "batch-check.yml" and "batch_check.sh" not in runs:
            continue
        if jobs and job not in jobs:
            continue
        for s in steps:
            sp = (s.get("with") or {}).get("sparse-checkout")
            if str(s.get("uses", "")).startswith("actions/checkout") and sp and ".github" not in sp.split():
                bad.append(f"{name} {job}: checkout {sp.split()}")
        for line in runs.splitlines():
            if "sparse-checkout set" in line and ".github" not in line.split():
                bad.append(f"{name} {job}: {line.strip()}")
print("\n".join(bad), file=sys.stderr)
sys.exit(1 if bad else 0)
PY

# 18. (round 5) The dedicated writer's hold mark (tools/writer_publish.py land_hold_mark: done/landhold.<pr>.<head> in the
# merger's root) is durable as tools/verdict_one.sh's is (tools/merger_loop.sh touches the same file): state_save carries
# done/ on merger-state (done.list) and a new runner's state_load puts it back
(
  sed -n '/^state_save() {/,/^LAST_STATE=0/p' "$here/tools/merger_loop.sh" > "$fx/state18.sh"
  source "$fx/state18.sh"
  iso() { date -u -d "@$1" +%FT%TZ; }
  git init -q --bare "$fx/remote18"
  runner18() {
    export ROOT="$fx/r18-$1" ORDER_ROWS="$fx/r18-$1/review-rows" CREDIT_RETRY_FILE="$fx/r18-$1/credit_retry.txt"
    mkdir -p "$ROOT/base/tools" "$ROOT/remerge" "$ROOT/done" "$ORDER_ROWS"
    git -C "$ROOT/base" init -q; git -C "$ROOT/base" remote add origin "file://$fx/remote18"
    cp "$here/tools/credit_retries.py" "$here/tools/merger_turn.py" "$ROOT/base/tools/"
    touch "$ROOT/queue.tsv" "$ROOT/vlog.txt" "$ROOT/merger_out.txt" "$CREDIT_RETRY_FILE"
  }
  END=$(( $(date +%s) + 600 ))
  h18=$(printf 'c%.0s' {1..40})
  runner18 first
  PYTHONPATH="$here/tools" python3 -c 'import sys
from pathlib import Path
import writer_publish as w
w.land_hold_mark(Path(sys.argv[1]), dict(pr=71, head=sys.argv[2]))' "$ROOT" "$h18" || exit 1
  [[ -e $ROOT/done/landhold.71.$h18 ]] || { echo "the writer wrote no mark"; exit 1; }
  state_save > /dev/null || exit 1
  runner18 next
  state_load > /dev/null || exit 1
  [[ -e $ROOT/done/landhold.71.$h18 ]] || { echo "the mark did not cross the handover"; exit 1; }
) || fail "18: the dedicated writer's hold mark is not durable across runners"

# 19. More than one checking server (LEANFAST_URLS): the worker's box is SHARD mod their number (commas or spaces, a
# trailing / dropped); unset: LEANFAST_URL, as before
git -C "$WS" checkout -q "$C0"; rm -f "$BC/land-stop.logged" "$BC/main-refresh-failed"
# (tools/leanfast_boxes.sh lf_boxes, from the checker tree: one URL a line read whole; an empty entry skipped, never
# the worker's box)
for c in "|0|http://lf" "http://a/, http://b|5|http://b" "http://a http://b|4|http://a" "http://a|7|http://a" \
         "http://a
http://b|1|http://b" "http://a,,http://b|1|http://b" "http://a,,http://b|2|http://a" ",, ,|3|http://lf" "http://a"$'\r\n'"http://b"$'\r\n'"|1|http://b"; do
  IFS='|' read -r -d '' u sh want <<< "$c"; want=${want%$'\n'}
  mkwork "$C0"; : > "$fx/lfcalls"; : > "$fx/lfcalls.url"; cp "$here/tools/leanfast_boxes.sh" "$W/root/tools/"
  LEANFAST_URLS=$u SHARD=$sh remote_check "$W" > /dev/null || fail "19 '$u' shard $sh: the server's accept not kept"
  [[ $(cat "$fx/lfcalls.url") == "$want" ]] || fail "19 '$u' shard $sh: asked $(cat "$fx/lfcalls.url"), want $want"
done

if (( FAILS == 0 )); then echo "land audit lanes: all checks passed"; else echo "land audit lanes: $FAILS FAILED"; exit 1; fi
