#!/usr/bin/env bash
# tools/batch_check.sh remote_check: a heavy file is sent to the checking server at most twice in 6 hours. A send that
# ends in a timeout (the server's timed_out or "timeout" reason, or no answer within the whole BATCH_REMOTE_WAIT) is a
# row of $BC/remote_timeouts.tsv, keyed by path and bytes; with two rows in the window the file is checked here
# without asking the server. publish_now's filter (remote_timeouts_keep) keeps the window's well-formed rows once.
# Run: bash tests/test_batch_remote_cap.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
for f in log secs land_audit_on land_stopped remote_window remote_key remote_timeouts_keep remote_timeouts remote_check; do
  src=$(awk -v f="$f" '$0 ~ "^" f "\\(\\) \\{" { p = 1 } p { print } p && /^}/ { exit }' "$here/tools/batch_check.sh")
  [[ -n $src ]] || { fail "$f not found in tools/batch_check.sh"; continue; }
  eval "$src"
done
declare -F remote_check remote_timeouts remote_timeouts_keep > /dev/null || { echo "FAIL: functions missing"; exit 1; }

git init -q -b main "$fx/ws"; mkdir -p "$fx/ws/statements"; echo s > "$fx/ws/statements/a.lean"
git -C "$fx/ws" add -A && git -C "$fx/ws" commit -qm main
C=$(git -C "$fx/ws" rev-parse HEAD)
export WS="$fx/ws" BC="$fx/bc"; mkdir -p "$BC"
F=proofs/Heavy.lean
mkwork() {   # $1 the file's text; the server answers as LF_MODE says
  W="$fx/w"; rm -rf "$W"; mkdir -p "$W/root/tools"
  printf '%s\n' "$1" > "$W/submission.lean"; echo "$F" > "$W/file"; echo "$C" > "$W/main_commit"
  jq -nc --arg f "$F" '{ok: true, file: $f, problem: "Heavy", kind: "proof", polarity: null}' > "$W/lint.json"
  cat > "$W/root/tools/leanfast.py" <<'PY'
import hashlib, json, os, sys
f = sys.argv[-1]; c = sys.argv[sys.argv.index("--commit") + 1]
open(os.environ["LF_CALLS"], "a").write(f + "\n")
mode = os.environ.get("LF_MODE", "timeout")
if mode == "down":
    sys.exit("leanfast: connection refused")
sha = hashlib.sha256(open(f, "rb").read()).hexdigest()
r = {"id": f, "path": f, "state": "done", "content_sha256": sha, "env_commit": c, "env_pinned": True, "parity": "reviewed",
     "checks": ["compile", "guard", "axioms"], "timed_out": False, "verdict": "accepted"}
if mode == "timeout":
    r.update(verdict="fault", reason="timeout: lean exceeded 1800 s", timed_out=True)
elif mode == "repeat":
    r.update(verdict="fault", reason="Timeout (repeat: 2 earlier timeouts in 6 h)", timed_out=False)
elif mode == "reject":
    r.update(verdict="rejected", reason="does not compile")
print(json.dumps(r))
PY
}
# (the client's own wait running out: `timeout` as remote_check calls it, without waiting the real 30 s and more)
timeout() { if [[ ${FAKE_WAIT_OUT:-0} == 1 ]]; then echo "$F" >> "$LF_CALLS"; return 124; fi; command timeout "$@"; }
export CMD=worker BATCH_REMOTE=1 LEANFAST_URL=http://lf LEANFAST_KEY_ID=k LEANFAST_SECRET=s LF_CALLS="$fx/lfcalls"
calls() { wc -l < "$fx/lfcalls" | tr -d ' '; }
rows() { [[ -f $BC/remote_timeouts.tsv ]] && wc -l < "$BC/remote_timeouts.tsv" | tr -d ' ' || echo 0; }
reset() { : > "$fx/lfcalls"; rm -f "$BC/remote_timeouts.tsv"; }

# 1. Two server timeouts: sent twice, the third time checked here without asking the server
reset; mkwork "theorem heavy : True := by heavy_tactic"
LF_MODE=timeout remote_check "$W" > /dev/null && fail "1: a timeout kept"
LF_MODE=timeout remote_check "$W" > /dev/null && fail "1: a timeout kept (2)"
[[ $(calls) == 2 && $(rows) == 2 ]] || fail "1: $(calls) sends, $(rows) rows after two timeouts"
out=$(LF_MODE=accept remote_check "$W") && fail "1: the third send went out and was kept"
[[ $(calls) == 2 ]] || fail "1: the server asked a third time"
grep -q "2 timeouts on the checking server in the last 6 h: not sent again, checked here" <<< "$out" || fail "1: no log: $out"
[[ ! -e $W/verdict.json ]] || fail "1: a verdict written for a file not sent"

# 2. The same bytes in another pull request's work dir: the same key, not sent; other bytes at the same path: sent
mkwork "theorem heavy : True := by heavy_tactic"
LF_MODE=accept remote_check "$W" > /dev/null && fail "2: the same bytes sent again"
[[ $(calls) == 2 ]] || fail "2: the same bytes sent a third time"
mkwork "theorem heavy : True := by other_bytes"
LF_MODE=accept remote_check "$W" > /dev/null || fail "2: other bytes not sent (or their accept not kept)"
[[ $(calls) == 3 && $(rows) == 2 ]] || fail "2: $(calls) sends, $(rows) rows"

# 3. The server's fast repeat fault ("timeout (repeat: ...)", whatever timed_out says) counts as a timeout
reset; mkwork "theorem heavy : True := by repeat_case"
LF_MODE=repeat remote_check "$W" > /dev/null; LF_MODE=repeat remote_check "$W" > /dev/null
LF_MODE=accept remote_check "$W" > /dev/null && fail "3: sent a third time after two repeat faults"
[[ $(calls) == 2 && $(rows) == 2 ]] || fail "3: $(calls) sends, $(rows) rows"

# 4. No answer within the whole wait counts; a wait cut short by the run's deadline does not; nor a refused connection
reset; mkwork "theorem heavy : True := by wait_case"
FAKE_WAIT_OUT=1 remote_check "$W" > /dev/null && fail "4: kept with no answer"
[[ $(rows) == 1 ]] || fail "4: the client's whole wait not counted ($(rows) rows)"
BATCH_DEADLINE=$(( $(date -u +%s) + 100 )) FAKE_WAIT_OUT=1 remote_check "$W" > /dev/null
[[ $(calls) == 2 && $(rows) == 1 ]] || fail "4: a wait cut by the deadline counted ($(calls) sends, $(rows) rows)"
LF_MODE=down remote_check "$W" > /dev/null && fail "4: kept with the server down"
[[ $(calls) == 3 && $(rows) == 1 ]] || fail "4: a refused connection counted ($(calls) sends, $(rows) rows)"

# 5. A rejection or an accept is no timeout
reset; mkwork "theorem heavy : True := by plain"
LF_MODE=reject remote_check "$W" > /dev/null && fail "5: a rejection kept"
LF_MODE=accept remote_check "$W" > /dev/null || fail "5: the accept not kept"
[[ $(rows) == 0 ]] || fail "5: $(rows) rows for answers that were not timeouts"

# 6. Rows older than the window do not count; BATCH_REMOTE_TIMEOUT_CAP=0 turns the cap off; =1 stops after one
reset; mkwork "theorem heavy : True := by old_rows"
K=$(remote_key "$F" "$W/submission.lean")
printf '%s\t%s\n' "$K" $(( EPOCHSECONDS - 30000 )) "$K" $(( EPOCHSECONDS - 22000 )) > "$BC/remote_timeouts.tsv"
LF_MODE=accept remote_check "$W" > /dev/null || fail "6: old rows held the file back"
printf '%s\t%s\n' "$K" $(( EPOCHSECONDS - 100 )) "$K" $(( EPOCHSECONDS - 50 )) >> "$BC/remote_timeouts.tsv"
BATCH_REMOTE_TIMEOUT_CAP=0 LF_MODE=accept remote_check "$W" > /dev/null || fail "6: cap 0 still held the file back"
LF_MODE=accept remote_check "$W" > /dev/null && fail "6: two recent rows did not hold the file back"
[[ $(calls) == 2 ]] || fail "6: $(calls) sends"
reset; mkwork "theorem heavy : True := by cap_one"
LF_MODE=timeout BATCH_REMOTE_TIMEOUT_CAP=1 remote_check "$W" > /dev/null
BATCH_REMOTE_TIMEOUT_CAP=1 LF_MODE=accept remote_check "$W" > /dev/null && fail "6: cap 1 sent a second time"
[[ $(calls) == 1 ]] || fail "6: cap 1: $(calls) sends"

# 7. BATCH_REMOTE=0: nothing asked and nothing recorded, as before
reset; mkwork "theorem heavy : True := by off"
BATCH_REMOTE=0 remote_check "$W" && fail "7: kept with BATCH_REMOTE=0"
[[ $(calls) == 0 && $(rows) == 0 ]] || fail "7: $(calls) sends, $(rows) rows with BATCH_REMOTE=0"

# 8. publish_now's filter: the window's well-formed rows, each once
k1=$(printf a%.0s {1..64}); k2=$(printf b%.0s {1..64})
printf '%s\t%s\n' "$k1" "$EPOCHSECONDS" "$k1" "$EPOCHSECONDS" "$k2" $(( EPOCHSECONDS - 30000 )) \
  "short" "$EPOCHSECONDS" "${k1^^}" "$EPOCHSECONDS" "$k2" "x1" > "$fx/in.tsv"
printf '%s\t%s\t%s\n' "$k2" "$EPOCHSECONDS" extra >> "$fx/in.tsv"
mkdir -p "$fx/pub"; remote_timeouts_keep "$fx/in.tsv" "$fx/pub/remote_timeouts.tsv" || fail "8: filter failed"
[[ $(cat "$fx/pub/remote_timeouts.tsv") == "$k1"$'\t'"$EPOCHSECONDS" ]] || fail "8: kept: $(cat "$fx/pub/remote_timeouts.tsv")"

# 9. The census and the shards carry the ledger (tools/batch_census.sh, the workflow's copy into $BC, publish_now)
grep -q 'remote_timeouts.tsv' "$here/tools/batch_census.sh" || fail "9: the census does not gather the ledger"
grep -q 'for file in reviewed.tsv recheck.tsv remote_timeouts.tsv; do' "$here/.github/workflows/batch-check.yml" ||
  fail "9: batch-check.yml does not copy the census's ledger into \$BC"
grep -q 'remote_timeouts_keep "$BC/remote_timeouts.tsv" "$BC/pub/remote_timeouts.tsv"' "$here/tools/batch_check.sh" ||
  fail "9: publish_now does not publish the ledger"

if (( FAILS )); then echo "$FAILS failure(s)"; exit 1; fi
echo "batch remote cap: all cases pass"
