#!/usr/bin/env bash
# 16 Dec: live refs through GraphQL first (.github/merger-api-refs) and no PR head / merge ref Git reads while GitHub
# refuses them (.github/merger-git-reads 'auto', verdict_one.sh git_reads_paused).
set -u
cd "$(dirname "$0")/.."
fail=0; ok() { echo "ok: $*"; }; bad() { echo "FAIL: $*"; fail=1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
# --- verify_writer_head.py api_refs: same lines as a Git ref read, only for a live open head
python3 -I - <<'PY' || fail=1
import json, sys
sys.path.insert(0, "tools")
from verify_writer_head import api_refs
H = "a" * 40; M = "b" * 40; O = "https://github.com/o/r"
def pr(n, **kw):
    d = dict(number=n, state="OPEN", isDraft=False, baseRefName="main", headRefOid=H, headRefName="x",
             headRef=dict(name="x", target=dict(__typename="Commit", oid=H)))
    d.update(kw); return d
def reply(**prs):
    return lambda body: json.dumps({"data": {"repository": dict(nameWithOwner="o/r",
        main=dict(name="main", target=dict(__typename="Commit", oid=M)), **prs)}})
def check(name, cond):
    print(("ok: " if cond else "FAIL: ") + name)
    if not cond: sys.exit(1)
r = api_refs(O, "o/r", ["refs/heads/main", "refs/pull/7/head"], run=reply(p7=pr(7)))
check("open head and main listed", r == {"refs/heads/main": M, "refs/pull/7/head": H})
check("closed PR omitted", api_refs(O, "o/r", ["refs/pull/7/head"], run=reply(p7=pr(7, state="CLOSED"))) == {})
check("draft omitted", api_refs(O, "o/r", ["refs/pull/7/head"], run=reply(p7=pr(7, isDraft=True))) == {})
check("branch moved past headRefOid omitted", api_refs(O, "o/r", ["refs/pull/7/head"],
      run=reply(p7=pr(7, headRef=dict(name="x", target=dict(__typename="Commit", oid="c" * 40))))) == {})
check("deleted head branch omitted", api_refs(O, "o/r", ["refs/pull/7/head"], run=reply(p7=pr(7, headRef=None))) == {})
check("other base omitted", api_refs(O, "o/r", ["refs/pull/7/head"], run=reply(p7=pr(7, baseRefName="dev"))) == {})
for name, run in [("errors", lambda b: json.dumps({"errors": [{"message": "x"}], "data": None})),
                  ("other repo", lambda b: json.dumps({"data": {"repository": {"nameWithOwner": "x/y"}}})),
                  ("not json", lambda b: "<html>")]:
    try:
        api_refs(O, "o/r", ["refs/heads/main"], run=run); check(name + " raises", False)
    except (ValueError, KeyError, TypeError):
        check(name + " raises", True)
for refs in (["refs/pull/7/merge"], ["refs/heads/dev"], []):
    try:
        api_refs(O, "o/r", refs, run=reply()); check("bad ref %r refused" % refs, False)
    except ValueError:
        check("bad ref %r refused" % refs, True)
many = {f"p{n}": pr(n) for n in range(1, 61)}
r = api_refs(O, "o/r", ["refs/heads/main"] + [f"refs/pull/{n}/head" for n in range(1, 61)], run=reply(**many))
check("a 60-PR group and main in one query", len(r) == 61)
try:
    api_refs("https://evil/o/r", "o/r", ["refs/heads/main"], run=reply()); check("origin mismatch refused", False)
except ValueError:
    check("origin mismatch refused", True)
# late_refs: a ref that GitHub never updated. "<number>:<head>:<what the ref gives>"
from verify_writer_head import late_refs
A, B, C = "1" * 40, "2" * 40, "c" * 40
def own(*oids): return dict(nodes=[dict(commit=dict(oid=o)) for o in oids])
def late(seen, head=H, **kw):
    return late_refs(O, "o/r", [f"7:{head}:{seen}"], run=reply(p7=pr(7, **{"commits": own(A, B, H), **kw})))
yes = {"refs/pull/7/head": H}
check("a missing ref: the API's head", late("-") == yes)
check("a ref at an earlier commit of the pull request", late(A) == yes and late(B) == yes)
check("a ref at any other commit: not listed", late(C) == {} and late(H) == {})
check("a ref at a commit after the head: not listed", late(B, commits=own(A, H, B)) == {})
check("no commits given: not listed", late(A, commits=own()) == {})
for name, kw in [("another head", dict(headRefOid=C, headRef=dict(name="x", target=dict(__typename="Commit", oid=C)))), ("the branch moved on", dict(headRef=dict(name="x", target=dict(__typename="Commit", oid=C)))),
                 ("closed", dict(state="CLOSED")), ("merged", dict(state="MERGED")), ("draft", dict(isDraft=True)), ("branch deleted", dict(headRef=None)), ("another base", dict(baseRefName="dev"))]:
    check("late ref, " + name + ": not listed", late("-", **kw) == {} and late(A, **kw) == {})
two = []
r = late_refs(O, "o/r", [f"7:{A}:-", f"7:{H}:-"], run=lambda b: two.append(b.count("pullRequest(number:7)")) or reply(p7=pr(7, commits=own(A, H)))(b))
check("two requests of one pull request: asked once, only the head it has now", r == yes and two == [1])
check("no such pull request", late_refs(O, "o/r", [f"7:{H}:-"], run=reply(p7=None)) == {})
for name, asked, run in [("errors", [f"7:{H}:-"], lambda b: json.dumps({"errors": [{}], "data": {"repository": dict(nameWithOwner="o/r", p7=pr(7, commits=own(H)))}})), ("not json", [f"7:{H}:-"], lambda b: ""),
                         ("bad row", [f"7:{H}:x"], reply()), ("none", [], reply()), ("65 rows", [f"{n}:{H}:-" for n in range(1, 66)], reply())]:
    try:
        late_refs(O, "o/r", asked, run=run); check("late refs, " + name + " raises", False)
    except (ValueError, KeyError, TypeError):
        check("late refs, " + name + " raises", True)
PY
# --- git_reads_paused
eval "$(sed -n '/^git_read_note() {/,/^}/p;/^git_reads_paused() {/,/^}/p' tools/verdict_one.sh)"
WS=$T/ws; mkdir -p "$WS/base/.github"; echo auto > "$WS/base/.github/merger-git-reads"
F=$T/git-reads.tsv
paused() { ( export GITHUB_WORKSPACE=$WS OMA_GITREAD_FILE=$F PR=${1:-123}; git_reads_paused ) && echo yes || echo no; }
now=$(date -u +%s)
printf '%s F\n%s F\n' $((now-20)) $((now-10)) > "$F"
[[ $(paused) == no ]] && ok "2 failures: Git reads go on" || bad "paused after 2"
printf '%s F\n' $((now-5)) >> "$F"; rm -f "$F.probe"
[[ $(paused) == no ]] && ok "3 failures: the first review is the probe (Git)" || bad "no probe"
[[ $(paused) == yes ]] && ok "3 failures: next review skips Git" || bad "not paused"
[[ $(paused 120) == no ]] && ok "PR ending in 0 keeps Git (comparison group)" || bad "control group paused"
touch -d "@$((now-100))" "$F.probe"
[[ $(paused) == no && $(paused) == yes ]] && ok "probe again after 90 s, then paused" || bad "probe timing"
( export OMA_GITREAD_FILE=$F; git_read_note S )
[[ $(paused) == no ]] && ok "a success after the last failure ends the pause" || bad "success ignored"
printf '%s F\n%s F\n%s F\n' $((now-400)) $((now-390)) $((now-380)) > "$F"
[[ $(paused) == no ]] && ok "failures older than 300 s do not count" || bad "old failures counted"
printf '%s F\n%s F\n%s F\n' $((now-3)) $((now-2)) $((now-1)) > "$F"; touch "$F.probe"
[[ $(paused) == yes ]] && ok "fresh failures: paused" || bad "fresh"
printf '%s F\n%s F\n%s S\n%s F\n' $((now-9)) $((now-8)) $((now-7)) $((now-6)) > "$F"; touch "$F.probe"
[[ $(paused) == no ]] && ok "only failures after the last success count" || bad "pre-success failures counted"
printf 'fatal: couldn'"'"'t find remote ref refs/pull/9/merge\n' > "$T/err"
( export OMA_GITREAD_FILE=$F; git_read_note F "$T/err"; git_read_note F "$T/err"; git_read_note F "$T/err" )
[[ $(paused) == no && $(grep -c ' F$' "$F") == 3 ]] && ok "a missing ref is not a refused read" || bad "missing ref logged as F"
printf '%s F\n%s F\n%s F\n' $((now-3)) $((now-2)) $((now-1)) > "$F"
TICKS=""; ( export GITHUB_WORKSPACE=$WS OMA_GITREAD_FILE=$F PR=130; tick() { echo "$1" >> "$T/ticks"; }; git_reads_paused ) || :
grep -qx gitreadcontrol "$T/ticks" && ok "comparison review ticked" || bad "no control tick"
echo off > "$WS/base/.github/merger-git-reads"; [[ $(paused) == no ]] && ok "switch off: Git as before" || bad "switch off"
echo api > "$WS/base/.github/merger-git-reads"; rm -f "$F.probe"
[[ $(paused) == yes && $(paused 130) == yes && ! -e $F.probe ]] && ok "switch api: never through Git, no probe, no comparison group" || bad "switch api"
( export GITHUB_WORKSPACE=$WS PR=5; unset OMA_GITREAD_FILE; git_reads_paused && git_reads_paused recheck ) && ok "switch api: without a record of reads" || bad "switch api, no record"
rm -f "$WS/base/.github/merger-git-reads"; [[ $(paused) == no ]] && ok "switch absent: Git as before" || bad "switch absent"
echo auto > "$WS/base/.github/merger-git-reads"; printf '%s S\n%s F\n%s F\n%s F\n' $now $now $now $now > "$F"; touch "$F.probe"
[[ $(paused) == yes ]] && ok "failures after a success in the same second count (file order)" || bad "same-second order"
( export OMA_GITREAD_FILE=$F GIT_READ_ROLE=control; git_read_note S )
[[ $(paused) == yes ]] && ok "a comparison review's success does not end the pause" || bad "control success ended pause"
# --- the decision: a REST file list never rejects for the file count; landed files dropped
D=$T/dec; mkdir -p "$D/artifact" "$D/base/data" "$D/base/proofs"
git -C "$D/base" init -q; echo old > "$D/base/proofs/B.lean"; echo '{"problems":[{"id":"A"},{"id":"B"}]}' > "$D/base/data/catalog.json"
git -C "$D/base" add -A; git -C "$D/base" -c user.name=t -c user.email=t@t commit -qm m
BSHA=$(git -C "$D/base" rev-parse HEAD:proofs/B.lean)
echo '{"verdict":"accepted","problem":"A"}' > "$D/artifact/verdict.json"
sed -n "/^tick refs; REST_FILES=/,/^PY$/p" tools/verdict_one.sh | sed '1d;$d' > "$T/decide.py"
HS=$(printf 'f%.0s' {1..40})
row() { printf '{"filename":"%s","status":"added","sha":"%s","contents_url":"https://api.github.com/x?ref=%s"}' "$1" "$2" "${3:-$HS}"; }
decide() { ( cd "$D"; REST_FILES=$1 HEAD_SHA=$HS python3 -I "$T/decide.py" | head -1 ); }
echo "[$(row proofs/A.lean 1111111111111111111111111111111111111111)]" > "$D/files.json"
[[ $(decide 1) == accepted ]] && ok "REST: one file of this head decides as before" || bad "rest one file: $(decide 1)"
echo "[$(row proofs/B.lean 1111111111111111111111111111111111111111)]" > "$D/files.json"
[[ $(decide 1) == rejected ]] && ok "REST: one file of another problem is still rejected" || bad "rest wrong file: $(decide 1)"
echo "[$(row proofs/A.lean 1111111111111111111111111111111111111111),$(row proofs/B.lean "$BSHA")]" > "$D/files.json"
[[ $(decide 1) == noverdict ]] && ok "REST: a file already landed still shows -> no verdict (never accepted for the other file)" || bad "landed file: $(decide 1)"
[[ $( cd "$D"; REST_FILES=1 HEAD_SHA=$HS GIT_READS_PAUSED=0 MERGE_REF_MISSING=1 python3 -I "$T/decide.py" | head -1 ) == rejected ]] &&
  ok "REST: no merge ref while Git answers (conflict) -> rejected as before" || bad "conflict not rejected"
[[ $( cd "$D"; REST_FILES=1 HEAD_SHA=$HS GIT_READS_PAUSED=1 MERGE_REF_MISSING=1 python3 -I "$T/decide.py" | head -1 ) == noverdict ]] &&
  ok "REST while paused: no verdict" || bad "paused rest"
echo "[$(row proofs/A.lean 1111111111111111111111111111111111111111),$(row proofs/C.lean 2222222222222222222222222222222222222222)]" > "$D/files.json"
[[ $(decide 1) == noverdict ]] && ok "REST: two new files -> no verdict, retried" || bad "rest two files: $(decide 1)"
[[ $(decide 0) == rejected ]] && ok "Git list: two new files -> rejected as before" || bad "git two files: $(decide 0)"
echo "[$(row proofs/A.lean 1111111111111111111111111111111111111111 $(printf 'e%.0s' {1..40}))]" > "$D/files.json"
[[ $(decide 1) == noverdict ]] && ok "REST list of another head: no verdict" || bad "other head: $(decide 1)"
# --- merger_turn: a REST no-verdict row waits, batch rows included
python3 -I - "$T" <<'PY' || fail=1
import os, sys, time, pathlib
sys.path.insert(0, "tools")
import merger_turn as mt
d = pathlib.Path(sys.argv[1]) / "rows"; (d / ".restwait").mkdir(parents=True); (d / "r1").write_text("x")
(d / ".restwait" / "r1").touch()
row = b"\t".join([b"a"] * 7 + [b"batch"])
now = time.time()
ok1 = mt.backoff_ready(d.parent, d, "r1", row, now) is False
ok2 = mt.backoff_ready(d.parent, d, "r1", row, now + 700) is True
(d / ".restwait" / "gone").touch(); mt.prune_failures(d)
ok3 = not (d / ".restwait" / "gone").exists() and (d / ".restwait" / "r1").exists()
for n, c in [("REST no-verdict batch row waits 600 s", ok1), ("then ready", ok2), ("marker of a gone row pruned", ok3)]:
    print(("ok: " if c else "FAIL: ") + n)
sys.exit(0 if ok1 and ok2 and ok3 else 1)
PY
grep -q "if grep -q 'file list read through the REST API' \"\$2\"" tools/merger_loop.sh && ok "loop marks REST no-verdict rows" || bad "restwait wiring"
# --- wiring
grep -q 'if (( ${GIT_READS_PAUSED:-0} )); then' tools/verdict_one.sh && grep -q 'elif (( ! GIT_READS_PAUSED )) &&' tools/verdict_one.sh &&
  grep -q 'git_reads_paused && GIT_READS_PAUSED=1' tools/verdict_one.sh && ok "verdict_one: both fetches skipped while paused" || bad "verdict wiring"
grep -q -- '--api-refs "refs/pull/$PR/head"' tools/git_merge.sh && grep -q -- '--api-refs "${group_refs\[@\]}" > gm_live_refs' tools/git_merge.sh &&
  grep -q 'if (( live_api || thin_none )); then' tools/git_merge.sh &&
  ok "git_merge: API head check, API live refs fallback (group put back when Git then fails)" || bad "git_merge wiring"
grep -q 'if (os.environ.get("REST_FILES") == "1" and len(files) > 1 and' tools/verdict_one.sh &&
  grep -q 'if \[\[ $VERDICT == noverdict \]\]; then' tools/verdict_one.sh &&
  ok "REST list while paused never rejects for the file count" || bad "rest guard wiring"
grep -q -- '--api-refs refs/heads/main' tools/merger_loop.sh && grep -q 'OMA_GITREAD_FILE="$ROOT/git-reads.tsv"' tools/merger_loop.sh &&
  ok "merger_loop: refresh asks the API whether main moved; workers get the read log" || bad "loop wiring"
# --- git_merge verify_current_head: an API match returns before any Git read
mkdir -p "$T/gm/base/tools" "$T/gm/base/.github"; echo on > "$T/gm/base/.github/merger-api-refs"
cat > "$T/gm/base/tools/verify_writer_head.py" <<'PY'
import os, sys
print(os.environ["FAKE"] + "\trefs/pull/" + os.environ["PR"] + "/head") if sys.argv[1] == "--api-refs" else sys.exit(1)
PY
eval "$(sed -n '/^api_refs_on() {/,/^}/p;/^verify_current_head() {/,/^}/p' tools/git_merge.sh)"
G="false"
r=$(cd "$T/gm"; GITHUB_WORKSPACE=$T/gm PR=5 HEAD_SHA=$(printf 'd%.0s' {1..40}) FAKE=$(printf 'd%.0s' {1..40}) verify_current_head 2>/dev/null; echo $?)
[[ $r == 0 ]] && ok "API match: head confirmed without Git" || bad "api match rc $r"
r=$(cd "$T/gm"; GITHUB_WORKSPACE=$T/gm PR=5 HEAD_SHA=$(printf 'd%.0s' {1..40}) FAKE=$(printf 'e%.0s' {1..40}) verify_current_head 2>/dev/null; echo $?)
[[ $r != 0 ]] && ok "API disagreement: Git decides (here unreadable -> not confirmed)" || bad "api mismatch accepted"
(( fail == 0 )) && echo "merger api refs: all checks passed"
exit $fail
