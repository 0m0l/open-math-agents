#!/usr/bin/env python3
"""Tests of tools/physics_merge.py (the trusted stage that merges and records physics contributions) and of the two
physics workflows. No network; nothing from a contribution is executed (programs here are text only, and the tool only
parses them). Problems are the clearly marked examples of tests/physics_fixtures.json.
Run: python3 -I tests/test_physics_merge.py"""
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest.mock
import zipfile
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "tools"))
import physics_merge as pm  # noqa: E402

pm.time.sleep = lambda s: None
FAIL = 0


def ok(cond, name):
    global FAIL
    print(("ok   " if cond else "FAIL ") + name)
    FAIL += not cond


fx = json.load(open(os.path.join(HERE, "physics_fixtures.json"), encoding="utf-8"))
CERT = next(c["obj"] for c in fx["cases"] if c["name"] == "valid certified proposal with quantity")
PID = CERT["id"]
REVIEW = dict(CERT, verify="review")
REPRO = dict(CERT, verify="reproducible")
README = "EXAMPLE ONLY. " + "x" * 220
SHA = "a" * 40
SHA2 = "b" * 40

# --- switch, program key, bounds ------------------------------------------------------------------------------------
ok(pm.parse_switch("apply 20\n# comment") == ("apply", 20), "switch: apply N")
ok(pm.parse_switch("dry 5") == ("dry", 5), "switch: dry N")
ok(pm.parse_switch("off") == ("off", 0) and pm.parse_switch("") == ("off", 0) and pm.parse_switch("apply 0") == ("off", 0)
   and pm.parse_switch("apply all") == ("off", 0), "switch: anything else is off")
RUNPY = "from fractions import Fraction as F\nimport json\nlo = F(1, 3)\nprint(json.dumps({'interval': [str(lo), str(lo + F(1, 6))]}))\n"
K = pm.code_key(RUNPY)
near = {
    "a new comment": "# mine\n" + RUNPY,
    "trailing spaces": RUNPY.replace("\n", "  \n", 1),
    "tabs for spaces": "def f():\n\treturn 1\nprint(f())\n",
    "a pass": RUNPY + "pass\n",
    "comments after strings": "\n".join(l + "  # c" if ("'" in l) else l for l in RUNPY.split("\n")),
    "an unused constant assignment": "x_ = 0\n" + RUNPY,
    "a docstring and renamed variables": '"""mine"""\n' + RUNPY.replace("lo", "low"),
    "an import alias": RUNPY.replace("Fraction as F", "Fraction").replace("F(", "Fraction("),
}
for what, src in near.items():
    base = "def f():\n    return 1\nprint(f())\n" if what == "tabs for spaces" else RUNPY
    ok(pm.code_key(src) == pm.code_key(base), f"copy: {what} does not hide a copy")
ok(pm.code_key(RUNPY) != pm.code_key(RUNPY.replace("F(1, 6)", "F(1, 7)")), "copy: another computation is another program")
ok(pm.code_key("print(x)\n") != pm.code_key("len(x)\n"), "copy: built-in and library names are kept")
ok(pm.code_key("s = '#x'\nprint(s)\n") != pm.code_key("s = '\nprint(s)\n"), "copy: a # inside a string is not a comment")
ok(pm.code_key("def f(:\n").startswith("lines:") and pm.code_key("def f(:  # c\n") == pm.code_key("def f(:\n"),
   "copy: a program that does not parse still gets a normalised key")
ok(isinstance(pm.code_key("(" * 5000 + ")" * 5000), str), "copy: a pathological program cannot crash the key")
R = [{"problem": PID, "verify": "certified", "interval": ["1/4", "1/2"]},
     {"problem": PID, "verify": "certified", "interval": ["0.3", "0.6"]},
     {"problem": "other-problem", "verify": "certified", "interval": ["0", "0.01"]},
     {"problem": PID, "verify": "certified", "outcome": "certified"}]
ok(pm.recorded_bound(R, PID) == (F(3, 10), F(1, 2)), "bound: intersection of the recorded intervals of the problem")
ok(pm.recorded_bound(R, "nothing-recorded") is None, "bound: none recorded")
ok(pm.progress((F(3, 10), F(1, 2)), (F(31, 100), F(1, 2)))[0] == "ok", "progress: a higher lower end")
ok(pm.progress((F(3, 10), F(1, 2)), (F(3, 10), F(1, 2)))[0] == "none", "progress: the same bound is no progress")
ok(pm.progress((F(3, 10), F(1, 2)), (F(6, 10), F(7, 10)))[0] == "conflict", "progress: a disjoint bound is a conflict")
rec = {"problem": PID, "outcome": "reproduced", "by": ["alice"], "pr": 7, "summary": "s" * 10, "date": "2026-12-12", "key": K}
ok(pm.parse_marker("Accepted.\n\n" + pm.marker(rec)) == rec, "marker: the record round-trips through the comment")
ok(pm.parse_marker(pm.marker(dict(rec, pr=1)) + "\n" + pm.marker(rec))["pr"] == 7, "marker: the last record of a text wins")
ok(pm.parse_marker("no marker") is None and pm.parse_marker(pm.MARK + "{bad -->") is None, "marker: absent or broken")

# --- decide ---------------------------------------------------------------------------------------------------------
D = f"evidence/physics/{PID}/alice-1"
OUT = '{"interval": ["1/3", "1/2"]}\n'
T = {f"{D}/run.py": RUNPY, f"{D}/claim.json": '{"interval": ["0.3", "0.55"]}', f"{D}/README.md": README}
TR = {f"{D}/run.py": "print(2)\n", f"{D}/claim.json": '{"result": 2, "tolerance": "1e-9"}', f"{D}/README.md": README}
ART_R = {"pr": 10, "head_sha": SHA, "problem": PID, "author": "alice", "dir": D, "output": "2\n"}


def ctx(**kw):
    texts = kw.pop("texts", T)
    c = dict(
        pr={"number": 10, "title": f"Physics result: {PID}", "author": "alice", "head": SHA, "base": "main", "draft": False, "state": "open"},
        problem=CERT,
        run={"id": 1, "head_sha": SHA, "path": pm.WORKFLOW, "event": "pull_request", "display_title": "physics-check #10",
             "status": "completed", "conclusion": "success"},
        artifact={"pr": 10, "head_sha": SHA, "problem": PID, "author": "alice", "dir": D, "output": OUT},
        files=[(p, "added", len(t.encode())) for p, t in texts.items()], texts=texts, results=[], main_keys={},
        main_dirs=set(), passing=[], accepted_keys={})
    c.update(kw)
    return pm.decide(**c)


def rctx(**kw):
    kw.setdefault("problem", REPRO)
    kw.setdefault("texts", TR)
    kw.setdefault("artifact", ART_R)
    return ctx(**kw)


a, why, r = ctx()
ok(a == "hold" and r is None and "cannot be checked by machine" in why, "decide: a valid certified contribution is held, never merged automatically")
a, why, _ = ctx(texts=dict(T, **{f"{D}/claim.json": '{"interval": ["1/3", "1/3"]}'}), artifact={
    "pr": 10, "head_sha": SHA, "problem": PID, "dir": D, "output": '{"interval": ["1/3", "1/3"]}\n'})
ok(a == "hold" and "lo < hi" in why, "decide: a point 'enclosure' (lo = hi) is held")
ok(pm.AUTOMATIC == (), "policy: no contract is merged without a person")
a, why, r = rctx()
ok(a == "hold" and r is None and "own claim.json" in why, "decide: a valid reproduction is held too (print(42) with {result: 42} would pass)")
a, why, _ = rctx(texts=dict(TR, **{f"{D}/run.py": "print(42)\n", f"{D}/claim.json": '{"result": 42}'}), artifact=dict(ART_R, output="42\n"))
ok(a == "hold", "decide: the trivial print(42) reproduction is held, never merged")
# --- from here: the merge machinery, kept for a contract a machine can establish one day (AUTOMATIC is empty)
pm.AUTOMATIC = ("reproducible",)
a, _, r = rctx()
ok(a == "merge" and r["outcome"] == "reproduced" and r["by"] == ["alice"] and r["pr"] == 10 and r["key"] == pm.code_key("print(2)\n"),
   "decide: a reproducible contribution is merged and credited to its author, with its program key")
ok(ctx(problem=None)[0] == "wait", "decide: unknown problem")
ok(ctx(problem=REVIEW)[0] == "hold" and ctx(problem=dict(CERT, verify="lean"))[0] == "hold", "decide: lean and review are not automatic: held")
_lh = ctx(problem=dict(CERT, verify="lean"))
ok(f"statements/{PID}.lean" in _lh[1] and f"proofs/{PID}.lean" in _lh[1] and "OMA.S_" + PID.replace("-", "_") in _lh[1],
   "decide: a lean hold says where it goes instead (the mathematics statement, then proof)")
ok(ctx(run=None)[0] == "wait", "decide: no run for the head: nothing to do (never re-triggered)")
base_run = {"id": 1, "head_sha": SHA, "path": pm.WORKFLOW, "event": "pull_request", "display_title": "physics-check #10", "status": "completed"}
ok(ctx(run=dict(base_run, conclusion="skipped"))[0] == "retrigger", "decide: a skipped run (the old gate) is re-triggered")
ok(ctx(run=dict(base_run, conclusion="failure"))[0] == "wait", "decide: a failed check waits for the contributor")
ok(ctx(run=dict(base_run, conclusion="action_required"))[0] == "wait", "decide: a run waiting for approval waits")
ok(ctx(run=dict(base_run, status="in_progress", conclusion=None))[0] == "wait", "decide: a running check waits")
ok(ctx(run=dict(base_run, conclusion="success", head_sha=SHA2))[0] == "wait", "decide: a run of another head is not this pull request's")
ok(ctx(run=dict(base_run, conclusion="success", display_title="physics-check #11"))[0] == "wait", "decide: a run titled for another pull request")
ok(ctx(pr={"number": 10, "title": f"Physics result: {PID}", "author": "alice", "head": SHA, "base": "dev", "draft": False, "state": "open"})[0] == "wait",
   "decide: only pull requests into main")
wf_files = [(p, "added", 10) for p in TR] + [(".github/workflows/physics-check.yml", "modified", 10)]
ok(rctx(files=wf_files)[0] == "hold", "decide: a pull request that also changes a workflow is held (its green run proves nothing)")
ok(rctx(files=[(p, "modified", 10) for p in TR])[0] == "hold", "decide: a modified file is held")
ok(rctx(files_error="run.py is not a regular file (mode 120000)")[0] == "hold", "decide: a file the pinned read refused is held")
T2 = {k.replace("alice-1", "bob-1"): v for k, v in TR.items()}
ok(rctx(texts=T2)[0] == "hold", "decide: a folder named after someone else is held")
ok(rctx(main_dirs={D})[0] == "hold", "decide: a folder already on main is held (never closed)")
ok(rctx(texts=dict(TR, **{f"{D}/README.md": "short"}))[0] == "hold", "decide: main's format check is applied again")
ok(rctx(artifact=None)[0] == "wait", "decide: no artifact, no merge")
ok(rctx(artifact=dict(ART_R, pr=11))[0] == "wait", "decide: an artifact of another pull request")
ok(rctx(artifact=dict(ART_R, output="3\n"))[0] == "hold", "decide: the output is compared with the claim again")
KR = pm.code_key("print(2)\n")
ok(rctx(main_keys={KR: f"evidence/physics/{PID}/carol-1"})[0] == "hold", "decide: a copy of a merged program is held, not closed")
ok(rctx(texts=dict(TR, **{f"{D}/run.py": "# mine\nx_ = 1\nprint(2)  \npass\n"}), main_keys={KR: "x"})[0] == "hold",
   "decide: a near-copy of a merged program is held")
ok(rctx(accepted_keys={KR: 9})[0] == "hold", "decide: a copy of a program merged in this pass is held")
ok(rctx(passing=[("2026-12-01T00:00:00Z", 12, KR), ("2026-12-02T00:00:00Z", 10, KR)])[0] == "wait",
   "decide: a LATER-numbered pull request whose check passed earlier goes first (no squatting by number)")
ok(rctx(passing=[("2026-12-03T00:00:00Z", 8, KR), ("2026-12-02T00:00:00Z", 10, KR)])[0] == "merge",
   "decide: an earlier-numbered pull request that passed later does not block")
ok(rctx(passing=[("2026-12-01T00:00:00Z", 8, pm.code_key("print(3)\n")), ("2026-12-02T00:00:00Z", 10, KR)])[0] == "merge",
   "decide: an earlier pull request with another program does not block")
mine = [{"problem": PID, "outcome": "reproduced", "by": ["Alice"], "pr": 3}]
ok(rctx(results=mine)[0] == "hold", "decide: one reproduction per person and problem")
ok(rctx(results=[dict(mine[0], by=["bob"])])[0] == "merge", "decide: someone else's reproduction does not block")

# --- results.json through physics_record --------------------------------------------------------------------------
with tempfile.TemporaryDirectory() as d:
    json.dump(REPRO, open(os.path.join(d, PID + ".json"), "w"))
    a, _, r = rctx()
    new, err = pm.apply_record({"results": []}, r, d)
    e = new["results"][0] if new else {}
    ok(err is None and e["outcome"] == "reproduced" and e["key"] == r["key"] and "signed_off" not in e,
       "record: machine-checked result with its program key, never signed off")
    _, err = pm.apply_record(new, r, d)
    ok(err and "already recorded" in err, "record: once per pull request")
    _, err = pm.apply_record({"results": []}, dict(r, key="not-a-hash"), d)
    ok(err and "key" in err, "record: the key is a sha256 digest")
    json.dump(CERT, open(os.path.join(d, PID + ".json"), "w"))
    c = dict(r, outcome="certified")
    _, err = pm.apply_record({"results": []}, dict(c, interval=["1/3", "1/3"]), d)
    ok(err and "lo < hi" in err, "record: a point interval is refused")
    _, err = pm.apply_record({"results": []}, dict(c, interval=["0.9", "0.1"]), d)
    ok(err and "interval" in err, "record: a reversed interval is refused")


# A pinned folder lookup must get the same complete REST listing on either route.
folder = f"evidence/physics/{PID}/alice-1"
entry = {"path": "run.py", "mode": "100644", "type": "blob", "sha": SHA, "size": 20}
listing = {"sha": SHA2, "truncated": False, "tree": [entry]}
commit = {"oid": SHA, "file": {"oid": SHA2, "type": "tree", "mode": 0o40000}}
direct = {"data": {"repository": {"object": commit}}}
walk = [{"tree": {"sha": SHA2}}] + [
    dict(listing, tree=[{"type": "tree", "mode": "040000", "path": part, "sha": SHA2}]) for part in folder.split("/")
] + [listing]


def replies(*items):
    return unittest.mock.patch.object(pm.subprocess, "run", side_effect=[
        subprocess.CompletedProcess([], 0, stdout=json.dumps(item).encode()) for item in items])


with replies(direct, listing) as requests:
    client = pm.GitHub("o/r", "write", "read")
    got = client.tree_at(SHA, folder)
    first, last = requests.call_args_list
    ok(got == {"run.py": entry} and client.left == 398 and first.args[0][2] == "graphql"
       and json.loads(first.kwargs["input"])["variables"] == {"owner": "o", "repo": "r", "head": SHA, "folder": folder}
       and last.args[0][2] == f"repos/o/r/git/trees/{SHA2}" and all(c.kwargs["env"]["GH_TOKEN"] == "read" for c in (first, last)),
       "tree: two budgeted reads at the pinned head, including the complete REST listing")

for bad in (dict(direct, errors=[{"message": "partial"}]), {"data": None},
            {"data": {"repository": {"object": dict(commit, file=None)}}},
            {"data": {"repository": {"object": dict(commit, file=dict(commit["file"], mode=0o120000))}}},
            {"data": {"repository": {"object": dict(commit, oid=SHA2)}}}):
    with replies(bad, *walk, *walk):
        client = pm.GitHub("o/r", "t")
        ok(client.tree_at(SHA, folder) == client.tree_at(SHA, folder) == got and client.left == 387,
           "tree: ambiguous lookup falls back once, then uses REST for the pass")

for bad in (dict(listing, truncated=True), dict(listing, sha=SHA), dict(listing, tree=[]),
            dict(listing, tree=[dict(entry, size=None)]), dict(listing, tree=[entry, entry])):
    with replies(direct, bad):
        try:
            pm.GitHub("o/r", "t").tree_at(SHA, folder)
            ok(False, "tree: incomplete listing must defer")
        except RuntimeError:
            ok(True, "tree: incomplete listing defers instead of reporting missing files")

with replies({"data": None}) as requests:
    client = pm.GitHub("o/r", "t", max_calls=1)
    try:
        client.tree_at(SHA, folder)
        ok(False, "tree: fallback must respect the budget")
    except pm.Budget:
        ok(client.left == 0 and requests.call_count == 1, "tree: no unbudgeted fallback request")

# --- one pass with a fake GitHub -----------------------------------------------------------------------------------

def zip_of(obj):
    b = io.BytesIO()
    with zipfile.ZipFile(b, "w") as z:
        z.writestr("result.json", json.dumps(obj))
    return b.getvalue()


class FakeGH:
    repo = "example/repo"

    def __init__(self, prs, runs, contribs, results, merged_pending=(), comments=None, messages=None):
        self.prs, self.runs, self.c = prs, runs, contribs
        self.data, self.sha, self.writes, self.reads = results, "r0", [], []
        self.pending, self.comm, self.msgs = list(merged_pending), comments or {}, messages or {}
        self.active, self.left = True, 10 ** 6

    def results(self):
        return json.loads(json.dumps(self.data)), self.sha

    def put_results(self, data, sha, message):
        assert sha == self.sha
        self.data, self.sha = data, self.sha + "x"
        self.writes.append(("PUT", "results", message, None))

    def write(self, method, path, data=None, token=None):
        self.writes.append((method, path, data, token))

    def open_prs(self):
        return self.prs

    def runs_by_head(self):
        return self.runs

    def runs_for_head(self, head):
        self.reads.append(("runs", head))
        return list(getattr(self, "old_runs", {}).get(head, []))

    def workflow_active(self):
        return self.active

    def by_head(self, head):
        return next(c for c in self.c.values() if c["head"] == head)

    def changed_files(self, head):
        self.reads.append(("compare", head))
        return self.by_head(head)["changed"]

    def tree_at(self, head, folder):
        self.reads.append(("tree", head))
        return self.by_head(head)["tree"]

    def blob(self, sha):
        self.reads.append(("blob", sha))
        for c in self.c.values():
            if sha in c["blobs"]:
                return c["blobs"][sha]
        raise AssertionError(sha)

    def artifact(self, run_id):
        return json.loads(zipfile.ZipFile(io.BytesIO(zip_of(self.c[run_id]["art"]))).read("result.json"))

    def merged_pending(self):
        return self.pending

    def comments(self, n):
        return self.comm.get(n, [])

    def merge_message(self, n):
        return self.msgs.get(n, "")

    def head_reachable(self, head_repo, head_ref):
        self.reads.append(("head", head_repo))
        return bool(head_repo) and head_repo != "gone/fork"


def pr(n, author, head, labels=(), draft=False):
    return {"number": n, "title": f"Physics result: {PID}", "state": "open", "draft": draft, "base": "main", "head": head,
            "author": author, "labels": list(labels), "created": "2026-12-01T00:00:00Z", "head_repo": f"{author}/fork", "head_ref": "main"}


def contribution(n, author, head, runpy, claim, out, conclusion="success", when="2026-12-01T00:00:00Z", folder=None):
    d = folder or f"evidence/physics/{PID}/{author}-1"
    texts = {"run.py": runpy, "claim.json": claim, "README.md": README}
    blobs, changed, tree = {}, [], {}
    for i, (nm, t) in enumerate(texts.items()):
        sha = (f"{n:04d}{i}" * 10)[:40]
        blobs[sha] = t
        changed.append({"filename": f"{d}/{nm}", "status": "added", "sha": sha})
        tree[nm] = {"path": nm, "mode": "100644", "type": "blob", "sha": sha, "size": len(t.encode())}
    run = {"id": n, "head_sha": head, "path": pm.WORKFLOW, "event": "pull_request", "display_title": f"physics-check #{n}",
           "status": "completed", "conclusion": conclusion, "updated_at": when}
    art = {"pr": n, "head_sha": head, "problem": PID, "author": author, "dir": d, "output": out}
    return {"n": n, "author": author, "head": head, "blobs": blobs, "changed": changed, "tree": tree, "run": run, "art": art}


def fake(cs, results=None, prs=None, runs=None, **kw):
    return FakeGH(prs or [pr(c["n"], c["author"], c["head"]) for c in cs],
                  runs if runs is not None else {c["head"]: [c["run"]] for c in cs},
                  {c["n"]: c for c in cs}, results or {"results": []}, **kw)


def h(n):
    return f"{n:x}" * 40 if n < 16 else (str(n) * 40)[:40]


def merges(g):
    return [int(w[1].split("/")[-2]) for w in g.writes if w[0] == "PUT" and w[1].endswith("/merge")]


def closed(g):
    return [w for w in g.writes if w[0] == "PATCH" and w[2] == {"state": "closed"}]


WF_ROOT = os.path.join(HERE, "..")
REPRO_OUT = "2\n"
CLAIM_R = '{"result": 2, "tolerance": "1e-9"}'

with tempfile.TemporaryDirectory() as root:
    json.dump(REPRO, open(os.path.join(root, PID + ".json"), "w"))
    os.makedirs(os.path.join(root, ".github", "workflows"))
    open(os.path.join(root, pm.WORKFLOW), "w").write(open(os.path.join(WF_ROOT, pm.WORKFLOW), encoding="utf-8").read())
    pm.physics_check.DIR = root
    rload = lambda pid: REPRO if pid == PID else None  # noqa: E731
    cload = lambda pid: CERT if pid == PID else None  # noqa: E731

    # 21 alice valid; 22 bob near-copy of 21 (passed later); 23 carol skipped (old gate); 24 dave other program;
    # 25 erin no run at all
    c21 = contribution(21, "alice", h(21), "print(2)\n", CLAIM_R, REPRO_OUT, when="2026-12-01T01:00:00Z")
    c22 = contribution(22, "bob", h(22), "# mine\nprint(2)\n", CLAIM_R, REPRO_OUT, when="2026-12-01T02:00:00Z")
    c23 = contribution(23, "carol", h(23), "print(2)\n", CLAIM_R, REPRO_OUT, conclusion="skipped")
    c24 = contribution(24, "dave", h(24), "print(1 + 1)\n", CLAIM_R, REPRO_OUT, when="2026-12-01T03:00:00Z")
    c25 = contribution(25, "erin", h(25), "print(2)\n", CLAIM_R, REPRO_OUT)
    cs = [c21, c22, c23, c24, c25]
    runs = {c["head"]: [c["run"]] for c in cs if c is not c25}

    # (2) dry: no write of any kind, even with a re-trigger token and skipped / missing runs
    g = fake(cs, runs=runs)
    out = []
    status = pm.run_pass(g, "dry", 10, root, out, retrigger_token="app-token", problems=rload, checks_var="1")
    ok(status == 0 and g.writes == [], "dry: no write at all (no comment, label, merge, close or reopen)")
    ok(any(l.startswith("#21 ") and ": merge:" in l for l in out) and any(l.startswith("#22 ") and ": hold:" in l for l in out),
       "dry: the report says what apply would do (#21 merged, the near-copy #22 held)")

    # apply
    g = fake(cs, runs=runs)
    out = []
    status = pm.run_pass(g, "apply", 10, root, out, retrigger_token="app-token", problems=rload, checks_var="1")
    ok(status == 0 and merges(g) == [21, 24], "apply: #21 and #24 (another program) are merged, in filing order")
    ok(all(w[2]["sha"] == h(int(w[1].split("/")[-2])) and w[2]["merge_method"] == "squash" and pm.MARK in w[2]["commit_message"]
           for w in g.writes if w[0] == "PUT" and w[1].endswith("/merge")), "apply: merges are pinned to the checked head and carry the record")
    ok([w for w in closed(g) if w[3] is None] == [], "apply: nothing is ever closed by the write token")
    re_ = [w for w in g.writes if w[0] == "PATCH" and w[3] == "app-token"]
    ok([w[2]["state"] for w in re_] == ["closed", "open"] and all(w[1].endswith("/23") for w in re_),
       "apply: only the skipped #23 is re-triggered with the App token (#25 has no run: left alone)")
    ok(any(w[0] == "POST" and w[1].endswith("/23/labels") and w[2] == {"labels": [pm.RETRIGGERED]} for w in g.writes),
       "apply: a re-triggered pull request is labelled, so it is re-triggered once")
    order = [(w[0], w[1].split("/")[-1]) for w in g.writes if "/21" in w[1]]
    ok(order[:3] == [("POST", "labels"), ("PUT", "merge"), ("POST", "comments")], "apply: label, merge, THEN the accepted comment")
    rs = g.data["results"]
    ok([r["pr"] for r in rs] == [21, 24] and rs[0]["by"] == ["alice"] and rs[0]["key"] == pm.code_key("print(2)\n")
       and all("signed_off" not in r for r in rs), "apply: results.json has both, credited, with their program keys")
    ok(sum(1 for w in g.writes if w[0] == "PUT" and w[1] == "results") == 1, "apply: one results.json commit for the pass")
    ok(any(w[0] == "DELETE" and w[1].endswith("/21/labels/" + pm.PENDING) for w in g.writes), "apply: the pending label goes once recorded")
    ok(any(w[0] == "POST" and w[1].endswith("/22/labels") and w[2] == {"labels": [pm.HOLD]} for w in g.writes), "apply: the near-copy #22 is held")
    g2 = fake(cs, runs=runs)
    pm.run_pass(g2, "apply", 1, root, [], problems=rload, checks_var="1")
    ok(merges(g2) == [21], "apply: at most N merges a run")

    # the default policy: in a real pass nothing is merged either
    pm.AUTOMATIC = ()
    g = fake(cs, runs=runs)
    out = []
    pm.run_pass(g, "apply", 10, root, out, problems=rload, checks_var="1")
    ok(merges(g) == [] and g.data["results"] == [] and any(l.startswith("#21 ") and ": hold:" in l for l in out),
       "policy: an apply pass merges and records nothing (reproductions held for a reviewer)")
    pm.AUTOMATIC = ("reproducible",)

    # (2) re-trigger guards
    g = fake(cs, runs=runs, prs=[dict(pr(23, "carol", h(23)), head_repo="gone/fork")])
    out = []
    pm.run_pass(g, "apply", 10, root, out, retrigger_token="app-token", problems=rload, checks_var="1")
    ok(g.writes == [] and any("could not be reopened" in l for l in out), "re-trigger: never closed when its head repository or branch is gone")
    g = fake(cs, runs=runs, prs=[dict(pr(23, "carol", h(23)), head_repo=None)])
    pm.run_pass(g, "apply", 10, root, [], retrigger_token="app-token", problems=rload, checks_var="1")
    ok(g.writes == [], "re-trigger: never closed when the head repository is unknown (deleted fork)")
    g = fake(cs, runs=runs, prs=[pr(23, "carol", h(23), labels=[pm.RETRIGGERED])])
    pm.run_pass(g, "apply", 10, root, [], retrigger_token="app-token", problems=rload, checks_var="1")
    ok(g.writes == [], "re-trigger: once per pull request (label)")
    g = fake(cs, runs=runs, prs=[pr(23, "carol", h(23))])
    pm.run_pass(g, "apply", 10, root, [], retrigger_token="app-token", problems=rload, checks_var="off")
    ok(g.writes == [], "re-trigger: not while PHYSICS_CHECKS=off")
    g = fake(cs, runs=runs, prs=[pr(23, "carol", h(23))])
    g.active = False
    pm.run_pass(g, "apply", 10, root, [], retrigger_token="app-token", problems=rload, checks_var="1")
    ok(g.writes == [], "re-trigger: not while physics-check is disabled")
    c26 = contribution(26, "fred", h(26), "print(2)\n", CLAIM_R, REPRO_OUT, conclusion="skipped")
    c26["changed"] = [{"filename": "README.md", "status": "modified", "sha": "0" * 40}]
    g = fake([c26])
    pm.run_pass(g, "apply", 10, root, [], retrigger_token="app-token", problems=rload, checks_var="1")
    ok(g.writes == [], "re-trigger: not for a pull request with no evidence/physics file")

    class ReopenFails(FakeGH):
        def write(self, method, path, data=None, token=None):
            self.writes.append((method, path, data, token))
            if data == {"state": "open"} and path.endswith("/23"):
                raise RuntimeError("HTTP 422 cannot reopen")

    g = ReopenFails([pr(23, "carol", h(23)), pr(21, "alice", h(21))], runs, {23: c23, 21: c21}, {"results": []})
    out = []
    status = pm.run_pass(g, "apply", 10, root, out, retrigger_token="app-token", problems=rload, checks_var="1")
    ok(status == 1 and any("COULD NOT BE REOPENED" in l for l in out), "re-trigger: a failed reopen is retried and reported loudly")
    ok(sum(1 for w in g.writes if w[2] == {"state": "open"}) == 4 and merges(g) == [21], "re-trigger: retried, and the pass goes on")

    # (2b) the re-trigger priority list (.github/physics-priority): re-trigger order only, never the filing order
    ok(pm.parse_priority("# reviewer sign-offs\n107\n\n104  # note\n107\nabc\n#105\n0\n103\n") == [107, 104, 103]
       and pm.parse_priority("") == [] and pm.parse_priority(None) == [], "priority: one number per line, comments and junk ignored, first kept")
    ok(pm.retrigger_order([101, 102, 103, 105, 107], [107, 999, 103]) == [107, 103, 101, 102, 105]
       and pm.retrigger_order([3, 1, 2], []) == [3, 1, 2], "priority: listed first in the list's order, then the rest in filing order")
    sk = [contribution(n, f"user{n}", h(n), "print(2)\n", CLAIM_R, REPRO_OUT, conclusion="skipped") for n in range(101, 109)]
    sk_prs = [pr(c["n"], c["author"], c["head"], labels=[pm.RETRIGGERED] if c["n"] == 104 else ()) for c in sk]
    PRIO = [107, 104, 105, 103]

    def reopened(g):
        return [int(w[1].split("/")[-1]) for w in g.writes if w[0] == "PATCH" and w[2] == {"state": "open"}]

    g = fake(sk, prs=sk_prs)
    out = []
    status = pm.run_pass(g, "apply", 10, root, out, retrigger_token="app-token", retrigger_max=5, problems=rload,
                         checks_var="1", priority=PRIO)
    ok(status == 0 and [int(w[1].split("/")[-1]) for w in closed(g)] == [107, 105, 103, 101, 102] and reopened(g) == [107, 105, 103, 101, 102],
       "priority: budget 5 goes to the listed pull requests first (in list order), the leftover to the others in filing order")
    ok(all(w[3] == "app-token" for w in g.writes if w[0] == "PATCH"), "priority: re-triggers use the App token only")
    ok([int(w[1].split("/")[-2]) for w in g.writes if w[0] == "POST" and w[2] == {"labels": [pm.RETRIGGERED]}] == [107, 105, 103, 101, 102],
       "priority: each re-triggered pull request is labelled (once each); the labelled #104 is skipped without using the budget")
    g = fake(sk, prs=sk_prs)
    pm.run_pass(g, "apply", 10, root, [], retrigger_token="app-token", retrigger_max=2, problems=rload, checks_var="1", priority=PRIO)
    ok(reopened(g) == [107, 105], "priority: a small budget is spent on the list only")
    g = fake(sk, prs=sk_prs)
    pm.run_pass(g, "apply", 10, root, [], retrigger_token="app-token", retrigger_max=5, problems=rload, checks_var="1")
    ok(reopened(g) == [101, 102, 103, 105, 106], "priority: without a list, filing order")
    g = fake(sk, prs=sk_prs)
    out = []
    pm.run_pass(g, "apply", 10, root, out, retrigger_token="app-token", retrigger_max=0, problems=rload, checks_var="1", priority=PRIO)
    ok(g.writes == [] and not any("re-triggered" in l for l in out), "priority: budget 0 = no re-trigger at all")
    g = fake(sk, prs=sk_prs)
    pm.run_pass(g, "dry", 10, root, [], retrigger_token="app-token", retrigger_max=5, problems=rload, checks_var="1", priority=PRIO)
    ok(g.writes == [], "priority: dry still makes no write")

    class CloseFails(FakeGH):
        def write(self, method, path, data=None, token=None):
            if data == {"state": "closed"} and path.endswith("/105"):
                raise RuntimeError("HTTP 429 secondary rate limit")
            self.writes.append((method, path, data, token))

    g = CloseFails(sk_prs, {c["head"]: [c["run"]] for c in sk}, {c["n"]: c for c in sk}, {"results": []})
    out = []
    status = pm.run_pass(g, "apply", 10, root, out, retrigger_token="app-token", retrigger_max=5, problems=rload, checks_var="1", priority=PRIO)
    ok(status == 0 and reopened(g) == [107] and any("no more re-triggers this pass" in l for l in out),
       "priority: a refused close (rate limit) stops the re-triggers of the pass, nothing left closed")

    # filing order of decisions (who filed first) is the same with or without the list, even when it names a later copy
    mix = [c21, c22, c23, c24] + sk[:3]
    mix_runs = {c["head"]: [c["run"]] for c in mix}
    outs, gs = [], []
    for prio_ in ([], [22, 24, 103, 23]):
        g = fake(mix, runs=mix_runs)
        o = []
        pm.run_pass(g, "apply", 10, root, o, retrigger_token="app-token", retrigger_max=5, problems=rload, checks_var="1", priority=prio_)
        outs.append([l for l in o if re.match(r"^#\d+ \S+: (merge|hold|wait|retrigger):", l)])
        gs.append(g)
    ok(outs[0] == outs[1] and [int(l[1:].split()[0]) for l in outs[1]] == [21, 22, 23, 24, 101, 102, 103],
       "priority: decisions are made in filing order, the same with or without the list")
    ok(merges(gs[0]) == merges(gs[1]) == [21, 24] and [r["pr"] for r in gs[1].data["results"]] == [21, 24]
       and any(w[1].endswith("/22/labels") and w[2] == {"labels": [pm.HOLD]} for w in gs[1].writes),
       "priority: the list credits nobody: #21 (filed first) is merged and recorded, the listed later copy #22 is held")
    ok(reopened(gs[0]) == [23, 101, 102, 103] and reopened(gs[1]) == [103, 23, 101, 102],
       "priority: only the re-trigger order changes")

    # (3) certified: a computed point "enclosure" and a valid one are held; a correct later result is not blocked
    json.dump(CERT, open(os.path.join(root, PID + ".json"), "w"))
    bogus = "import json\nfrom fractions import Fraction as F\nv = F(1, 3)\nprint(json.dumps({'interval': [str(v), str(v)]}))\n"
    c31 = contribution(31, "mallory", h(31), bogus, '{"interval": ["1/3", "1/3"]}', '{"interval": ["1/3", "1/3"]}\n')
    c32 = contribution(32, "alice", h(32), RUNPY, '{"interval": ["0.3", "0.55"]}', OUT)
    g = fake([c31, c32])
    out = []
    pm.run_pass(g, "apply", 10, root, out, problems=cload, checks_var="1")
    ok(merges(g) == [] and closed(g) == [] and g.data["results"] == [], "certified: nothing merged, closed or recorded automatically")
    ok(any(l.startswith("#31 ") and "lo < hi" in l for l in out) and any(l.startswith("#32 ") and ": hold:" in l for l in out),
       "certified: the fake point bound and the valid bound are both held for a person")

    # (3b) budget: many passing certified contributions. A pass used to spend its whole call budget reading them and
    # then write nothing (every hold became "wait: budget"), pass after pass. Reads now leave WRITE_RESERVE for the
    # writes, and an already-held pull request is not read again, so each pass holds some and the next goes further.
    class Budgeted(FakeGH):
        def __init__(self, *a, left=400, **kw):
            super().__init__(*a, **kw)
            self.left = left

        def _spend(self, k=1):
            if self.left <= 0:
                raise pm.Budget()
            self.left -= k

        def changed_files(self, head):
            self._spend(2)  # compare + head commit
            return super().changed_files(head)

        def tree_at(self, head, folder):
            self._spend(5)  # the trees of evidence/physics/<id>/<author>-<n>
            return super().tree_at(head, folder)

        def blob(self, sha):
            self._spend()
            return super().blob(sha)

        def artifact(self, run_id):
            self._spend(2)
            return super().artifact(run_id)

        def write(self, method, path, data=None, token=None):
            self._spend()
            super().write(method, path, data, token)

    many = [contribution(100 + i, f"user{i}", h(100 + i), RUNPY.replace("1, 6", f"1, {7 + i}"), '{"interval": ["0.3", "0.55"]}', OUT,
                         folder=f"evidence/physics/{PID}/user{i}-1") for i in range(60)]
    prs = [pr(c["n"], c["author"], c["head"]) for c in many]
    held_before = set()
    for rnd in range(6):
        g = Budgeted([dict(q, labels=q["labels"] + ([pm.HOLD] if q["number"] in held_before else []),
                           hold={"head": q["head"], "key": "", "t": "", "problem": PID} if q["number"] in held_before else None) for q in prs],
                     {c["head"]: [c["run"]] for c in many}, {c["n"]: c for c in many}, {"results": []}, left=400)
        pm.run_pass(g, "apply", 10, root, [], problems=cload, checks_var="1", per_problem=10 ** 6)
        new = {int(w[1].split("/")[-2]) for w in g.writes if w[0] == "POST" and w[1].endswith("/labels") and w[2] == {"labels": [pm.HOLD]}}
        ok(not (new & held_before), f"budget round {rnd}: a held pull request is not held twice")
        ok(not any(r[1] == c["head"] for r in g.reads for c in many if c["n"] in held_before),
           f"budget round {rnd}: held pull requests are not read again")
        held_before |= new
        if len(held_before) == len(many):
            break
        ok(new, f"budget round {rnd}: the pass holds something although its reads alone would use the whole budget")
    ok(len(held_before) == len(many), "budget: every passing contribution is held within a few passes")

    # (3c) hold marker: a held pull request is skipped only at the head its hold comment names; a new push is re-read
    # and re-commented (no second label); a marker written by anyone but the bot is ignored
    c50 = contribution(50, "alice", h(50), RUNPY, '{"interval": ["0.3", "0.55"]}', OUT, when="2026-12-01T01:00:00Z")
    g = fake([c50], prs=[dict(pr(50, "alice", h(50), labels=[pm.HOLD]), hold={"head": h(51), "key": "", "t": "", "problem": PID})])
    out = []
    pm.run_pass(g, "apply", 10, root, out, problems=cload, checks_var="1")
    cm = [w for w in g.writes if w[1].endswith("/50/comments")]
    ok(("compare", h(50)) in g.reads and len(cm) == 1 and pm.parse_hold([{"author": {"login": "github-actions"}, "body": cm[0][2]["body"]}])["head"] == h(50)
       and not any(w[1].endswith("/50/labels") for w in g.writes),
       "hold marker: a held pull request with a new head is re-read and re-commented with the new head, not re-labelled")
    key50 = pm.parse_hold([{"author": {"login": "github-actions"}, "body": cm[0][2]["body"]}])["key"]
    ok(key50 == pm.code_key(RUNPY), "hold marker: the comment keeps the program key")
    c51 = contribution(51, "bob", h(51), RUNPY, '{"interval": ["0.3", "0.55"]}', OUT, when="2026-12-01T02:00:00Z")
    g = fake([c50, c51], prs=[dict(pr(50, "alice", h(50), labels=[pm.HOLD]), hold={"head": h(50), "key": key50, "t": "2026-12-01T01:00:00Z", "problem": PID}),
                              pr(51, "bob", h(51))])
    out = []
    pm.run_pass(g, "apply", 10, root, out, problems=cload, checks_var="1")
    ok(("compare", h(50)) not in g.reads and not any("/50/" in w[1] for w in g.writes), "hold marker: held at this head: not read, nothing written")
    ok(any(l.startswith("#51 ") and ": hold:" in l and "#50, which passed first and is held" in l for l in out)
       and any(w[1].endswith("/51/labels") for w in g.writes),
       "hold marker: a skipped held pull request still counts for copies, and its copy is held (not left waiting)")
    # the held original's run is past runs_by_head's window: still skipped, still counts for copies, no lookup
    g = fake([c50, c51], prs=[dict(pr(50, "alice", h(50), labels=[pm.HOLD]), hold={"head": h(50), "key": key50, "t": "2026-12-01T01:00:00Z", "problem": PID}),
                              pr(51, "bob", h(51))], runs={h(51): [c51["run"]]})
    out = []
    pm.run_pass(g, "apply", 10, root, out, problems=cload, checks_var="1")
    ok(("runs", h(50)) not in g.reads and any(l.startswith("#51 ") and "#50, which passed first and is held" in l for l in out),
       "hold marker: an aged-out run of a held original changes nothing")
    # a new title (another problem) at the same head is not covered by the marker
    g = fake([c50], prs=[dict(pr(50, "alice", h(50), labels=[pm.HOLD]), hold={"head": h(50), "key": key50, "t": "", "problem": "other-problem"})])
    pm.run_pass(g, "apply", 10, root, [], problems=cload, checks_var="1")
    ok(("compare", h(50)) in g.reads, "hold marker: bound to the problem: a retitled pull request is re-read")
    forged = [{"author": {"login": "mallory"}, "body": pm.hold_marker(h(50), "k", "t", PID)}]
    ok(pm.parse_hold(forged) is None and pm.parse_hold([{"user": {"login": pm.BOT}, "body": pm.hold_marker(h(50), "k", "t", PID)}])["head"] == h(50),
       "hold marker: only the bot's comments count")

    # (3d) budget sizing: a small budget still reads one pull request a pass; dry runs keep no write reserve
    g = Budgeted([pr(c["n"], c["author"], c["head"]) for c in many], {c["head"]: [c["run"]] for c in many}, {c["n"]: c for c in many}, {"results": []}, left=60)
    pm.run_pass(g, "apply", 10, root, [], problems=cload, checks_var="1", per_problem=10 ** 6)
    ok(sum(1 for r in g.reads if r[0] == "compare") >= 1, "budget: a 60-call budget still reads a pull request")
    reads_apply = sum(1 for r in g.reads if r[0] == "compare")
    g = Budgeted([pr(c["n"], c["author"], c["head"]) for c in many], {c["head"]: [c["run"]] for c in many}, {c["n"]: c for c in many}, {"results": []}, left=400)
    pm.run_pass(g, "dry", 10, root, [], problems=cload, checks_var="1", per_problem=10 ** 6)
    g2 = Budgeted([pr(c["n"], c["author"], c["head"]) for c in many], {c["head"]: [c["run"]] for c in many}, {c["n"]: c for c in many}, {"results": []}, left=400)
    pm.run_pass(g2, "apply", 10, root, [], problems=cload, checks_var="1", per_problem=10 ** 6)
    ok(sum(1 for r in g.reads if r[0] == "compare") > sum(1 for r in g2.reads if r[0] == "compare") and g.writes == [],
       "budget: dry keeps no write reserve (reads further than apply) and writes nothing")

    # (3e) a run older than runs_by_head's window is looked up by head (one call); none found: wait as before
    g = fake([c50])
    g.runs, g.old_runs = {}, {h(50): [c50["run"]]}
    out = []
    pm.run_pass(g, "apply", 10, root, out, problems=cload, checks_var="1")
    ok(("runs", h(50)) in g.reads and any(l.startswith("#50 ") and ": hold:" in l for l in out),
       "old run: found by its head and decided")
    # a broken artifact (contributor-controlled run) or an API error on it: the pull request waits, no hold, no
    # marker, and the pass goes on
    class BadArt(FakeGH):
        def artifact(self, run_id):
            if run_id == 50:
                raise pm.zlib.error("invalid stored block lengths")
            raise RuntimeError("HTTP 502")
    c52 = contribution(52, "carol", h(52), RUNPY.replace("1, 6", "1, 9"), '{"interval": ["0.3", "0.55"]}', OUT)
    g = BadArt([pr(50, "alice", h(50)), pr(52, "carol", h(52))], {h(50): [c50["run"]], h(52): [c52["run"]]}, {50: c50, 52: c52}, {"results": []})
    out = []
    pm.run_pass(g, "apply", 10, root, out, problems=cload, checks_var="1")
    ok(g.writes == [] and all(any(l.startswith(f"#{n} ") and ": wait:" in l and "artifact" in l for l in out) for n in (50, 52)),
       "artifact: a malformed zip or an API error means wait (no hold, no marker), and the pass goes on")
    # a small budget with dead heads still reads a passing pull request
    g = Budgeted([pr(1000 + i, f"dead{i}", h(1000 + i)) for i in range(30)] + [pr(50, "alice", h(50))], {h(50): [c50["run"]]},
                 {50: c50}, {"results": []}, left=60)
    pm.run_pass(g, "apply", 10, root, [], problems=cload, checks_var="1")
    ok(("compare", h(50)) in g.reads, "dead heads: a small budget keeps room for one passing read")

    # a small budget with no passing pull request known: the old-head lookups still run
    g = Budgeted([pr(50, "alice", h(50))], {}, {50: c50}, {"results": []}, left=42)
    g.old_runs = {h(50): [c50["run"]]}
    pm.run_pass(g, "apply", 10, root, [], problems=cload, checks_var="1")
    ok(("runs", h(50)) in g.reads, "dead heads: with no passing read waiting, a small budget still looks heads up")

    # 250 dead heads (no run anywhere) filed before 30 passing ones: lookups are capped per pass and rotate, and the
    # passing ones are still read and held in the same pass
    dead = [pr(1000 + i, f"dead{i}", h(1000 + i)) for i in range(250)]
    live = many[:30]
    g = Budgeted(dead + [pr(c["n"], c["author"], c["head"]) for c in live], {c["head"]: [c["run"]] for c in live},
                 {c["n"]: c for c in live}, {"results": []}, left=400)
    pm.run_pass(g, "apply", 10, root, [], problems=cload, checks_var="1", per_problem=10 ** 6)
    looked = [r[1] for r in g.reads if r[0] == "runs"]
    ok(len(looked) == pm.LOOKUPS and any(w[1].endswith("/labels") and w[2] == {"labels": [pm.HOLD]} for w in g.writes),
       "dead heads: at most LOOKUPS head lookups a pass, and the passing pull requests are still held")
    real_time = pm.time.time
    pm.time.time = lambda: real_time() + 1800
    g2 = Budgeted(dead, {}, {}, {"results": []}, left=400)
    pm.run_pass(g2, "apply", 10, root, [], problems=cload, checks_var="1")
    pm.time.time = real_time
    ok(set(r[1] for r in g2.reads if r[0] == "runs") != set(looked), "dead heads: the next half hour looks up other heads")
    json.dump(REPRO, open(os.path.join(root, PID + ".json"), "w"))

    # (3f) automatic merge waits while a copy that passed EARLIER was not read this pass (budget)
    c61 = contribution(61, "alice", h(61), "print(2)\n", CLAIM_R, REPRO_OUT, when="2026-12-01T03:00:00Z")
    c62 = contribution(62, "bob", h(62), "print(2)\n", CLAIM_R, REPRO_OUT, when="2026-12-01T01:00:00Z")
    g = Budgeted([pr(61, "alice", h(61)), pr(62, "bob", h(62))], {h(61): [c61["run"]], h(62): [c62["run"]]}, {61: c61, 62: c62}, {"results": []}, left=40)
    out = []
    pm.run_pass(g, "apply", 10, root, out, problems=rload, checks_var="1")
    ok(merges(g) == [] and any(l.startswith("#61 ") and "passed earlier was not read" in l for l in out),
       "copies: no automatic merge while an earlier-passing pull request of the problem is unread")
    g = fake([c61, c62])
    pm.run_pass(g, "apply", 10, root, [], problems=rload, checks_var="1")
    ok(merges(g) == [62], "copies: with both read, the earlier-passing #62 is merged")

    # (4) pinned reads: a symlink, an oversized file, a tree that differs from the compare
    c41 = contribution(41, "alice", h(41), "print(2)\n", CLAIM_R, REPRO_OUT)
    c41["tree"]["run.py"] = dict(c41["tree"]["run.py"], mode="120000")
    c42 = contribution(42, "bob", h(42), "print(2)\n", CLAIM_R, REPRO_OUT)
    c42["tree"]["run.py"] = dict(c42["tree"]["run.py"], size=pm.MAX_FILE + 1)
    c43 = contribution(43, "carol", h(43), "print(2)\n", CLAIM_R, REPRO_OUT)
    c43["tree"]["extra.py"] = {"path": "extra.py", "mode": "100644", "type": "blob", "sha": "e" * 40, "size": 3}
    g = fake([c41, c42, c43])
    out = []
    pm.run_pass(g, "dry", 10, root, out, problems=rload)
    ok(all(any(l.startswith(f"#{n} ") and ": hold:" in l for l in out) for n in (41, 42, 43)), "pinned: symlink, oversized and mismatched files are held")
    ok(not any(r[0] == "blob" for r in g.reads), "pinned: sizes and modes are checked before any download")
    ok(any("mode 120000" in l for l in out) and any("larger than" in l for l in out), "pinned: the reasons are given")

    # A missing entry contradicts the compare at the same head, even if GitHub reports no truncation.
    c44 = contribution(44, "dave", h(44), "print(2)\n", CLAIM_R, REPRO_OUT)
    missing = c44["tree"].pop("claim.json")
    g = fake([c44])
    out = []
    pm.run_pass(g, "apply", 10, root, out, problems=rload)
    ok(not g.writes and not any(r[0] == "blob" for r in g.reads) and any(": wait:" in l for l in out),
       "pinned: a missing added file defers without a download or a persistent hold")
    c44["tree"]["claim.json"] = missing
    files, texts, err = pm.read_pr_files(g, h(44))
    ok(not err and len(files) == len(texts) == 3, "pinned: the same head can be read when the listing recovers")

    # (5) the earliest passing run wins; a failing or draft earlier pull request does not block
    c51 = contribution(51, "squatter", h(51), "print(2)\n", CLAIM_R, REPRO_OUT, when="2026-12-05T00:00:00Z")
    c52 = contribution(52, "alice", h(52), "print(2)  # mine\n", CLAIM_R, REPRO_OUT, when="2026-12-04T00:00:00Z")
    g = fake([c51, c52])
    pm.run_pass(g, "apply", 10, root, [], problems=rload)
    ok(merges(g) == [52], "fairness: the program whose check passed first is merged, not the lower-numbered copy")
    c53 = contribution(53, "squatter", h(53), "print(2)\n", CLAIM_R, REPRO_OUT, conclusion="failure")
    c54 = contribution(54, "alice", h(54), "print(2)\n", CLAIM_R, REPRO_OUT)
    c55 = contribution(55, "zed", h(55), "print(2)\n", CLAIM_R, REPRO_OUT, when="2026-11-01T00:00:00Z")
    g = fake([c53, c54, c55], prs=[pr(53, "squatter", h(53)), pr(54, "alice", h(54)), pr(55, "zed", h(55), draft=True)])
    pm.run_pass(g, "apply", 10, root, [], problems=rload)
    ok(merges(g) == [54], "fairness: a failing or draft pull request with the same program blocks nobody")
    c56 = contribution(56, "alice", h(56), "print(2.0)\n", CLAIM_R, REPRO_OUT, folder=f"evidence/physics/{PID}/alice-2")
    g = fake([c56], results={"results": [{"problem": PID, "verify": "reproducible", "outcome": "reproduced", "by": ["alice"], "pr": 54}]})
    pm.run_pass(g, "apply", 10, root, [], problems=rload)
    ok(merges(g) == [], "fairness: a second reproduction by the same person is held")

    # (6) robustness: an API error on one pull request, a per-problem cap, a timeout in gh
    class Flaky(FakeGH):
        def changed_files(self, head):
            if head == h(61):
                raise RuntimeError("HTTP 404")
            return super().changed_files(head)

    c61 = contribution(61, "alice", h(61), "print(2)\n", CLAIM_R, REPRO_OUT)
    c62 = contribution(62, "bob", h(62), "print(1+1)\n", CLAIM_R, REPRO_OUT)
    g = Flaky([pr(61, "alice", h(61)), pr(62, "bob", h(62))], {h(61): [c61["run"]], h(62): [c62["run"]]}, {61: c61, 62: c62}, {"results": []})
    out = []
    status = pm.run_pass(g, "apply", 10, root, out, problems=rload)
    ok(status == 0 and any(l.startswith("#61 ") and "error" in l for l in out) and any(l.startswith("#62 ") for l in out),
       "robust: one failing pull request does not stop the pass")
    ok(merges(g) == [] and any(l.startswith("#62 ") and "passed earlier was not read" in l for l in out),
       "robust: an unread (failed) earlier pull request of the problem defers the automatic merge (its program is unknown)")
    many = [contribution(70 + i, f"user{i}", h(70 + i), f"print({i})\n", CLAIM_R, REPRO_OUT) for i in range(5)]
    g = fake(many)
    out = []
    pm.run_pass(g, "dry", 10, root, out, problems=rload, per_problem=3)
    ok(sum(1 for r in g.reads if r[0] == "compare") == 3 and sum("examined at a later run" in l for l in out) == 2,
       "robust: at most N pull requests of one problem are read per pass")
    calls = []

    def slow(*a, **k):
        calls.append(1)
        raise subprocess.TimeoutExpired("gh", 90)

    real = pm.subprocess.run
    pm.subprocess.run = slow
    try:
        pm.GitHub("o/r", "t").read("x")
        ok(False, "robust: a gh timeout becomes a RuntimeError after retries")
    except RuntimeError:
        ok(len(calls) == 3, "robust: a gh timeout is retried, then a RuntimeError (caught per pull request)")
    finally:
        pm.subprocess.run = real

    real_gh = pm.GitHub("o/r", "t")
    real_gh.read = lambda path, **kw: {"commit": {"sha": "1" * 40}} if "alice/fork/branches/fix%2Fa" in path else (_ for _ in ()).throw(RuntimeError("HTTP 404"))
    ok(real_gh.head_reachable("alice/fork", "fix/a") and not real_gh.head_reachable("alice/fork", "gone")
       and not real_gh.head_reachable(None, "main") and not real_gh.head_reachable("bad repo", "main"),
       "re-trigger: the head check reads the fork's branch, and anything unreadable counts as gone")

    # (7) merge refused: no accepted comment, label removed; record failure keeps the label; unchanged: no PUT
    class MergeFails(FakeGH):
        def write(self, method, path, data=None, token=None):
            self.writes.append((method, path, data, token))
            if path.endswith("/merge"):
                raise RuntimeError("HTTP 405 required status check")

    g = MergeFails([pr(21, "alice", h(21))], {h(21): [c21["run"]]}, {21: c21}, {"results": []})
    pm.run_pass(g, "apply", 10, root, [], problems=rload)
    ok(not any(w[1].endswith("/comments") for w in g.writes) and any(w[0] == "DELETE" and pm.PENDING in w[1] for w in g.writes)
       and not any(w[1] == "results" for w in g.writes), "merge refused: no 'accepted' comment, label removed, nothing recorded")
    orig = pm.apply_record
    pm.apply_record = lambda d, r, pd=None: (None, "boom")
    g = fake([c21])
    out = []
    status = pm.run_pass(g, "apply", 10, root, out, problems=rload)
    pm.apply_record = orig
    ok(status == 1 and not any(w[0] == "DELETE" and pm.PENDING in w[1] for w in g.writes) and not any(w[1] == "results" for w in g.writes),
       "record failed: reported, the pending label is kept for recovery, no empty commit")
    g = fake([], results={"results": [{"problem": PID, "outcome": "reproduced", "pr": 9}]})
    pm.run_pass(g, "apply", 10, root, [], problems=rload)
    ok(g.writes == [], "nothing new: results.json is not rewritten")
    # recovery: the latest record comment, else the merge commit's message
    old = dict(rec, pr=88, by=["mallory"])
    new_ = dict(rec, pr=88, by=["alice"])
    g = fake([], merged_pending=[88, 89], comments={88: [
        {"user": {"login": pm.BOT}, "body": pm.marker(old)}, {"user": {"login": "mallory"}, "body": pm.marker(dict(rec, pr=88, by=["x"]))},
        {"user": {"login": pm.BOT}, "body": pm.marker(new_)}]}, messages={89: "Physics result\n\n" + pm.marker(dict(rec, pr=89))})
    pm.run_pass(g, "apply", 10, root, [], problems=rload)
    got = {r["pr"]: r["by"] for r in g.data["results"]}
    ok(got == {88: ["alice"], 89: ["alice"]}, "recovery: the latest bot record comment wins; else the merge commit message")

# --- the workflows --------------------------------------------------------------------------------------------------
wf = open(os.path.join(HERE, "..", ".github", "workflows", "physics-check.yml"), encoding="utf-8").read()
job_if = [l for l in wf.splitlines() if l.strip().startswith("if:")]
ok(job_if and "vars.PHYSICS_CHECKS != 'off'" in job_if[0] and "!= '0'" not in wf,
   "physics-check: main's gate (off switches it off; a '0' gate is false on fork runs, where vars are null)")
ok(pm.gate_on(os.path.join(HERE, ".."), "1") and pm.gate_on(os.path.join(HERE, ".."), None) and not pm.gate_on(os.path.join(HERE, ".."), "off"),
   "physics-merge: re-triggers only while the gate is on")
ok("upload-artifact" in wf and "name: physics-result" in wf and "PHYSICS_OUTPUT_LINE" in wf, "physics-check: the run's output line goes to the trusted stage")
ok("secrets." not in wf and "pull_request_target" not in wf.replace("never pull_request_target", ""), "physics-check: still untrusted (no secret, not pull_request_target)")
mw = open(os.path.join(HERE, "..", ".github", "workflows", "physics-merge.yml"), encoding="utf-8").read()
on_block = mw.split("\non:\n", 1)[1].split("\npermissions:", 1)[0]
ok("pull_request" not in on_block and "workflow_run:" in on_block, "physics-merge: never triggered by a pull request event")
# (the files are main's, read by .github/read_tree.sh; what follows runs the workflow's own steps against a local copy of
# such a repository, through a Git that refuses reads as GitHub does)
import base64  # noqa: E402
import shutil  # noqa: E402
import yaml  # noqa: E402
steps = yaml.safe_load(mw)["jobs"]["merge"]["steps"]
ok("actions/checkout@" not in mw and [s.get("name", "")[:12] for s in steps] == ["Main's files", "App token (o", "Merge, recor"], "physics-merge: one read, then the token, then the tool")
ok(not any(k in s for s in steps for k in ("if", "continue-on-error")) and mw.count("physics_merge.py\n") == 1
   and steps[2]["run"].strip() == "python3 -I base/tools/physics_merge.py" and "GH_READ_TOKEN" not in str(steps[0]),
   "physics-merge: the step that writes runs once, never in a retry, and never after a read that failed")
ok("/commits/main\")" in steps[0]["run"] and 'read_tree.sh" sparse "$main"' in steps[0]["run"] and "?ref=$main" in steps[0]["run"], "physics-merge: reads main only, with main's script")


def passes(refuse, drop=(), patience="900"):
    """The workflow's first and last steps, as Actions runs them (the second only after the first succeeded), with a
    stand-in for the tool: (exit status, log, runs of the tool, waits, files read, files of the former checkout)."""
    with tempfile.TemporaryDirectory() as t:
        j = lambda *a: os.path.join(t, *a)  # noqa: E731
        env = dict(os.environ, GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_NOSYSTEM="1", GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t",
                   GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t")
        git = lambda *a: subprocess.run(["git", *a], env=env, check=True, capture_output=True, text=True).stdout.strip()  # noqa: E731
        files = {"README.md": "r", "tools/physics_merge.py": f"open({j('ran')!r}, 'a').write('ran\\n')\n", "tools/sub/x.py": "x",
                 "content/o.json": "o", "content/proposals/p.json": "p", "content/physics/results.json": '{"results": []}',
                 "evidence/n": "n", "evidence/other/n": "n", "evidence/physics/p/a-1/run.py": "print(1)", "lib/l.ts": "l",
                 ".github/physics-merge": "apply 20\n", ".github/workflows/physics-check.yml": "x", ".github/other/x": "x", "proofs/p.lean": "p"}
        for p, text in files.items():
            if p not in drop:
                os.makedirs(os.path.dirname(j("seed", p)), exist_ok=True)
                open(j("seed", p), "w", encoding="utf-8").write(text)
        git("init", "-q", "-b", "main", j("seed"))
        git("-C", j("seed"), "add", "-A")
        git("-C", j("seed"), "commit", "-qm", "main")
        main = git("-C", j("seed"), "rev-parse", "HEAD")
        git("clone", "-q", "--bare", j("seed"), j("srv", "o", "r"))
        for k in ("allowFilter", "allowAnySHA1InWant"):
            git("-C", j("srv", "o", "r"), "config", "uploadpack." + k, "true")
        os.makedirs(j("bin")), os.makedirs(j("work")), os.makedirs(j("temp"))
        script = os.path.join(HERE, "..", ".github", "read_tree.sh")
        for name, body in {
                "git": f"""if [[ " $* " == *" fetch "* ]]; then echo f >> {t}/fetches; if (( $(wc -l < {t}/fetches) <= {refuse} )); then
echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; exit 128; fi; fi; exec {shutil.which('git')} "$@" """,
                "sleep": f"echo $1 >> {t}/waits; exec {shutil.which('sleep')} 0.2",
                "curl": f"""grep -qx 'header = "Authorization: Bearer secret-token"' || exit 9; out=; p=
for a; do [[ $p != -o ]] || out=$a; p=$a; done
case $a in */commits/main) printf %s {main} ;; */contents/.github/read_tree.sh\\?ref={main}) cp '{script}' "$out" ;; *) exit 22 ;; esac"""}.items():
            open(j("bin", name), "w", encoding="utf-8").write("#!/usr/bin/env bash\n" + body + "\n")
            os.chmod(j("bin", name), 0o755)
        env.update(PATH=j("bin") + ":" + env["PATH"], RUNNER_TEMP=j("temp"), GITHUB_SERVER_URL="file://" + j("srv"), GITHUB_REPOSITORY="o/r",
                   GITHUB_API_URL="https://api.invalid", GITHUB_SHA="0" * 40, GH_TOKEN="secret-token", READ_PATIENCE=patience)
        log, code = "", 0
        for s in (steps[0], steps[2]):
            r = subprocess.run(["bash", "-e", "-c", s["run"]], cwd=j("work"), env=env, capture_output=True, text=True)
            log, code = log + r.stdout + r.stderr, r.returncode
            if code:
                break
        read = lambda p: open(p, encoding="utf-8").read().split() if os.path.exists(p) else []  # noqa: E731
        tree = lambda d: sorted(os.path.relpath(os.path.join(r, f), d) for r, ds, fs in os.walk(d) if ".git" not in os.path.relpath(r, d).split(os.sep) for f in fs)  # noqa: E731
        git("clone", "-q", j("srv", "o", "r"), j("cone"))
        git("-C", j("cone"), "sparse-checkout", "set", "--cone", "tools", "content/physics", "evidence/physics", ".github/workflows")
        kept = subprocess.run(["grep", "-rqE", "secret-token|" + base64.b64encode(b"x-access-token:secret-token").decode(), j("work")]).returncode == 0
        return code, log, len(read(j("ran"))), len(read(j("waits"))), tree(j("work", "base")), tree(j("cone")), kept


code, log, ran, waits, got, want, kept = passes(3)
ok(code == 0 and ran == 1 and waits == 3 and got == want and ".github/physics-merge" in got and "evidence/physics/p/a-1/run.py" in got,
   "physics-merge: read refused three times, then the same files as before, and the tool run once")
ok(not kept, "physics-merge: the token is not left in main's files")
code, log, ran, waits, *_ = passes(10 ** 6, patience="100")
ok(code != 0 and ran == 0 and waits >= 1 and "::error::GitHub refused this read" in log and "physics-merge: off" not in log,
   "physics-merge: a read refused to the end is a red run, and nothing was decided, merged or written")
for f in (".github/physics-merge", "content/physics/results.json"):
    code, log, ran, *_ = passes(0, drop=(f,))
    ok(code != 0 and ran == 0 and f"::error::{f} is missing" in log, f"physics-merge: without {f}, a red run, not a switch read as off")
# (the tool itself, main's, while GitHub refuses its API reads: an error, never a report with nothing in it, and no write)
with tempfile.TemporaryDirectory() as t:
    open(os.path.join(t, "gh"), "w").write(f'#!/bin/sh\necho "$*" >> {t}/calls\necho "gh: API rate limit exceeded (HTTP 429)" >&2\nexit 1\n')
    os.chmod(os.path.join(t, "gh"), 0o755)
    open(os.path.join(t, "switch"), "w").write("apply 20\n")
    r = subprocess.run([sys.executable, "-I", os.path.join(HERE, "..", "tools", "physics_merge.py")], capture_output=True, text=True,
                       env=dict(os.environ, PATH=t + ":" + os.environ["PATH"], REPO="o/r", GH_TOKEN="x", SWITCH=os.path.join(t, "switch"), GITHUB_STEP_SUMMARY=""))
    ok(r.returncode != 0 and "HTTP 429" in r.stderr and "physics-merge:" not in r.stdout and " -X " not in " " + open(os.path.join(t, "calls")).read(),
       "physics-merge: the tool's own refused read ends in an error, with no report and no write")
ok("base/tools/physics_merge.py" in mw and "SWITCH: base/.github/physics-merge" in mw and "PHYSICS_CHECKS: ${{ vars.PHYSICS_CHECKS }}" in mw,
   "physics-merge: runs main's tool with main's switch and the variable")
ok(all(re.match(r"^\s*([A-Z_]+|if|group):", l) for l in mw.splitlines() if "${{" in l), "physics-merge: expressions only in env/if, never inside a script")
sw = open(os.path.join(HERE, "..", ".github", "physics-merge"), encoding="utf-8").read()
ok(pm.parse_switch(sw)[0] in ("off", "dry", "apply"), "the switch file parses")
ok("GH_TOKEN: ${{ secrets.GITHUB_TOKEN }}" in mw and "GH_READ_TOKEN: ${{ steps.app.outputs.token }}" in mw
   and "secrets.GITHUB_TOKEN" not in mw.split("GH_READ_TOKEN:", 1)[1].split("\n", 1)[0],
   "physics-merge: re-triggers use the App token (GH_READ_TOKEN), never GITHUB_TOKEN")
rmax = re.findall(r"^\s*PHYSICS_RETRIGGER_MAX: (.*)$", mw, re.M)
ok(rmax == ["${{ (github.event_name == 'schedule' || github.event_name == 'workflow_dispatch') && '5' || '0' }}"],
   "physics-merge: re-triggers (5) only on scheduled and manual runs, 0 on workflow_run (no chaining) and push")
ok("workflow_dispatch:" in on_block and "schedule:" in on_block, "physics-merge: the re-triggering events exist")
pf = os.path.join(HERE, "..", ".github", "physics-priority")
ok(not os.path.exists(pf) or all(re.fullmatch(r"\s*(#.*)?|[0-9]+\s*(#.*)?", l) for l in open(pf, encoding="utf-8").read().splitlines()),
   "the re-trigger priority file holds only numbers and comments")
src = open(os.path.join(HERE, "..", "tools", "physics_merge.py"), encoding="utf-8").read()
ok(not re.search(r"(?<![.\w])(exec|eval|compile)\(|import_module|__import__", src), "physics_merge.py never compiles or runs a contribution")

# --- open_prs reads past the search cap (1,000 results a query) in creation-time windows -----------------------------
def _node(n):
    return {"number": n, "title": f"Physics result: {PID}", "state": "OPEN", "isDraft": False, "baseRefName": "main", "headRefOid": h(1),
            "headRefName": "main", "headRepository": {"nameWithOwner": "a/b"}, "createdAt": f"2026-12-01T{n // 3600:02d}:{n // 60 % 60:02d}:{n % 60:02d}Z",
            "author": {"login": "alice"}, "labels": {"nodes": []}, "comments": {"nodes": []}}


ALL = list(range(1, 1074))
calls = []


def fake_gh(args, token, data=None, binary=False):
    q = next(a[2:] for a in args if a.startswith("q="))
    cur = next((a[2:] for a in args if a.startswith("c=")), None)
    calls.append(q)
    since = q.split("created:>=")[1] if "created:>=" in q else None
    pool = [n for n in ALL if since is None or _node(n)["createdAt"] >= since][:pm.SEARCH_CAP]
    i = int(cur or 0)
    page = pool[i:i + 100]
    return {"data": {"search": {"issueCount": len(pool), "pageInfo": {"hasNextPage": i + 100 < len(pool), "endCursor": str(i + 100)},
                                "nodes": [_node(n) for n in page]}}}


gw = pm.GitHub("o/r", "t")
gw._gh = fake_gh
got = gw.open_prs()
ok([p["number"] for p in got] == ALL and "sort:created-asc" in calls[0] and any("created:>=" in c for c in calls),
   "open_prs: all 1,073 open pull requests, past the 1,000-result search cap")

print(f"\n{'FAILED' if FAIL else 'all passed'} ({FAIL} failures)")
sys.exit(1 if FAIL else 0)
