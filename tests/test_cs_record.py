"""tools/cs_record.py: a reviewer records an answer only after the whole check was repeated from main, on what GitHub
says the pull request is. GitHub is a stub here; no network. Run: python3 -I tests/test_cs_record.py"""
import argparse
import hashlib
import json
import os
import shutil
import sys
import tempfile

HERE = os.path.dirname(os.path.realpath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import cs_check as cc  # noqa: E402
import cs_record as rec  # noqa: E402

TMP = tempfile.mkdtemp(prefix="cs-record-test-")
FAILS, COUNT = [], [0]


def ok(cond, name, extra=""):
    COUNT[0] += 1
    print(("ok   " if cond else "FAIL ") + name + (f"   [{extra}]" if extra and not cond else ""), flush=True)
    if not cond:
        FAILS.append(name)


PID, FREE = "cwcode-18-6-5", "example-no-checker"
GOOD = open(os.path.join(ROOT, "tools/cs/tests/known/cw18.words"), "rb").read()
README = b"EXAMPLE ONLY. Found by a tabu search over orbits of a cyclic group; the seed and the source are listed in full. " * 3
BASE = os.path.join(TMP, "base")
os.makedirs(os.path.join(BASE, "content/cs"))
shutil.copytree(os.path.join(ROOT, "tools/cs"), os.path.join(BASE, "tools/cs"))
R = os.path.join(BASE, "content/cs/results.json")
p = os.path.join(BASE, "tools/cs/records", PID + ".json")
r = cc.load(p)
r["cells"][0]["beat"] = 60  # (so that 61 words to 69 words are answers here)
r["statement_sha256"] = hashlib.sha256(b"EXAMPLE").hexdigest()
json.dump(r, open(p, "w"))
json.dump({"problems": [{"id": i, "check": "file", "statement": "EXAMPLE"} for i in (PID, FREE)]}, open(os.path.join(BASE, "content/cs/problems.json"), "w"))


def words(n):
    return b"\n".join([l for l in GOOD.splitlines() if l[:1] in b"01"][:n]) + b"\n"


def blob(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


class Stub:
    repo = "example/demo"

    def __init__(self):
        self.prs, self.blobs, self.times, self.trees = {}, {}, {}, {}

    def add(self, n, who, value, at, pid=PID, answer=None, folder=None, state="open", merged=False, title=None, mode="100644", extra=None, status="added"):
        a = answer if answer is not None else words(value)
        fs = {"README.md": README, "answer.txt": a, "claim.json": json.dumps({"problem": pid, "value": value, "by": who}).encode()}
        fs.update(extra or {})
        head = f"{n:040x}"
        folder = folder or f"evidence/cs/{pid}/{who}-1"
        self.blobs.update({blob(b): b for b in fs.values()})
        self.trees[head, folder] = {k: {"mode": mode if k == "answer.txt" else "100644", "type": "blob", "sha": blob(b), "size": len(b)} for k, b in fs.items()}
        self.prs[n] = {"number": n, "state": state, "merged": merged, "title": title or f"CS result: {pid}", "user": {"login": who}, "head": {"sha": head},
                       "base": {"ref": "main"}, "changed_files": len(fs), "_files": [{"filename": f"{folder}/{k}", "status": status, "sha": blob(b)} for k, b in fs.items()]}
        self.times[head] = at
        return self

    def pull(self, n): return self.prs[n]
    def read(self, path): return self.prs[int(path.split("/pulls/")[1].split("/")[0])]["_files"]
    def tree_at(self, head, folder): return self.trees[head, folder]
    def blob_bytes(self, sha): return self.blobs[sha]
    def filed_at(self, head): return self.times[head]
    def others(self, pid, n):
        return [(k, v["user"]["login"], v["head"]["sha"]) for k, v in self.prs.items()
                if k != n and v["title"] == f"CS result: {pid}" and (v["state"] == "open" or v["merged"])]


def reset(results=()):
    json.dump({"_doc": "x", "results": list(results)}, open(R, "w"))


def record(hub, n, **kw):
    """(what happened, printed text, results)"""
    a = dict(pr=n, reviewer="rita", signed_off=True, summary=None, reviewed=False, improves=None, others_read=False)
    a.update(kw)
    said = []
    try:
        rec.run(argparse.Namespace(**a), hub, BASE, said.append)
        how = "done"
    except cc.Refused as e:
        how = "refused: " + str(e)
    except rec.Stop as e:
        how = "stopped: " + str(e)
    return how, "\n".join(said), cc.load(R)["results"]


reset()
hub = Stub().add(10, "alice", 62, "2026-12-24T10:00:00Z")
how, said, rs = record(hub, 10, signed_off=False, reviewer=None)
ok(how == "done" and rs == [] and "nothing written" in said, "without --signed-off: shown, nothing written", how + said)
how, said, rs = record(hub, 10)
e = rs[0] if rs else {}
ok(how == "done" and len(rs) == 1 and e["by"] == ["alice"] and e["value"] == 62 and e["record"] == 60 and e["direction"] == "above" and e["outcome"] == "improved"
   and e["signed_off"] is True and e["reviewer"] == "rita" and e["filed_at"] == "2026-12-24T10:00:00Z" and e["head"] == f"{10:040x}"
   and e["file_sha256"] == hashlib.sha256(words(62)).hexdigest() and e["cell"] == {"length": 18, "min_distance": 6}, "a better answer is recorded, with what was checked", json.dumps(rs) + how)
ok("--match-head-commit " + f"{10:040x}" in said, "the merge command is tied to the checked commit", said)
how, _, rs = record(hub, 10)
ok(how != "done" and len(rs) == 1, "the same pull request twice: once", how)

hub.add(11, "bob", 62, "2026-12-24T11:00:00Z", answer=b"# mine\n" + words(62))
how, _, rs = record(hub, 11)
ok(how.startswith("refused") and "no improvement" in how and len(rs) == 1, "a second answer, equal to the recorded one: refused", how)
hub.add(12, "bob", 62, "2026-12-24T11:00:00Z")
how, _, rs = record(hub, 12)
ok("already recorded from pull request 10" in how and len(rs) == 1, "a copy of the recorded file: refused", how)
hub.add(13, "carol", 65, "2026-12-24T12:00:00Z")
how, _, rs = record(hub, 13, others_read=True)
ok(how == "done" and len(rs) == 2 and rs[1]["value"] == 65 and rs[1]["record"] == 62, "a strictly better later answer: recorded, against the first one", how)

# who was first: GitHub's own time of the check on that commit
reset()
hub = Stub().add(20, "mallory", 62, "2026-12-24T15:00:00Z").add(21, "alice", 62, "2026-12-24T10:00:00Z", answer=b"# a\n" + words(62))
how, said, rs = record(hub, 20)
ok(how.startswith("stopped") and "21" in how and rs == [], "an older pull request number whose files came later is not the first", how)
how, said, rs = record(hub, 21)
ok(how == "done" and rs[0]["pr"] == 21, "the first answer filed is recorded without a question", how + said)
reset()
hub = Stub().add(22, "alice", 62, None).add(23, "bob", 63, "2026-12-24T10:00:00Z")
how, _, rs = record(hub, 22)
ok(how.startswith("stopped") and rs == [], "unknown filing time: the reviewer must look at the others", how)
how, _, rs = record(hub, 22, others_read=True)
ok(how == "done", "... and says so", how)
hub = Stub().add(26, "mallory", 62, "2026-12-24T09:00:00Z", answer=b"junk\n").add(27, "alice", 62, "2026-12-24T12:00:00Z")
reset()
how, said, _ = record(hub, 27)
ok(how == "done" and "does not count" in said, "an earlier pull request that the check refuses holds nobody back", how + said)
hub = Stub().add(24, "alice", 62, "2026-12-24T12:00:00Z").add(25, "bob", 63, "2026-12-24T10:00:00Z", state="closed")
reset()
ok(record(hub, 24)[0] == "done", "a pull request closed without a merge does not hold the others")

# a green check of a pull request that is not only an answer is worth nothing here
reset()
for name, kw, word in (
        ("it changes a fourth file", dict(extra={"run.py": b"x"}), "4 files are changed"),
        ("it changes an existing file", dict(status="modified"), "never changes"),
        ("another person's folder", dict(folder=f"evidence/cs/{PID}/bob-1"), "your own login"),
        ("a folder elsewhere", dict(folder="tools/cs"), "folder must be"),
        ("another title", dict(title="Physics result: x"), "title must be"),
        ("a link", dict(mode="120000"), "only plain files"),
        ("an executable", dict(mode="100755"), "only plain files"),
        ("a wrong claim", dict(answer=words(63)), "the program measures 63"),
        ("a wrong answer", dict(answer=words(62) + b"1" * 18 + b"\n"), "answer.txt")):
    how, _, rs = record(Stub().add(30, "alice", 62, "2026-12-24T10:00:00Z", **kw), 30)
    ok(how.startswith("refused") and word in how and rs == [], f"refused: {name}", how)
hub = Stub().add(31, "alice", 62, "2026-12-24T10:00:00Z")
hub.prs[31]["_files"][1]["sha"] = "0" * 40
ok(record(hub, 31)[0].startswith("stopped"), "the pull request changed while it was read: stopped")
ok(record(Stub().add(32, "alice", 62, "x", state="closed"), 32)[0].startswith("stopped"), "closed without a merge: stopped")
ok(record(Stub().add(33, "alice", 62, "x", state="closed", merged=True), 33)[0] == "done", "already merged: can still be recorded")
reset()
ok("own answer" in record(Stub().add(34, "Rita", 62, "x"), 34)[0], "nobody signs off their own answer")
ok("--reviewer" in record(Stub().add(35, "alice", 62, "x"), 35, reviewer=None)[0], "a sign-off has a name")
ok("HTML" in record(Stub().add(36, "alice", 62, "x"), 36, summary="see <img src=x>")[0], "no HTML in the summary")
ok("measured" in record(Stub().add(37, "alice", 62, "x"), 37, reviewed=True)[0], "--reviewed cannot replace a program's verdict")

# a problem without a checking program: a person reads it
reset()
hub = Stub().add(40, "alice", "makespan 1774", "2026-12-24T10:00:00Z", pid=FREE, answer=b"1 2 3\n")
ok("--reviewed" in record(hub, 40)[0], "held: not recorded without --reviewed")
ok("--summary" in record(hub, 40, reviewed=True)[0], "held: the reviewer writes the summary")
how, _, rs = record(hub, 40, reviewed=True, summary="Schedule of length 1774, read and recomputed by hand")
ok(how == "done" and rs[0]["outcome"] == "reviewed" and rs[0]["value"] == "makespan 1774", "held: recorded once read", how)
hub.add(41, "bob", "makespan 1773", "2026-12-24T11:00:00Z", pid=FREE, answer=b"3 2 1\n")
ok("--improves" in record(hub, 41, reviewed=True, summary="Schedule of length 1773")[0], "held: a second answer must be strictly better")
how, _, rs = record(hub, 41, reviewed=True, summary="Schedule of length 1773", improves="1773 is below the recorded 1774")
ok(how == "done" and len(rs) == 2, "held: ... and the reviewer says why", how)

ok(cc.load(os.path.join(ROOT, "content/cs/results.json"))["results"] == [] or all(x.get("signed_off") for x in cc.load(os.path.join(ROOT, "content/cs/results.json"))["results"]), "the real records are all signed off")
shutil.rmtree(TMP, ignore_errors=True)
print(f"{COUNT[0]} checks, {len(FAILS)} failed" + (": " + "; ".join(FAILS) if FAILS else ""))
sys.exit(1 if FAILS else 0)
