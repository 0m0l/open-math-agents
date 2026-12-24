"""The check of computer-science answers: tools/cs_check.py and the step of .github/workflows/cs-check.yml that runs it,
on real Git pull requests built here. No network. Run: python3 -I tests/test_cs_check.py
Every object is a known one (tools/cs/tests/known) or a small change of it; "accepted" is reached by moving our record by
one, since nobody here has a new record."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.realpath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import cs_check as cc  # noqa: E402

KNOWN = os.path.join(ROOT, "tools/cs/tests/known")
TMP = tempfile.mkdtemp(prefix="cs-check-test-")
FAILS, COUNT = [], [0]
README = b"EXAMPLE ONLY. Found by a tabu search over orbits of a cyclic group, written in C; the seed and the source are listed. " * 3


def ok(cond, name, extra=""):
    COUNT[0] += 1
    print(("ok   " if cond else "FAIL ") + name + (f"   [{extra}]" if extra and not cond else ""), flush=True)
    if not cond:
        FAILS.append(name)


def known(name):
    return open(os.path.join(KNOWN, name), "rb").read()


def claim(pid, value, by="alice", **kw):
    return json.dumps({"problem": pid, "value": value, "by": by, **kw}).encode()


# a copy of what the check reads on main, where a record can be moved. Problems no longer listed are added back for the test.
BASE = os.path.join(TMP, "base")
os.makedirs(os.path.join(BASE, "content/cs"))
shutil.copytree(os.path.join(ROOT, "tools/cs"), os.path.join(BASE, "tools/cs"))
shutil.copy(os.path.join(ROOT, "tools/cs_check.py"), os.path.join(BASE, "tools"))
REAL = cc.catalogue()
LIST = {}
for d, f in [(d, f) for d in ("tools/cs/records", "tools/cs/more/records") for f in os.listdir(os.path.join(BASE, d))]:
    pid = f[:-5]
    st = REAL[pid]["statement"] if pid in REAL else "EXAMPLE " + pid
    LIST[pid] = {"id": pid, "check": "file", "statement": st}
    p = os.path.join(BASE, d, f)
    r = cc.load(p)
    if pid not in REAL:
        r["statement_sha256"] = hashlib.sha256(st.encode()).hexdigest()
        json.dump(r, open(p, "w"))
LIST["example-no-checker"] = {"id": "example-no-checker", "check": "file", "statement": "EXAMPLE"}
LIST["example-lean"] = {"id": "example-lean", "check": "lean", "statement": "EXAMPLE"}
json.dump({"problems": list(LIST.values())}, open(os.path.join(BASE, "content/cs/problems.json"), "w"))
json.dump({"results": []}, open(os.path.join(BASE, "content/cs/results.json"), "w"))


def move(pid, **kw):
    p = os.path.join(BASE, "tools/cs/records", pid + ".json")
    p = p if os.path.exists(p) else os.path.join(BASE, "tools/cs/more/records", pid + ".json")
    r = cc.load(p)
    r.update(kw)
    json.dump(r, open(p, "w"))


def judge(pid, answer, value=None, author="alice", folder=None, title=None, recorded=(), **files):
    fs = {"answer.txt": answer, "claim.json": claim(pid, value if value is not None else 1, author), "README.md": README}
    fs.update({k.replace("_", "."): v for k, v in files.items()})
    try:
        return cc.judge(fs, folder or f"evidence/cs/{pid}/{author}-1", author, title, BASE, recorded=list(recorded))
    except cc.Refused as e:
        return {"verdict": "refused", "reason": str(e)}


def refused(name, v, *words):
    ok(v["verdict"] == "refused" and all(w in v["reason"] for w in words), name, str(v)[:300])


# 1. each family: today's record is "no improvement"; against a record moved by one it is accepted; one wrong element is refused
def drop_line(b, i=-1):
    ls = b.decode().splitlines()
    ls.pop(i)
    return ("\n".join(ls) + "\n").encode()


FAMILIES = (
    ("words", "cwcode-18-6-5", "cw18.words", 69, {"cells": [{"n": 18, "d": 6, "beat": 68}]}, lambda b: b.replace(b"\n1", b"\n0", 1).replace(b"0\n", b"1\n", 1), "line"),
    ("graphs, degree and diameter", "degdiam-3-5", "dd_3_5_70.graph", 70, {"record": 69}, lambda b: drop_line(b), "announces"),
    ("graphs, cage", "cage-3-13", "cage_3_13_272.graph", 272, {"record": 273}, lambda b: drop_line(b), "announces"),
    ("networks, sorting", "sortnet-size-17", None, 71, {"record": 72}, lambda b: drop_line(b), "unsorted"),
    ("networks, depth", "sortnet-depth-18", None, 11, {"record": 12}, lambda b: drop_line(b), "unsorted"),
    ("matmul", "matmul-rank-334", "matmul_3x3x4.txt", 29, {"record": 30}, lambda b: drop_line(b), "wrong product"),
)
nets = sorted(n for n in os.listdir(KNOWN) if "17" in n or "18" in n)
for title, pid, name, value, moved, spoil, why in FAMILIES:
    if name is None:
        pat = "N17L71" if "17" in pid else "N18L78"
        name = next(n for n in nets if re.search(pat, n, re.I) or re.search(pat[1:3] + ".*" + pat[4:], n))
    good = known(name)
    refused(f"{title}: today's record is no improvement", judge(pid, good, value), "no improvement", "Not judged by this program")
    move(pid, **moved)
    v = judge(pid, good, value)
    ok(v["verdict"] == "accepted" and v["measured"] == value and v["file_sha256"] == hashlib.sha256(good).hexdigest(), f"{title}: valid and better is accepted", str(v))
    refused(f"{title}: one element wrong", judge(pid, spoil(good), value), why)
    refused(f"{title}: claim.json says another number", judge(pid, good, value + 1), f"measures {value}")

# ... and the five programs of tools/cs/more, on small known objects against a record made for them
golay = ["0" * i + "101011100011" + "0" * (11 - i) for i in range(12)]
golay = ("code 2 24 12\n" + "".join(r + str(r.count("1") % 2) + "\n" for r in golay)).encode()
MORE = (
    ("lincodes", "lincode-q2-37-15", golay, 8, {"n": 24, "k": 12, "record": 7, "target": 8}, lambda b: b.replace(b"1", b"0", 9).replace(b"code 0", b"code 2"), "answer.txt"),
    ("qcodes", "qcode-24-12", b"stabilizer 5 1\nXZZXI\nIXZZX\nXIXZZ\nZXIXZ\n", 3, {"n": 5, "k": 1, "record": 2, "target": 3}, lambda b: b.replace(b"ZXIXZ", b"ZXIXX"), "anticommute"),
    ("sequences", "costas-32", " ".join(str(pow(3, i, 31)) for i in range(1, 31)).encode() + b"\n", 30, {"orders": [30]}, lambda b: b.replace(b"3 9", b"9 3", 1), "same vector"),
    ("boolfn", "covering-array-binary-strength3", "".join(f"{i:05b}\n" for i in range(32)).encode(), 32, {"cells": {"5": 33}}, lambda b: b"".join(l for l in b.splitlines(True) if not l.startswith(b"111")), "answer.txt"),
    ("chains", "g-strips11-longest-plan-7", b"vars 7\naction -1 +1\nstart 0000000\ngoal 1000000\n", 1, {"record": 0}, lambda b: b.replace(b"goal 10", b"goal 11"), "answer.txt"),
)
for title, pid, good, value, moved, spoil, why in MORE:
    ok(judge(pid, good, value)["verdict"] == "refused", f"{title}: not what today's record asks for")
    move(pid, **moved)
    v = judge(pid, good, value)
    ok(v["verdict"] == "accepted" and v["measured"] == value, f"{title}: valid and better is accepted", str(v))
    refused(f"{title}: one element wrong", judge(pid, spoil(good), value), why)
    refused(f"{title}: claim.json says another number", judge(pid, good, value + 1), "measures", str(value))
    one = {"problem": pid, "outcome": "improved", "signed_off": True, "value": value, "pr": 5, "cell": v["cell"], "file_sha256": "0" * 64}
    v = judge(pid, good + b"\n", value, "bob", recorded=[one])
    ok(v["verdict"] == ("held" if title in ("lincodes", "qcodes", "sequences", "boolfn") else "refused"), f"{title}: a second answer, only equal, is never accepted", str(v))
move("lincode-q2-37-15", max_pairs=1)
v = judge("lincode-q2-37-15", golay, 8)
ok(v["verdict"] == "held" and "not certified within the limits" in v["reason"], "beyond the program's limits: held, not refused", str(v))
sd = cc.record_of("singly-even-selfdual-80-40-16")
ok(cc.raised(sd, [dict(one, problem=sd["id"], value=16, cell={})]) is None, "a code recorded: a later one is compared by a person")
on = os.path.join(BASE, "tools/cs/on.json")
was = open(on).read()
for name in ("qcodes", "chains"):
    d = json.loads(was)
    del d["programs"][name]
    json.dump(d, open(on, "w"))
    _, pid, good, value = next(m for m in MORE if m[0] == name)[:4]
    ok(judge(pid, good, value)["verdict"] == "held" and judge("costas-32", MORE[2][2], 30)["verdict"] == "accepted", f"{name} taken out of on.json: held, the others go on")
d = json.loads(was)
d["off"]["costas-32"] = "x"
json.dump(d, open(on, "w"))
ok(judge("costas-32", MORE[2][2], 30)["verdict"] == "held" and cc.record_of("costas-33", BASE), "one problem put in off: held, the others go on")
open(on, "w").write(was)

# 2. a second answer counts only if it strictly improves the recorded one
pid, good = "cwcode-18-6-5", known("cw18.words")
first = {"problem": pid, "outcome": "improved", "signed_off": True, "value": 69, "pr": 5, "cell": {"length": 18, "min_distance": 6}, "file_sha256": "0" * 64}
refused("second answer, only equal to the recorded one", judge(pid, good, 69, "bob", recorded=[first]), "no improvement")
ok(judge(pid, good, 69, "bob", recorded=[dict(first, value=68)])["verdict"] == "accepted", "second answer, strictly better than the recorded one")
ok(judge(pid, good, 69, "bob", recorded=[dict(first, signed_off=False)])["verdict"] == "accepted", "a record nobody signed off counts for nothing")
refused("the very file already recorded", judge(pid, good, 69, "bob", recorded=[dict(first, value=68, file_sha256=hashlib.sha256(good).hexdigest())]), "already recorded")
rec = cc.record_of("quaternary-code-a4-6-3")
r2 = cc.raised(rec, [{"problem": rec["id"], "outcome": "improved", "signed_off": True, "value": 600, "cell": {"length": 7, "min_distance": 4}}])
ok([c["beat"] for c in r2["cells"]] == [164, 600, 600, 352, 76], "several sizes: only those the recorded code covers are raised", str(r2["cells"]))
mrg = cc.load(os.path.join(ROOT, "tools/cs/records/merging-network-open-sizes.json"))
r2 = cc.raised(mrg, [{"problem": mrg["id"], "outcome": "improved", "signed_off": True, "value": 43, "cell": {"merge": [8, 15]}}])
ok(r2["pairs"]["8,15"] == 43 and r2["pairs"]["9,15"] == 47, "merging networks: only the recorded pair is raised")
sh = cc.record_of("shannon-capacity-c9-lower")
r2 = cc.raised(sh, [{"problem": sh["id"], "outcome": "improved", "signed_off": True, "value": 82, "cell": {"dimension": 3}}])
ok(r2["capacity"] == {"base": 82, "root": 3}, "capacity of the 9-cycle: the recorded words give the new bound")
ok(cc.raised(sh, [{"problem": sh["id"], "outcome": "improved", "signed_off": True, "value": 81, "cell": {"dimension": 3}}])["capacity"] == sh["capacity"], "capacity: an equal bound changes nothing")

cov = cc.load(os.path.join(ROOT, "tools/cs/more/records/covering-array-binary-strength3.json"))
ok(cc.raised(cov, [dict(first, problem=cov["id"], value=18, cell={"k": 21})]) is None and cc.raised(cov, []) == cov,
   "a program whose recorded answers cannot be compared: a person does it, never the old record")
for off in ("trifferent-codes-length-10", "merging-network-open-sizes", "single-deletion-code-n12"):
    ok(cc.record_of(off) is None and off not in cc.index()["checkers"], f"{off}: its program judges nothing today")

# 3. no program, or a text that changed: a person reads it
v = judge("example-no-checker", b"17 42 1\n", "makespan 1774")
ok(v["verdict"] == "held", "a problem without a checking program is held", str(v))
refused("... but its format is checked: binary", judge("example-no-checker", b"\x00\xff\x00", 1), "answer.txt", "UTF-8")
refused("... empty", judge("example-no-checker", b" \n", 1), "empty")
refused("... more than 10 MB", judge("example-no-checker", b"1" * 10_000_001, 1), "larger than")
move("degdiam-3-6", statement_sha256="0" * 64)
v = judge("degdiam-3-6", known("dd_3_6_132.graph"), 132)
ok(v["verdict"] == "held" and "text changed" in v["reason"], "the page's text changed since its record was reviewed: held", str(v))

# 4. who, where, what
refused("another person's folder", judge(pid, good, 69, folder="evidence/cs/cwcode-18-6-5/bob-1"), "your own login")
ok(judge(pid, good, 69, "Alice", folder="evidence/cs/cwcode-18-6-5/alice-1")["verdict"] == "accepted", "a login's letter case does not matter")
refused("title of another problem", judge(pid, good, 69, title="degdiam-3-5"), "the title names")
refused("not a listed problem", judge("example-unknown", b"1", 1), "not a problem")
refused("a Lean problem", judge("example-lean", b"1", 1), "Lean proof")
for bad in ("evidence/cs/../cs/x-1", "evidence/cs/cwcode-18-6-5/alice-0", "evidence/cs/cwcode-18-6-5/alice-1/x", "evidence/physics/cwcode-18-6-5/alice-1",
            "evidence/cs/cwcode-18-6-5/alice-1\n", "evidence/cs/cwcode-18-6-5/alice-99999", "/etc/alice-1"):
    refused(f"folder {bad!r}", judge(pid, good, 69, folder=bad), "folder")
for name, c in {"not JSON": b"{", "a list": b"[]", "deep nesting": b"[" * 19000, "an unknown key": claim(pid, 69, verdict="accepted"), "another problem": claim("degdiam-3-5", 69),
                "another author": claim(pid, 69, "bob"), "a key given twice": b'{"problem":"cwcode-18-6-5","by":"alice","value":1,"value":69}',
                "NaN": b'{"problem":"cwcode-18-6-5","by":"alice","value":NaN}', "1e999": b'{"problem":"cwcode-18-6-5","by":"alice","value":1e999}',
                "a huge number": b'{"problem":"cwcode-18-6-5","by":"alice","value":' + b"9" * 9000 + b"}", "a boolean": claim(pid, True),
                "no value": b'{"problem":"cwcode-18-6-5","by":"alice"}', "a hidden character": claim(pid, "6\u202e9"), "too large": b" " * 20_001}.items():
    refused(f"claim.json: {name}", judge(pid, good, 69, claim_json=c), "claim.json")
refused("README.md too short", judge(pid, good, 69, README_md=b"found it"), "too short")
refused("README.md with a script", judge(pid, good, 69, README_md=README + b"<ScRiPt src=x>"), "HTML")
refused("README.md with invisible characters", judge(pid, good, 69, README_md=README + "\u202e".encode()), "invisible")

# 5. hostile answers to a checked problem
for name, a in {"empty": b"", "binary": bytes(range(256)) * 10, "over 1 MiB": b"0" * 18 + b"\n" + b"#\n" * 600_000, "one line of 1 MB": b"0" * 1_000_000,
                "workflow commands": b"::set-output name=x::y\n", "shell words": b"$(touch /tmp/cs-check-pwned)`id`\n"}.items():
    v = judge(pid, a, 69)
    refused(f"answer.txt: {name}", v, "answer.txt")
    line = cc.safe(v["reason"])
    ok("::" not in line and "##[" not in line and "\n" not in line and line.isascii(), f"answer.txt: {name}: the printed line is harmless", line)
ok(not os.path.exists("/tmp/cs-check-pwned"), "nothing of an answer was run")
ok(cc.safe("a\n::error::x ##[add-path]é\x1b[31m") == "a?: :error: :x # #[add-path]??[31m", "printed text: one line, ASCII, no workflow command", cc.safe("a\n::error::x ##[add-path]é\x1b[31m"))

# 6. our own faults are never put on the contributor
move("matmul-rank-344", program="../../evil")
ok(judge("matmul-rank-344", known("matmul_3x4x4.txt"), 38)["verdict"] == "held", "a record's program that on.json does not name is never run")
try:
    cc.run_checker({"id": "x", "program": "../../evil"}, b"", BASE)
    ok(False, "... nor by its name alone: our error")
except cc.Broken:
    ok(True, "... nor by its name alone: our error")

# 7. the workflow's own step, on real pull requests (merge commits), with a real Git diff
wf = open(os.path.join(ROOT, ".github/workflows/cs-check.yml"), encoding="utf-8").read()
step = wf.split("      - name: The check\n")[1].split("        run: |\n")[1]
step = "\n".join(l[10:] for l in step.splitlines())
ok("pull_request_target" not in re.sub(r"#.*", "", wf) and "secrets." not in wf and "write" not in re.sub(r"#.*", "", wf), "the workflow has no secret and writes nothing")
ok(re.findall(r"uses:", wf) == [], "the workflow uses no outside action")
ok("${{" not in step, "nothing of the pull request is pasted into the script")
GIT = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t", GIT_CONFIG_GLOBAL="/dev/null")
OLD = "evidence/cs/degdiam-3-5/carol-1/answer.txt"


def pull(change, title=f"CS result: {pid}", author="alice"):
    """(exit status, printed lines, summary) of the workflow's step for a pull request made by change(dir)."""
    work = tempfile.mkdtemp(dir=TMP)
    pr = os.path.join(work, "pr")
    os.makedirs(os.path.join(pr, os.path.dirname(OLD)))
    git = lambda *a: subprocess.run(["git", "-C", pr, *a], env=GIT, check=True, capture_output=True)  # noqa: E731
    git("init", "-q", "-b", "main")
    open(os.path.join(pr, OLD), "w").write("old\n")
    git("add", "-A"); git("commit", "-qm", "main")
    git("checkout", "-q", "-b", "p")
    change(pr)
    git("add", "-A"); git("commit", "-qm", "p", "--allow-empty")
    git("checkout", "-q", "main"); git("merge", "-q", "--no-ff", "-m", "merge", "p")
    os.symlink(BASE, os.path.join(work, "base"))
    env = dict(GIT, TITLE=title, AUTHOR=author, RUNNER_TEMP=work, GITHUB_STEP_SUMMARY=os.path.join(work, "summary"))
    p = subprocess.run(["bash", "-c", step], cwd=work, env=env, capture_output=True, text=True, timeout=120)
    s = open(os.path.join(work, "summary")).read() if os.path.exists(os.path.join(work, "summary")) else ""
    shutil.rmtree(work)
    return p.returncode, p.stdout.splitlines(), s, p.stderr


def put(d, path, data):
    os.makedirs(os.path.dirname(os.path.join(d, path)), exist_ok=True)
    with open(os.path.join(d, path), "wb") as f:
        f.write(data)


def answer(d, who="alice", n=1, a=good, value=69, by=None):
    f = f"evidence/cs/{pid}/{who}-{n}/"
    put(d, f + "answer.txt", a)
    put(d, f + "claim.json", claim(pid, value, by or who))
    put(d, f + "README.md", README)
    return os.path.join(d, f)


def expect(name, change, code, *words, **kw):
    rc, out, summary, err = pull(change, **kw)
    last = out[-1] if out else ""
    fine = rc == code and all(w in last for w in words) and last.startswith("cs-check ") and out[0].startswith("::stop-commands::") and len(out) == 2 \
        and not last.startswith("::") and last in summary
    ok(fine, "pull request: " + name, f"{rc} {out} {err[-300:]}")


def linked(d):
    f = answer(d)
    os.remove(f + "answer.txt")
    os.symlink("/etc/passwd", f + "answer.txt")


def linked_folder(d):
    answer(d, "x")
    os.makedirs(os.path.join(d, "evidence/cs", pid), exist_ok=True)
    os.symlink("x-1", os.path.join(d, "evidence/cs", pid, "alice-1"))


expect("a better answer", lambda d: answer(d), 0, "accepted: valid; 69 words")
expect("a worse one", lambda d: answer(d, a=drop_line(good), value=68), 1, "refused:", "no improvement")
expect("another person's folder", lambda d: answer(d, "bob"), 1, "refused:", "your own login")
expect("an existing file changed", lambda d: (answer(d), put(d, OLD, b"new\n")), 1, "refused:")
expect("only an existing file changed", lambda d: put(d, OLD, b"new\n"), 1, "refused:", "never changes")
expect("an existing file removed", lambda d: os.remove(os.path.join(d, OLD)), 1, "refused:", "never changes")
expect("the workflow and the tools changed too", lambda d: (answer(d), put(d, ".github/workflows/cs-check.yml", b"x")), 1, "refused:", "exactly three")
expect("a file outside the folder", lambda d: put(d, "tools/cs/words.py", b"x"), 1, "refused:", "only README.md")
expect("a link in place of the answer", linked, 1, "refused:", "only plain files")
expect("a link in place of the folder", linked_folder, 1, "refused:")
expect("an executable file", lambda d: os.chmod(answer(d) + "answer.txt", 0o755), 1, "refused:", "only plain files")
expect("a fourth file", lambda d: put(answer(d), "run.py", b"print(1)"), 1, "refused:", "exactly three")
expect("two files", lambda d: os.remove(answer(d) + "README.md"), 1, "refused:", "missing: README.md")
expect("two folders", lambda d: os.renames(answer(d) + "README.md", os.path.join(d, f"evidence/cs/{pid}/alice-2/README.md")), 1, "refused:", "one single folder")
expect("names with a line break and a workflow command", lambda d: put(d, f"evidence/cs/{pid}/alice-1/a\n::add-mask::x", b"x"), 1, "refused:")
expect("a name of a parent folder's look", lambda d: put(d, f"evidence/cs/{pid}/alice-1/..txt", b"x"), 1, "refused:")
expect("workflow commands in the answer", lambda d: answer(d, a=b"::error::hello\n##[error]x\n"), 1, "refused:", "answer.txt")
expect("20 MB of answer", lambda d: answer(d, a=b"0" * 20_000_000), 1, "refused:", "larger than")
expect("2,000 files", lambda d: [put(d, f"evidence/cs/{pid}/alice-1/{i}", b"x") for i in range(2000)], 1, "refused:", "exactly three")
expect("nothing", lambda d: None, 1, "refused:", "adds no file")
for t in ("CS result: " + pid + " and more", "CS result: ../../etc", "cs result: " + pid, "CS result: $(id)", "CS result: x\n::error::y"):
    expect(f"title {t!r}", lambda d: answer(d), 1, "refused:", "title", title=t)
expect("the title of another problem", lambda d: answer(d), 1, "refused:", "the title names", title="CS result: degdiam-3-5")

# 8. the client's way: a folder on disk
d = tempfile.mkdtemp(dir=TMP)
f = answer(d)
run = lambda *a: subprocess.run([sys.executable, "-I", os.path.join(BASE, "tools/cs_check.py"), "--author", "alice", "--root", d, *a], capture_output=True, text=True)  # noqa: E731
p = run("--folder", f"evidence/cs/{pid}/alice-1/")
ok(p.returncode == 0 and p.stdout.count("\n") == 1 and "accepted" in p.stdout, "client: the same verdict for a folder on disk", p.stdout + p.stderr)
os.remove(f + "answer.txt"); os.mkfifo(f + "answer.txt")
p = run("--folder", f"evidence/cs/{pid}/alice-1")
ok(p.returncode == 1 and "not a regular file" in p.stdout, "client: a pipe is refused, not waited for", p.stdout + p.stderr)
os.remove(f + "answer.txt"); os.symlink("/dev/zero", f + "answer.txt")
p = run("--folder", f"evidence/cs/{pid}/alice-1")
ok(p.returncode == 1 and "symbolic links" in p.stdout, "client: a link is refused", p.stdout + p.stderr)
p = run("--folder", "../../etc/alice-1")
ok(p.returncode == 1 and "refused" in p.stdout, "client: a path out of the checkout is refused", p.stdout + p.stderr)

# 9. what the pages say of the checkers is what the records say
ok(cc.load(os.path.join(ROOT, "content/cs/checkers.json")) == json.loads(json.dumps(cc.index())), "content/cs/checkers.json is current (tools/cs_check.py --index)")
for pid, p in REAL.items():
    r = cc.record_of(pid)
    if r is not None and (p["check"] != "file" or r["statement_sha256"] != hashlib.sha256(p["statement"].encode()).hexdigest()):
        ok(False, f"{pid}: its statement changed since its record was read: read it again, then tools/cs/tests/make_records.py")

shutil.rmtree(TMP, ignore_errors=True)
print(f"{COUNT[0]} checks, {len(FAILS)} failed" + (": " + "; ".join(FAILS) if FAILS else ""))
sys.exit(1 if FAILS else 0)
