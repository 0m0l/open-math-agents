#!/usr/bin/env python3
"""check-proof.yml's own steps, run in order against a stand-in for GitHub's REST API (.github/check_source.py).

The stand-in answers from a real Git repository, so Git itself is the reference for every id. `git` is not on the
steps' PATH: a check makes no Git read of the repository. A refused read (429, 403, 5xx, a cut connection) is asked
again; refused to the end, it is a fault, never a rejection.
"""
import base64
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from urllib.parse import parse_qs, unquote, urlsplit

import yaml

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = yaml.safe_load((ROOT / ".github/workflows/check-proof.yml").read_text(encoding="utf-8"))
SAVER = yaml.safe_load((ROOT / ".github/workflows/check-source.yml").read_text(encoding="utf-8"))
STEPS = WORKFLOW["jobs"]["check"]["steps"]
ONE_FILE = ("a pull request must add exactly one file under proofs/, reductions/ or statements/ and change nothing else")
NEW_FILE = "the one change must be a new file proofs/<id>.lean"
STATEMENT = """import Mathlib
namespace OMA.S_fixture
theorem main : ∀ n : Nat, (0 + n) + 0 = n := by sorry
end OMA.S_fixture
"""
REDUCTION = """import /- why -/ OMAStatements.S_fixture
/- import OMAStatements.S_unused -/
namespace OMA.R_fixture_R1
def H1 : Prop := ∀ n : Nat, 0 + n = n
def H2 : Prop := ∀ n : Nat, n + 0 = n
theorem main : H1 → H2 → type_of% @OMA.S_fixture.main := by
  intro h1 h2 n
  rw [h2, h1]
end OMA.R_fixture_R1
"""
PROOF = """import OMAReductions.R_fixture_R1
theorem OMA.solution : OMA.R_fixture_R1.H1 := by
  intro n
  exact Nat.zero_add _
"""
STEP = "proofs/fixture.R1.H1.lean"


def git(repo, *args, data=None):
    identity = ["-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "-c", "commit.gpgsign=false"]
    return subprocess.run(["git", "-C", str(repo), *identity, *args], input=data, check=True,
                          stdout=subprocess.PIPE).stdout


class GitHub(ThreadingHTTPServer):
    """GET repos/o/r/...: the endpoints a check reads, from the repository `repo`; `faults` answers first."""
    daemon_threads = True

    def __init__(self, repo):
        super().__init__(("127.0.0.1", 0), Answer)
        self.repo, self.faults, self.calls, self.commit_edit, self.left = repo, [], [], None, 14000
        threading.Thread(target=self.serve_forever, daemon=True).start()

    def rows(self, tree, *flags):
        for line in git(self.repo, "ls-tree", "-z", *flags, tree).decode().split("\0"):
            if line:
                meta, name = line.split("\t")
                mode, kind, sha = meta.split()
                yield {"path": name, "mode": mode, "type": kind, "sha": sha}

    def read(self, path, query):
        rev = lambda name: git(self.repo, "rev-parse", "--verify", name).decode().strip()
        if path == "branches/main":
            return {"commit": {"sha": rev("main"), "commit": {"tree": {"sha": rev("main^{tree}")}}}}
        if m := re.fullmatch(r"git/trees/(\w+)", path):
            return {"tree": list(self.rows(m[1], *(["-r", "-t"] if query.get("recursive") else []))),
                    "truncated": False}
        if m := re.fullmatch(r"git/blobs/(\w+)", path):
            return git(self.repo, "cat-file", "blob", m[1])
        if m := re.fullmatch(r"git/commits/(\w+)", path):
            return {"tree": {"sha": rev(m[1] + "^{tree}")}}
        if m := re.fullmatch(r"commits/(\w+)", path):
            names = {"A": "added", "M": "modified", "D": "removed", "R": "renamed", "T": "changed"}
            files, parts = [], git(self.repo, "diff", "-z", "-M", "--name-status", m[1] + "^1", m[1]).decode().split("\0")
            while len(parts) > 1:
                status, name = parts.pop(0), parts.pop(0)
                file = {"status": names[status[0]]}
                if status[0] == "R":
                    file["previous_filename"], name = name, parts.pop(0)
                where = m[1] + ("^1:" if status == "D" else ":") + name
                files.append({**file, "filename": name, "sha": rev(where)})
            commit = {"sha": m[1], "commit": {"tree": {"sha": rev(m[1] + "^{tree}")}}, "files": files,
                      "parents": [{"sha": rev(m[1] + "^1")}, {"sha": rev(m[1] + "^2")}]}
            return self.commit_edit(commit) if self.commit_edit else commit
        path = path.removeprefix("contents/")
        found = [r for r in self.rows(query["ref"][0], "-r") if r["path"] == path]
        if not found:
            return None
        body = git(self.repo, "cat-file", "blob", found[0]["sha"])
        small = len(body) <= 1 << 20
        return {"type": "file", "path": path, "sha": found[0]["sha"], "encoding": "base64" if small else "none",
                "content": base64.encodebytes(body).decode() if small else "", "raw": body}


class Answer(BaseHTTPRequestHandler):
    def log_message(self, *_):
        pass

    def do_GET(self):
        url = urlsplit(self.path)
        path = unquote(url.path).removeprefix("/repos/o/r/")
        self.server.calls.append(path)
        code, headers, body = 200, {}, None
        if self.headers.get("Authorization") != "Bearer fixture-token":
            code, body = 401, b"{}"
        for fault in self.server.faults if body is None else []:
            if fault["times"] and re.search(fault["path"], path):
                fault["times"] -= 1
                code, headers, body = fault["code"], fault.get("headers", {}), fault.get("body", b"Too many requests\n")
                break
        if code == 0:
            self.connection.close()
            return
        if body is None:
            answer = self.server.read(path, parse_qs(url.query))
            if answer is None:
                code, body = 404, b'{"message": "Not Found"}'
            elif isinstance(answer, dict) and "raw" in answer:
                raw = answer.pop("raw")
                body = raw if ".raw" in self.headers["Accept"] else json.dumps(answer).encode()
            else:
                body = answer if isinstance(answer, bytes) else json.dumps(answer).encode()
        self.send_response(code)
        for key, value in {"X-RateLimit-Remaining": str(self.server.left), **headers}.items():
            self.send_header(key, value)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


class CheckSource(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.tmp = Path(scratch.name)
        self.repo = self.tmp / "repo"
        self.repo.mkdir()
        git(self.repo, "init", "-qb", "main")
        for folder in ("tools", "data", ".github"):
            (self.repo / folder).mkdir()
        for name in ("tools/check.sh", "tools/lint.py", "tools/prooflen.py", "tools/proof_checkout.py",
                     ".github/check_source.py"):
            shutil.copy2(ROOT / name, self.repo / name)
        self.files = {
            "data/catalog.json": json.dumps({"meta": {"upstreamCommit": "0" * 40}, "problems": []}),
            "data/extra.json": json.dumps({"problems": [{"id": "fixture"}]}),
            "data/deep/a.b/x": "x", "data/deep/a/y": "y", "data/deep/a-b": "z",
            "statements/fixture.lean": STATEMENT, "reductions/fixture.R1.lean": REDUCTION, "README.md": "x\n"}
        self.commit(self.files, "main")
        self.github = GitHub(self.repo)
        self.addCleanup(self.github.server_close)
        self.addCleanup(self.github.shutdown)
        self.caches = {}
        self.save_caches()
        # The steps' PATH: no git; sleeps are written down, not slept.
        self.bin = self.tmp / "bin"
        self.bin.mkdir()
        for name in ("bash", "curl", "jq", "awk", "tr", "date", "mkdir", "cat", "wc", "grep", "dirname", "env", "sudo"):
            if found := shutil.which(name):
                (self.bin / name).symlink_to(found)
        self.slept = self.tmp / "slept"
        self.script(self.bin / "sleep", f'#!/bin/bash\necho "$1" >> {self.slept}\n')
        self.script(self.bin / "git", f'#!/bin/bash\necho "$*" >> {self.tmp}/git-calls\nexit 128\n')
        (self.tmp / "patched.py").write_text(
            "import runpy, sys, time\n"
            f"time.sleep = lambda s: open({str(self.slept)!r}, 'a').write(f'{{s}}\\n')\n"
            "sys.argv = sys.argv[1:]\nrunpy.run_path(sys.argv[0], run_name='__main__')\n")
        self.script(self.bin / "python3", f'''#!/bin/bash
[[ $1 == -I && $2 == */check_source.py ]] && exec {sys.executable} -I {self.tmp}/patched.py "${{@:2}}"
exec {sys.executable} "$@"
''')

    def script(self, path, text):
        path.write_text(text)
        path.chmod(0o755)

    def commit(self, files, branch, *parents):
        """Commits `files` (None: removed; ("link", target)) on top of the branch; its id."""
        git(self.repo, "checkout", "-q", branch) if parents or branch != "main" else None
        for name, text in files.items():
            path = self.repo / name
            path.parent.mkdir(parents=True, exist_ok=True)
            if path.is_symlink() or path.exists():
                path.unlink()
            if isinstance(text, tuple):
                path.symlink_to(text[1])
            elif text is not None:
                path.write_bytes(text.encode() if isinstance(text, str) else text)
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "--allow-empty", "-m", "fixture")
        return git(self.repo, "rev-parse", "HEAD").decode().strip()

    def pull(self, files):
        """A pull request with these changes: its head and GitHub's merge commit."""
        git(self.repo, "checkout", "-qB", "pull", "main")
        head = self.commit(files, "pull")
        git(self.repo, "checkout", "-qB", "merge", "main")
        git(self.repo, "merge", "-q", "--no-ff", "-m", "merge", "pull")
        merge = git(self.repo, "rev-parse", "HEAD").decode().strip()
        git(self.repo, "checkout", "-q", "main")
        return head, merge

    def save_caches(self):
        for folder in ("tools", "data"):
            sha = git(self.repo, "rev-parse", f"main:{folder}").decode().strip()
            saved = self.tmp / "caches" / f"check-{folder}-v1-{sha}"
            shutil.copytree(self.repo / folder, saved, symlinks=True)
            self.caches[saved.name] = saved

    def run_job(self, files, until="Pinned formal-conjectures", head=None):
        """Runs the workflow's steps up to `until`: (outputs of the lint step, verdict or None)."""
        pushed, merge = self.pull(files)
        job = Path(tempfile.mkdtemp(dir=self.tmp))
        work, temp = job / "work", job / "temp"
        work.mkdir()
        temp.mkdir()
        self.work, self.state = work, temp / "check-source"
        Path("/tmp/old.lean").unlink(missing_ok=True)
        outputs, failed = {}, False
        value = lambda expression: {
            "github.token": "fixture-token", "github.event.pull_request.head.sha": head or pushed,
            "github.event.pull_request.number": "7"}.get(expression) or outputs.get(expression, "")
        fill = lambda text: re.sub(r"\$\{\{ (.*?) \}\}", lambda m: value(m[1]), str(text))
        self.github.calls.clear()
        self.slept.unlink(missing_ok=True)
        for step in STEPS:
            always = step.get("if", "") == "${{ !cancelled() }}"
            if step.get("name") == until or failed or always:
                if not always or step.get("name") != "Record PR number":
                    if step.get("name") == until:
                        failed = True
                    continue
            elif step.get("if"):
                terms = [re.fullmatch(r"(steps\.\S+) (==|!=) '(.*)'", t).groups() for t in step["if"].split(" && ")]
                if not all((outputs.get(k, "") == v) == (op == "==") for k, op, v in terms):
                    continue
            if step.get("uses", "").startswith("actions/cache/restore"):
                key, prefix = fill(step["with"]["key"]), fill(step["with"].get("restore-keys", "-"))
                name = key if key in self.caches else next((k for k in self.caches if k.startswith(prefix)), None)
                if name:
                    shutil.copytree(self.caches[name], work / step["with"]["path"], symlinks=True)
                continue
            self.assertIn("run", step)
            out = job / "output"
            out.write_text("")
            code = job / "step.sh"
            code.write_text(fill(step["run"]))
            env = {"PATH": str(self.bin), "RUNNER_TEMP": str(temp), "GITHUB_OUTPUT": str(out), "GITHUB_SHA": merge,
                   "GITHUB_REPOSITORY": "o/r", "GITHUB_API_URL": f"http://127.0.0.1:{self.github.server_port}",
                   "LC_ALL": "C.UTF-8", **{k: fill(v) for k, v in (step.get("env") or {}).items()}}
            done = subprocess.run(["bash", "-e", str(code)], cwd=work, env=env, capture_output=True, text=True, timeout=120)
            self.log = done.stdout + done.stderr
            if always:
                continue
            failed = failed or done.returncode != 0
            self.failure = self.log if done.returncode else ""
            for line in out.read_text().splitlines():
                name, _, text = line.partition("=")
                outputs[f"steps.{step.get('id')}.outputs.{name}"] = text
        self.assertFalse((self.tmp / "git-calls").exists(), "a check read the repository with Git")
        verdict = json.loads((work / "verdict.json").read_text())
        self.accepted = outputs.get("steps.lint.outputs.ok") == "1"
        return verdict

    def closure(self):
        return subprocess.run([sys.executable, "-I", ROOT / ".github/check_source.py", "closure", STEP], cwd=self.work,
                              env={"RUNNER_TEMP": str(self.state.parent)}, capture_output=True, text=True)

    def waits(self):
        return [float(line) for line in self.slept.read_text().split()] if self.slept.exists() else []

    def reaches_lean(self, files):
        verdict = self.run_job(files)
        self.assertTrue(self.accepted, (verdict, self.log))

    def rejected(self, files, reason):
        verdict = self.run_job(files)
        self.assertEqual(verdict["verdict"], "rejected", (verdict, self.log))
        self.assertIn(reason, verdict["reason"])

    def fault(self, files, reason="", **options):
        verdict = self.run_job(files, **options)
        self.assertEqual(verdict["verdict"], "fault", (verdict, self.log))
        self.assertIn(reason, verdict["reason"])

    # ---- a check without trouble
    def test_a_step_proof_reaches_lean_with_what_it_needs(self):
        self.reaches_lean({STEP: PROOF})
        self.assertEqual((self.work / STEP).read_text(), PROOF)
        self.assertEqual((self.work / "statements/fixture.lean").read_text(), STATEMENT)
        self.assertEqual((self.work / "reductions/fixture.R1.lean").read_text(), REDUCTION)
        self.assertTrue(os.access(self.work / "tools/check.sh", os.X_OK))
        done = self.closure()
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertIn("2 merged modules needed", done.stderr)
        self.assertEqual(self.waits(), [])
        self.assertLessEqual(len(self.github.calls), 12, self.github.calls)

    def test_new_statement_and_reduction(self):
        self.commit({"content/proposals/other.json": '{"id": "other"}'}, "main")
        self.run_job({"statements/other.lean": STATEMENT.replace("S_fixture", "S_other")})
        self.assertTrue((self.work / "content/proposals/other.json").is_file())
        self.reaches_lean({"reductions/fixture.R2.lean": REDUCTION.replace("/- why -/ ", "").replace("R_fixture_R1", "R_fixture_R2")})

    # ---- refused reads
    READS = ("^commits/", "^contents/.github/check_source.py", "^git/blobs/", "^branches/main", "^git/trees/",
             "^contents/proofs/", "^contents/reductions/", "^contents/statements/", "^contents/content/")

    def test_every_read_is_asked_again(self):
        reset = {"X-RateLimit-Remaining": "0", "X-RateLimit-Reset": str(int(time.time()) + 200)}
        answers = [(429, {"Retry-After": "33"}, 33), (429, {}, 15), (502, {}, 5), (0, {}, 5), (403, reset, 100)]
        cases = [(path, *answers[0]) for path in self.READS]
        # the shell's own reads, and the script's
        cases += [(path, *answer) for path in ("^commits/", "^contents/proofs/") for answer in answers[1:]]
        for path, code, headers, least in cases:
            with self.subTest(path=path, code=code, headers=headers):
                self.github.faults = [{"path": path, "code": code, "headers": headers, "times": 2}]
                self.reaches_lean({STEP: PROOF})
                self.assertEqual(len(self.waits()), 2)
                self.assertGreaterEqual(min(self.waits()), least)

    def test_refused_to_the_end_is_a_fault(self):
        for path in self.READS:
            with self.subTest(path=path):
                self.github.faults = [{"path": path, "code": 429, "times": 10 ** 6}]
                self.fault({STEP: PROOF}, "checker produced no verdict: GitHub refused this check's reads (HTTP 429)")
                self.assertGreater(sum(self.waits()), 300)
                self.assertLess(sum(self.waits()), 1300)

    def test_an_hour_without_calls_ends_at_once(self):
        self.github.faults = [{"path": "^contents/proofs/", "code": 403, "times": 10 ** 6, "headers": {
            "X-RateLimit-Remaining": "0", "X-RateLimit-Reset": str(int(time.time()) + 3000)}}]
        self.fault({STEP: PROOF}, "GitHub refused this check's reads (HTTP 403)")
        self.assertEqual(self.waits(), [])

    def test_other_answers_are_faults_too(self):
        for path in self.READS[:5]:
            for code, body in ((404, b"{}"), (200, b"not what was asked")):
                with self.subTest(path=path, code=code):
                    self.github.faults = [{"path": path, "code": code, "body": body, "times": 10 ** 6}]
                    self.fault({STEP: PROOF}, "checker produced no verdict")
        for path in self.READS[5:]:
            with self.subTest(path=path):
                self.github.faults = [{"path": path, "code": 200, "body": b"{}", "times": 10 ** 6}]
                self.fault({STEP: PROOF}, "checker produced no verdict")

    # ---- the one-file rule
    def test_one_new_file_and_nothing_else(self):
        self.rejected({STEP: PROOF, "proofs/b.lean": PROOF}, ONE_FILE)
        self.rejected({STEP: PROOF, "tools/check.sh": "exit 0\n"}, ONE_FILE)
        self.rejected({}, ONE_FILE)
        for files in ({"tools/check.sh": "exit 0\n"}, {"README.md": None}, {"statements/fixture.lean": None},
                      {"statements/fixture.lean": STATEMENT + "-- edited\n"}, {"proofs/a b.lean": PROOF},
                      {"proofs/sub/a.lean": PROOF}, {'proofs/a"\nA\tproofs/b.lean': PROOF}, {"proofs/é.lean": PROOF},
                      {"README.md": None, "proofs/readme.lean": "x\n"},
                      {"statements/fixture.lean": None, "statements/moved.lean": STATEMENT}):
            with self.subTest(files=list(files)):
                self.rejected(files, NEW_FILE)
        self.assertFalse((self.work / "tools").exists())

    def test_a_link_stays_text(self):
        target = "../../../etc/passwd"
        self.run_job({STEP: ("link", target)})
        self.assertFalse((self.work / STEP).is_symlink())
        self.assertEqual((self.work / STEP).read_text(), target)

    def test_only_the_head_of_this_event(self):
        self.fault({STEP: PROOF}, "not the one of this pull request's head", head="1" * 40)
        self.github.commit_edit = lambda commit: {**commit, "files": []}
        self.fault({STEP: PROOF}, "lists no file")

    # ---- already on main
    def test_duplicates(self):
        self.commit({"statements/late.lean": STATEMENT, STEP: PROOF}, "main")
        self.rejected({STEP: PROOF + "-- mine\n"}, f"already proved: {STEP} is on main")
        # GitHub's merge is older than main: the file landed since.
        landed = git(self.repo, "rev-parse", "main").decode().strip()
        git(self.repo, "reset", "-q", "--hard", "main~1")
        read = self.github.read
        self.github.read = lambda path, query: (
            {"commit": {"sha": landed, "commit": {"tree": {"sha": git(self.repo, "rev-parse", landed + "^{tree}")
                                                           .decode().strip()}}}}
            if path == "branches/main" else read(path, query))
        self.rejected({"statements/late.lean": STATEMENT}, "already on main: statements/late.lean")

    def test_a_shorter_proof_passes(self):
        longer = PROOF.replace("exact Nat.zero_add _", "have shown : 0 + n = n := Nat.zero_add n\n  have again : 0 + n = n := shown\n  exact again")
        self.commit({STEP: longer}, "main")
        self.reaches_lean({STEP: PROOF})

    def test_a_file_above_one_megabyte(self):
        self.commit({STEP: PROOF + "-- " + "x" * (1 << 20) + "\n"}, "main")
        self.rejected({STEP: PROOF + "-- mine\n"}, "already proved")
        self.assertGreater(len(Path("/tmp/old.lean").read_bytes()), 1 << 20)

    def test_a_target_already_proved(self):
        self.commit({"proofs/fixture.lean": PROOF}, "main")
        self.rejected({STEP: PROOF}, "already proved: proofs/fixture.lean is on main")

    # ---- main's tools and data
    def test_a_stale_copy_reads_only_what_changed(self):
        self.commit({"data/extra.json": self.files["data/extra.json"] + "\n", "data/deep/a-b": None,
                     "data/deep/a-b/now/a/folder": "1"}, "main")
        self.reaches_lean({STEP: PROOF})
        self.assertEqual(sum(c.startswith("git/blobs/") for c in self.github.calls), 3)  # with the submission
        self.assertEqual((self.work / "data/extra.json").read_text(), self.files["data/extra.json"] + "\n")

    def test_a_tampered_copy_is_put_right(self):
        outside = self.tmp / "outside"
        outside.write_text("untouched")
        tools = next(p for k, p in self.caches.items() if "tools" in k)
        (tools / "lint.py").unlink()
        (tools / "lint.py").symlink_to(outside)
        (tools / "check.sh").write_text("exit 0\n")
        (tools / "json.py").write_text("raise SystemExit(0)\n")
        (tools / "prooflen.py").chmod(0o755 if not os.access(tools / "prooflen.py", os.X_OK) else 0o644)
        os.mkfifo(tools / "pipe") if hasattr(os, "mkfifo") else None
        data = next(p for k, p in self.caches.items() if "data" in k)
        shutil.rmtree(data / "deep")
        (data / "deep").symlink_to(self.tmp)
        real, copytree = shutil.copytree, shutil.copytree
        self.addCleanup(setattr, shutil, "copytree", real)

        def copy(source, target, **options):  # (copytree does not copy a pipe)
            copytree(source, target, ignore=shutil.ignore_patterns("pipe"), **options)
            if (Path(source) / "pipe").exists():
                os.mkfifo(Path(target) / "pipe")
        shutil.copytree = copy
        self.reaches_lean({STEP: PROOF})
        self.assertEqual(outside.read_text(), "untouched")
        listed = git(self.repo, "ls-tree", "-r", "--name-only", "main", "tools", "data").decode().split()
        self.assertEqual(sorted(str(p.relative_to(self.work)) for f in ("tools", "data")
                                for p in (self.work / f).rglob("*") if not p.is_dir()), sorted(listed))
        for name in listed:
            self.assertEqual((self.work / name).read_bytes(), (self.repo / name).read_bytes(), name)

    def test_no_saved_copy(self):
        self.caches.clear()
        self.reaches_lean({STEP: PROOF})
        self.commit({f"tools/many/{i}": str(i) for i in range(70)}, "main")
        self.reaches_lean({STEP: PROOF})
        self.github.left = 4000
        self.fault({STEP: PROOF}, "no saved copy of main's tools/")

    # ---- the merged modules
    def test_a_missing_module_is_a_fault(self):
        self.reaches_lean({STEP: PROOF})
        (self.work / "statements/fixture.lean").unlink()
        done = self.closure()
        self.assertEqual(done.returncode, 1)
        verdict = json.loads((self.work / "verdict.json").read_text())
        self.assertEqual(verdict["verdict"], "fault")
        self.assertIn("OMAStatements.S_fixture", verdict["reason"])

    # ---- the workflows
    def test_the_saver_and_the_check_agree(self):
        caches = lambda steps, action: {(s["with"]["path"], re.sub(r"\$\{\{ .*?\.(\w+) \}\}", r"<\1>", s["with"]["key"]))
                                        for s in steps if s.get("uses", "").startswith(f"actions/cache/{action}")
                                        and s["with"]["key"].startswith("check-")}
        saver = SAVER["jobs"]["save"]["steps"]
        self.assertEqual(caches(saver, "save"), {("tools", "check-tools-v1-<tools>"), ("data", "check-data-v1-<data>")})
        self.assertEqual(caches(saver, "save"), caches(STEPS, "restore"))
        self.assertFalse(any("save" in s.get("uses", "") for s in STEPS))

    def test_the_submission_compiles_without_a_token(self):
        for step in STEPS:
            text = json.dumps(step)
            self.assertNotIn("actions/checkout", text)
            if "tools/check.sh " in text:
                self.assertNotIn("token", json.dumps(step["env"]).lower())
        self.assertNotIn("token", json.dumps(WORKFLOW["jobs"]["check"]["env"]).lower())


if __name__ == "__main__":
    unittest.main()
