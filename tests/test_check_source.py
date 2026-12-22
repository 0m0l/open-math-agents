#!/usr/bin/env python3
"""check-proof.yml's own steps, run in order against a stand-in for GitHub's REST API (.github/check_source.py).

The stand-in answers from a real Git repository, so Git itself is the reference for every id. `git` is not on the
steps' PATH: a check makes no Git read of the repository. A refused read (429, 403, 5xx, a cut connection) is asked
again; refused to the end, it is a fault, never a rejection.
"""
import base64
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import unittest
import unittest.mock
from urllib.parse import parse_qs, unquote, urlsplit
import zipfile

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
ALWAYS = ("${{ !cancelled() }}",
          "${{ !cancelled() && (steps.lean2.outcome == 'success' || steps.cache.outcome == 'skipped') }}")
# Until check-proof.yml uses the script, its tests have nothing to run.
IN_USE = any("check-source" in step.get("run", "") for step in STEPS)
SAVED = ("test_the_saver", "test_a_folder_above_githubs_limit", "test_the_run_of_an_artifact",
         "test_the_saver_and_the_check_agree")
OURS, FORK = 1, 2  # repository ids


def archive(files):
    """A check-source artifact: a zip of one tar.gz. `files`: {name: bytes, (bytes, mode) or a TarInfo to add as is}."""
    inner, outer = io.BytesIO(), io.BytesIO()
    with tarfile.open(fileobj=inner, mode="w:gz") as tar:
        for name, value in files.items():
            if isinstance(value, tarfile.TarInfo):
                tar.addfile(value)
                continue
            data, mode = value if isinstance(value, tuple) else (value, 0o644)
            member = tarfile.TarInfo(name)
            member.size, member.mode = len(data), mode
            tar.addfile(member, io.BytesIO(data))
    with zipfile.ZipFile(outer, "w") as out:
        out.writestr("check-source.tar.gz", inner.getvalue())
    return outer.getvalue()


def git(repo, *args, data=None):
    identity = ["-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "-c", "commit.gpgsign=false"]
    return subprocess.run(["git", "-C", str(repo), *identity, *args], input=data, check=True,
                          stdout=subprocess.PIPE).stdout


def git_id(where, name):
    return git(where, "rev-parse", name).decode().strip()


class GitHub(ThreadingHTTPServer):
    """GET repos/o/r/...: the endpoints a check reads, from the repository `repo`; `faults` answers first."""
    daemon_threads = True

    def __init__(self, repo):
        super().__init__(("127.0.0.1", 0), Answer)
        self.repo, self.faults, self.calls, self.commit_edit, self.left, self.limit = repo, [], [], None, 14000, 15000
        self.artifacts, self.saved, self.strict = [], [], True  # rows with their run and bytes; (ref, key)
        self.raw, self.tip = True, "main"  # does the raw host answer?; what the branch main is for the API
        threading.Thread(target=self.serve_forever, daemon=True).start()

    def rows(self, tree, *flags):
        for line in git(self.repo, "ls-tree", "-z", *flags, tree).decode().split("\0"):
            if line:
                meta, name = line.split("\t")
                mode, kind, sha = meta.split()
                yield {"path": name, "mode": mode, "type": kind, "sha": sha}

    def offer(self, data, name="check-source", age=0, digest=None, expired=False, event="push", branch="main",
              head=OURS, path=".github/workflows/check-source.yml", conclusion="success"):
        """An artifact `age` hours old, and the run that uploaded it."""
        at = lambda hours: time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() + 3600 * hours))
        number = len(self.artifacts) + 100
        self.artifacts.append({
            "row": {"id": number, "name": name, "created_at": at(-age), "expires_at": at(168 - age), "expired": expired,
                    "digest": digest or "sha256:" + hashlib.sha256(data).hexdigest(), "size_in_bytes": len(data),
                    "workflow_run": {"id": 1000 + number, "head_branch": branch, "repository_id": OURS,
                                     "head_repository_id": head}},
            "run": {"id": 1000 + number, "event": event, "path": path, "head_branch": branch, "conclusion": conclusion,
                    "created_at": at(-age), "repository": {"id": OURS}, "head_repository": {"id": head}},
            "data": data})
        return number

    def changed(self, old, new):
        """The files between two commits as the API lists them: it says nothing of their modes."""
        names = {"A": "added", "M": "modified", "D": "removed", "R": "renamed", "T": "changed"}
        files, parts = [], git(self.repo, "diff", "-z", "-M", "--name-status", old, new).decode().split("\0")
        while len(parts) > 1:
            status, name = parts.pop(0), parts.pop(0)
            file = {"status": names[status[0]]}
            if status[0] == "R":
                file["previous_filename"], name = name, parts.pop(0)
            where = f"{old if status == 'D' else new}:{name}"
            files.append({**file, "filename": name, "sha": git(self.repo, "rev-parse", where).decode().strip()})
        return files

    def read(self, path, query):
        rev = lambda name: git(self.repo, "rev-parse", "--verify", name).decode().strip()
        if path == "actions/workflows/check-source.yml/runs":
            runs = [a["run"] for a in self.artifacts if not self.strict or (
                [a["run"][k] for k in ("event", "head_branch", "conclusion", "path")] ==
                [query["event"][0], query["branch"][0], query["status"][0], ".github/workflows/check-source.yml"])]
            runs.sort(key=lambda run: run["created_at"], reverse=True)
            return {"total_count": len(runs), "workflow_runs": runs[:int(query["per_page"][0])]}
        if path == "actions/artifacts":
            rows = [a["row"] for a in self.artifacts if a["row"]["name"] == query["name"][0]]
            rows.sort(key=lambda row: row["created_at"], reverse=True)
            return {"total_count": len(rows), "artifacts": rows[:int(query["per_page"][0])]}
        if m := re.fullmatch(r"actions/runs/(\d+)", path):
            return next(a["run"] for a in self.artifacts if a["run"]["id"] == int(m[1]))
        if m := re.fullmatch(r"compare/(\w+)\.\.\.(\w+)", path):
            head = rev(self.tip if m[2] == "main" else m[2])
            describe = lambda sha: {"sha": sha, "commit": {"tree": {"sha": rev(sha + "^{tree}")}}, "parents": [
                {"sha": parent} for parent in git(self.repo, "rev-parse", sha + "^@").decode().split()]}
            commits = git(self.repo, "rev-list", "--reverse", f"{m[1]}..{head}").decode().split()
            files = self.changed(m[1], head)[:300]
            return {"status": "ahead" if commits else "identical", "base_commit": describe(m[1]),
                    "commits": [describe(sha) for sha in commits[-250:]], "files": files}
        if m := re.fullmatch(r"actions/runs/(\d+)/artifacts", path):
            return {"artifacts": [a["row"] for a in self.artifacts if a["run"]["id"] == int(m[1])]}
        if m := re.fullmatch(r"blob-storage/(\d+)", path):
            return next(a["data"] for a in self.artifacts if a["row"]["id"] == int(m[1]))
        if path == "actions/caches":
            keys = [key for ref, key in self.saved if ref == query["ref"][0]]
            return {"total_count": len(keys), "actions_caches": [{"key": key} for key in keys[:100]]}
        if path == "branches/main":
            return {"commit": {"sha": rev(self.tip), "commit": {"tree": {"sha": rev(self.tip + "^{tree}")}}}}
        if m := re.fullmatch(r"git/trees/(\w+)", path):
            return {"tree": list(self.rows(m[1], *(["-r", "-t"] if query.get("recursive") else []))),
                    "truncated": False}
        if m := re.fullmatch(r"git/blobs/(\w+)", path):
            return git(self.repo, "cat-file", "blob", m[1])
        if m := re.fullmatch(r"git/commits/(\w+)", path):
            return {"tree": {"sha": rev(m[1] + "^{tree}")}}
        if m := re.fullmatch(r"commits/(\w+)", path):
            files = self.changed(m[1] + "^1", m[1])
            commit = {"sha": m[1], "commit": {"tree": {"sha": rev(m[1] + "^{tree}")}}, "files": files,
                      "parents": [{"sha": rev(m[1] + "^1")}, {"sha": rev(m[1] + "^2")}]}
            return self.commit_edit(commit) if self.commit_edit else commit
        if m := re.fullmatch(r"/raw/o/r/(\w+)/(.*)", path, re.S):
            if not self.raw:
                return None
            path, query = m[2], {"ref": [m[1]]}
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
        # GitHub sends a download on to its storage, which is not to get the token.
        outside = path.startswith(("blob-storage/", "/raw/"))
        if self.headers.get("Authorization") != (None if outside else "Bearer fixture-token"):
            code, body = 401, b"{}"
        elif m := re.fullmatch(r"actions/artifacts/(\d+)/zip", path):
            code, headers, body = 302, {"Location": f"/repos/o/r/blob-storage/{m[1]}"}, b""
        for fault in self.server.faults if code != 401 else []:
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
                body = raw if path.startswith("/raw/") or ".raw" in self.headers["Accept"] else json.dumps(answer).encode()
            else:
                body = answer if isinstance(answer, bytes) else json.dumps(answer).encode()
        self.send_response(code)
        budget = {} if outside else {"X-RateLimit-Remaining": str(self.server.left),
                                                              "X-RateLimit-Limit": str(self.server.limit)}
        for key, value in {**budget, **headers}.items():
            self.send_header(key, value)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


class CheckSource(unittest.TestCase):
    def setUp(self):
        if not IN_USE and self._testMethodName not in SAVED:
            self.skipTest("check-proof.yml does not use check_source.py yet")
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
        self.save_copy()
        # The steps' PATH: no git; sleeps are written down, not slept.
        self.bin = self.tmp / "bin"
        self.bin.mkdir()
        for name in ("bash", "curl", "jq", "awk", "tr", "date", "mkdir", "cat", "wc", "grep", "dirname", "env", "sudo",
                     "tail"):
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

    def copy_of_main(self, **changes):
        """main's tools/ and data/ and its list as check-source.yml packs them, with `changes` (None: left out)."""
        rows = list(self.github.rows("main", "-r"))
        files = {"index.json": json.dumps({
            "commit": git(self.repo, "rev-parse", "main").decode().strip(),
            "files": {row["path"]: [row["mode"], row["sha"]] for row in rows}}).encode()}
        for row in rows:
            if row["path"].startswith(("tools/", "data/")):
                body = git(self.repo, "cat-file", "blob", row["sha"])
                files[row["path"]] = body, 0o755 if row["mode"] == "100755" else 0o644
        return {name: value for name, value in {**files, **changes}.items() if value is not None}

    def save_copy(self, **changes):
        self.github.artifacts.clear()
        self.github.offer(archive(self.copy_of_main(**changes)))

    def blobs(self):
        """Files of tools/ and data/ read one by one."""
        if not self.github.raw:
            return sum(call.startswith("git/blobs/") for call in self.github.calls) - 1  # without the submission
        return sum(bool(re.match(r"/raw/o/r/\w+/(tools|data)/", call)) for call in self.github.calls)

    def api_calls(self):
        """The calls GitHub counts in the hour."""
        return [call for call in self.github.calls if not call.startswith(("/raw/", "blob-storage/"))]

    def assert_main(self):
        """./tools and ./data are main's, and nothing else is there."""
        listed = git(self.repo, "ls-tree", "-r", "--name-only", "main", "tools", "data").decode().split()
        self.assertEqual(sorted(str(p.relative_to(self.work)) for f in ("tools", "data")
                                for p in (self.work / f).rglob("*") if not p.is_dir()), sorted(listed))
        for name in listed:
            self.assertEqual((self.work / name).read_bytes(), (self.repo / name).read_bytes(), name)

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
            always = step.get("if", "") in ALWAYS
            if step.get("name") == until or failed or always:
                if not always or step.get("name") != "Record PR number":
                    if step.get("name") == until:
                        failed = True
                    continue
            elif step.get("if"):
                terms = [re.fullmatch(r"(steps\.\S+) (==|!=) '(.*)'", t).groups() for t in step["if"].split(" && ")]
                if not all((outputs.get(k, "") == v) == (op == "==") for k, op, v in terms):
                    continue
            self.assertIn("run", step, "a check restores nothing before it lints")
            out = job / "output"
            out.write_text("")
            code = job / "step.sh"
            code.write_text(fill(step["run"]))
            env = {"PATH": str(self.bin), "RUNNER_TEMP": str(temp), "GITHUB_OUTPUT": str(out), "GITHUB_SHA": merge,
                   "GITHUB_REPOSITORY": "o/r", "GITHUB_API_URL": f"http://127.0.0.1:{self.github.server_port}",
                   "OMA_RAW_URL": f"http://127.0.0.1:{self.github.server_port}/raw", "LC_ALL": "C.UTF-8",
                   **{k: fill(v) for k, v in (step.get("env") or {}).items()}}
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
        self.assertEqual(self.blobs(), 0)
        commit = self.api_calls()[0]
        self.assertEqual(self.api_calls(), [commit, "actions/artifacts", "actions/artifacts/100/zip",
                                            "compare/" + git(self.repo, "rev-parse", "main").decode().strip() + "...main"])
        self.assert_main()
        # The raw host is not needed: then the script, the submission and what it needs are asked of the API.
        self.github.raw = False
        self.reaches_lean({STEP: PROOF})
        self.assertEqual(len(self.api_calls()), 4 + 4, self.api_calls())

    def test_new_statement_and_reduction(self):
        self.commit({"content/proposals/other.json": '{"id": "other"}'}, "main")
        self.run_job({"statements/other.lean": STATEMENT.replace("S_fixture", "S_other")})
        self.assertTrue((self.work / "content/proposals/other.json").is_file())
        self.reaches_lean({"reductions/fixture.R2.lean": REDUCTION.replace("/- why -/ ", "").replace("R_fixture_R1", "R_fixture_R2")})

    # ---- refused reads
    ORDINARY = ("^commits/", "^contents/.github/check_source.py", "^git/blobs/")
    NO_COPY = ("^branches/main", "^git/trees/")  # without the saved copy
    READS = ORDINARY + NO_COPY

    def for_path(self, path):
        """The raw host silent, so that each file is an API read; no saved copy for the reads it spares."""
        self.github.raw = False
        self.github.faults = []
        self.save_copy()
        if path in self.NO_COPY:
            self.github.artifacts.clear()

    def test_every_read_is_asked_again(self):
        reset = {"X-RateLimit-Remaining": "0", "X-RateLimit-Reset": str(int(time.time()) + 200)}
        answers = [(429, {"Retry-After": "33"}, 33), (429, {}, 15), (502, {}, 5), (0, {}, 5), (403, reset, 100)]
        cases = [(path, *answers[0]) for path in self.READS]
        # the shell's own reads, and the script's
        cases += [(path, *answer) for path in ("^commits/", "^git/blobs/") for answer in answers[1:]]
        for path, code, headers, least in cases:
            if headers is reset:
                reset["X-RateLimit-Reset"] = str(int(time.time()) + 200)
            with self.subTest(path=path, code=code, headers=headers):
                self.for_path(path)
                self.github.faults = [{"path": path, "code": code, "headers": headers, "times": 2}]
                self.reaches_lean({STEP: PROOF})
                self.assertEqual(len(self.waits()), 2)
                self.assertGreaterEqual(min(self.waits()), least)

    def test_refused_to_the_end_is_a_fault(self):
        for path in self.READS:
            with self.subTest(path=path):
                self.for_path(path)
                self.github.faults = [{"path": path, "code": 429, "times": 10 ** 6}]
                self.fault({STEP: PROOF}, "checker produced no verdict: GitHub refused this check's reads (HTTP 429)")
                self.assertGreater(sum(self.waits()), 300)
                self.assertLess(sum(self.waits()), 1300)

    def test_an_hour_without_calls_ends_at_once(self):
        self.for_path("^git/blobs/")
        self.github.faults = [{"path": "^git/blobs/", "code": 403, "times": 10 ** 6, "headers": {
            "X-RateLimit-Remaining": "0", "X-RateLimit-Reset": str(int(time.time()) + 3000)}}]
        self.fault({STEP: PROOF}, "GitHub refused this check's reads (HTTP 403)")
        self.assertEqual(self.waits(), [])

    def test_other_answers_are_faults_too(self):
        for path in self.READS:
            for code, body in ((404, b"{}"), (200, b"not what was asked"), (200, b"{}")):
                with self.subTest(path=path, code=code):
                    self.for_path(path)
                    self.github.faults = [{"path": path, "code": code, "body": body, "times": 10 ** 6}]
                    self.fault({STEP: PROOF}, "checker produced no verdict")

    def test_the_raw_host_is_only_a_shorter_way(self):
        for code, body in ((404, b""), (429, b""), (500, b""), (0, b""), (200, b"other bytes")):
            with self.subTest(code=code):
                self.github.faults = [{"path": "^/raw/", "code": code, "body": body, "times": 10 ** 6}]
                self.reaches_lean({STEP: PROOF})
                self.assertEqual((self.work / STEP).read_text(), PROOF)
                self.assertEqual((self.work / "statements/fixture.lean").read_text(), STATEMENT)
                self.assertEqual(self.waits(), [])

    # ---- the one-file rule
    def test_one_new_file_and_nothing_else(self):
        self.rejected({STEP: PROOF, "proofs/b.lean": PROOF}, ONE_FILE)
        self.rejected({STEP: PROOF, "tools/check.sh": "exit 0\n"}, ONE_FILE)
        self.rejected({}, ONE_FILE)
        for files in ({"tools/check.sh": "exit 0\n"}, {"README.md": None}, {"statements/fixture.lean": None},
                      {"statements/fixture.lean": STATEMENT + "-- edited\n"}, {"proofs/a b.lean": PROOF},
                      {"proofs/a.lean ": PROOF}, {" proofs/a.lean": PROOF}, {"proofs/ a.lean": PROOF},
                      {"proofs/sub/a.lean": PROOF}, {'proofs/a"\nA\tproofs/b.lean': PROOF}, {"proofs/é.lean": PROOF},
                      {"README.md": None, "proofs/readme.lean": "x\n"},
                      {"statements/fixture.lean": None, "statements/moved.lean": STATEMENT}):
            with self.subTest(files=list(files)):
                self.rejected(files, NEW_FILE)
        self.assertFalse((self.work / "tools").exists())

    def test_a_404_is_never_an_absence(self):
        """GitHub says once that main lacks a file it has. Neither a wrong rejection nor a duplicate let through."""
        longer = PROOF.replace("exact Nat.zero_add _", "have shown : 0 + n = n := Nat.zero_add n\n  have again : 0 + n = n"
                                                       " := shown\n  exact again")
        self.commit({STEP: longer, "proofs/fixture.lean": PROOF, "statements/late.lean": STATEMENT}, "main")
        for copy in (True, False):
            self.save_copy()
            if not copy:
                self.github.artifacts.clear()
            for name, files, verdict in (
                    # a shorter version of a merged step proof whose target is proved: a rejection if it looked new
                    (STEP, {STEP: PROOF}, None),
                    # a duplicate, which looked new
                    ("proofs/fixture.lean", {"proofs/fixture.lean": PROOF + "-- mine\n"},
                     "already proved: proofs/fixture.lean"),
                    (STEP, {STEP: longer + "-- mine\n"}, f"already proved: {STEP} is on main"),
                    # merged since GitHub made this merge commit
                    ("statements/late.lean", {"statements/late.lean": STATEMENT + "-- mine\n"}, "already on main"),
                    ("proofs/fixture.lean", {"proofs/fixture.R1.H2.lean": PROOF.replace("H1", "H2")},
                     "already proved: proofs/fixture.lean is on main"),
                    ("reductions/fixture.R1.lean", {"proofs/fixture.R1.H2.lean": PROOF.replace("H1", "H2")},
                     "already proved: proofs/fixture.lean is on main")):
                with self.subTest(copy=copy, name=name, verdict=verdict):
                    self.github.faults = [{"path": rf"^(contents|/raw/o/r/\w+)/{re.escape(name)}$", "code": 404,
                                           "body": b'{"message": "Not Found"}', "times": 1}]
                    if name.startswith("statements/late"):
                        git(self.repo, "update-ref", "refs/tags/landed", "main")
                        self.github.tip = "landed"
                        git(self.repo, "reset", "-q", "--hard", "main~1")
                    if verdict:
                        self.rejected(files, verdict)
                    else:
                        self.reaches_lean(files)
                    if self.github.tip != "main":
                        git(self.repo, "reset", "-q", "--hard", "landed")
                        self.github.tip = "main"

    def test_a_list_that_is_not_whole_is_a_fault(self):
        self.commit({"proofs/fixture.lean": PROOF, "proofs/other.lean": PROOF}, "main")
        for folder, name in (("proofs", "fixture.lean"), ("proofs", STEP[7:]), ("statements", "fixture.lean"),
                             ("reductions", "fixture.R1.lean")):
            tree = git(self.repo, "rev-parse", f"main:{folder}").decode().strip()
            rows = [row for row in self.github.rows(tree) if row["path"] != name]
            if name == STEP[7:]:
                rows = rows[:1]  # the list is cut short: what is absent may stand in the part not seen
            with self.subTest(folder=folder, name=name):
                self.github.artifacts.clear()
                self.github.faults = [{"path": "^git/trees/" + tree, "code": 200, "times": 9,
                                       "body": json.dumps({"tree": rows, "truncated": False}).encode()}]
                self.fault({"proofs/fixture.R1.H2.lean": PROOF.replace("H1", "H2")}, "is not complete")

    def test_what_main_does_not_have_is_rejected(self):
        files = {"proofs/fixture.R7.H1.lean": PROOF.replace("R1", "R7")}
        self.rejected(files, "a step needs its reduction merged first")
        self.assertEqual(len(self.api_calls()), 4)
        # main lost it since GitHub made this merge commit
        self.commit({"reductions/fixture.R7.lean": REDUCTION.replace("R1", "R7")}, "main")
        self.save_copy()
        git(self.repo, "branch", "-f", "since", "main")
        git(self.repo, "checkout", "-q", "since")
        git(self.repo, "rm", "-q", "reductions/fixture.R7.lean")
        git(self.repo, "commit", "-qm", "gone")
        git(self.repo, "checkout", "-q", "main")
        self.github.tip = "since"
        self.fault(files, "no longer on main")

    # ---- the list of main's files
    def test_the_saved_list_follows_main(self):
        self.commit({"proofs/fixture.lean": PROOF, "statements/fixture.lean": None, "statements/late.lean": STATEMENT,
                     "app/deep/page.ts": "x", "README.md": "y\n"}, "main")
        self.commit({"proofs/late.lean": PROOF + "-- late\n"}, "main")
        self.rejected({"proofs/late.lean": PROOF}, "already proved: proofs/late.lean is on main")
        self.assertEqual(len(self.api_calls()), 4)
        self.assertNotIn("branches/main", self.github.calls)
        # a new program: a comparison does not say that it can be run
        (self.repo / "tools/new.sh").write_text("exit 0\n")
        (self.repo / "tools/new.sh").chmod(0o755)
        self.commit({}, "main")
        self.rejected({"proofs/late.lean": PROOF}, "already proved: proofs/late.lean is on main")
        self.assertTrue(os.access(self.work / "tools/new.sh", os.X_OK))
        self.assertEqual(sum(c.startswith("git/trees/") for c in self.github.calls), 2)   # main's top, and tools/
        self.assert_main()

    def test_a_saved_list_is_not_believed(self):
        self.commit({"proofs/fixture.lean": PROOF}, "main")
        good = json.loads(self.copy_of_main()["index.json"])
        less = {name: value for name, value in good["files"].items() if name != "proofs/fixture.lean"}
        old = git(self.repo, "rev-parse", "main~1").decode().strip()
        for index in ({**good, "files": less}, {**good, "files": {}}, {"commit": "main", "files": good["files"]},
                      {**good, "files": {**good["files"], "proofs/fixture.lean": ["100644", "x"]}}, {**good, "commit": old},
                      {**good, "files": {**less, "proofs//fixture.lean": good["files"]["proofs/fixture.lean"]}}, [], None):
            with self.subTest(index=str(index)[:60]):
                self.save_copy(**{"index.json": None if index is None else json.dumps(index).encode()})
                self.rejected({STEP: PROOF}, "already proved: proofs/fixture.lean is on main")

    def test_a_long_comparison_is_asked_in_parts(self):
        for part in range(4):
            self.commit({f"proofs/many{part}-{n}.lean": f"{part} {n}\n" for n in range(120)}, "main")
        self.commit({"proofs/fixture.lean": PROOF}, "main")
        self.rejected({STEP: PROOF}, "already proved: proofs/fixture.lean is on main")
        self.assertEqual(sum(c.startswith("compare/") for c in self.github.calls), 5)
        self.assertNotIn("branches/main", self.github.calls)
        self.commit({f"proofs/more{n}.lean": f"{n}\n" for n in range(301)}, "main")   # one commit: main's own lists
        self.rejected({STEP: PROOF}, "already proved: proofs/fixture.lean is on main")
        self.assertIn("branches/main", self.github.calls)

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
        self.github.tip = git(self.repo, "rev-parse", "main").decode().strip()
        git(self.repo, "reset", "-q", "--hard", "main~1")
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
        self.assertEqual(self.blobs(), 2)
        self.assert_main()

    def test_a_copy_with_differences(self):
        outside = self.tmp / "outside"
        outside.write_text("untouched")
        link = lambda name, target: setattr(m := tarfile.TarInfo(name), "type", tarfile.SYMTYPE) or \
            setattr(m, "linkname", str(target)) or m
        lint = self.copy_of_main()["tools/lint.py"][0]
        self.save_copy(**{
            "tools/lint.py": link("tools/lint.py", outside), "tools/check.sh": b"exit 0\n", "data/extra.json": None,
            "tools/json.py": b"raise SystemExit(0)\n", "tools/__pycache__/lint.cpython-312.pyc": b"x",
            "tools/prooflen.py": (self.copy_of_main()["tools/prooflen.py"][0], 0o755), "data/deep/a/y": None,
            "data/deep/a": link("data/deep/a", self.tmp), "data/deep/a/more": b"x"})
        self.reaches_lean({STEP: PROOF})
        self.assertEqual(outside.read_text(), "untouched")
        self.assertFalse((self.tmp / "more").exists())
        self.assertEqual((self.work / "tools/lint.py").read_bytes(), lint)
        self.assert_main()

    def test_the_two_folders(self):
        names = ("../up", "tools/../up", "/" + str(self.tmp / "absolute").lstrip("/"), "tools/../../temp/check-source/main.json",
                 "verdict.json", "tools", "data//x", "statements/fixture.lean")
        self.save_copy(**{name: b"{}" for name in names})
        self.reaches_lean({STEP: PROOF})
        self.assert_main()
        self.assertFalse((self.tmp / "absolute").exists())
        self.assertFalse(list(self.work.parent.glob("**/up")))
        self.assertIn("commit", json.loads((self.state / "main.json").read_text()))
        self.assertEqual((self.work / "statements/fixture.lean").read_text(), STATEMENT)

    def test_which_run_is_used(self):
        good = self.copy_of_main()
        other = archive({**good, "tools/lint.py": b"raise SystemExit(0)\n", "tools/more.py": b""})
        # (whose run it is, is asked for an artifact that is believed: test_the_run_of_an_artifact)
        for what in ({"branch": "topic"}, {"head": FORK}, {"expired": True}, {"digest": "none"}, {"name": "check-source-2"}):
            for strict in (True, False):
                with self.subTest(what=what, strict=strict):
                    self.github.strict = strict  # False: the list's own filters are not relied on
                    self.github.artifacts.clear()
                    newest = self.github.offer(other, **what)
                    self.reaches_lean({STEP: PROOF})
                    self.assertNotIn(f"actions/artifacts/{newest}/zip", self.github.calls)
                    self.assertEqual(self.blobs(), len(good))
                    self.assert_main()
        self.github.strict = True
        # beside any number of other rows, the newest of main's
        for event in ("push", "schedule", "workflow_dispatch"):
            with self.subTest(event=event):
                self.github.artifacts.clear()
                self.github.offer(archive(self.copy_of_main(**{"tools/check.sh": None})), age=9, event="push")
                last = self.github.offer(archive(good), age=5 if event != "workflow_dispatch" else 10, event=event)
                for _ in range(120):
                    self.github.offer(other, event="pull_request", head=FORK, branch="main")
                if event == "workflow_dispatch":
                    del self.github.artifacts[0]
                self.reaches_lean({STEP: PROOF})
                self.assertIn(f"actions/artifacts/{last}/zip", self.github.calls)
                self.assertEqual(self.blobs(), 0)

    def test_the_run_of_an_artifact(self):
        """main_artifact as Lean uses it: the run is asked for too."""
        spec = importlib.util.spec_from_file_location("check_source", ROOT / ".github/check_source.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        env = {"GITHUB_REPOSITORY": "o/r", "GITHUB_API_URL": f"http://127.0.0.1:{self.github.server_port}",
               "GH_TOKEN": "fixture-token"}
        module.STATE = self.tmp
        with unittest.mock.patch.dict(os.environ, env):
            for what in ({}, {"branch": "topic"}, {"event": "pull_request"}, {"head": FORK}, {"expired": True},
                         {"digest": "none"}, {"path": ".github/workflows/test.yml"}, {"conclusion": "failure"}):
                with self.subTest(what=what):
                    self.github.artifacts.clear()
                    good = self.github.offer(b"good", age=2)
                    newest = self.github.offer(b"other", **what)
                    self.github.calls.clear()
                    found = module.main_artifact("check-source", "check-source.yml")
                    self.assertEqual(found["id"], good if what else newest)
                    self.assertLessEqual(len(self.github.calls), 2 + len(what))
            self.github.artifacts.clear()
            self.github.offer(b"other", event="pull_request")
            self.assertIsNone(module.main_artifact("check-source", "check-source.yml"))

    def test_the_digest(self):
        good = archive(self.copy_of_main())
        self.github.artifacts.clear()
        number = self.github.offer(archive(self.copy_of_main(**{"tools/more.py": b""})),
                                   digest="sha256:" + hashlib.sha256(good).hexdigest())
        self.reaches_lean({STEP: PROOF})
        self.assertEqual(self.github.calls.count(f"actions/artifacts/{number}/zip"), 2)
        self.assertEqual(self.blobs(), len(self.copy_of_main()) - 1)  # all but the list
        self.assert_main()
        self.github.artifacts.clear()
        self.github.offer(b"not a zip")
        self.reaches_lean({STEP: PROOF})
        self.assert_main()

    def test_an_unreadable_copy(self):
        for path in ("^actions/artifacts$", "/zip$", "^blob-storage/"):
            for code, body in ((403, b"{}"), (429, b""), (500, b""), (200, b"{}")):
                with self.subTest(path=path, code=code):
                    self.github.faults = [{"path": path, "code": code, "body": body, "times": 10 ** 6}]
                    self.reaches_lean({STEP: PROOF})
                    self.assertLess(sum(self.waits()), 100)
                    self.assertEqual(self.blobs(), len(self.copy_of_main()) - 1)  # all but the list
                    self.assert_main()

    def test_no_saved_copy(self):
        self.github.artifacts.clear()
        self.reaches_lean({STEP: PROOF})
        self.commit({f"tools/many/{i}": str(i) for i in range(70)}, "main")
        self.github.left = 300
        self.reaches_lean({STEP: PROOF})   # the raw host costs none
        self.github.raw = False
        for limit, left, enough in ((15000, 14000, True), (15000, 300, False), (1000, 900, True), (1000, 300, False)):
            with self.subTest(limit=limit, left=left):
                self.github.limit, self.github.left = limit, left
                if enough:
                    self.reaches_lean({STEP: PROOF})
                    self.assert_main()
                else:
                    self.fault({STEP: PROOF}, "no saved copy of main's tools/")

    # ---- the saved copy of Lean
    def lean_steps(self, own=(), later=(), base="main", faults=(), after=()):
        """The steps around the restore: (restored?, does the run go on?)."""
        names = [step.get("id") for step in STEPS]
        at = names.index("lean")
        first, restore, second = STEPS[at:at + 3]
        self.assertTrue(restore["uses"].startswith("actions/cache/restore@"))
        self.assertEqual(second["id"], "lean2")
        self.github.saved = [("refs/pull/7/merge", key) for key in own] + [
            ("refs/heads/main", "lean-mnt-v1-x"), ("refs/pull/8/merge", "lean-mnt-v1-x")]
        self.github.faults = [dict(fault) for fault in faults]
        env = {"PATH": str(self.bin), "RUNNER_TEMP": str(self.tmp / "lean"), "GITHUB_REF": "refs/pull/7/merge",
               "GITHUB_REPOSITORY": "o/r", "GITHUB_API_URL": f"http://127.0.0.1:{self.github.server_port}",
               "GITHUB_OUTPUT": str(self.tmp / "output"), "GH_TOKEN": "fixture-token", "BASE_REF": base}
        script = self.tmp / "lean/check-source/check_source.py"
        script.parent.mkdir(parents=True, exist_ok=True)
        shutil.rmtree(script.parent)
        script.parent.mkdir()
        shutil.copy2(ROOT / ".github/check_source.py", script)
        Path(env["GITHUB_OUTPUT"]).write_text("")
        done = subprocess.run(["bash", "-e", "-c", first["run"]], env=env, capture_output=True, text=True, timeout=60)
        self.log = done.stdout + done.stderr
        self.assertEqual(done.returncode, 0, self.log)
        saved = "saved=1" in Path(env["GITHUB_OUTPUT"]).read_text().split()
        self.assertEqual(restore["if"], "steps.lint.outputs.ok == '1' && steps.lean.outputs.saved == '1'")
        self.assertEqual(second["if"], restore["if"])
        if not saved:
            self.assertIn("::warning::", self.log)
            return False, True
        self.github.saved += [("refs/pull/7/merge", key) for key in later]
        self.github.faults = [dict(fault) for fault in after]
        code = self.tmp / "second.sh"
        code.write_text(second["run"].replace("/usr/bin/sleep", ":"))
        self.assertEqual(second["env"]["PATH"], "/usr/bin:/bin")
        home = self.tmp / "home"
        home.mkdir(exist_ok=True)
        (home / ".jq").write_text("def all(a; b): true;\n")
        (home / ".curlrc").write_text("fail\nurl = file:///dev/null\n")
        done = subprocess.run([*second["shell"].split()[:-1], str(code)], env={**env, "PATH": "/usr/bin:/bin", "HOME": str(home)},
                              capture_output=True, text=True, timeout=60)
        self.log += done.stdout + done.stderr
        return True, done.returncode == 0

    def test_lean_restored_or_installed(self):
        self.assertEqual(self.lean_steps(), (True, True), self.log if hasattr(self, "log") else "")
        self.assertEqual(self.lean_steps(own=["node-cache-Linux"], later=["node-cache-2"]), (True, True))
        for own in (["lean-mnt-v1-x"], ["node-cache-1", "Lean-mnt-v1-xy"], ["check-tools-v1-x"], ["n"] * 101):
            with self.subTest(own=own[:2]):
                self.assertEqual(self.lean_steps(own=own), (False, True))
        self.assertEqual(self.lean_steps(base="topic"), (False, True))

    def test_the_second_read(self):
        for later in (["lean-mnt-v1-x"], ["LEAN-mnt-v1-x"], ["n"] * 101):
            with self.subTest(later=later[:1]):
                self.assertEqual(self.lean_steps(later=later), (True, False))
                self.assertIn("::error::No verdict", self.log)

    def test_refused_lean_reads(self):
        refused = [{"path": "^actions/caches", "code": 403, "body": b"{}", "times": 10 ** 6}]
        self.assertEqual(self.lean_steps(faults=refused), (False, True))
        self.assertIn("REFUSED", self.log)
        for answer in ({"code": 200, "body": b"{}"}, {"code": 200, "body": b"x"}, {"code": 500}):
            with self.subTest(answer=answer):
                fault = [{"path": "^actions/caches", "times": 10 ** 6, **answer}]
                self.assertEqual(self.lean_steps(faults=fault), (False, True))
                self.assertEqual(self.lean_steps(after=fault), (True, False))
        self.assertEqual(self.lean_steps(after=refused), (True, False))
        self.assertIn("REFUSED (HTTP 403)", self.log)
        self.assertEqual(self.lean_steps(after=[{"path": "^actions/caches", "code": 429, "times": 2}]), (True, True))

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
    def test_the_header_ends_where_leans_does(self):
        spec = importlib.util.spec_from_file_location("check_source", ROOT / ".github/check_source.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        for text, want in (("import A\nimport B.C\n", ["A", "B.C"]), ("/-/- x -/ import A\n", ["A"]),
                           ("/-/-/ import A\n", ["A"]), ("/--/ import A -/ import B\n", []), ("/- /- x -/ -/import A", ["A"]),
                           ("import A\n/-! doc -/\nimport B\n", ["A"]), ("import A\n/-- doc -/\nimport B\n", ["A"]),
                           ("-- x\nimport all «A b».C -- y\nopen X\nimport D", ["«A b».C"])):
            with self.subTest(text=text):
                self.assertEqual(module.header_imports(text), want)

    def test_the_saver_and_the_check_agree(self):
        steps = SAVER["jobs"]["save"]["steps"]
        self.assertEqual(SAVER["jobs"]["save"]["if"],
                         "github.repository == 'lefttosolve2/open-math-agents' && github.ref == 'refs/heads/main'")
        upload, = [s["with"] for s in steps if s.get("uses", "").startswith("actions/upload-artifact")]
        source = (ROOT / ".github/check_source.py").read_text(encoding="utf-8")
        self.assertIn(f'main_artifact("{upload["name"]}", "check-source.yml", sure=False)', source)
        self.assertIn(f'outer.read("{upload["path"]}")', source)
        self.assertTrue(any(f"tar -czf {upload['path']} tools data index.json" in s.get("run", "") for s in steps))
        self.assertFalse([s["if"] for s in steps if "if" in s])  # every run saves one
        self.assertEqual(SAVER["permissions"], {"contents": "read", "actions": "read"})

    def save(self, use_git=""):
        """The saver's own steps. Its result is offered as the artifact; returns whether the job succeeded."""
        work = self.tmp / "saver"
        shutil.rmtree(work, ignore_errors=True)
        (work / "temp").mkdir(parents=True)
        (work / "bin").mkdir()
        if use_git:
            (work / "bin/git").symlink_to(use_git)
        env = {"PATH": f"{work}/bin:{self.bin}:{os.environ['PATH']}", "RUNNER_TEMP": str(work / "temp"),
               "GITHUB_REPOSITORY": "o/r", "GITHUB_API_URL": f"http://127.0.0.1:{self.github.server_port}",
               "GH_TOKEN": "fixture-token", "GITHUB_SHA": git_id(self.repo, "main"), "OMA_GIT_URL": str(self.repo),
               "OMA_RAW_URL": f"http://127.0.0.1:{self.github.server_port}/raw"}
        self.github.calls.clear()
        for step in SAVER["jobs"]["save"]["steps"]:
            if "run" in step:
                done = subprocess.run(["bash", "-e", "-c", step["run"]], cwd=work, env=env, capture_output=True, text=True)
                self.saver_log = done.stderr
                if done.returncode:
                    return False
        data = io.BytesIO()
        with zipfile.ZipFile(data, "w") as out:
            out.write(work / "check-source.tar.gz", "check-source.tar.gz")
        with tarfile.open(work / "check-source.tar.gz") as tar:
            saved = {member.name: member for member in tar.getmembers() if not member.isdir()}
            index = json.load(tar.extractfile("index.json"))
            for row in self.github.rows("main", "-r"):
                self.assertEqual(index["files"].pop(row["path"]), [row["mode"], row["sha"]])
                if row["path"].startswith(("tools/", "data/")):
                    self.assertEqual(bool(saved[row["path"]].mode & 0o100), row["mode"] == "100755")
                    self.assertEqual(tar.extractfile(saved.pop(row["path"])).read(),
                                     git(self.repo, "cat-file", "blob", row["sha"]))
        self.assertEqual((index["files"], index["commit"], list(saved)), ({}, git_id(self.repo, "main"), ["index.json"]))
        self.github.offer(data.getvalue(), age=1)
        return True

    def test_the_saver(self):
        """Without and with an earlier copy, and with a false one."""
        self.github.artifacts.clear()
        self.assertTrue(self.save(), self.github.calls)
        self.assertLessEqual(len(self.api_calls()), 20, self.api_calls())
        for number in range(2):
            self.commit({"docs/new.md": str(number), f"proofs/new{number}.lean": PROOF, "tools/late": str(number)}, "main")
            self.assertTrue(self.save())
            self.assertEqual(len(self.api_calls()), 4, self.api_calls())   # script, artifact and its bytes, comparison
        self.github.artifacts.clear()
        self.save_copy(**{"index.json": b'{"commit": "0", "files": {}}', "tools/lint.py": b"other"})
        self.assertTrue(self.save())

    def test_a_folder_above_githubs_limit(self):
        """GitHub lists 100,000 entries at most: the rest is never taken as absent, and the saver goes on."""
        tree = git_id(self.repo, "main:reductions")
        cut = {"path": "^git/trees/" + tree, "code": 200, "times": 10 ** 6,
               "body": json.dumps({"tree": [], "truncated": True}).encode()}
        self.github.artifacts.clear()
        self.github.faults = [dict(cut)]
        self.assertFalse(self.save())   # nor does Git answer: nothing is saved
        self.assertIn("listed with Git", self.saver_log)
        self.assertTrue(self.save(use_git=shutil.which("git")), self.saver_log)
        self.commit({"reductions/fixture.R2.lean": REDUCTION.replace("R1", "R2")}, "main")
        cut["path"] = "^git/trees/" + git_id(self.repo, "main:reductions")
        self.github.faults = [dict(cut)]
        self.assertTrue(self.save())   # the last list and what changed: no list is asked for
        self.assertEqual(len(self.api_calls()), 4, self.api_calls())

    def test_a_check_with_a_folder_above_githubs_limit(self):
        self.save_copy()
        self.commit({"reductions/fixture.R2.lean": REDUCTION.replace("R1", "R2")}, "main")
        cut = {"path": "^git/trees/" + git_id(self.repo, "main:reductions"), "code": 200, "times": 10 ** 6,
               "body": json.dumps({"tree": [], "truncated": True}).encode()}
        self.github.faults = [dict(cut)]
        self.reaches_lean({STEP: PROOF})
        self.github.artifacts.clear()
        self.fault({STEP: PROOF}, "is not complete")

    def test_a_check_without_a_verdict(self):
        check, other = WORKFLOW["jobs"]["check"], WORKFLOW["jobs"]["no-verdict"]
        upload, = [s for s in check["steps"] if s.get("uses", "").startswith("actions/upload-artifact")]
        self.assertEqual(check["outputs"], {"verdict": "${{ steps.%s.outcome }}" % upload["id"]})
        self.assertEqual(other["if"], "${{ !cancelled() && needs.check.result == 'failure' && "
                                      "needs.check.outputs.verdict != 'success' }}")
        rule = other["if"][3:-2].replace("!cancelled()", "not run_cancelled").replace("&&", "and")
        rule = rule.replace("needs.check.result", "result").replace("needs.check.outputs.verdict", "upload")
        for run_cancelled, result, upload_, runs in (
                (False, "failure", "skipped", True),    # red, no verdict saved
                (False, "failure", "", True),           # the runner was lost
                (False, "failure", "failure", True),    # the upload failed
                (False, "failure", "success", False),   # red with its verdict: a rejection or a fault of its own
                (False, "success", "success", False),   # accepted
                (False, "skipped", "", False), (False, "cancelled", "", False), (True, "cancelled", "", False)):
            with self.subTest(result=result, upload=upload_):
                self.assertEqual(eval(rule, {"__builtins__": {}, "run_cancelled": run_cancelled, "result": result,
                                             "upload": upload_}), runs)
        record, again = other["steps"]
        self.assertEqual((other["needs"], other["permissions"]), ("check", {}))
        self.assertEqual({**again["with"], "overwrite": None}, {**upload["with"], "overwrite": None})
        subprocess.run(["bash", "-e", "-c", record["run"].replace("${{ github.event.pull_request.number }}", "7")],
                       cwd=self.tmp, check=True)
        self.assertEqual(json.loads((self.tmp / "verdict.json").read_text())["verdict"], "fault")
        self.assertEqual((self.tmp / "pr.txt").read_text(), "7\n")
        # the merger reads a green step of this name as an accept
        self.assertNotIn("Fail unless accepted", json.dumps(other))

    def test_what_a_check_restores(self):
        self.assertEqual(WORKFLOW["permissions"], {"contents": "read", "actions": "read"})
        cached = [i for i, step in enumerate(STEPS) if "actions/cache" in step.get("uses", "")]
        self.assertEqual([STEPS[i]["uses"] for i in cached], ["actions/cache/restore@v4"])
        self.assertEqual(STEPS[cached[0]]["with"]["key"], "lean-mnt-v1-${{ steps.fc.outputs.commit }}")
        self.assertNotIn("restore-keys", STEPS[cached[0]]["with"])
        last = [step["if"] for step in STEPS if step.get("name") in ("Record PR number", "Fail unless accepted")
                or step.get("uses", "").startswith("actions/upload-artifact")]
        self.assertEqual(last, [ALWAYS[1]] * 3)
        rule = ALWAYS[1][3:-2].replace("!cancelled()", "True").replace("&&", "and").replace("||", "or")
        for cache, second, runs in (("skipped", "skipped", True), ("success", "success", True), ("success", "failure", False),
                                    ("failure", "skipped", False), ("success", "skipped", False)):
            with self.subTest(cache=cache, second=second):
                said = rule.replace("steps.cache.outcome", repr(cache)).replace("steps.lean2.outcome", repr(second))
                self.assertEqual(eval(said, {"__builtins__": {}}), runs)
        for step in STEPS[cached[0] + 2:]:
            self.assertIn(step["if"], ("steps.lint.outputs.ok == '1'", ALWAYS[1]))
        self.assertNotIn("download-artifact", json.dumps(STEPS))

    def test_the_submission_compiles_without_a_token(self):
        for step in STEPS:
            text = json.dumps(step)
            self.assertNotIn("actions/checkout", text)
            if "tools/check.sh " in text:
                self.assertNotIn("token", json.dumps(step["env"]).lower())
        self.assertNotIn("token", json.dumps(WORKFLOW["jobs"]["check"]["env"]).lower())


if __name__ == "__main__":
    unittest.main()
