#!/usr/bin/env python3
"""check-proof's saved Lean copy: warm-lean-cache.yml's artifact from main, compared by SHA-256 before it is read, and
put in place only if everything in it stays in its two folders.
Runs the workflows' own steps against a small stand-in for GitHub. Usage: python3 tests/test_lean_copy.py"""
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
import tarfile
import tempfile
import threading
import time
import types
import unittest
import unittest.mock
from urllib.parse import parse_qs, urlsplit
import zipfile

import yaml

ROOT = Path(__file__).resolve().parents[1]
load = lambda name: yaml.safe_load((ROOT / f".github/workflows/{name}.yml").read_text(encoding="utf-8"))
CHECK, WARM = load("check-proof")["jobs"]["check"]["steps"], load("warm-lean-cache")
SAVE = WARM["jobs"]["warm"]["steps"]
PIN = "a" * 40
at = lambda age: time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 3600 * age))


def named(steps, name):
    found, = [step for step in steps if step.get("name") == name]
    return found


class GitHub(ThreadingHTTPServer):
    daemon_threads = True

    def __init__(self):
        super().__init__(("127.0.0.1", 0), Answer)
        self.rows, self.runs, self.data, self.calls, self.zip = [], {}, {}, [], []  # zip: failures to answer first
        threading.Thread(target=self.serve_forever, daemon=True).start()

    def offer(self, data, name=f"lean-{PIN}", digest=None, age=1, expired=False, event="push", branch="main", head=1,
              path=".github/workflows/warm-lean-cache.yml", conclusion="success"):
        number = len(self.rows) + 10
        self.data[number] = data
        self.rows.append({"id": number, "name": name, "expired": expired, "created_at": at(age), "size_in_bytes": len(data),
                          "digest": digest or "sha256:" + hashlib.sha256(data).hexdigest(),
                          "workflow_run": {"id": number + 1000, "head_branch": branch, "repository_id": 1,
                                           "head_repository_id": head}})
        self.runs[number + 1000] = {
            "id": number + 1000, "event": event, "head_branch": branch, "path": path, "conclusion": conclusion,
            "status": "completed", "created_at": at(age), "repository": {"id": 1}, "head_repository": {"id": head}}

    def read(self, path, query):
        rows = sorted(self.rows, key=lambda row: row["created_at"], reverse=True)
        if path == "actions/artifacts":
            rows = [row for row in rows if row["name"] == query["name"][0]]
            return {"total_count": len(rows), "artifacts": rows[:100]}
        if m := re.fullmatch(r"actions/runs/(\d+)", path):
            return self.runs[int(m[1])]
        if m := re.fullmatch(r"actions/runs/(\d+)/artifacts", path):
            return {"artifacts": [row for row in rows if row["workflow_run"]["id"] == int(m[1])]}
        if path.endswith("/runs"):
            since = query.get("created", [">="])[0].removeprefix(">=")
            runs = [run for run in self.runs.values() if run["event"] == query["event"][0] and run["created_at"] >= since]
            return {"workflow_runs": sorted(runs, key=lambda run: run["created_at"], reverse=True)[:int(query["per_page"][0])]}


class Answer(BaseHTTPRequestHandler):
    def log_message(self, *_):
        pass

    def do_GET(self):
        url = urlsplit(self.path)
        path, token = url.path.removeprefix("/repos/o/r/"), self.headers.get("Authorization")
        self.server.calls.append(path)
        headers, short, slow = {}, 0, False
        if m := re.fullmatch(r"/storage/(\d+)", path):
            code, body = (200, self.server.data[int(m[1])]) if token is None else (401, b"the token was sent on")
            kind = self.server.zip.pop(0) if self.server.zip else ""
            if (m := re.fullmatch(r"bytes=(\d+)-(\d+)", self.headers.get("Range") or "")) and code == 200 and kind != "whole":
                code, body = 206, body[int(m[1]):int(m[2]) + 1]
            if kind == "busy":
                code, body = 503, b""
            short, slow = len(body) // 2 if kind == "cut" else 0, kind == "slow"
        elif token != "Bearer fixture-token":
            code, body = 401, b"{}"
        elif m := re.fullmatch(r"actions/artifacts/(\d+)/zip", path):
            code, headers, body = 302, {"Location": f"http://127.0.0.1:{self.server.server_port}/storage/{m[1]}"}, b""
            if self.server.zip and self.server.zip[0] not in ("", "cut", "slow", "whole", "busy"):
                code, headers, body = self.server.zip.pop(0), {}, b""
        else:
            code, body = 200, json.dumps(self.server.read(path, parse_qs(url.query))).encode()
        self.send_response(code)
        for key, value in {**headers, "Content-Length": str(len(body))}.items():
            self.send_header(key, value)
        self.end_headers()
        try:
            for i in range(100 if slow else 0):  # a byte at a time, for 10 s
                self.wfile.write(body[i:i + 1])
                time.sleep(0.1)
            self.wfile.write(body[:short] if short else body)
        except OSError:
            pass


class LeanCopy(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.tmp = Path(scratch.name)
        self.github = GitHub()
        self.addCleanup(self.github.server_close)
        self.addCleanup(self.github.shutdown)
        self.main, self.mnt, self.temp = self.tmp / "main", self.tmp / "mnt", self.tmp / "temp"
        for name, text in {"elan/bin/lake": "lake", "elan/env": "env", "fc/.lake/build/A.olean": "olean", "fc/x": "x"}.items():
            (self.main / name).parent.mkdir(parents=True, exist_ok=True)
            (self.main / name).write_text(text)
        (self.main / "elan/bin/lake").chmod(0o755)
        (self.main / "elan/bin/lean").symlink_to("lake")
        (self.main / "elan/bin/lakefile").hardlink_to(self.main / "elan/bin/lake")
        (self.main / "fc/.lake/docs").mkdir()
        (self.main / "fc/.lake/docs/A").symlink_to("../build/A.olean")
        self.good = self.pack()

    def shell(self, step, folder, **env):
        """Runs a step with /mnt/oma as `folder`: its outputs."""
        self.temp.mkdir(exist_ok=True)
        out = self.tmp / "output"
        out.write_text("")
        code = step["run"].replace("/mnt/oma", str(folder)).replace("sleep ", ": ")
        done = subprocess.run(["bash", "-e", "-c", code], capture_output=True, text=True, timeout=60, env={
            "PATH": os.environ["PATH"], "RUNNER_TEMP": str(self.temp), "GITHUB_OUTPUT": str(out), "GITHUB_REPOSITORY": "o/r",
            "GITHUB_API_URL": f"http://127.0.0.1:{self.github.server_port}", "GH_TOKEN": "fixture-token", "COMMIT": PIN,
            "ELAN_HOME": f"{folder}/elan", "OMA_FC": f"{folder}/fc", "LC_ALL": "C.UTF-8", **env})
        self.log = done.stdout + done.stderr
        self.assertEqual(done.returncode, 0, self.log)
        return dict(line.split("=", 1) for line in out.read_text().splitlines())

    def pack(self):
        """self.main as the saver's own step and upload-artifact pack it."""
        self.temp.mkdir(exist_ok=True)
        (self.temp / "lean.tar.zst").unlink(missing_ok=True)
        self.shell(named(SAVE, "One archive of the tree"), self.main)
        return self.zip((self.temp / "lean.tar.zst").read_bytes())

    def zip(self, archive):
        data = io.BytesIO()
        with zipfile.ZipFile(data, "w") as out:
            out.writestr("lean.tar.zst", archive)
        return data.getvalue()

    def made(self, *members, end=b""):
        """An archive of these after main's two folders: (name, type, link)."""
        data = io.BytesIO()
        with tarfile.open(fileobj=data, mode="w", format=tarfile.PAX_FORMAT) as out:
            for name, kind, link in (("elan", tarfile.DIRTYPE, ""), ("elan/lake", tarfile.REGTYPE, ""),
                                     ("fc/.lake", tarfile.DIRTYPE, ""), *members):
                member = tarfile.TarInfo(name)
                member.type, member.linkname, member.mode = kind, link, 0o755
                out.addfile(member, io.BytesIO())
        return self.zip(subprocess.run(["zstd", "-q"], input=data.getvalue() + end, capture_output=True, check=True).stdout)

    def module(self):
        spec = importlib.util.spec_from_file_location("check_source", ROOT / ".github/check_source.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        return module

    def check(self, **constants):
        """The check's two steps: was the copy used? Without it, neither folder is there."""
        shutil.rmtree(self.mnt, ignore_errors=True)
        shutil.rmtree(self.temp, ignore_errors=True)
        (self.mnt / "fc").mkdir(parents=True)
        (self.temp / "check-source").mkdir(parents=True)
        script = (ROOT / ".github/check_source.py").read_text(encoding="utf-8")
        for name, value in constants.items():
            script, found = re.subn(rf"(?m)^((?:PARTS, )?{name} = (?:\d+, )?)\d+", rf"\g<1>{value}", script)
            self.assertEqual(found, 1)
        (self.temp / "check-source/check_source.py").write_text(script.replace("time.sleep(", "abs("))
        self.github.calls.clear()
        hit = self.shell(named(CHECK, "Saved Lean copy"), self.mnt)["saved"] == "1"
        self.assertFalse((self.temp / "lean.zip").exists())
        self.assertEqual(sorted(p.name for p in self.mnt.iterdir()), ["elan", "fc"] if hit else ["fc"])  # nothing else
        if not hit:
            self.assertIn("::warning::Lean is installed", self.log)
            self.assertEqual([p.name for p in self.mnt.rglob("*")], ["fc"])
        return hit

    def test_the_copy_is_mains_tree(self):
        self.github.offer(self.good)
        self.assertTrue(self.check(), self.log)
        self.assertEqual((self.mnt / "fc/.lake/build/A.olean").read_text(), "olean")
        self.assertEqual(os.readlink(self.mnt / "elan/bin/lean"), "lake")
        self.assertTrue(os.access(self.mnt / "elan/bin/lake", os.X_OK))
        self.assertTrue((self.mnt / "elan/bin/lake").samefile(self.mnt / "elan/bin/lakefile"))
        self.assertEqual((self.mnt / "fc/.lake/docs/A").read_text(), "olean")
        self.assertFalse((self.mnt / "fc/x").exists())
        self.assertLessEqual(len([call for call in self.github.calls if not call.startswith("/storage")]), 5)

    def test_another_tree_is_never_unpacked(self):
        digest = "sha256:" + hashlib.sha256(self.good).hexdigest()
        lake = self.main / "elan/bin/lake"
        changes = {"a changed file": lambda: lake.write_text("Lake"), "an added file": lambda: (self.main / "elan/new").touch(),
                   "a link": lambda: (self.main / "fc/.lake/out").symlink_to("/etc"), "a mode": lambda: lake.chmod(0o4755),
                   "a file less": lambda: (self.main / "elan/env").unlink()}
        for what, change in changes.items():
            with self.subTest(what=what):
                change()
                self.github.rows.clear()
                self.github.offer(self.pack(), digest=digest)
                self.assertFalse(self.check())
                self.assertIn("another digest", self.log)

    def test_only_mains_own_run_of_this_pin(self):
        self.assertFalse(self.check())  # no copy at all
        for what in ({"name": "lean-" + "b" * 40}, {"branch": "topic"}, {"event": "pull_request"}, {"head": 2},
                     {"path": ".github/workflows/test.yml"}, {"expired": True}, {"digest": "none"}):
            with self.subTest(what=what):
                self.github.rows.clear()
                self.github.runs.clear()
                self.github.offer(self.good, **what)
                self.assertFalse(self.check())

    def test_a_download_that_fails(self):
        self.github.offer(self.good)
        for failures, hit in ((["cut"], True), (["busy", "cut"], True), ([502], True), (["cut"] * 3, True), (["cut"] * 6, False),
                              (["whole"] * 6, False), ([429, 503], False), ([410, 410], False)):
            with self.subTest(failures=failures):
                self.github.zip = list(failures)
                self.assertEqual(self.check(), hit, self.log)
                self.assertEqual(self.github.zip, [])

    def test_a_download_in_parts(self):
        self.github.offer(self.good)
        parts = -(-len(self.good) // 100)
        self.assertGreater(parts, 3)
        for failures, asked in (([], parts), (["cut", "", "busy"], parts + 2)):
            with self.subTest(failures=failures):
                self.github.zip = list(failures)
                self.assertTrue(self.check(PART_BYTES="100"), self.log)
                self.assertEqual(sum(call.startswith("/storage") for call in self.github.calls), asked)
                self.assertEqual(sum(call.endswith("/zip") for call in self.github.calls), 1)

    def test_a_slow_download_ends(self):
        self.github.offer(self.good)
        self.github.zip = ["slow"]
        started = time.monotonic()
        self.assertFalse(self.check(LEAN_SECONDS="1"))
        self.assertLess(time.monotonic() - started, 5)
        self.assertEqual(sum(call.endswith("/zip") for call in self.github.calls), 1)

    def test_nothing_leaves_the_two_folders(self):
        file, link, hard, folder = tarfile.REGTYPE, tarfile.SYMTYPE, tarfile.LNKTYPE, tarfile.DIRTYPE
        self.github.offer(self.made(("elan/a", folder, ""), ("elan/a/up", link, "../lake"), ("elan/a/lake", hard, "elan/lake"),
                                    ("fc/.lake/elan", link, "../../elan/a")))
        self.assertTrue(self.check(), self.log)
        for what, members in {
                "an absolute path": [("/elan/x", file, "")], "a path with ..": [("elan/../../x", file, "")],
                "another folder": [("up/x", file, "")], "the checkout": [("fc/lakefile.toml", file, "")],
                "a name that only starts alike": [("elan2/x", file, "")],
                "an absolute link": [("elan/x", link, "/etc/passwd")], "a link above": [("elan/x", link, "../../x")],
                "a link to the checkout": [("fc/.lake/x", link, "../lakefile.toml")],
                "a link above through a folder": [("elan/x", link, "lake/../../../x")],
                "a folder that is a link": [("fc/.lake", link, "../elan")],
                "a file through a link": [("elan/a", link, "../fc/.lake"), ("elan/a/x", file, "")],
                "a link in place of a folder": [("elan/a/x", file, ""), ("elan/a", link, "../fc/.lake")],
                "a folder in place of a link": [("elan/a", link, "../fc/.lake"), ("elan/a", folder, "")],
                "a folder through a link": [("elan/a", link, "../fc/.lake"), ("elan/a/b/c", folder, "")],
                "a hard link outside": [("elan/x", hard, "/etc/passwd")], "a hard link above": [("elan/x", hard, "../x")],
                "a hard link to a link": [("elan/a", link, "lake"), ("elan/x", hard, "elan/a")],
                "a file twice": [("elan/lake", file, "")], "a pipe": [("elan/x", tarfile.FIFOTYPE, "")],
                "a device": [("elan/x", tarfile.CHRTYPE, "")]}.items():
            with self.subTest(what=what):
                self.github.rows.clear()
                self.github.offer(self.made(*members))
                self.assertFalse(self.check())
                self.assertIn("the saved copy is not used", self.log)
        with self.subTest(what="more after its end"):
            self.github.rows.clear()
            self.github.offer(self.made(end=b"x" * 10240))
            self.assertFalse(self.check())
            self.assertIn("more after its end", self.log)

    def test_a_last_header_that_tar_alone_reads(self):
        """Python's tarfile takes it for the archive's end; GNU tar would make its link."""
        link = tarfile.TarInfo("elan/x")
        link.type, link.linkname = tarfile.SYMTYPE, "/etc"
        header = bytearray(link.tobuf(tarfile.USTAR_FORMAT))
        header[108:116], header[148:156] = b"zzzzzzz\0", b" " * 8
        header[148:156] = b"%06o\0 " % sum(header)
        folder = tarfile.TarInfo("elan")
        folder.type = tarfile.DIRTYPE
        tar = folder.tobuf(tarfile.USTAR_FORMAT) + bytes(header) + bytes(10240)
        self.github.offer(self.zip(subprocess.run(["zstd", "-q"], input=tar, capture_output=True, check=True).stdout))
        self.assertFalse(self.check())

    def test_an_archive_that_is_not_whole(self):
        with zipfile.ZipFile(io.BytesIO(self.good)) as good:
            archive = good.read("lean.tar.zst")
        for what, data in (("cut", self.zip(archive[:-20])), ("no archive", self.zip(b"")), ("no zip", b"x")):
            with self.subTest(what=what):
                self.github.rows.clear()
                self.github.offer(data)
                self.assertFalse(self.check())
                self.assertIn("the saved copy is not used", self.log)

    def test_tar_gets_only_what_was_checked(self):
        """A good entry, a refused one and another, each a megabyte: tar never hears of the last two."""
        module = self.module()
        data, out = io.BytesIO(), io.BytesIO()
        with tarfile.open(fileobj=data, mode="w", format=tarfile.PAX_FORMAT) as tar:
            for name in ("elan/good", "elan/../../bad", "elan/after"):
                member = tarfile.TarInfo(name)
                member.size = 1 << 20
                tar.addfile(member, io.BytesIO(bytes(member.size)))
        with self.assertRaises(ValueError):
            module.stays_inside(module.Checked(io.BytesIO(data.getvalue()), out))
        self.assertIn(b"elan/good", out.getvalue())
        self.assertNotIn(b"bad", out.getvalue())
        # the same behind a header that Python takes for the archive's end, and tar only skips
        tar = data.getvalue()
        start = tar.index(b"elan/../../bad")
        broken, out = bytearray(tar), io.BytesIO()
        broken[start + 108:start + 116], broken[start + 148:start + 156] = b"zzzzzzz\0", b" " * 8
        broken[start + 148:start + 156] = b"%06o\0 " % sum(broken[start:start + 512])
        with self.assertRaisesRegex(ValueError, "more after its end"):
            module.stays_inside(module.Checked(io.BytesIO(bytes(broken)), out))
        self.assertNotIn(b"bad", out.getvalue())
        out = io.BytesIO()
        with zipfile.ZipFile(io.BytesIO(self.good)) as good:
            tar = subprocess.run(["zstd", "-dc"], input=good.read("lean.tar.zst"), capture_output=True, check=True).stdout
        module.stays_inside(module.Checked(io.BytesIO(tar), out))
        self.assertEqual(out.getvalue(), tar)

    def test_a_link_in_the_way_is_refused_at_once(self):
        """The file through a link, and the link in place of a folder: tar never hears of either."""
        module = self.module()
        file, link, target = tarfile.REGTYPE, tarfile.SYMTYPE, "../fc/.lake"
        for first, second in ((("elan/a", link, target), ("elan/a/second", file, "")),
                              (("elan/a/second", file, ""), ("elan/a", link, target))):
            with self.subTest(first=first[0]):
                data, out = io.BytesIO(), io.BytesIO()
                with tarfile.open(fileobj=data, mode="w", format=tarfile.PAX_FORMAT) as tar:
                    for name, kind, to in (first, ("elan/between", file, ""), second):
                        member = tarfile.TarInfo(name)
                        member.type, member.linkname, member.size = kind, to, (1 << 20) * (name == "elan/between")
                        tar.addfile(member, io.BytesIO(bytes(member.size)))
                with self.assertRaisesRegex(ValueError, "is not a file, folder or link"):
                    module.stays_inside(module.Checked(io.BytesIO(data.getvalue()), out))
                self.assertIn(b"elan/between", out.getvalue())
                self.assertNotIn(target.encode() if second[1] == link else b"second", out.getvalue())

    def test_free_space(self):
        self.github.offer(self.good)
        self.assertFalse(self.check(LEAN_TREE="9" * 15))   # its tree would not fit
        self.assertIn("not enough free space", self.log)
        self.assertFalse([call for call in self.github.calls if call.endswith("/zip")])
        module = self.module()
        dest, home = Path("/temp/lean.zip"), Path("/mnt/elan")
        for devices, free, fits in (((1, 2), (100, 350), True), ((1, 2), (99, 350), False), ((1, 2), (100, 349), False),
                                    ((1, 1), (450, 450), True), ((1, 1), (449, 449), False)):
            with self.subTest(devices=devices, free=free), \
                    unittest.mock.patch.object(module.os, "stat", lambda path: types.SimpleNamespace(
                        st_dev=devices[path == home.parent])), \
                    unittest.mock.patch.object(module.shutil, "disk_usage", lambda path: types.SimpleNamespace(
                        free=free[path == home.parent])):
                self.assertEqual(module.room(100, dest, home), fits)

    def test_a_place_already_taken(self):
        self.github.offer(self.good)
        shell = self.shell

        def taken(step, folder, **env):
            (folder / "fc/.lake/old").mkdir(parents=True)
            return shell(step, folder, **env)
        self.shell = taken
        self.assertFalse(self.check())

    def test_the_check_uses_nothing_else(self):
        self.assertNotIn("actions/cache", json.dumps(CHECK))
        names = [step.get("name") for step in CHECK]
        first = names.index("Saved Lean copy")
        self.assertEqual(names[first:first + 2], ["Saved Lean copy", "Lean toolchain and Mathlib cache"])
        self.assertEqual(CHECK[first]["env"]["COMMIT"], "${{ steps.fc.outputs.commit }}")
        self.assertEqual(CHECK[first + 1]["env"], {"HIT": "${{ steps.lean.outputs.saved }}"})

    def test_the_saver(self):
        self.assertEqual(WARM["permissions"], {"contents": "read", "actions": "read"})
        names = [step.get("name") or step["uses"] for step in SAVE]
        build = names.index("Lean toolchain, Mathlib cache, formal-conjectures libraries")
        pack, upload = names.index("One archive of the tree"), names.index("actions/upload-artifact@v4")
        # built in this run, and packed before another step changes the tree
        self.assertEqual(SAVE[pack]["if"], "steps.build.outcome == 'success'")
        self.assertEqual(SAVE[upload]["if"], SAVE[pack]["if"])
        self.assertEqual(SAVE[build]["id"], "build")
        self.assertEqual(names[build + 1:upload], ["Save for every pull request", "One archive of the tree"])
        self.assertEqual(WARM["jobs"]["warm"]["if"],
                         "github.repository == 'lefttosolve2/open-math-agents' && github.ref == 'refs/heads/main'")
        self.assertEqual(named(SAVE, "Restore base libraries for pinned problems")["if"],  # not over a tree just built
                         "steps.pinned_hit.outputs.cache-hit != 'true' && steps.build.outcome == 'skipped'")
        for step in SAVE[:pack]:
            if "cache/restore" in step.get("uses", ""):
                self.assertIs(step["with"]["lookup-only"], True)
        self.assertEqual(SAVE[upload]["with"]["name"], "lean-${{ steps.fc.outputs.commit }}")
        self.assertEqual(SAVE[upload]["with"]["path"], "${{ runner.temp }}/lean.tar.zst")

    def test_when_the_saver_builds(self):
        """A stand-in for gh that reads the fixtures with the step's own filter."""
        stub = self.tmp / "bin/gh"
        stub.parent.mkdir()
        stub.write_text(f"#!/bin/bash\ncurl -sf -H 'Authorization: Bearer fixture-token' \"$GITHUB_API_URL/$2\" | jq -r \"$4\"\n")
        stub.chmod(0o755)
        step = named(SAVE, "An artifact less than a week old?")
        for offers, saved in (([], False), ([{}], True), ([{"age": 24 * 8}], False), ([{"age": 24 * 8}, {"age": 24 * 6}], True),
                              ([{"branch": "topic"}], False), ([{"head": 2}], False), ([{"expired": True}], False),
                              ([{"conclusion": "failure"}], False), ([{"name": "lean-" + "b" * 40}], False),
                              ([{"event": "pull_request"}], False), ([{"event": "schedule", "age": 24 * 5}], True),
                              # newer runs that built nothing, and other artifacts of that name
                              ([{"age": 24 * 6}] + [{"name": "x"}] * 9 + [{"event": "pull_request", "head": 2}] * 150, True)):
            with self.subTest(offers=offers[:9]):
                self.github.rows.clear()
                self.github.runs.clear()
                for offer in offers:
                    self.github.offer(b"x", **offer)
                out = self.shell(step, self.main, PATH=f"{stub.parent}:{os.environ['PATH']}")
                self.assertEqual(out.get("saved") == "true", saved, self.log)


if __name__ == "__main__":
    unittest.main()
