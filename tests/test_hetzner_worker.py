"""Offline verifier contract, signature and check.sh tests. python3 -I tests/test_hetzner_worker.py"""
import base64
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import threading
import unittest
from unittest.mock import patch
from urllib.parse import parse_qs, urlsplit
from urllib.error import HTTPError

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("slot", ROOT / "tools/hetzner_worker.py")
slot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(slot)
PATH = "proofs/a.R1.H2.R3.H4.lean"
IMAGE = "sha256:" + "4" * 64
BODY = "import OMAReductions.R_a_R1_H2_R3\n-- ✓\n".encode()
SHA = hashlib.sha256(BODY).hexdigest()
JOB = dict(seq=12, lease="b"*48, path=PATH, sha256=SHA, generation=15, previousSha256=None,
           worker="hz1", image=IMAGE, until=2**52)
OK = dict(file=PATH, verdict="accepted", reason="checked ✓", ok=True, replayed=True)


class Contract(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.key = self.work / "private"
        self.public = self.work / "public"
        subprocess.run(["openssl", "genpkey", "-algorithm", "ed25519", "-out", self.key], check=True)
        subprocess.run(["openssl", "pkey", "-in", self.key, "-pubout", "-out", self.public], check=True)
        self.requests = []
        self.renewed = threading.Event()
        self.responses = {"/api/files/" + SHA: BODY, "/api/pool/claim": {"job": JOB}}
        self.site = slot.Site("https://example.test", "secret")
        self.site.opener.open = self.reply

    def reply(self, request, timeout):
        url = urlsplit(request.full_url)
        query = parse_qs(url.query)
        self.requests.append((url.path, query, json.loads(request.data) if request.data else None,
                              request.get_header("Authorization")))
        if url.path == "/api/pool/renew":
            self.renewed.set()
        default = (dict(path=query["path"][0], generation=3, sha256=SHA) if url.path == "/api/catalogue"
                   else dict(ok=True, until=JOB["until"]))
        obj = self.responses.get(url.path, default)
        if isinstance(obj, int):
            raise HTTPError(request.full_url, obj, "error", {}, io.BytesIO())
        stream = io.BytesIO(obj if isinstance(obj, bytes) else json.dumps(obj).encode())
        stream.status = 200
        return stream

    def verify(self, result, reason):
        url, _, report, _ = self.requests[-1]
        self.assertEqual(url, "/api/pool/verdict")
        signature = self.work / "sig"
        signature.write_bytes(base64.b64decode(report.pop("signature"), validate=True))
        self.assertEqual(report, dict(result=result, reason=reason, lease=JOB["lease"], seq=12))
        message = self.work / "msg"
        message.write_bytes(json.dumps(["lts-verdict-v1", "hz1", JOB["lease"], 12, PATH, SHA,
                                        15, IMAGE, result, reason], separators=(",", ":"), ensure_ascii=False).encode())
        subprocess.run(["openssl", "pkeyutl", "-verify", "-rawin", "-pubin", "-inkey", self.public,
                        "-sigfile", signature, "-in", message], check=True, stdout=subprocess.DEVNULL)

    def test_check_cycle(self):
        podman = self.work / "podman"
        podman.write_text("""#!/usr/bin/env python3
from pathlib import Path
import os, sys
assert 'HZ_KEY_FILE' not in os.environ
args = sys.argv[1:]
assert args[-2:] == [%r, %r]
for option in ('--read-only', '--network=none', '--cap-drop=ALL', '--pull=never',
               '--security-opt=no-new-privileges', '--pids-limit=256', '--memory=12g'):
    assert option in args
mounts = [x for x in args if ':/opt/oma/' in x]
assert len(mounts) == 3 and all(m.endswith(':ro,Z') for m in mounts)
for mount in mounts:
    root = Path(mount.split(':')[0])
    assert len(list(root.iterdir())) == (2 if root.name == 'reductions' else 1)
    assert all(p.read_bytes() == %r for p in root.iterdir())
print(%r)
""" % (IMAGE[7:], PATH, BODY, json.dumps(OK)))
        podman.chmod(0o700)
        with patch.dict(os.environ, PATH=str(self.work)+os.pathsep+os.environ["PATH"], HZ_KEY_FILE=str(self.key)):
            self.assertTrue(slot.cycle(self.site, "hz1", IMAGE, self.key))
        self.verify("accept", OK["reason"])
        self.assertEqual([q for path, q, _, _ in self.requests if path == "/api/catalogue"],
                         [dict(path=[p], generation=["15"]) for p in
                          ["reductions/a.R1.H2.R3.lean", "reductions/a.R1.lean", "statements/a.lean"]])
        for url, q, body, auth in self.requests:
            self.assertEqual(auth, None if url == "/api/catalogue" else "Bearer secret")

    def test_blob_or_generation_mismatch_faults(self):
        self.responses["/api/files/" + SHA] = b"wrong bytes"
        with patch.object(slot, "sandbox") as sandbox, patch.object(slot.STOP, "wait"):
            slot.cycle(self.site, "hz1", IMAGE, self.key)
            self.verify("fault", "checker infrastructure failure")
            self.responses["/api/files/" + SHA] = BODY
            self.responses["/api/catalogue"] = dict(path="reductions/a.R1.H2.R3.lean", generation=16, sha256=SHA)
            slot.cycle(self.site, "hz1", IMAGE, self.key)
            self.verify("fault", "checker infrastructure failure")
            sandbox.assert_not_called()

    def test_pinned_incumbent_and_replacement_rules(self):
        old = b"-- Credit: First\n-- Source: Paper\ntheorem OMA.solution := " + b"a"*100
        sha = hashlib.sha256(old).hexdigest()
        self.responses["/api/files/" + sha] = old
        slot.stage(self.site, dict(JOB, previousSha256=sha), self.work)
        self.assertEqual((self.work / "proofs/.incumbent").read_bytes(), old)
        # Exercise the entrypoint with cgroup fixtures and a stub for Lean.
        tools = self.work / "tools"
        tools.mkdir()
        shutil.copy(ROOT / "tools/prooflen.py", tools)
        (tools / "check.sh").write_text('echo checked\n')
        (self.work / "template").mkdir()
        for name, value in (("cpu.max","200000 100000"), ("memory.max","1000000000"),
                            ("pids.max","256"), ("memory.swap.max","0")):
            (self.work / name).write_text(value)
        script = (ROOT / "tools/hetzner_check.sh").read_text().replace("/tmp", str(self.work))
        script = script.replace("/sys/fs/cgroup", ".").replace("/opt/oma", str(self.work))
        script = script.replace("/opt/formal-conjectures", str(self.work / "template"))
        for new, reason in ((old, "not_shorter"), (b"other", "missing_headers"), (old[:-30], None)):
            (self.work / PATH).chmod(0o600)
            (self.work / PATH).write_bytes(new)
            proc = subprocess.run(["bash", "-c", script, "entry", PATH], cwd=self.work, capture_output=True)
            if reason:
                self.assertEqual(slot.classify(proc.returncode, json.loads(proc.stdout), PATH), ("reject", reason))
            else:
                self.assertEqual((proc.returncode, proc.stdout), (0, b"checked\n"), proc.stderr)

    def test_renewal_loss_releases_and_does_not_sign(self):
        self.responses["/api/pool/renew"] = 409
        def check(root, image, path, lost):
            self.assertTrue(lost.wait(3))
            return "accept", "checked"
        with patch.object(slot, "sandbox", check), patch.object(slot, "sign") as sign:
            slot.cycle(self.site, "hz1", IMAGE, self.key, renewal=.05)
            sign.assert_not_called()
        self.assertEqual(self.requests[-1][0], "/api/pool/release")

    def test_renew_while_busy(self):
        def check(root, image, path, lost):
            self.assertTrue(self.renewed.wait(3))
            return "reject", "does not compile"
        with patch.object(slot, "sandbox", check):
            slot.cycle(self.site, "hz1", IMAGE, self.key, renewal=.05)
        self.verify("reject", "does not compile")

    def test_only_the_compile_deadline_gets_a_signed_resource_fault(self):
        for reason, expected in (("timeout: over 30 minutes", "resource_limit:lean_timeout"),
                                 ("timeout: interrupted", "checker infrastructure failure")):
            def check(root, image, path, lost):
                return slot.classify(1, dict(file=path, verdict="rejected", reason=reason), path)
            with patch.object(slot, "sandbox", check), patch.object(slot.STOP, "wait"):
                slot.cycle(self.site, "hz1", IMAGE, self.key)
            self.verify("fault", expected)

    def test_refusal_no_redirect_and_url_safety(self):
        for url in ("http://example.org", "https://alice:secret@example.org", "https://example.org/?bad"):
            with self.assertRaises(ValueError):
                slot.Site(url, "secret")
        for code, error in ((302, slot.Fault), (401, slot.Refused), (403, slot.Refused), (503, slot.Fault)):
            self.responses["/api/pool/claim"] = code
            with self.assertRaises(error):
                slot.cycle(self.site, "hz1", IMAGE, self.key)
        self.responses["/api/files/" + SHA] = 401
        with self.assertRaises(slot.Refused):
            self.site.blob(SHA)

    def test_bad_jobs_and_non_deterministic_failures(self):
        for changes in (dict(path="../x"), dict(path="proofs/../x.lean"), dict(image="latest"), dict(worker="other"),
                        dict(until=1), dict(lease=""), dict(seq=True), dict(sha256="0"), dict(generation=-1)):
            with self.assertRaises(slot.Fault):
                slot.validate({**JOB, **changes}, "hz1", IMAGE)
        for changes in (dict(file="proofs/b.lean"), dict(replayed=False), dict(ok=False)):
            with self.assertRaises(slot.Fault):
                slot.classify(0, {**OK, **changes}, PATH)
        for reason in ("does not compile (exit 137: killed)", "lint: lint took more than 120 seconds"):
            with self.assertRaises(slot.Fault):
                slot.classify(1, dict(file=PATH, verdict="rejected", reason=reason), PATH)
        missing = dict(file=PATH, verdict="rejected", reason="lint: missing", missingPrerequisite="reductions/a.R1.H2.R3.lean")
        self.assertEqual(slot.classify(1, missing, PATH), ("waiting", missing["missingPrerequisite"]))


class Replay(unittest.TestCase):
    def test_real_lint_compilation_replay_readback(self):
        fake = runpy.run_path(str(ROOT / "tests/test_check.py"))
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            fc = root / "fc"
            for name in ("tools", "data", "proofs", "reductions", "bin", "fc/.lake/build/lib/lean"):
                (root / name).mkdir(parents=True)
            for name in ("check.sh", "lint.py", "oma_guard.lean", "oma_audit.lean"):
                shutil.copy(ROOT / "tools" / name, root / "tools")
            git = ["git", "-C", fc]
            subprocess.run(git + ["init", "-q"], check=True)
            subprocess.run(git + ["-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                                  "commit", "--allow-empty", "--no-gpg-sign", "-qm", "pin"], check=True)
            pin = subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip()
            (fc / "lakefile.toml").touch()
            problem = dict(id="Foo.x", decl="Foo.x", module="FormalConjectures.Foo", kind="open")
            (root / "data/catalog.json").write_text(json.dumps(dict(meta=dict(upstreamCommit=pin), problems=[problem])))
            (root / "data/extra.json").write_text('{"problems":[{"id":"extra"}]}')
            reduction = "reductions/extra.R1.lean"
            (root / reduction).touch()
            lint = subprocess.run(["python3", "-I", "tools/lint.py", reduction, "data/catalog.json"],
                                  cwd=root, capture_output=True)
            self.assertEqual(json.loads(lint.stdout)["missingPrerequisite"], "statements/extra.lean")
            path = "proofs/Foo.x.lean"
            (root / path).write_text("import FormalConjectures.Foo\ntheorem OMA.solution : type_of% @Foo.x := by exact?\n")
            (root / "bin/fake_lean.py").write_text(fake["FAKE_LEAN_JSON"])
            lake = root / "bin/lake"
            lake.write_text("""#!/usr/bin/env bash
set -eu
if [[ $1 == build ]]; then exit 0; fi
if [[ $2 == leanchecker ]]; then
  [[ $3 == OMAHZSubmission && -s .lake/build/lib/lean/OMAHZSubmission.olean ]]
  exit "$REPLAY_STATUS"
fi
if [[ $4 == -o ]]; then
  cmp "$6" ../proofs/Foo.x.lean
  if [[ $REPLAY_STATUS == 124 ]]; then exit 124; fi
  echo 'compiled' > "$5"
  exit 0
fi
grep -q '^import OMAHZSubmission$' "$4"
grep -q '^#oma_guard proof OMA.solution @Foo.x' "$4"
python3 -I ../bin/fake_lean.py "$4" ../log
""")
            lake.chmod(0o700)
            for status, log, verdict in ((0, fake["NO_AXIOMS"], "accepted"),
                                         (0, "'OMA.solution' depends on axioms: [sorryAx]\n", "rejected"),
                                         (124, "", "rejected"),
                                         (1, fake["NO_AXIOMS"], "fault")):
                (fc / ".lake/build/lib/lean/OMAHZSubmission.olean").unlink(missing_ok=True)
                (root / "log").write_text(log)
                env = dict(os.environ, PATH=str(root / "bin") + os.pathsep + os.environ["PATH"],
                           OMA_FC=str(fc), OMA_REPLAY="1", REPLAY_STATUS=str(status))
                result = subprocess.run(["bash", "tools/check.sh", path], env=env, cwd=root, capture_output=True)
                self.assertTrue(result.stdout, result.stderr)
                report = json.loads(result.stdout)
                self.assertEqual(report["verdict"], verdict, (report, result.stderr))
                if verdict == "accepted":
                    self.assertIs(report["replayed"], True)
                if status == 124:
                    self.assertEqual(slot.classify(result.returncode, report, path),
                                     ("fault", "resource_limit:lean_timeout"))


if __name__ == "__main__":
    unittest.main()
