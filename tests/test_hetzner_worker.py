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
import ssl
import subprocess
import tempfile
import threading
import unittest
from unittest.mock import Mock, call, patch
from urllib.parse import parse_qs, urlsplit
from urllib.error import HTTPError, URLError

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


class ClientCertificate(unittest.TestCase):
    def test_https_requires_a_private_certificate_file(self):
        with tempfile.TemporaryDirectory() as d:
            pem = Path(d) / "client.pem"
            with patch.dict(os.environ, HZ_CLIENT_PEM=str(pem)):
                for mode in (None, 0o644):
                    if mode:
                        pem.touch()
                        pem.chmod(mode)
                    with self.assertRaisesRegex(ValueError, "HZ_CLIENT_PEM"):
                        slot.Site("https://example.test", "secret")
                pem.chmod(0o600)
                with self.assertRaises(ssl.SSLError):
                    slot.Site("https://example.test", "secret")
                with patch.object(ssl.SSLContext, "load_cert_chain") as load:
                    slot.Site("https://example.test", "secret")
                    load.assert_called_once_with(pem, password=b"")
                    slot.Site("http://localhost:9000", "secret")
                    self.assertEqual(load.call_count, 1)


class Renewal(unittest.TestCase):
    def setUp(self):
        self.now = 1000
        for name in ("time", "monotonic"):
            clock = patch.object(slot.time, name, side_effect=lambda: self.now)
            clock.start()
            self.addCleanup(clock.stop)
        stop = patch.object(slot, "STOP", threading.Event())
        stop.start()
        self.addCleanup(stop.stop)
        with patch.object(slot, "private_file", return_value="fixture.pem"), patch.object(ssl.SSLContext, "load_cert_chain"):
            self.site = slot.Site("https://example.test", "secret")
        self.site.opener.open = Mock()
        self.finished = Mock()
        self.finished.wait.side_effect = self.advance
        self.lease = slot.Lease(1_600_000)
        self.ref = dict(seq=12, lease=JOB["lease"])

    def advance(self, delay):
        self.now += delay
        return False

    def http(self, status, body=b"", headers=None):
        return HTTPError("https://example.test/api/pool/renew", status, "error", headers or {}, io.BytesIO(body))

    def reply(self, body=b'{"ok":true,"until":1700000}'):
        stream = io.BytesIO(body)
        stream.status = 200
        return stream

    def run_renew(self, *answers):
        self.site.opener.open.side_effect = answers
        self.lease.renew(self.site, self.ref, self.finished)

    def test_transient_recovery_same_lease_and_retry_after(self):
        self.run_renew(URLError(TimeoutError()), self.http(503, headers={"Retry-After": "30"}),
                       self.http(503, b'{"error":"temporarily_unavailable"}'), self.reply())
        self.assertEqual(self.finished.wait.call_args_list, [call(1), call(30), call(7)])
        self.assertEqual(self.site.opener.open.call_count, 4)
        for args, kwargs in self.site.opener.open.call_args_list:
            self.assertEqual(json.loads(args[0].data), self.ref)
            self.assertEqual(args[0].full_url, "https://example.test/api/pool/renew")
        self.assertEqual(self.lease.left(), 662)

    def test_verdict_permanent_failure_never_retried(self):
        for error in (self.http(401), self.http(403), self.http(409), self.http(400),
                      self.http(503, b'{"error":"pool_stopped"}', {"Retry-After": "30"}),
                      self.reply(b'{"ok":false}'), URLError(ssl.SSLCertVerificationError())):
            with self.subTest(error=error), patch.object(slot.STOP, "wait") as wait:
                self.site.opener.open.reset_mock()
                self.site.opener.open.side_effect = [error, self.reply()]
                with self.assertRaises((slot.Refused, slot.Fault, URLError)):
                    self.lease.deliver(self.site, self.ref)
                self.site.opener.open.assert_called_once()
                wait.assert_not_called()

    def test_verdict_deadline_and_stop(self):
        self.now = 1600 - 30 - slot.REQUEST_SECONDS - 5
        self.site.opener.open.side_effect = [self.http(429, headers={"Retry-After": "30"}), self.reply()]
        with patch.object(slot.STOP, "wait") as wait, self.assertRaises(slot.Fault):
            self.lease.deliver(self.site, self.ref)
        wait.assert_not_called()
        self.site.opener.open.assert_called_once()
        self.site.opener.open.reset_mock()
        self.site.opener.open.side_effect = [self.http(504), self.reply()]
        with patch.object(slot.STOP, "wait", return_value=True) as wait, self.assertRaises(slot.Fault):
            self.lease.deliver(self.site, self.ref)
        wait.assert_called_once_with(1)
        self.site.opener.open.assert_called_once()

    def test_verdict_retries_bounded(self):
        self.site.opener.open.side_effect = [TimeoutError() for _ in range(4)] + [self.reply()]
        with patch.object(slot.STOP, "wait", side_effect=self.advance) as wait, self.assertRaises(TimeoutError):
            self.lease.deliver(self.site, self.ref)
        self.assertEqual(wait.call_args_list, [call(1), call(3), call(7)])
        self.assertEqual(self.site.opener.open.call_count, 4)

    def test_claim_never_retried(self):
        self.site.opener.open.side_effect = [self.http(503, headers={"Retry-After": "30"}), self.reply()]
        with self.assertRaises(slot.Fault):
            slot.cycle(self.site, "hz1", IMAGE, None)
        self.site.opener.open.assert_called_once()

    def test_permanent_errors_and_invalid_renewals_stop(self):
        for error in (self.http(401), self.http(403), self.http(409), self.http(503),
                      self.http(503, b'{"error":"pool_stopped"}', {"Retry-After": "5"}),
                      self.http(503, b"garbled", {"Retry-After": "5"}),
                      URLError(ssl.SSLCertVerificationError()), self.reply(b'{"ok":false}'),
                      self.reply(b'{"ok":true,"until":999999}'), self.reply(b'{"ok":true,"until":1e99}')):
            with self.subTest(error=error):
                self.site.opener.open.reset_mock()
                with self.assertRaises((slot.Refused, slot.Fault, URLError)):
                    self.run_renew(error, self.reply())
                self.site.opener.open.assert_called_once()
                self.finished.wait.assert_not_called()
                self.assertEqual(self.lease.left(), 600)

    def test_retry_exhaustion_and_no_deadline_extension(self):
        with self.assertRaises(slot.Busy):
            self.run_renew(*(self.http(502) for _ in range(4)), self.reply())
        self.assertEqual(self.site.opener.open.call_count, 4)
        self.assertEqual(self.finished.wait.call_args_list, [call(1), call(3), call(7)])
        self.assertEqual(self.lease.left(), 589)

    def test_expiry_budget_before_sleep_and_after_response(self):
        self.now = 1600 - slot.RENEW_MARGIN - 1
        with self.assertRaises(slot.Fault):
            self.run_renew(ConnectionResetError(), self.reply())
        self.finished.wait.assert_not_called()
        def late(*args, **kwargs):
            self.now = 1601
            return self.reply()
        self.site.opener.open.side_effect = late
        with self.assertRaises(slot.Fault):
            self.lease.renew(self.site, self.ref, self.finished)
        self.assertLess(self.lease.left(), 0)

    def test_stop_or_completion_interrupts_backoff(self):
        self.finished.wait.side_effect = lambda _: True
        self.run_renew(self.http(504), self.reply())
        self.assertEqual(self.lease.left(), 600)
        self.site.opener.open.assert_called_once()
        self.finished.wait.side_effect = lambda _: slot.STOP.set()
        with self.assertRaises(slot.Fault):
            self.run_renew(self.http(504), self.reply())
        self.assertEqual(self.site.opener.open.call_count, 2)

    def test_clock_rollback_never_extends_lease(self):
        with patch.object(slot.time, "time", return_value=0):
            self.now = 1200
            self.run_renew(self.reply())
            self.assertEqual(self.lease.left(), 500)
            self.now = 1700
            with self.assertRaises(slot.Fault):
                self.run_renew(self.reply())
            self.site.opener.open.assert_called_once()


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
        with patch.object(slot, "private_file", return_value="fixture.pem"), patch.object(ssl.SSLContext, "load_cert_chain"):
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
            self.assertEqual(auth, "Bearer secret")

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

    def test_verdict_delivery_resends_identical_signed_bytes(self):
        attempts = []

        def responder(request, timeout):
            if request.full_url.endswith("/pool/verdict"):
                attempts.append(request.data)
                if len(attempts) == 1:
                    raise TimeoutError()
                if len(attempts) == 2:
                    raise HTTPError(request.full_url, 503, "busy", {"Retry-After": "30"}, io.BytesIO())
            return self.reply(request, timeout)

        self.site.opener.open = responder
        with patch.object(slot, "sandbox", return_value=("accept", "checked")), \
                patch.object(slot, "sign", wraps=slot.sign) as sign, \
                patch.object(slot.STOP, "wait", return_value=False) as wait:
            self.assertTrue(slot.cycle(self.site, "hz1", IMAGE, self.key))
        self.assertEqual(wait.call_args_list, [call(1), call(30)])
        self.assertEqual(len(attempts), 3)
        self.assertEqual(len(set(attempts)), 1)
        sign.assert_called_once()
        self.verify("accept", "checked")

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
    def test_real_lint_guarded_compilation_then_replay(self):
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
[[ $4 == -o ]]
grep -q '^#oma_guard proof OMA.solution @Foo.x' "$6"
grep -q '^theorem OMA.solution ' "$6"
if [[ $REPLAY_STATUS == 124 ]]; then exit 124; fi
echo 'compiled' > "$5"
python3 -I ../bin/fake_lean.py "$6" ../log
""")
            lake.chmod(0o700)
            for status, log, verdict in ((0, fake["NO_AXIOMS"], "accepted"),
                                         (0, "'OMA.solution' depends on axioms: [sorryAx]\n", "rejected"),
                                         (124, "", "rejected"),
                                         (1, fake["NO_AXIOMS"], "fault")):
                for name in ("OMAStatements", "OMAReductions"):
                    dest = fc / name
                    if dest.is_symlink():
                        dest.unlink()
                    elif dest.exists():
                        shutil.rmtree(dest)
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
