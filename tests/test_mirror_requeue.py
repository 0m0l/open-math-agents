"""The shell mock's requeue protocol, without opening loopback sockets."""
import io
import json
import os
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]


class MirrorRequeueMock(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.site = Path(self.tmp.name)
        with patch.dict(os.environ, {"MOCK_SITE": str(self.site), "MOCK_PORT_FILE": ""}), \
             patch.object(sys, "argv", ["mock_site.py", "0"]), \
             patch("http.server.HTTPServer") as server:
            self.handler = runpy.run_path(str(ROOT / "tests/mock_site.py"))["H"]
            server.return_value.serve_forever.assert_called_once()
        self.identity = dict(seq=1, claim="claim-a", hzKeyId="key-a", hzSeq=47, acceptedAt="2026-12-23T00:00:00Z")
        self.publish(self.identity)

    def publish(self, identity):
        (self.site / "mirror_pending.json").write_text(json.dumps([dict(seq=1, acceptance=identity)]))

    def post(self, body):
        request = object.__new__(self.handler)
        request.path = "/api/queue"
        raw = json.dumps({"oidc": "test-oidc", **body}).encode()
        request.headers = {"Content-Length": str(len(raw))}
        request.rfile = io.BytesIO(raw)
        result = []
        request.send = lambda status, value: result.extend((status, value))
        request.do_POST()
        return result

    def report(self, identity=None):
        return self.post(dict(action="mirror_requeue", seqs=[1], acceptances=[identity or self.identity],
                              reason="already_proved:twin beta is on main"))

    def test_requeue_identity_replay_and_new_acceptance(self):
        for field in ({"claim": "other"}, {"hzKeyId": "other"}, {"hzSeq": 48}, {"acceptedAt": "later"}):
            self.assertEqual(self.report({**self.identity, **field}), [200, dict(ok=True, updated=0)])
        self.assertEqual(self.report(), [200, dict(ok=True, updated=1)])
        self.assertEqual(self.report(), [200, dict(ok=True, updated=0)])
        self.assertEqual(self.post(dict(action="mirror_pending", limit=10))[1]["files"], [])
        entries = [json.loads(line) for line in (self.site / "mirror_requeued.log").read_text().splitlines()]
        self.assertEqual(entries[-2]["queueReason"], "already proved: twin beta is on main")
        newer = {**self.identity, "claim": "claim-b", "hzSeq": 48}
        self.publish(newer)
        self.assertEqual(self.report(), [200, dict(ok=True, updated=0)])
        self.assertEqual(len(self.post(dict(action="mirror_pending", limit=10))[1]["files"]), 1)
        self.assertEqual(self.report(newer), [200, dict(ok=True, updated=1)])

    def test_failed_report_stays_pending_then_retries(self):
        (self.site / "mirror_requeue_fail").touch()
        self.assertEqual(self.report()[0], 503)
        self.assertEqual(len(self.post(dict(action="mirror_pending", limit=10))[1]["files"]), 1)
        (self.site / "mirror_requeue_fail").unlink()
        self.assertEqual(self.report(), [200, dict(ok=True, updated=1)])

    def test_switches_invalid_identity_and_completed_mirror(self):
        self.assertEqual(self.post(dict(action="mirror_requeue", seqs=[1], reason="test"))[0], 400)
        for marker, code in (("mirror_off", 404), ("mirror_kill", 409)):
            (self.site / marker).touch()
            self.assertEqual(self.report()[0], code)
            (self.site / marker).unlink()
        self.assertEqual(self.post(dict(action="mirrored", seqs=[1], mirror_sha="a" * 40))[0], 200)
        self.assertEqual(self.report(), [200, dict(ok=True, updated=0)])


if __name__ == "__main__":
    unittest.main()
