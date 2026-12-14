"""Offline by construction. Run python3 -I tests/test_research_snapshot.py."""
import gzip
import io
import json
import runpy
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

snapshot = runpy.run_path(str(Path(__file__).resolve().parents[1] / "public/research-data/snapshot.py"))
commit = "b" * 40


class Reply(io.BytesIO):
    status = 200
    headers = {"Content-Encoding": "gzip"}


class ResearchSnapshot(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dest = Path(tmp.name) / "new"
        self.responses = {
            "main": {"object": {"sha": commit}},
            "solved": {"count": 1, "solved": [{"problem_id": "P", "outcome": "pending"}]},
            "returns": {"schema": "lts.returns.v1", "rows": [{"problem_id": "P", "total": 9}]},
            "open_review.json": {"confirmed": {}, "flagged": {}},
            "community_review.json": {"flagged": {}, "known": {}},
        }
        def fake(request, timeout):
            if isinstance(request, str):
                self.assertEqual(request, "https://api.github.com/repos/lefttosolve2/open-math-agents/git/ref/heads/main")
                return io.BytesIO(json.dumps(self.responses["main"]).encode())
            self.assertNotIn("Authorization", request.headers)
            body = self.responses[request.full_url.split("/")[-1]]
            if not isinstance(body, bytes):
                body = json.dumps(body).encode()
            return Reply(gzip.compress(body))

        stub = patch.dict(snapshot["capture"].__globals__, {"urlopen": fake})
        stub.start()
        self.addCleanup(stub.stop)

    def test_pinned_capture_and_tamper(self):
        snapshot["capture"](self.dest)
        manifest = json.loads((self.dest / "manifest.json").read_text())
        self.assertEqual(len(manifest["files"]), 4)
        self.assertIn(commit, manifest["files"]["open_review.json"]["url"])
        self.responses.clear()
        snapshot["verify"](self.dest)
        (self.dest / "solved.json").write_text("{}")
        with self.assertRaises(ValueError):
            snapshot["verify"](self.dest)

    def test_site_only(self):
        del self.responses["main"]
        snapshot["capture"](self.dest, site_only=True, without_returns=True)
        self.assertEqual({p.name for p in self.dest.iterdir()}, {"manifest.json", "solved.json"})
        snapshot["verify"](self.dest)
        with self.assertRaises(FileExistsError):
            snapshot["capture"](self.dest, site_only=True)

    def test_bad_data_leaves_no_snapshot(self):
        for bad in (b"<html>not available</html>", b"{", b'{"a":NaN}', {"count": 3, "solved": []}, {"count": 0, "solved": []}, {"count": True, "solved": [{"problem_id":"P","outcome":"open"}]}):
            self.responses["solved"] = bad
            with self.assertRaises(ValueError):
                snapshot["capture"](self.dest)
            self.assertEqual(list(self.dest.parent.iterdir()), [])

    def test_no_partial_success_on_last_file(self):
        self.responses["community_review.json"] = {"error": "temporarily unavailable"}
        with self.assertRaises(ValueError):
            snapshot["capture"](self.dest)
        self.assertFalse(self.dest.exists())

    def test_empty_returns_do_not_masquerade_as_data(self):
        self.responses["returns"]["rows"] = []
        with self.assertRaises(ValueError):
            snapshot["capture"](self.dest)
        self.assertFalse(self.dest.exists())

    def test_bad_revision(self):
        with self.assertRaises(ValueError):
            snapshot["capture"](self.dest, commit="../unexpected")
        self.assertFalse(self.dest.exists())

    def test_limit_applies_after_decompression(self):
        with patch.dict(snapshot["capture"].__globals__, {"LIMIT": 8}):
            with self.assertRaises(ValueError):
                snapshot["capture"](self.dest)
        self.assertFalse(self.dest.exists())


if __name__ == "__main__":
    unittest.main()
