"""Exercise the loopback mock's GitHub handler without opening a socket."""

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
BASE, LIVE = "a" * 40, "b" * 40


class NoSocketServer:
    def __init__(self, address, handler):
        self.server_address = address

    def serve_forever(self):
        pass


class MockGithub(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.state = Path(self.tmp.name)
        with patch.dict(os.environ, {"MOCK_SITE": self.tmp.name, "MOCK_PORT_FILE": "", "MOCK_THREADS": "0"}), \
                patch.object(sys, "argv", ["mock_site.py", "0"]), \
                patch("http.server.HTTPServer", NoSocketServer), patch("http.server.ThreadingHTTPServer", NoSocketServer):
            self.handler_class = runpy.run_path(str(ROOT / "tests/mock_site.py"))["H"]

    def get(self, url):
        handler = self.handler_class.__new__(self.handler_class)
        handler.path, handler.command, handler.headers = url, "GET", {}
        handler.wfile = io.BytesIO()
        response = {"headers": {}}
        handler.send_response = lambda code: response.update(code=code)
        handler.send_header = lambda key, value: response["headers"].update({key.lower(): value})
        handler.end_headers = lambda: None
        handler.do_GET()
        response["body"] = json.loads(handler.wfile.getvalue())
        return response

    def test_compare_page_two_and_recorded_query(self):
        body = {"status": "ahead", "merge_base_commit": {"sha": BASE}, "behind_by": 0, "ahead_by": 2}
        (self.state / "github_compare.json").write_text(json.dumps(body))
        path = f"/repos/fixture/repo/compare/{BASE}...{LIVE}"
        response = self.get(path + "?per_page=1&page=2")
        self.assertEqual(response["code"], 200)
        self.assertEqual(response["body"], body)
        self.assertEqual(json.loads((self.state / "github_requests.log").read_text()),
                         {"path": path, "query": {"per_page": "1", "page": "2"}})

    def test_commits_page(self):
        body = [{"sha": LIVE, "parents": [{"sha": BASE}]}]
        (self.state / "github_commits.json").write_text(json.dumps(body))
        response = self.get(f"/repos/fixture/repo/commits?sha={LIVE}&per_page=100")
        self.assertEqual(response["code"], 200)
        self.assertEqual(response["body"], body)

    def test_rate_limit_status_and_headers(self):
        (self.state / "github_headers.json").write_text(json.dumps({"Retry-After": "60", "x-ratelimit-reset": "1800000000"}))
        for code in (403, 429):
            with self.subTest(code=code):
                (self.state / "github_status").write_text(str(code))
                response = self.get(f"/repos/fixture/repo/compare/{BASE}...{LIVE}?per_page=1&page=2")
                self.assertEqual(response["code"], code)
                self.assertEqual(response["headers"]["retry-after"], "60")
                self.assertEqual(response["headers"]["x-ratelimit-reset"], "1800000000")

    def test_unbounded_invalid_or_duplicated_queries_rejected(self):
        compare = f"/repos/fixture/repo/compare/{BASE}...{LIVE}"
        for query in ("", "per_page=1", "per_page=1&page=1", "per_page=100&page=2",
                      "per_page=1&page=2&page=2", "per_page=1&page=2&extra=1"):
            with self.subTest(query=query):
                self.assertEqual(self.get(compare + "?" + query)["code"], 400)
        for query in (f"sha={LIVE}", f"sha={LIVE}&per_page=200", f"sha={LIVE}&per_page=100&page=2",
                      f"sha={LIVE}&sha={LIVE}&per_page=100", "sha=main&per_page=100"):
            with self.subTest(query=query):
                self.assertEqual(self.get("/repos/fixture/repo/commits?" + query)["code"], 400)

    def test_site_get_behavior_unchanged(self):
        response = self.get("/api/queue")
        self.assertEqual((response["code"], response["body"]), (200, {"live": False}))
        self.assertFalse((self.state / "github_requests.log").exists())
        self.assertEqual(self.get("/oidc")["body"], {"value": "test-oidc"})


if __name__ == "__main__":
    unittest.main()
