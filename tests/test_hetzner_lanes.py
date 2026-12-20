"""Operator CLI contract. No requests leave this process."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import hetzner_lanes as lanes


class Lanes(unittest.TestCase):
    def setUp(self):
        names = [*lanes.LANES, "proposals.yml", "physics-check.yml", "physics-merge.yml",
                 "biology.yml", "deploy-cloudflare.yml", "test.yml", "warm-lean-cache.yml"]
        self.items = {name: dict(id=i, path=".github/workflows/" + name, state="active")
                      for i, name in enumerate(names, 1)}
        self.repo = dict(id=lanes.REPO_ID, full_name=lanes.REPO, permissions=dict(admin=True),
                         pull_request_creation_policy="all")
        self.busy = {}
        self.writes = []
        self.apply = True

    def fake(self, path="", method="GET", *fields):
        if method != "GET":
            self.writes.append((method, path, *fields))
            if self.apply:
                if method == "PATCH":
                    self.repo["pull_request_creation_policy"] = "collaborators_only"
                elif method == "PUT":
                    self.items[path.split("/")[-2]]["state"] = "disabled_manually"
        if path == "":
            return self.repo
        if path == "/actions/workflows?per_page=100":
            return dict(total_count=len(self.items), workflows=list(self.items.values()))
        if method == "GET":
            wid = int(path.split("/")[3])
            status = path.split("status=")[1].split("&")[0]
            count = self.busy.get((wid, status), 0)
            return dict(total_count=count, workflow_runs=[dict(id=10)] if count else [])

    def invoke(self, *flags):
        out, err = StringIO(), StringIO()
        with patch.object(sys, "argv", ["lanes", *flags]), patch.object(lanes, "api", self.fake), \
             redirect_stdout(out), redirect_stderr(err):
            code = lanes.main()
        return code, json.loads(out.getvalue() or "{}"), err.getvalue()

    def test_default_does_not_mutate(self):
        code, result, _ = self.invoke()
        self.assertEqual(code, 1)
        self.assertFalse(result["drained"])
        self.assertEqual(self.writes, [])

    def test_allowlist_only_and_no_cancellation(self):
        self.busy[(self.items["batch-pr.yml"]["id"], "queued")] = 1401
        self.busy[(self.items["backlog.yml"]["id"], "in_progress")] = 1
        code, result, _ = self.invoke("--retire")
        self.assertEqual(code, 1)
        self.assertEqual(result["enabled"], [])
        self.assertEqual(result["busy"], {"batch-pr.yml": {"queued": 1401}, "backlog.yml": {"in_progress": 1}})
        self.assertEqual(self.writes, [("PUT", f"/actions/workflows/{name}/disable") for name in lanes.LANES])
        self.assertTrue(all(w["state"] == "active" for name, w in self.items.items() if name not in lanes.LANES))
        self.writes.clear()
        for status in ("waiting", "requested", "pending"):
            self.busy = {(1, status): 1}
            self.assertEqual(self.invoke()[0], 1)
        self.busy.clear()
        self.assertEqual(self.invoke("--retire")[0], 0)
        self.assertEqual(self.writes, [])

    def test_no_assumption_that_disable_succeeded(self):
        self.apply = False
        self.assertEqual(self.invoke("--retire")[0], 1)

    def test_missing_workflow_or_wrong_repo_fails_before_writes(self):
        self.items["proposals.yml"]["state"] = "disabled_manually"
        self.assertEqual(self.invoke("--retire")[0], 2)
        self.items["proposals.yml"]["state"] = "active"
        self.items.pop("check-proof.yml")
        self.assertEqual(self.invoke("--retire")[0], 2)
        self.repo["id"] = 1
        self.assertEqual(self.invoke("--restrict-prs")[0], 2)
        self.assertFalse(self.writes)

    def test_repository_policy_is_separate_and_verified(self):
        self.repo["permissions"] = {"admin": False}
        self.assertEqual(self.invoke("--restrict-prs")[0], 2)
        self.assertFalse(self.writes)
        self.repo["permissions"] = {"admin": True}
        self.apply = False
        self.assertEqual(self.invoke("--restrict-prs")[0], 2)
        self.apply = True
        code, result, warning = self.invoke("--restrict-prs")
        self.assertIn("ALL pull request types", warning)
        self.assertEqual(code, 0)
        self.assertEqual(result["pull_request_creation_policy"], "collaborators_only")
        self.assertEqual(self.invoke("--restrict-prs")[0], 0)
        self.assertEqual(self.writes, [("PATCH", "", "-f", "pull_request_creation_policy=collaborators_only")] * 2)
        with self.assertRaises(SystemExit):
            self.invoke("--retire", "--restrict-prs")


if __name__ == "__main__":
    unittest.main()
