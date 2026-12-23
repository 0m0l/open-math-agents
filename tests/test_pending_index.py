import contextlib
import importlib.util
import io
import json
import re
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock


tool = Path(__file__).resolve().parents[1] / "tools/pending_index.py"
spec = importlib.util.spec_from_file_location("pending_index", tool)
index = importlib.util.module_from_spec(spec)
spec.loader.exec_module(index)
NOW = 1795934400


def pr(n, *, at=NOW, state="OPEN", by="solver", kind="User", labels=(), more=False):
    return {"number": n, "fullDatabaseId": 5000000000+n, "state": state, "title": f"proof: p-{n}", "createdAt": index.utc(NOW - 300),
            "updatedAt": index.utc(at), "headRefOid": f"{n:040x}", "author": {"login": by, "__typename": kind} if by else None,
            "labels": {"nodes": [{"name": name} for name in labels], "pageInfo": {"hasNextPage": more}}}


def page(nodes, after=None):
    return {"nodes": nodes, "pageInfo": {"hasNextPage": after is not None, "endCursor": after}}


class Pages:
    def __init__(self, *expected):
        self.expected = list(expected)
        self.label_reads = []

    def page(self, full, after):
        want, cursor, reply = self.expected.pop(0)
        if (want, cursor) != (full, after):
            raise AssertionError((want, cursor, full, after))
        if isinstance(reply, Exception):
            raise reply
        return reply

    def review_label(self, number):
        self.label_reads.append(number)
        return True


class PendingIndexTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.db_path = Path(self.temp.name) / "cache"
        self.output = Path(self.temp.name) / "open_all.jsonl"
        self.db = index.open_index(self.db_path, "example/test")

    def tearDown(self):
        self.db.close()

    def rows(self):
        index.write_rows(self.db, self.output)
        return [json.loads(s) for s in self.output.read_text().splitlines()]

    def test_graphql_census_and_delta(self):
        # Exercise the query builder that the Pages fixture bypasses.
        api = index.GitHub("example/test", Path(self.temp.name))
        rows = page([pr(1)])
        reply = {"data": {"repository": {"pullRequests": rows}, "rateLimit": {"remaining": 120}}}
        for full, order in [(True, "CREATED_AT"), (False, "UPDATED_AT")]:
            api.request = Mock(return_value=reply)
            self.assertEqual(api.page(full, "next"), rows)
            api.request.assert_called_once()
            self.assertEqual(api.request.call_args.args, ("graphql", "--input", "-"))
            body = json.loads(api.request.call_args.kwargs["body"])
            self.assertEqual(body["variables"], {"owner": "example", "repo": "test", "after": "next"})
            query = body["query"]
            self.assertRegex(query, r"\bowner\s*:\s*\$owner\b")
            self.assertRegex(query, r"\bname\s*:\s*\$repo\b")
            args = re.search(r"\bpullRequests\s*\(([^)]*)\)", query)[1]
            self.assertRegex(args, r"after\s*:\s*\$after\b")
            self.assertRegex(args, rf"field\s*:\s*{order}\b")
            self.assertRegex(args, r"direction\s*:\s*DESC\b")
            if full:
                self.assertRegex(args, r"states\s*:\s*OPEN\b")
            else:
                self.assertNotIn("states", args)  # closed and merged PRs must reach the delta
            fields = re.sub(r"\([^)]*\)", "", query)  # repository's name argument isn't the label field
            for field in ("id", "number", "fullDatabaseId", "state", "title", "headRefOid", "baseRefName",
                          "createdAt", "updatedAt", "author", "login", "__typename", "labels", "name",
                          "endCursor", "hasNextPage", "remaining"):
                self.assertRegex(fields, rf"\b{field}\b")
        self.assertEqual(api.remaining, 120)
        api.request.return_value = dict(reply, errors=[{"message": "partial result"}])
        with self.assertRaises(index.Deferred):
            api.page(False, None)
        reply["data"]["rateLimit"]["remaining"] = 119
        api.request.return_value = reply
        with self.assertRaises(index.Deferred):
            api.page(False, None)

    def test_optional_file_lookup_budget(self):
        # Simultaneous filings with GitHub IDs in reverse PR order. Leave each lookup
        # unresolved so each scenario starts with all 301 candidates.
        rows = [dict(pr(n), id=str(n), fullDatabaseId=302-n, title="unnamed", baseRefName="main")
                for n in range(1, 302)]
        index.apply_page(self.db, "live", None, page(rows))
        api = index.GitHub("example/test", Path(self.temp.name))

        def lookups(start, remaining, elapsed=0):
            batches = []

            def request(*args, body, timeout, attempts):
                self.assertEqual(args, ("graphql", "--input", "-"))
                self.assertEqual((timeout, attempts), (8, 1))
                payload = json.loads(body)
                self.assertRegex(payload["query"], r"\bnodes\s*\(\s*ids\s*:\s*\$ids\b")
                ids = payload["variables"]["ids"]
                batches.append([int(node) for node in ids])
                clock.return_value = elapsed
                return {"data": {"nodes": [None] * len(ids), "rateLimit": {"remaining": remaining}}}

            api.remaining = start
            api.request = request
            with unittest.mock.patch.object(index.time, "monotonic", return_value=0) as clock:
                index.refresh_file_titles(self.db, api)
            return batches

        oldest = list(range(301, 266, -1))
        newest = [list(range(n, n+35)) for n in range(1, 246, 35)]
        self.assertEqual(lookups(199, 199), [])
        self.assertEqual(lookups(200, 199), [oldest])
        self.assertEqual(lookups(200, 200, elapsed=18), [oldest])  # under 8 seconds left
        self.assertEqual(lookups(200, 200), [oldest, *newest])

    def test_resume_and_catch_up(self):
        api = Pages((True, None, page([pr(1), pr(2), pr(3)], "p2")),
                    (True, "p2", index.Deferred("budget reserved")))
        with self.assertRaises(index.Deferred):
            index.refresh(self.db, api, NOW)
        self.assertIsNone(index.meta(self.db, "watermark"))
        self.assertEqual(self.rows(), [])
        self.db.close()
        self.db = index.open_index(self.db_path, "example/test")
        api = Pages((True, "p2", page([pr(4, by=None)])),
                    (False, None, page([pr(2, at=NOW+10, state="MERGED"), pr(5, at=NOW+5, kind="Bot", more=True)])))
        index.refresh(self.db, api, NOW+15)
        self.assertFalse(api.expected)
        self.assertEqual(api.label_reads, [5])
        rows = self.rows()
        self.assertEqual([r["number"] for r in rows], [5, 4, 3, 1])
        self.assertEqual(rows[0]["by"], "solver[bot]")
        self.assertEqual(rows[0]["head"], f"{5:040x}")
        self.assertTrue(rows[0]["review"])
        self.assertIsNone(rows[1]["by"])

    def test_changes_at_the_boundary_and_failed_window(self):
        index.refresh(self.db, Pages((True, None, page([pr(1), pr(2)])), (False, None, page([]))), NOW)
        original = self.rows()
        changes = [pr(3, at=NOW-120, by="helper[bot]", kind="Bot", labels=["needs-human-review"], more=True)]
        api = Pages((False, None, page(changes, "p2")), (False, "p2", index.Deferred("503")))
        with self.assertRaises(index.Deferred):
            index.refresh(self.db, api, NOW+900)
        self.assertEqual(index.meta(self.db, "watermark"), str(NOW))
        self.assertEqual(self.rows(), original)

        updated = dict(pr(1, at=NOW-120), title="revised title")
        api = Pages((False, None, page(changes,"p2")),
                    (False, "p2", page([updated, pr(2, at=NOW-120, state="CLOSED"), pr(7, at=NOW-121)], "older")))
        index.refresh(self.db, api, NOW+900)
        self.assertFalse(api.expected)
        self.assertFalse(api.label_reads)
        rows = self.rows()
        self.assertEqual([r["number"] for r in rows], [3, 1])
        self.assertEqual(rows[0]["by"], "helper[bot]")
        self.assertEqual(rows[1]["title"], "revised title")

        api = Pages((False, None, page([pr(2, at=NOW+900), pr(3, at=NOW+900, state="MERGED")])))
        index.refresh(self.db, api, NOW+1800)
        self.assertEqual([r["number"] for r in self.rows()], [2, 1])

    def test_periodic_census_keeps_the_live_feed_during_reconciliation(self):
        index.refresh(self.db, Pages((True, None, page([pr(1), pr(99)])), (False, None, page([]))), NOW)
        later = NOW + 4*3600
        api = Pages((False, None, page([pr(2, at=later)])),
                    (True, None, page([pr(2), pr(1)], "p2")),
                    (True, "p2", index.Deferred("paused")))
        with contextlib.redirect_stderr(io.StringIO()):
            index.refresh(self.db, api, later)
        self.assertEqual([r["number"] for r in self.rows()], [99, 2, 1])
        api = Pages((False, None, page([pr(3, at=later+30)])),
                    (True, "p2", page([])),
                    (False, None, page([pr(3, at=later+30)])))
        index.refresh(self.db, api, later+60)
        self.assertEqual([r["number"] for r in self.rows()], [3, 2, 1])
        self.assertFalse(api.expected)

    def test_simultaneous_openings_keep_github_order(self):
        first = dict(pr(1), fullDatabaseId=5000000002)
        second = dict(pr(2), fullDatabaseId=5000000001)
        index.refresh(self.db, Pages((True, None, page([first, second])), (False, None, page([]))), NOW)
        self.assertEqual([r["number"] for r in self.rows()], [1, 2])

    def test_unfinished_cursor_does_not_advance(self):
        index.refresh(self.db, Pages((True, None, page([pr(1)])), (False, None, page([]))), NOW)
        for malformed in (page([], "more"), {"nodes":[pr(2)],"pageInfo":{"hasNextPage":True,"endCursor":None}}):
            with self.assertRaises(ValueError):
                index.refresh(self.db, Pages((False, None, malformed)), NOW+900)
            self.assertEqual(self.rows()[0]["number"],1)
            self.assertEqual(index.meta(self.db,"watermark"),str(NOW))

    def test_nonstandard_titles_follow_verified_single_file_revisions(self):
        rows = [dict(pr(n), id=str(n), baseRefName="main", title="A new submission") for n in range(1, 9)]
        rows[0]["title"] = "Proof: problem-1"
        rows[1]["baseRefName"] = "other"
        index.refresh(self.db, Pages((True, None, page(rows)), (False, None, page([]))), NOW)
        api = Mock(remaining=1000)
        def files(node_ids):
            reply = []
            for node in node_ids:
                row = rows[int(node)-1]
                path = "statements/id.lean" if node == "4" else "proofs/id.lean"
                if node == "6":
                    path = "notes/id.lean"
                reply.append(dict(row, headRefOid="0"*40 if node == "8" else row["headRefOid"],
                                  changedFiles=2 if node == "5" else 1,
                                  files={"nodes": [{"path":path, "changeType":"MODIFIED" if node in ("3","4") else "ADDED"}]}))
            return reply
        api.files.side_effect = files
        index.refresh_file_titles(self.db, api)
        self.assertEqual(set(api.files.call_args.args[0]), {"3","4","5","6","7","8"})
        self.assertEqual([r["number"] for r in self.rows() if r["title"] == "id"], [7,3])
        api.files.reset_mock()
        index.refresh_file_titles(self.db, api)
        api.files.assert_called_once_with(["8"])

        # Edit the title on one head, revise another and close a third. A stale
        # cached path or an unavailable GitHub lookup must never overwrite these.
        changes = [dict(rows[2], title="proof: renamed"), dict(rows[6], headRefOid="a"*40), dict(rows[3], state="CLOSED")]
        index.refresh(self.db, Pages((False, None, page(changes))), NOW+10)
        api.remaining = 119
        api.files.reset_mock()
        index.refresh_file_titles(self.db, api)
        api.files.assert_not_called()
        api.remaining = 1000
        api.files.side_effect = index.Deferred("file lookup unavailable")
        with contextlib.redirect_stderr(io.StringIO()):
            index.refresh_file_titles(self.db, api)
        published = {r["number"]: r["title"] for r in self.rows()}
        self.assertNotIn(4, published)
        self.assertEqual(published[3], "proof: renamed")
        self.assertEqual(published[7], "A new submission")

    def test_review_label_reads_the_issue_not_the_pull_request(self):
        # pulls/<n> would make GitHub compute the pull request's mergeability (a test merge): the issue's labels instead
        api = index.GitHub("example/test", Path(self.temp.name))
        calls = []

        def run(cmd, **_):
            calls.append(cmd[4:])
            return Mock(returncode=0, stdout=self.reply, stderr="")
        with unittest.mock.patch.object(index.subprocess, "run", side_effect=run):
            self.reply = "false\ntrue\n"
            self.assertIs(api.review_label(9), True)
            self.reply = "false\n"
            self.assertIs(api.review_label(9), False)
            for reply in ("", "false\n{}\n"):
                self.reply = reply
                with self.assertRaises(index.Deferred):
                    api.review_label(9)
        self.assertEqual(calls[0][:3], ["api", "repos/example/test/issues/9/labels?per_page=100", "--paginate"])
        self.assertFalse(any("pulls/" in arg for call in calls for arg in call))


if __name__ == "__main__":
    unittest.main()
