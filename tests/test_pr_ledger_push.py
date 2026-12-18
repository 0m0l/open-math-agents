"""tools/pr_ledger_push.py against a fake writer store and a fake site that applies pr_ledger_put as
lib/acceptshadow.ts prLedgerPut / prLedgerRead do (a row replaced only by a strictly later through_at; sub_meta
'pr_ledger_through' never decreasing, set by every put; the ledger unknown while that is unset or > 60 min old).
No network, no Postgres: the reader and the poster are injected; psql and curl are mocked."""
import contextlib
from datetime import datetime, timedelta, timezone
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("pr_ledger_push", ROOT / "tools/pr_ledger_push.py")
plp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(plp)

NOW = datetime(2026, 12, 18, 22, 0, 0, tzinfo=timezone.utc)


def at(minutes_ago):
    return plp.iso_ms(NOW - timedelta(minutes=minutes_ago))


def parse(s):
    return plp.parse_iso(s)


class FakeSite:
    """The site's pr_ledger_put and prLedgerRead (lib/acceptshadow.ts), with a log of each put."""

    def __init__(self, fail_on=None, status=None):
        self.rows = {}        # path -> (filing_at, pr, through_at)
        self.meta = None      # sub_meta 'pr_ledger_through'
        self.puts = []        # (through_at, n rows, ledger known after the put)
        self.fail_on = fail_on or set()   # put indexes (0-based) answered 500
        self.status = status  # every put answered this status (e.g. 404)

    def known(self):
        return self.meta is not None and NOW - parse(self.meta) <= timedelta(minutes=60)

    def read(self, path):
        if not self.known():
            raise LookupError("pr_ledger_unknown")
        r = self.rows.get(path)
        return r[0] if r else None

    def post(self, body):
        assert body["action"] == "pr_ledger_put" and "oidc" not in body
        i = len(self.puts)
        if self.status:
            self.puts.append((body["through_at"], len(body["rows"]), self.known()))
            return self.status, {"error": "accept_shadow_disabled"}
        if i in self.fail_on:
            self.puts.append((body["through_at"], len(body["rows"]), self.known()))
            return 500, {"error": "internal"}
        t = parse(body["through_at"])
        assert t <= NOW + timedelta(minutes=5), "through_at ahead of now"
        assert len(body["rows"]) <= 2000 and len({r["path"] for r in body["rows"]}) == len(body["rows"])
        applied = 0
        for r in body["rows"]:
            assert plp.PATH_RE.match(r["path"])
            if r["filing_at"] is not None:
                assert type(r["pr"]) is int and r["pr"] > 0
            old = self.rows.get(r["path"])
            if old is None or t > parse(old[2]):
                self.rows[r["path"]] = (r["filing_at"], r["pr"] if r["filing_at"] else None, body["through_at"])
                applied += 1
        if self.meta is None or t > parse(self.meta):
            self.meta = body["through_at"]
        self.puts.append((body["through_at"], len(body["rows"]), self.known()))
        return 200, {"ok": True, "applied": applied, "throughAt": self.meta}


def store(rows, through):
    """A fake writer store: pr_ingest_pending rows (path, pr, filing_at) as the SQL's JSON (the SQL already reduces per
    path; here duplicates are left in so the tool's own reduction is tested too)."""
    def reader(sql):
        assert "merger_handoff.pr_ingest_pending" in sql and "merger_handoff.pr_ingest_state" in sql
        return json.dumps({"through_at": through, "rows": [{"path": p, "pr": n, "filing_at": f} for p, n, f in rows]})
    return reader


def quiet():
    return contextlib.redirect_stderr(io.StringIO())


class Ledger(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.state = os.path.join(self.dir.name, "state", "ledger.json")

    def tearDown(self):
        self.dir.cleanup()

    def go(self, reader, site, **kw):
        with quiet():
            return plp.run(reader, site.post, state_path=self.state, now=NOW, sleep=lambda s: None, **kw)

    def test_earliest_filing_per_path_one_put(self):
        site = FakeSite()
        rows = [("proofs/a.lean", 12, at(300)), ("proofs/a.lean", 10, at(400)), ("proofs/a.lean", 9, at(400)),
                ("statements/b.lean", 7, at(100)), ("bad/path.lean", 1, at(1)), ("proofs/c.lean", 0, at(1))]
        s = self.go(store(rows, at(5)), site)
        self.assertTrue(s["sent"])
        self.assertEqual(len(site.puts), 1)   # one chunk: no probe
        self.assertEqual(site.rows["proofs/a.lean"][:2], (at(400), 9))   # min filing_at, then the lower pr
        self.assertEqual(site.rows["statements/b.lean"][:2], (at(100), 7))
        self.assertNotIn("bad/path.lean", site.rows)
        self.assertNotIn("proofs/c.lean", site.rows)
        self.assertEqual(site.meta, at(5))
        self.assertEqual(site.read("proofs/a.lean"), at(400))
        self.assertIsNone(site.read("proofs/zzz.lean"))
        self.assertEqual(json.loads(Path(self.state).read_text())["open"], ["proofs/a.lean", "statements/b.lean"])

    def test_chunked_first_put_stays_unknown_until_complete(self):
        site = FakeSite()
        rows = [(f"proofs/p{i:03d}.lean", 100 + i, at(500 - i)) for i in range(7)]
        s = self.go(store(rows, at(2)), site, max_rows=2)
        self.assertEqual(s["chunks"], 4)
        # probe, then 4 chunks; before the last the site's ledger is never fresh (unset, then 2000-01-01 + 1 ms)
        self.assertEqual(len(site.puts), 5)
        self.assertEqual(site.puts[0][:2], (plp.PROBE_AT, 0))
        for t, n, known in site.puts[:-1]:
            self.assertFalse(known, site.puts)
        self.assertEqual(site.puts[-1][0], at(2))
        self.assertTrue(site.puts[-1][2])
        self.assertEqual(len(site.rows), 7)
        self.assertEqual(site.read("proofs/p000.lean"), at(500))

    def test_chunked_later_put_replaces_rows_and_keeps_freshness_until_last(self):
        site = FakeSite()
        self.go(store([("proofs/a.lean", 1, at(300)), ("proofs/b.lean", 2, at(300))], at(30)), site)
        self.assertEqual(site.meta, at(30))
        site.puts.clear()
        rows = [("proofs/a.lean", 3, at(200)), ("proofs/b.lean", 2, at(300)), ("proofs/c.lean", 4, at(100))]
        self.go(store(rows, at(1)), site, max_rows=1)
        # probe (answers the site's 30 min old through), 2 chunks at P + 1 ms, the last at T
        inner = plp.iso_ms(parse(at(30)) + timedelta(milliseconds=1))
        self.assertEqual([p[0] for p in site.puts], [plp.PROBE_AT, inner, inner, at(1)])
        self.assertEqual(site.rows["proofs/a.lean"][:2], (at(200), 3))   # replaced by the P + 1 ms chunk
        self.assertEqual(site.rows["proofs/c.lean"][:2], (at(100), 4))
        self.assertEqual(site.meta, at(1))

    def test_dropped_path_nulled_next_run(self):
        site = FakeSite()
        self.go(store([("proofs/a.lean", 1, at(300)), ("proofs/b.lean", 2, at(300))], at(20)), site)
        s = self.go(store([("proofs/b.lean", 2, at(300))], at(10)), site)
        self.assertEqual((s["open"], s["nulled"]), (1, 1))
        self.assertIsNone(site.read("proofs/a.lean"))
        self.assertEqual(site.rows["proofs/a.lean"], (None, None, at(10)))
        self.assertEqual(site.read("proofs/b.lean"), at(300))
        # nulled once: not sent again
        s = self.go(store([("proofs/b.lean", 2, at(300))], at(5)), site)
        self.assertEqual(s["nulled"], 0)

    def test_no_state_file_nulls_nothing(self):
        site = FakeSite()
        with quiet():
            plp.run(store([("proofs/a.lean", 1, at(300))], at(20)), site.post, state_path=None, now=NOW)
            plp.run(store([], at(10)), site.post, state_path=None, now=NOW)
        # the old row stays: its path is refused (earlier_pr), never credited wrongly
        self.assertEqual(site.read("proofs/a.lean"), at(300))

    def test_failure_midway_leaves_site_stale_and_state_covers_everything(self):
        site = FakeSite()
        self.go(store([("proofs/old.lean", 1, at(900))], at(90)), site)   # an hour and a half ago: stale now
        site.puts.clear()
        site.fail_on = {2, 3, 4}   # the second chunk, all its tries
        rows = [(f"proofs/n{i}.lean", 10 + i, at(50)) for i in range(4)]
        with self.assertRaises(plp.Failure), quiet():
            plp.run(store(rows, at(1)), site.post, state_path=self.state, now=NOW, sleep=lambda s: None, max_rows=2)
        self.assertFalse(site.known())
        self.assertNotEqual(site.meta, at(1))
        st = set(json.loads(Path(self.state).read_text())["open"])
        self.assertEqual(st, {"proofs/old.lean"} | {f"proofs/n{i}.lean" for i in range(4)})
        # the next run completes and nulls old.lean
        site.fail_on = set()
        s = self.go(store(rows, at(0)), site, max_rows=2)
        self.assertTrue(site.known())
        self.assertEqual(s["nulled"], 1)
        self.assertIsNone(site.read("proofs/old.lean"))

    def test_nothing_new_sends_nothing(self):
        site = FakeSite()
        rows = [(f"proofs/n{i}.lean", 10 + i, at(50)) for i in range(3)]
        self.go(store(rows, at(5)), site, max_rows=2)
        n = len(site.puts)
        s = self.go(store(rows, at(5)), site, max_rows=2)
        self.assertFalse(s["sent"])
        self.assertEqual(len(site.puts), n + 1)   # the probe only

    def test_site_off_refuses_at_once(self):
        site = FakeSite(status=404)
        with self.assertRaises(plp.Failure) as e, quiet():
            plp.run(store([("proofs/a.lean", 1, at(5))], at(1)), site.post, state_path=self.state, now=NOW, sleep=lambda s: None)
        self.assertIn("HTTP 404", str(e.exception))
        self.assertEqual(len(site.puts), 1)

    def test_retries_a_server_error(self):
        site = FakeSite(fail_on={0, 1})
        self.go(store([("proofs/a.lean", 1, at(5))], at(1)), site)
        self.assertEqual(len(site.puts), 3)
        self.assertTrue(site.known())

    def test_through_ahead_of_now_is_clamped(self):
        site = FakeSite()
        self.go(store([("proofs/a.lean", 1, at(5))], plp.iso_ms(NOW + timedelta(hours=2))), site)
        self.assertEqual(site.meta, plp.iso_ms(NOW))

    def test_no_through_at_sends_nothing(self):
        site = FakeSite()
        with self.assertRaises(plp.Failure), quiet():
            plp.run(lambda sql: json.dumps({"through_at": None, "rows": []}), site.post, now=NOW)
        self.assertEqual(site.puts, [])

    def test_dry_run_sends_nothing(self):
        site = FakeSite()
        s = self.go(store([("proofs/a.lean", 1, at(5))], at(1)), site, dry_run=True)
        self.assertEqual((site.puts, s["open"]), ([], 1))
        self.assertFalse(os.path.exists(self.state))

    def test_chunks_by_bytes(self):
        rows = [{"path": "proofs/" + "x" * 200 + f"{i}.lean", "filing_at": at(1), "pr": i + 1} for i in range(3000)]
        parts = plp.chunks(rows)
        self.assertTrue(all(len(p) <= plp.MAX_ROWS for p in parts))
        self.assertTrue(all(len(json.dumps(p)) < plp.MAX_BODY + 10_000 for p in parts))
        self.assertEqual(sum(len(p) for p in parts), 3000)
        self.assertEqual(len(plp.chunks([{"path": "proofs/a.lean", "filing_at": None, "pr": None}] * 4001)), 3)


SECRET_URL = "postgresql://writer:s3cr3t-pa55@db.example.invalid:5432/oma?sslmode=verify-full"


class Secrets(unittest.TestCase):
    def test_url_never_in_argv_or_logs(self):
        seen = {}

        def fake_run(args, input=None, env=None, **kw):
            seen.update(args=args, env=env, input=input)
            return subprocess.CompletedProcess(args, 2, "", "FATAL: password authentication failed for user writer at db.example.invalid " + SECRET_URL)
        err = io.StringIO()
        with mock.patch.dict(os.environ, {"OMA_WRITER_PG_URL": SECRET_URL}), mock.patch.object(plp.subprocess, "run", fake_run), \
                contextlib.redirect_stderr(err), contextlib.redirect_stdout(err):
            rc = plp.main(["--state", ""])
        self.assertEqual(rc, 1)
        self.assertEqual(seen["args"], ["psql", "-XAtq", "-v", "ON_ERROR_STOP=1"])
        self.assertNotIn(SECRET_URL, json.dumps(seen["args"]) + seen["input"])
        self.assertNotIn("OMA_WRITER_PG_URL", seen["env"])
        self.assertEqual((seen["env"]["PGHOST"], seen["env"]["PGPASSWORD"], seen["env"]["PGSSLMODE"]),
                         ("db.example.invalid", "s3cr3t-pa55", "verify-full"))
        out = err.getvalue()
        for s in ("s3cr3t", "db.example.invalid", "writer:"):
            self.assertNotIn(s, out)
        self.assertIn("psql exit 2", out)

    def test_no_url_reads_nothing(self):
        env = {k: v for k, v in os.environ.items() if k != "OMA_WRITER_PG_URL"}
        with mock.patch.dict(os.environ, env, clear=True), mock.patch.object(plp.subprocess, "run") as r, quiet():
            self.assertEqual(plp.main([]), 1)
        r.assert_not_called()

    def test_bad_url_refused_without_echo(self):
        err = io.StringIO()
        with mock.patch.dict(os.environ, {"OMA_WRITER_PG_URL": "mysql://u:hunter2@h/db"}), \
                mock.patch.object(plp.subprocess, "run") as r, contextlib.redirect_stderr(err):
            self.assertEqual(plp.main([]), 1)
        r.assert_not_called()
        self.assertNotIn("hunter2", err.getvalue())

    def test_site_post_token_and_body(self):
        seen = {}

        def fake_run(args, input=None, **kw):
            seen.update(args=args, body=json.loads(input))
            return subprocess.CompletedProcess(args, 0, b'{"ok":true,"applied":1,"throughAt":"2026-12-18T21:59:00.000Z"}\n200', b"")
        with mock.patch.dict(os.environ, {"SITE_OIDC": "tok-123", "OMA_SITE": "https://site.invalid"}), \
                mock.patch.object(plp.subprocess, "run", fake_run):
            status, answer = plp.site_post({"action": "pr_ledger_put", "through_at": at(1), "rows": []})
        self.assertEqual((status, answer["applied"]), (200, 1))
        self.assertEqual(seen["body"]["oidc"], "tok-123")
        self.assertIn("https://site.invalid/api/queue", seen["args"])
        self.assertNotIn("tok-123", " ".join(seen["args"]))


if __name__ == "__main__":
    unittest.main()
