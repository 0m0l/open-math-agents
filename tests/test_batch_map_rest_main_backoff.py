"""Offline retry tests: fake curl and clocks, real shared budget files."""
import email.utils
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location(
    "reader", Path(__file__).resolve().parents[1] / ".github/batch_map_rest_main.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)


class BackoffTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.now = 1800000000.0
        self.response = {}
        self.readers = 0
        for target, kwargs in (
            ("time.time", {"side_effect": lambda: self.now}),
            ("time.monotonic", {"side_effect": lambda: self.now}),
            ("random.uniform", {"return_value": 0.75}),
            ("subprocess.run", {"side_effect": self.curl}),
            ("log", {}),
        ):
            owner, _, name = target.rpartition(".")
            obj = getattr(mod, owner) if owner else mod
            patcher = patch.object(obj, name, **kwargs)
            setattr(self, "mock_" + name, patcher.start())
            self.addCleanup(patcher.stop)
        env = patch.dict(os.environ, {
            "REPO": "o/r", "GITHUB_TOKEN": "ghs_job_fixture", "SHARD": "backoff",
            "BATCH_MAP_REST_MAIN_BUDGET_DIR": str(self.root / "budget"),
            "BATCH_MAP_REST_MAIN_FLOOR": "4000", "BATCH_MAP_REST_MAIN_HOUR": "60",
            "BATCH_MAP_REST_MAIN_CALLS": "40",
        })
        env.start()
        self.addCleanup(env.stop)

    def reader(self):
        # New Reader and cache each time: only the runner budget carries state.
        self.readers += 1
        cache = self.root / str(self.readers)
        cache.mkdir()
        return mod.Reader(str(self.root), cache, 30)

    def curl(self, args, **kwargs):
        reply = self.response
        self.now += reply.get("elapsed", 0)
        if not reply.get("headerless"):
            headers = {"X-RateLimit-Remaining": "4999",
                       "X-RateLimit-Reset": str(int(self.now + 3600)), **reply.get("headers", {})}
            data = f"HTTP/2 {reply.get('status', 200)}\r\n"
            data += "".join(f"{k}: {v}\r\n" for k, v in headers.items()) + "\r\n"
            Path(args[args.index("--dump-header") + 1]).write_text(data)
        if "error" in reply:
            raise reply["error"]
        Path(args[args.index("--output") + 1]).write_text('{"ok": true}')
        return subprocess.CompletedProcess(args, reply.get("exit", 0))

    def fail_request(self):
        reader = self.reader()
        with self.assertRaises(mod.obj.NoAnswer):
            reader.get("fixture")
        self.assertEqual(reader.made, 1)
        return json.loads(reader.state_path.read_text())

    def test_growing_delays_persist_across_readers(self):
        for status, expected in ((429, (45, 90, 180)), (403, (45, 90, 180)),
                                 (500, (3.75, 7.5, 15)), (503, (3.75, 7.5, 15))):
            with self.subTest(status=status):
                self.reader().state_path.unlink(missing_ok=True)
                self.response = {"status": status}
                for count, delay in enumerate(expected, 1):
                    state = self.fail_request()
                    self.assertEqual(state["failures"], count)
                    self.assertEqual(state["wait_until"] - self.now, delay)
                    self.assertEqual(state["used"], count)
                    self.mock_uniform.assert_called_with(0.5, 1.0)
                    self.now = state["wait_until"]

    def test_jitter_and_cap(self):
        for jitter, expected in ((0.5, 900), (1.0, 1800)):
            with self.subTest(jitter=jitter):
                self.reader().state_path.write_text('{"failures": 10000}')
                self.mock_uniform.return_value = jitter
                self.response = {"status": 503}
                state = self.fail_request()
                self.assertEqual(state["failures"], 10001)
                self.assertEqual(state["wait_until"] - self.now, expected)

    def test_server_floors_above_cap_stop_pass(self):
        future = self.now + 7200
        for headers in ({"Retry-After": "7200"},
                        {"Retry-After": email.utils.formatdate(future, usegmt=True)},
                        {"X-RateLimit-Remaining": "0", "X-RateLimit-Reset": str(int(future))},
                        {"Retry-After": "3600", "X-RateLimit-Remaining": "0", "X-RateLimit-Reset": str(int(future))}):
            with self.subTest(headers=headers):
                self.reader().state_path.write_text('{"failures": 10}')
                self.response = {"status": 429, "headers": headers}
                state = self.fail_request()
                self.assertEqual(state["wait_until"], future)
                calls = self.mock_run.call_count
                self.response = {}
                with self.assertRaises(mod.obj.NoAnswer):
                    self.reader().get("fixture")
                self.assertEqual(self.mock_run.call_count, calls)

    def test_reset_is_not_a_floor_while_quota_remains(self):
        # A 5xx or secondary-limit refusal with quota left: exponential backoff, not the window's reset.
        for status, delay in ((503, 3.75), (429, 45), (403, 45)):
            with self.subTest(status=status):
                self.reader().state_path.unlink(missing_ok=True)
                self.response = {"status": status}
                state = self.fail_request()
                self.assertEqual(state["wait_until"] - self.now, delay)

    def test_retry_after_starts_at_response_time(self):
        self.response = {"status": 503, "elapsed": 10, "headers": {"Retry-After": "7200"}}
        state = self.fail_request()
        self.assertEqual(state["wait_until"], self.now + 7200)

    def test_success_resets_failures(self):
        self.response = {"status": 503}
        for _ in range(2):
            self.now = self.fail_request()["wait_until"]
        self.response = {}
        reader = self.reader()
        self.assertEqual(reader.get("fixture"), {"ok": True})
        state = json.loads(reader.state_path.read_text())
        self.assertEqual(state["failures"], 0)
        self.assertNotIn("wait_until", state)
        self.response = {"status": 503}
        self.assertEqual(self.fail_request()["wait_until"] - self.now, 3.75)

    def test_timeout_and_transport_failures_record_backoff(self):
        replies = ({"exit": 28}, {"error": subprocess.TimeoutExpired("curl", 25)},
                   {"error": OSError("transport unavailable")}, {"exit": 7})
        for count, reply in enumerate(replies, 1):
            with self.subTest(reply=reply):
                self.response = {"headerless": True, **reply}
                state = self.fail_request()
                self.assertEqual(state["failures"], count)
                self.assertEqual(state["wait_until"] - self.now, (3.75, 7.5, 15, 30)[count - 1])
                self.now = state["wait_until"]

    def test_timeout_preserves_received_server_floor(self):
        self.response = {"error": subprocess.TimeoutExpired("curl", 25),
                         "headers": {"Retry-After": "7200"}}
        state = self.fail_request()
        self.assertEqual(state["failures"], 1)
        self.assertEqual(state["wait_until"], self.now + 7200)


class BlockerEntryTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "entry"
        self.identity = ("a" * 40, "b" * 40, "c" * 40)
        self.header = "oma-rest-recheck 2 " + " ".join(self.identity)
        self.complete = (self.header + " 2\nfiles/a\nfiles/é\noma-rest-recheck end\n").encode()

    def test_complete_present_absent_and_empty(self):
        self.path.write_bytes(self.complete)
        self.assertEqual(mod.blocker_entry(self.path, "files/é"), (*self.identity, 0))
        self.assertEqual(mod.blocker_entry(self.path, "files/absent"), (*self.identity, 1))
        self.path.write_text(self.header + " 0\noma-rest-recheck end\n")
        self.assertEqual(mod.blocker_entry(self.path, "files/a"), (*self.identity, 1))

    def test_every_truncation_and_incorrect_count_is_unread(self):
        for cut in range(len(self.complete)):
            self.path.write_bytes(self.complete[:cut])
            with self.subTest(cut=cut), self.assertRaises(mod.obj.NoAnswer):
                mod.blocker_entry(self.path, "files/é")
        for data in (self.complete.replace(b" 2\n", b" 1\n"),
                     self.complete.replace(b"files/a\n", b""),
                     self.complete + b"extra\n"):
            self.path.write_bytes(data)
            with self.assertRaises(mod.obj.NoAnswer):
                mod.blocker_entry(self.path, "files/absent")

    def test_read_failure_is_not_absence(self):
        self.path.write_bytes(self.complete)
        with patch.object(Path, "read_bytes", side_effect=OSError("read failed")):
            with self.assertRaises(OSError):
                mod.blocker_entry(self.path, "files/absent")
        # The CLI maps a failed read to 2, including an error opening a directory.
        for path in (self.path.parent / "missing", self.path.parent):
            result = subprocess.run([sys.executable, "-I", mod.__file__, "--blocker-entry", str(path), "files/absent"], capture_output=True)
            self.assertEqual(result.returncode, 2)
            self.assertEqual(result.stdout, b"")


if __name__ == "__main__":
    unittest.main()
