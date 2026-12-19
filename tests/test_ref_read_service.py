"""Adversarial unit tests for tools/ref_read_service.py and verify_writer_head.py integration."""
from concurrent.futures import ThreadPoolExecutor
import http.client
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import threading
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / "tools"
sys.path.insert(0, str(TOOLS))

import ref_read_service as rrs  # noqa: E402

SHA1 = "a" * 40
SHA2 = "b" * 40
SHA3 = "c" * 40


def pkt(text: str | bytes) -> bytes:
    data = text.encode("ascii") if isinstance(text, str) else text
    return f"{len(data) + 4:04x}".encode("ascii") + data


def valid_ls_refs_body(*pairs: tuple[str, str]) -> bytes:
    return b"".join(pkt(f"{sha} {ref}\n") for ref, sha in pairs) + b"0000"


class MockUpstream:
    """Thread-safe configurable HTTP/1.1 keep-alive mock Git v2 upstream."""

    def __init__(self, handler_fn):
        self.handler_fn = handler_fn
        self.requests = []
        self.lock = threading.Lock()
        self.server = None
        self.thread = None

    def __enter__(self):
        parent = self

        class Handler(BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def log_message(self, format, *args):
                pass

            def do_POST(self):
                length = int(self.headers.get("Content-Length", "0"))
                body = self.rfile.read(length)
                t_recv_ns = time.monotonic_ns()
                with parent.lock:
                    idx = len(parent.requests)
                    parent.requests.append({
                        "idx": idx,
                        "path": self.path,
                        "headers": dict(self.headers),
                        "body": body,
                        "t_recv_ns": t_recv_ns,
                    })
                parent.handler_fn(self, idx, body)

        class _QuietThreadingHTTPServer(ThreadingHTTPServer):
            def handle_error(self, request, client_address):
                exc = sys.exc_info()[1]
                if isinstance(exc, (BrokenPipeError, ConnectionResetError)):
                    return
                super().handle_error(request, client_address)

        self.server = _QuietThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)
        self.thread.start()
        return self

    @property
    def origin(self) -> str:
        port = self.server.server_address[1]
        return f"http://127.0.0.1:{port}"

    def __exit__(self, *args):
        if self.server:
            self.server.shutdown()
            self.server.server_close()


def send_raw_response(handler: BaseHTTPRequestHandler, status: int, body: bytes, headers: dict | None = None):
    handler.send_response(status)
    hdrs = {
        "Content-Type": "application/x-git-upload-pack-result",
        "Content-Length": str(len(body)),
    }
    if headers:
        hdrs.update(headers)
    for k, v in hdrs.items():
        handler.send_header(k, v)
    handler.end_headers()
    handler.wfile.write(body)
    handler.wfile.flush()


class RunningService:
    """Helper running ref_read_service.py as a real subprocess with --port-file."""

    def __init__(
        self,
        *,
        window_ms=15,
        burst_coalesce_ms=None,
        max_batch=64,
        pool_size=4,
        hedge_workers=None,
        max_idle_conns=None,
        hedge_ms=1200,
        hedge_cooldown_sec=None,
        max_prefix_bleed=None,
        allow_loopback=True,
    ):
        self.window_ms = window_ms
        self.burst_coalesce_ms = burst_coalesce_ms
        self.max_batch = max_batch
        self.pool_size = pool_size
        self.hedge_workers = hedge_workers
        self.max_idle_conns = max_idle_conns
        self.hedge_ms = hedge_ms
        self.hedge_cooldown_sec = hedge_cooldown_sec
        self.max_prefix_bleed = max_prefix_bleed
        self.allow_loopback = allow_loopback
        self.tmpdir = None
        self.proc = None
        self.port = None

    def __enter__(self):
        self.tmpdir = tempfile.TemporaryDirectory()
        port_file = Path(self.tmpdir.name) / "port"
        cmd = [
            sys.executable,
            "-I",
            str(TOOLS / "ref_read_service.py"),
            "--host", "127.0.0.1",
            "--port", "0",
            "--port-file", str(port_file),
            "--window-ms", str(self.window_ms),
            "--max-batch", str(self.max_batch),
            "--pool-size", str(self.pool_size),
            "--hedge-ms", str(self.hedge_ms),
        ]
        if self.burst_coalesce_ms is not None:
            cmd.extend(["--burst-coalesce-ms", str(self.burst_coalesce_ms)])
        if self.hedge_workers is not None:
            cmd.extend(["--hedge-workers", str(self.hedge_workers)])
        if self.max_idle_conns is not None:
            cmd.extend(["--max-idle-conns", str(self.max_idle_conns)])
        if self.hedge_cooldown_sec is not None:
            cmd.extend(["--hedge-cooldown-sec", str(self.hedge_cooldown_sec)])
        if self.max_prefix_bleed is not None:
            cmd.extend(["--max-prefix-bleed", str(self.max_prefix_bleed)])
        if self.allow_loopback:
            cmd.append("--allow-loopback-origin")
        self.proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        deadline = time.monotonic() + 5.0
        while time.monotonic() < deadline:
            if port_file.exists():
                txt = port_file.read_text().strip()
                if txt.isdigit():
                    self.port = int(txt)
                    break
            if self.proc.poll() is not None:
                raise RuntimeError(f"service exited early: {self.proc.stderr.read().decode()}")
            time.sleep(0.01)
        if self.port is None:
            raise RuntimeError("timed out waiting for --port-file")
        return self

    @property
    def url(self) -> str:
        return f"http://127.0.0.1:{self.port}"

    def request(self, method: str, path: str, payload: dict | None = None, timeout: float = 5.0) -> tuple[int, dict]:
        conn = http.client.HTTPConnection("127.0.0.1", self.port, timeout=timeout)
        try:
            body = json.dumps(payload).encode("utf-8") if payload is not None else None
            hdrs = {"Content-Type": "application/json"} if body is not None else {}
            conn.request(method, path, body=body, headers=hdrs)
            resp = conn.getresponse()
            data = json.loads(resp.read().decode("utf-8"))
            return resp.status, data
        finally:
            conn.close()

    def post_ls_refs(self, origin: str, repo: str, refs: list[str], timeout_s: float = 3.0, direct: bool = False):
        return self.request("POST", "/v1/ls-refs", {
            "origin": origin,
            "repository": repo,
            "refs": refs,
            "timeout_s": timeout_s,
            "direct": direct,
        }, timeout=max(5.0, timeout_s + 2.0))

    def __exit__(self, *args):
        if self.proc:
            if self.proc.poll() is None:
                self.proc.terminate()
                try:
                    self.proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    self.proc.kill()
                    self.proc.wait(timeout=3)
            if self.proc.stdout:
                self.proc.stdout.close()
            if self.proc.stderr:
                self.proc.stderr.close()
        if self.tmpdir:
            self.tmpdir.cleanup()


class RefReadServiceTest(unittest.TestCase):
    def test_healthz_and_metrics_and_protocol_headers(self):
        def handler(h, idx, body):
            send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA1)))

        with MockUpstream(handler) as up, RunningService() as svc:
            status, health = svc.request("GET", "/healthz")
            self.assertEqual(status, 200)
            self.assertTrue(health["ok"])
            self.assertEqual(health["version"], rrs.SERVICE_VERSION)
            self.assertIn("pid", health)

            status, res = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"])
            self.assertEqual(status, 200)
            self.assertEqual(res, {"refs": {"refs/heads/main": SHA1}})

            req = up.requests[0]
            hdrs = {k.lower(): v for k, v in req["headers"].items()}
            self.assertEqual(hdrs["content-type"], "application/x-git-upload-pack-request")
            self.assertEqual(hdrs["accept"], "application/x-git-upload-pack-result")
            self.assertEqual(hdrs["git-protocol"], "version=2")
            self.assertEqual(hdrs["cache-control"], "no-cache, no-store")
            expected_body = pkt("command=ls-refs\n") + b"0001" + pkt("ref-prefix refs/heads/main\n") + b"0000"
            self.assertEqual(req["body"], expected_body)
            self.assertNotIn(b"peel", req["body"])
            self.assertNotIn(b"symrefs", req["body"])

            status, metrics = svc.request("GET", "/v1/metrics")
            self.assertEqual(status, 200)
            self.assertEqual(metrics["requests_total"], 1)
            self.assertEqual(metrics["batches_total"], 1)
            self.assertEqual(metrics["upstream_posts"], 1)
            self.assertGreater(metrics["upstream_bytes_sent"], 0)
            self.assertGreater(metrics["upstream_bytes_recv"], 0)

    def test_single_flight_coalescing_and_inflight_queueing_and_direct_bypass(self):
        gate = threading.Event()
        first_started = threading.Event()

        all_refs = [
            ("refs/heads/main", SHA1),
            ("refs/pull/1/head", SHA2),
            ("refs/pull/2/head", SHA3),
        ]

        def handler(h, idx, body):
            if idx == 0:
                first_started.set()
                gate.wait(timeout=3.0)
            matched = [(r, s) for r, s in all_refs if f"ref-prefix {r}\n".encode("ascii") in body]
            send_raw_response(h, 200, valid_ls_refs_body(*matched))

        with MockUpstream(handler) as up, RunningService(window_ms=40) as svc:
            with ThreadPoolExecutor(max_workers=4) as ex:
                # 3 concurrent callers coalesced into 1st batch
                t_before = time.monotonic_ns()
                f1 = ex.submit(svc.post_ls_refs, up.origin, "o/r", ["refs/heads/main"])
                f2 = ex.submit(svc.post_ls_refs, up.origin, "o/r", ["refs/pull/1/head"])
                self.assertTrue(first_started.wait(timeout=2.0))
                # Arrives WHILE 1st POST is in-flight: must NOT attach to 1st POST
                f3 = ex.submit(svc.post_ls_refs, up.origin, "o/r", ["refs/pull/2/head"])
                time.sleep(0.06)
                self.assertEqual(len(up.requests), 1)
                gate.set()

                self.assertEqual(f1.result(timeout=3), (200, {"refs": {"refs/heads/main": SHA1}}))
                self.assertEqual(f2.result(timeout=3), (200, {"refs": {"refs/pull/1/head": SHA2}}))
                self.assertEqual(f3.result(timeout=3), (200, {"refs": {"refs/pull/2/head": SHA3}}))
                self.assertGreaterEqual(up.requests[0]["t_recv_ns"], t_before)
                self.assertEqual(len(up.requests), 2)

            # Direct=True bypasses coalescing and never uses cross-request cache
            s4, r4 = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"], direct=True)
            self.assertEqual((s4, r4), (200, {"refs": {"refs/heads/main": SHA1}}))
            self.assertEqual(len(up.requests), 3)

            _, metrics = svc.request("GET", "/v1/metrics")
            self.assertEqual(metrics["coalesced_requests"], 1)
            self.assertEqual(metrics["upstream_posts"], 3)

    def test_slow_fork_does_not_block_upstream_repo(self):
        fork_started = threading.Event()
        release_fork = threading.Event()

        def handler(h, idx, body):
            if b"refs/pull/99/head" in body:
                fork_started.set()
                release_fork.wait(timeout=3.0)
                send_raw_response(h, 200, valid_ls_refs_body(("refs/pull/99/head", SHA2)))
            else:
                send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA1)))

        with MockUpstream(handler) as up, RunningService(window_ms=5, pool_size=4) as svc:
            with ThreadPoolExecutor(max_workers=2) as ex:
                slow = ex.submit(svc.post_ls_refs, up.origin, "contrib/fork", ["refs/pull/99/head"], 4.0)
                self.assertTrue(fork_started.wait(timeout=2.0))
                t0 = time.monotonic()
                fast_status, fast_res = svc.post_ls_refs(up.origin, "lefttosolve2/open-math-agents", ["refs/heads/main"])
                elapsed = time.monotonic() - t0
                self.assertEqual(fast_status, 200)
                self.assertEqual(fast_res, {"refs": {"refs/heads/main": SHA1}})
                self.assertLess(elapsed, 0.5)
                release_fork.set()
                self.assertEqual(slow.result(timeout=3)[0], 200)

    def test_ssrf_and_input_validation(self):
        with RunningService(allow_loopback=False) as svc:
            for bad_origin in (
                "http://127.0.0.1:8080",
                "http://localhost:8080",
                "http://[::1]:8080",
                "https://evil.example/o/r",
                "https://github.com/other/repo",
                "https://user:pass@github.com/o/r",
                "https://github.com/o/r?x=1",
            ):
                status, _ = svc.post_ls_refs(bad_origin, "o/r", ["refs/heads/main"])
                self.assertEqual(status, 400, f"expected 400 for {bad_origin}")

            for bad_ref in (
                "refs/heads/../evil",
                "refs/heads//evil",
                "refs/heads/evil.lock",
                "refs/heads/a@{b}",
                "refs/tags/v1",
                "refs/pull/0/head",
                "refs/heads/a\nb",
            ):
                status, _ = svc.post_ls_refs("https://github.com/o/r", "o/r", [bad_ref])
                self.assertEqual(status, 400, f"expected 400 for {bad_ref}")

            _, metrics = svc.request("GET", "/v1/metrics")
            self.assertGreater(sum(metrics["rejections"].values()), 0)

    def test_wire_exact_pkt_line_and_header_rejections(self):
        bad_cases = [
            (500, {}, valid_ls_refs_body(("refs/heads/main", SHA1))),
            (200, {"Content-Type": "text/plain"}, valid_ls_refs_body(("refs/heads/main", SHA1))),
            (200, {"Age": "5"}, valid_ls_refs_body(("refs/heads/main", SHA1))),
            (200, {"Warning": '110 - "Response is Stale"'}, valid_ls_refs_body(("refs/heads/main", SHA1))),
            (200, {"Warning": '111 - "Revalidation Failed"'}, valid_ls_refs_body(("refs/heads/main", SHA1))),
            (200, {}, pkt(f"{SHA1} refs/heads/main\n")),  # missing 0000
            (200, {}, valid_ls_refs_body(("refs/heads/main", SHA1)) + b"extra"),  # trailing after 0000
            (200, {}, b"0001" + valid_ls_refs_body(("refs/heads/main", SHA1))),
            (200, {}, b"0002" + valid_ls_refs_body(("refs/heads/main", SHA1))),
            (200, {}, b"0003" + valid_ls_refs_body(("refs/heads/main", SHA1))),
            (200, {}, b"0004" + valid_ls_refs_body(("refs/heads/main", SHA1))),
            (200, {}, pkt("ERR bad request\n") + b"0000"),
            (200, {}, pkt("unborn refs/heads/main\n") + b"0000"),
            (200, {}, valid_ls_refs_body(("refs/heads/main", "0" * 40))),
            (200, {}, pkt(f"{SHA1} refs/heads/main\r\n") + b"0000"),
            (200, {}, pkt(f"{SHA1} refs/heads/main symref-target:refs/heads/x\n") + b"0000"),
            (200, {}, valid_ls_refs_body(("refs/heads/main", SHA1), ("refs/heads/main", SHA2))),
            (200, {}, valid_ls_refs_body(("refs/heads/main", SHA1), ("refs/heads/main", SHA1))),
            (200, {}, valid_ls_refs_body(("refs/heads/other", SHA1))),
            (200, {}, b"003F" + b"a" * 59 + b"0000"),  # uppercase hex
            (200, {}, pkt(f"{SHA1} refs/heads/main\n") * 25 + b"0000"),  # > 1024 * 1 bytes
        ]
        idx_case = {"i": 0}

        def handler(h, idx, body):
            st, hdrs, raw = bad_cases[idx_case["i"]]
            send_raw_response(h, st, raw, hdrs)

        with MockUpstream(handler) as up, RunningService(window_ms=1) as svc:
            for i in range(len(bad_cases)):
                idx_case["i"] = i
                status, _ = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"])
                self.assertEqual(status, 502, f"case {i} did not fail closed with 502")

    def test_prefix_bleed_and_batch_isolation(self):
        def handler(h, idx, body):
            send_raw_response(h, 200, valid_ls_refs_body(
                ("refs/heads/main", SHA1),
                ("refs/heads/main-old", SHA2),  # prefix-bleed: must be ignored
                ("refs/pull/1/head", SHA3),
                # refs/pull/2/head omitted cleanly
            ))

        with MockUpstream(handler) as up, RunningService(window_ms=30) as svc:
            with ThreadPoolExecutor(max_workers=2) as ex:
                f1 = ex.submit(svc.post_ls_refs, up.origin, "o/r", ["refs/heads/main", "refs/pull/1/head"])
                f2 = ex.submit(svc.post_ls_refs, up.origin, "o/r", ["refs/pull/2/head"])
                self.assertEqual(f1.result(timeout=3), (200, {"refs": {"refs/heads/main": SHA1, "refs/pull/1/head": SHA3}}))
                self.assertEqual(f2.result(timeout=3), (200, {"refs": {}}))

    def test_deadline_budget_propagation_and_pruning(self):
        def handler(h, idx, body):
            time.sleep(0.25)
            send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA1)))

        with MockUpstream(handler) as up, RunningService(window_ms=25) as svc:
            with ThreadPoolExecutor(max_workers=2) as ex:
                # Short caller (0.10s) and long caller (1.5s) in same batch:
                # Upstream must NOT be aborted at 0.10s; long caller must succeed.
                short_f = ex.submit(svc.post_ls_refs, up.origin, "o/r", ["refs/heads/main"], 0.10)
                long_f = ex.submit(svc.post_ls_refs, up.origin, "o/r", ["refs/pull/1/head"], 1.5)
                s_short, _ = short_f.result(timeout=3)
                s_long, r_long = long_f.result(timeout=3)
                self.assertEqual(s_short, 504)
                self.assertEqual(s_long, 200)
                self.assertEqual(r_long, {"refs": {}})

    def test_idle_keepalive_reconnect(self):
        def handler(h, idx, body):
            if idx == 0:
                send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA1)))
                h.close_connection = True  # close socket after 1st response
            else:
                send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA2)))

        with MockUpstream(handler) as up, RunningService(window_ms=1, pool_size=1) as svc:
            s1, r1 = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"])
            self.assertEqual((s1, r1), (200, {"refs": {"refs/heads/main": SHA1}}))
            time.sleep(0.05)
            s2, r2 = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"])
            self.assertEqual((s2, r2), (200, {"refs": {"refs/heads/main": SHA2}}))
            _, metrics = svc.request("GET", "/v1/metrics")
            self.assertGreaterEqual(metrics["pool_reconnects"], 1)

    def test_hedge_fast_path_fires_zero_hedges(self):
        def handler(h, idx, body):
            time.sleep(0.02)
            send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA1)))

        with MockUpstream(handler) as up, RunningService(window_ms=1, hedge_ms=200) as svc:
            status, res = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"], timeout_s=3.0)
            self.assertEqual(status, 200)
            self.assertEqual(res, {"refs": {"refs/heads/main": SHA1}})
            _, metrics = svc.request("GET", "/v1/metrics")
            self.assertEqual(metrics["hedges_fired"], 0)
            self.assertEqual(metrics["hedges_won"], 0)

    def test_hedge_wins_on_stalled_primary_with_fresh_socket(self):
        def handler(h, idx, body):
            if idx == 0:
                # Primary stalls for 2.5s
                time.sleep(2.5)
                send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA1)))
            else:
                # Hedged second request responds in 50ms
                time.sleep(0.05)
                send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA2)))

        with MockUpstream(handler) as up, RunningService(window_ms=1, pool_size=4, hedge_ms=150) as svc:
            t0 = time.monotonic()
            status, res = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"], timeout_s=3.0)
            elapsed = time.monotonic() - t0
            self.assertEqual(status, 200)
            self.assertEqual(res, {"refs": {"refs/heads/main": SHA2}})
            self.assertLess(elapsed, 1.0)
            _, metrics = svc.request("GET", "/v1/metrics")
            self.assertGreaterEqual(metrics["hedges_fired"], 1)
            self.assertGreaterEqual(metrics["hedges_won"], 1)

    def test_hedge_fails_closed_on_corrupted_upstream_response(self):
        def handler(h, idx, body):
            if idx == 0:
                # Primary stalls past hedge_ms, then returns corrupted ERR packet before t2 finishes
                time.sleep(0.20)
                send_raw_response(h, 200, pkt("ERR corrupted upstream\n") + b"0000")
            else:
                # Hedged request is slower than primary's error
                time.sleep(0.40)
                send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA1)))

        with MockUpstream(handler) as up, RunningService(window_ms=1, pool_size=4, hedge_ms=100) as svc:
            status, _ = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"], timeout_s=3.0)
            self.assertEqual(status, 502)
            _, metrics = svc.request("GET", "/v1/metrics")
            self.assertGreaterEqual(metrics["hedges_fired"], 1)
            self.assertEqual(metrics["hedges_won"], 0)

    def test_verify_writer_head_unreachable_daemon_never_falls_back_to_curl(self):
        # Bind and immediately close a port so connection is refused.
        s = socket.socket()
        s.bind(("127.0.0.1", 0))
        closed_port = s.getsockname()[1]
        s.close()

        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "git").write_text("#!/bin/sh\necho https://github.com/o/r.git\n")
            (root / "curl").write_text("#!/bin/sh\necho CURL_CALLED >> curl.log\nexit 1\n")
            (root / "git").chmod(0o755)
            (root / "curl").chmod(0o755)

            env = {
                "PATH": f"{root}:{os.environ['PATH']}",
                "REPO": "o/r",
                "PR": "1",
                "HEAD_SHA": SHA1,
                "OMA_REF_SERVICE_URL": f"http://127.0.0.1:{closed_port}",
            }
            run = subprocess.run(
                [sys.executable, "-I", str(TOOLS / "verify_writer_head.py"), "--classify-head"],
                cwd=d, capture_output=True, env=env,
            )
            self.assertEqual(run.returncode, 75)
            self.assertFalse((root / "curl.log").exists())

            # --direct and --alternate must bypass OMA_REF_SERVICE_URL and call curl
            run_direct = subprocess.run(
                [sys.executable, "-I", str(TOOLS / "verify_writer_head.py"), "--direct", "--classify-head"],
                cwd=d, capture_output=True, env=env,
            )
            self.assertEqual(run_direct.returncode, 1)
            self.assertTrue((root / "curl.log").exists())

            (root / "curl.log").unlink()
            run_alt = subprocess.run(
                [sys.executable, "-I", str(TOOLS / "verify_writer_head.py"), "--alternate", "1"],
                cwd=d, capture_output=True, env=env,
            )
            self.assertEqual(run_alt.returncode, 1)
            self.assertTrue((root / "curl.log").exists())

    def test_verify_writer_head_refs_mode_against_service(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "git").write_text("#!/bin/sh\necho https://github.com/o/r.git\n")
            (root / "git").chmod(0o755)

            # Use a tiny local HTTP stub pretending to be ref_read_service on localhost
            class FakeService(BaseHTTPRequestHandler):
                def log_message(self, format, *args):
                    pass

                def do_POST(self):
                    length = int(self.headers.get("Content-Length", "0"))
                    req = json.loads(self.rfile.read(length).decode("utf-8"))
                    resp = json.dumps({"refs": {req["refs"][0]: SHA1}}).encode("utf-8")
                    self.send_response(200)
                    self.send_header("Content-Type", "application/json")
                    self.send_header("Content-Length", str(len(resp)))
                    self.end_headers()
                    self.wfile.write(resp)

            srv = ThreadingHTTPServer(("127.0.0.1", 0), FakeService)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                env = {
                    "PATH": f"{root}:{os.environ['PATH']}",
                    "REPO": "o/r",
                    "OMA_REF_SERVICE_URL": f"http://127.0.0.1:{srv.server_address[1]}",
                }
                run = subprocess.run(
                    [sys.executable, "-I", str(TOOLS / "verify_writer_head.py"), "--refs", "refs/heads/slot-1"],
                    cwd=d, capture_output=True, text=True, env=env,
                )
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout, f"{SHA1}\trefs/heads/slot-1\n")
            finally:
                srv.shutdown()
                srv.server_close()

    def test_prefix_bleed_ceiling_and_fail_closed(self):
        bleed_30 = [("refs/heads/main", SHA1)] + [
            (f"refs/heads/main-extra-{i:02d}", SHA2) for i in range(30)
        ]
        raw_30 = valid_ls_refs_body(*bleed_30)
        self.assertGreater(len(raw_30), 2048)

        def handler_ok(h, idx, body):
            send_raw_response(h, 200, raw_30)

        with MockUpstream(handler_ok) as up, RunningService(window_ms=1) as svc:
            status, res = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"])
            self.assertEqual(status, 200)
            self.assertEqual(res, {"refs": {"refs/heads/main": SHA1}})

        # Exceeding --max-prefix-bleed=5 must fail closed with 502
        bleed_6 = [("refs/heads/main", SHA1)] + [
            (f"refs/heads/main-extra-{i:02d}", SHA2) for i in range(6)
        ]

        def handler_6(h, idx, body):
            send_raw_response(h, 200, valid_ls_refs_body(*bleed_6))

        with MockUpstream(handler_6) as up, RunningService(window_ms=1, max_prefix_bleed=5) as svc:
            status, _ = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"])
            self.assertEqual(status, 502)

        # Unrelated ref must still fail closed with 502
        def handler_unrelated(h, idx, body):
            send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA1), ("refs/heads/other", SHA2)))

        with MockUpstream(handler_unrelated) as up, RunningService(window_ms=1) as svc:
            status, _ = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"])
            self.assertEqual(status, 502)

    def test_per_origin_hedge_circuit_breaker_and_early_rearm(self):
        def handler(h, idx, body):
            if idx in (0, 1):
                # Call 0: both primary and hedge stall past 0.6s timeout
                time.sleep(0.8)
                send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA1)))
            elif idx == 2:
                # Call 1: primary stalls past hedge_ms (100ms), but succeeds before timeout
                time.sleep(0.22)
                send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA2)))
            elif idx == 3:
                # Call 2: fast primary (< 100ms) re-arms circuit breaker early
                time.sleep(0.01)
                send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA3)))
            elif idx == 4:
                # Call 3 primary: stalls
                time.sleep(1.0)
                send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA1)))
            else:
                # Call 3 hedge: fast win
                time.sleep(0.02)
                send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA2)))

        with MockUpstream(handler) as up, RunningService(
            window_ms=1, hedge_ms=100, hedge_cooldown_sec=20.0
        ) as svc:
            # Call 0: dual timeout trips cooldown
            s0, _ = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"], timeout_s=0.6)
            self.assertEqual(s0, 504)
            time.sleep(0.05)
            _, m0 = svc.request("GET", "/v1/metrics")
            self.assertGreaterEqual(m0["cooldown_trips"], 1)
            self.assertEqual(m0["hedges_fired"], 1)

            # Call 1: primary stalls > hedge_ms, but hedge is suppressed by cooldown
            s1, r1 = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"], timeout_s=1.0)
            self.assertEqual((s1, r1), (200, {"refs": {"refs/heads/main": SHA2}}))
            _, m1 = svc.request("GET", "/v1/metrics")
            self.assertGreaterEqual(m1["hedges_suppressed_cooldown"], 1)
            self.assertEqual(m1["hedges_fired"], 1)

            # Call 2: fast primary clears cooldown early
            s2, r2 = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"], timeout_s=1.0)
            self.assertEqual((s2, r2), (200, {"refs": {"refs/heads/main": SHA3}}))

            # Call 3: hedge fires again and wins
            s3, r3 = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"], timeout_s=1.2)
            self.assertEqual((s3, r3), (200, {"refs": {"refs/heads/main": SHA2}}))
            _, m3 = svc.request("GET", "/v1/metrics")
            self.assertGreaterEqual(m3["hedges_fired"], 2)
            self.assertGreaterEqual(m3["hedges_won"], 1)

        # Also verify HTTP 429 and 503 trip cooldown
        def handler_rate_limit(h, idx, body):
            if idx == 0:
                send_raw_response(h, 429, b"rate limited")
            elif idx == 1:
                send_raw_response(h, 503, b"service unavailable")
            else:
                time.sleep(0.22)
                send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA1)))

        with MockUpstream(handler_rate_limit) as up, RunningService(
            window_ms=1, hedge_ms=100, hedge_cooldown_sec=20.0
        ) as svc:
            self.assertEqual(svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"])[0], 502)
            self.assertEqual(svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"])[0], 502)
            s_ok, _ = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"], timeout_s=1.0)
            self.assertEqual(s_ok, 200)
            _, m = svc.request("GET", "/v1/metrics")
            self.assertGreaterEqual(m["cooldown_trips"], 2)
            self.assertGreaterEqual(m["hedges_suppressed_cooldown"], 1)
            self.assertEqual(m["hedges_fired"], 0)

    def test_multi_repo_single_call_loopback_fanout(self):
        all_refs = [
            ("refs/heads/main", SHA1),
            ("refs/pull/1/head", SHA2),
            ("refs/pull/2/head", SHA3),
        ]

        def handler(h, idx, body):
            if "/fork1/" in h.path:
                time.sleep(0.15)
            matched = [(r, s) for r, s in all_refs if f"ref-prefix {r}\n".encode("ascii") in body]
            send_raw_response(h, 200, valid_ls_refs_body(*matched))

        with MockUpstream(handler) as up, RunningService(window_ms=30, pool_size=12) as svc:
            t_before = time.monotonic_ns()
            with ThreadPoolExecutor(max_workers=2) as ex:
                f1 = ex.submit(svc.request, "POST", "/v1/ls-refs", {
                    "items": [
                        {"origin": f"{up.origin}/o/upstream", "repository": "o/upstream", "refs": ["refs/heads/main"], "timeout_s": 3.0},
                        {"origin": f"{up.origin}/fork1/repo", "repository": "fork1/repo", "refs": ["refs/pull/1/head"], "timeout_s": 3.0},
                    ]
                })
                f2 = ex.submit(svc.request, "POST", "/v1/ls-refs", {
                    "items": [
                        {"origin": f"{up.origin}/o/upstream", "repository": "o/upstream", "refs": ["refs/pull/2/head"], "timeout_s": 3.0},
                        {"origin": f"{up.origin}/fork2/repo", "repository": "fork2/repo", "refs": ["refs/heads/main"], "timeout_s": 3.0},
                    ]
                })
                s1, r1 = f1.result(timeout=5)
                s2, r2 = f2.result(timeout=5)

            self.assertEqual(s1, 200)
            self.assertEqual(s2, 200)
            self.assertEqual(r1, {
                "results": [
                    {"ok": True, "refs": {"refs/heads/main": SHA1}},
                    {"ok": True, "refs": {"refs/pull/1/head": SHA2}},
                ]
            })
            self.assertEqual(r2, {
                "results": [
                    {"ok": True, "refs": {"refs/pull/2/head": SHA3}},
                    {"ok": True, "refs": {"refs/heads/main": SHA1}},
                ]
            })
            # o/upstream coalesced across the 2 callers: 1 POST for o/upstream + 1 for fork1 + 1 for fork2 = 3
            upstream_reqs = [r for r in up.requests if "/o/upstream/" in r["path"]]
            self.assertEqual(len(upstream_reqs), 1)
            for req in up.requests:
                self.assertGreaterEqual(req["t_recv_ns"], t_before)

    def test_bounded_lru_idle_conn_pool_eviction(self):
        def handler(h, idx, body):
            send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA1)))

        with MockUpstream(handler) as up1, MockUpstream(handler) as up2, MockUpstream(handler) as up3:
            with RunningService(window_ms=1, pool_size=4, max_idle_conns=2) as svc:
                for up in (up1, up2, up3, up1):
                    s, r = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"])
                    self.assertEqual((s, r), (200, {"refs": {"refs/heads/main": SHA1}}))
                _, metrics = svc.request("GET", "/v1/metrics")
                self.assertGreaterEqual(metrics["idle_conn_evictions"], 1)

        # Direct pool test verifying evicted socket is explicitly closed
        metrics = rrs.Metrics()
        pool = rrs.UpstreamPool(max_workers=2, metrics=metrics, max_idle_conns=1)
        try:
            with MockUpstream(handler) as up1, MockUpstream(handler) as up2:
                p1 = int(up1.origin.rsplit(":", 1)[1])
                p2 = int(up2.origin.rsplit(":", 1)[1])
                t1 = ("http", "127.0.0.1", p1, "/git-upload-pack")
                t2 = ("http", "127.0.0.1", p2, "/git-upload-pack")
                now_ns = time.monotonic_ns()
                pool.execute(t1, ["refs/heads/main"], 3.0, now_ns)
                evicted_conn = pool._idle_by_key[("http", "127.0.0.1", p1)][0]
                self.assertIsNotNone(evicted_conn.sock)
                pool.execute(t2, ["refs/heads/main"], 3.0, now_ns)
                self.assertIsNone(evicted_conn.sock)
                self.assertEqual(metrics.snapshot()["idle_conn_evictions"], 1)
        finally:
            pool.shutdown()

    def test_adaptive_burst_coalescing(self):
        all_refs = [
            ("refs/heads/main", SHA1),
            ("refs/pull/1/head", SHA2),
            ("refs/pull/2/head", SHA3),
        ]

        def handler(h, idx, body):
            matched = [(r, s) for r, s in all_refs if f"ref-prefix {r}\n".encode("ascii") in body]
            send_raw_response(h, 200, valid_ls_refs_body(*matched))

        with MockUpstream(handler) as up, RunningService(
            window_ms=10, burst_coalesce_ms=80, pool_size=4
        ) as svc:
            # Prime 1st arrival on o/r so next arrival triggers >= 2 arrivals in 500ms -> 80ms burst window
            s0, r0 = svc.post_ls_refs(up.origin, "o/r", ["refs/heads/main"])
            self.assertEqual((s0, r0), (200, {"refs": {"refs/heads/main": SHA1}}))

            with ThreadPoolExecutor(max_workers=2) as ex:
                f1 = ex.submit(svc.post_ls_refs, up.origin, "o/r", ["refs/pull/1/head"])
                # Sleep 30ms (> 10ms normal coalesce_ms, < 80ms burst_coalesce_ms)
                time.sleep(0.03)
                f2 = ex.submit(svc.post_ls_refs, up.origin, "o/r", ["refs/pull/2/head"])
                self.assertEqual(f1.result(timeout=3), (200, {"refs": {"refs/pull/1/head": SHA2}}))
                self.assertEqual(f2.result(timeout=3), (200, {"refs": {"refs/pull/2/head": SHA3}}))

            _, metrics = svc.request("GET", "/v1/metrics")
            self.assertGreaterEqual(metrics["coalesced_requests"], 1)
            self.assertEqual(metrics["upstream_posts"], 2)

    def test_fast_and_group_deadline_lanes_isolated(self):
        def handler(h, idx, body):
            if b"ref-prefix refs/pull/1/head\n" in body and b"ref-prefix refs/heads/main\n" in body:
                # Slow 8s group read
                time.sleep(0.9)
                send_raw_response(h, 200, valid_ls_refs_body(("refs/heads/main", SHA1), ("refs/pull/1/head", SHA2)))
            else:
                # Fast 3s single-head read must not wait behind the slow group read
                send_raw_response(h, 200, valid_ls_refs_body(("refs/pull/2/head", SHA3)))

        with MockUpstream(handler) as up, RunningService(window_ms=5, pool_size=4, hedge_ms=0) as svc:
            with ThreadPoolExecutor(max_workers=2) as ex:
                f_group = ex.submit(
                    svc.post_ls_refs, up.origin, "o/r", ["refs/heads/main", "refs/pull/1/head"], 8.0
                )
                time.sleep(0.05)
                t0 = time.monotonic()
                f_fast = ex.submit(svc.post_ls_refs, up.origin, "o/r", ["refs/pull/2/head"], 3.0)
                s_fast, r_fast = f_fast.result(timeout=2)
                fast_elapsed = time.monotonic() - t0
                s_group, r_group = f_group.result(timeout=3)
            self.assertEqual((s_fast, r_fast), (200, {"refs": {"refs/pull/2/head": SHA3}}))
            self.assertLess(fast_elapsed, 0.5, f"fast lane blocked behind slow group lane: {fast_elapsed:.3f}s")
            self.assertEqual(
                (s_group, r_group),
                (200, {"refs": {"refs/heads/main": SHA1, "refs/pull/1/head": SHA2}}),
            )


class ProxySupportTest(unittest.TestCase):
    def _pool(self, proxy_url, no_proxy=""):
        env = dict(os.environ)
        env.pop("HTTPS_PROXY", None); env.pop("https_proxy", None)
        env["NO_PROXY"] = no_proxy; env.pop("no_proxy", None)
        old = dict(os.environ); os.environ.clear(); os.environ.update(env)
        try:
            return rrs.UpstreamPool(1, rrs.Metrics(), proxy_url=proxy_url)
        finally:
            os.environ.clear(); os.environ.update(old)

    def test_https_upstream_tunnels_via_proxy_with_auth(self):
        pool = self._pool("http://user:pass@proxy.example:3128")
        try:
            conn = pool._make_conn("https", "github.com", 443, 3.0)
            self.assertEqual((conn.host, conn.port), ("proxy.example", 3128))
            self.assertEqual((conn._tunnel_host, conn._tunnel_port), ("github.com", 443))
            self.assertIn("Proxy-Authorization", conn._tunnel_headers)
            conn.close()
        finally:
            pool.shutdown()

    def test_no_proxy_and_http_upstream_go_direct(self):
        pool = self._pool("http://proxy.example:3128", no_proxy="github.com")
        try:
            conn = pool._make_conn("https", "github.com", 443, 3.0)
            self.assertEqual(conn.host, "github.com"); self.assertIsNone(conn._tunnel_host); conn.close()
            conn = pool._make_conn("http", "127.0.0.1", 9999, 3.0)
            self.assertEqual(conn.host, "127.0.0.1"); conn.close()
        finally:
            pool.shutdown()

    def test_invalid_proxy_rejected(self):
        with self.assertRaises(ValueError):
            self._pool("ftp://proxy.example")

    def test_config_validation_rejects_out_of_range(self):
        for kw in ({"max_batch": 0}, {"max_batch": 9999},
                   {"max_workers": 0}, {"coalesce_ms": -1},
                   {"hedge_ms": float("inf")}, {"max_idle_conns": -1}):
            with self.assertRaises(ValueError, msg=str(kw)):
                rrs.RefReadService(**kw)
        # CLI: bad port exits nonzero with a clean message, no traceback
        proc = subprocess.run(
            [sys.executable, "-I", str(TOOLS / "ref_read_service.py"),
             "--port", "70000"], capture_output=True, text=True, timeout=10)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("invalid --port", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_second_daemon_same_port_fails_clean_and_restart_works(self):
        with RunningService() as svc:
            proc = subprocess.run(
                [sys.executable, "-I", str(TOOLS / "ref_read_service.py"),
                 "--host", "127.0.0.1", "--port", str(svc.port)],
                capture_output=True, text=True, timeout=10)
            self.assertEqual(proc.returncode, 2)
            self.assertIn("cannot bind", proc.stderr)
            self.assertNotIn("Traceback", proc.stderr)
            # original daemon unaffected
            status, health = svc.request("GET", "/healthz")
            self.assertEqual(status, 200)
            self.assertTrue(health["ok"])

    def test_sigterm_removes_port_file_and_drains_inflight(self):
        def handler(h, idx, body):
            time.sleep(0.4)  # in-flight when SIGTERM lands
            send_raw_response(h, 200, valid_ls_refs_body(
                ("refs/heads/main", SHA1)))
        with MockUpstream(handler) as up:
            with RunningService() as svc:
                port_file = Path(svc.tmpdir.name) / "port"
                self.assertTrue(port_file.exists())
                result = {}
                def call():
                    try:
                        result["r"] = svc.post_ls_refs(
                            up.origin, "o/r", ["refs/heads/main"],
                            timeout_s=3.0)
                    except Exception as exc:  # noqa: BLE001
                        result["err"] = exc
                t = threading.Thread(target=call)
                t.start()
                time.sleep(0.15)  # request is in flight upstream
                svc.proc.terminate()
                t.join(timeout=5)
                svc.proc.wait(timeout=5)
                # drained, not dropped; clean exit; no stale port file
                self.assertNotIn("err", result)
                self.assertEqual(result["r"][0], 200)
                self.assertEqual(svc.proc.returncode, 0)
                self.assertFalse(port_file.exists())
            # restart on a fresh port works (upgrade path)
            with RunningService() as svc2:
                status, health = svc2.request("GET", "/healthz")
                self.assertEqual(status, 200)
                self.assertTrue(health["ok"])


if __name__ == "__main__":
    unittest.main()
