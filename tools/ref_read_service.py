"""Local read-only Git protocol v2 ls-refs batching service (pure stdlib)."""
import argparse
import asyncio
import base64
from collections import OrderedDict, deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import http.client
import json
import math
import os
from pathlib import Path
import re
import signal
import socket
import sys
import threading
import time
import urllib.parse

REPO_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
REF_RE = re.compile(r"^(?:refs/heads/main|refs/pull/[1-9][0-9]*/(?:head|merge)|refs/heads/[A-Za-z0-9._/-]+)$")
PKT_REF_RE = re.compile(rb"^([0-9a-f]{40}) ([!-~]+)\n$")
PKT_LEN_RE = re.compile(rb"^[0-9a-f]{4}$")
WARNING_STALE_RE = re.compile(r"\b11[01]\b")
ZERO_SHA = "0" * 40
MAX_RESPONSE_BODY_BYTES = 1024 * 1024  # local JSON request cap
SERVICE_VERSION = "2"  # bump on wire/ops-visible changes; healthz reports it
_STARTED_MONO = time.monotonic()


def packet(line: bytes) -> bytes:
    return f"{len(line) + 4:04x}".encode("ascii") + line


def is_valid_ref(ref: str) -> bool:
    if not isinstance(ref, str) or not REF_RE.fullmatch(ref):
        return False
    if ref == "refs/heads/main" or ref.startswith("refs/pull/"):
        return True
    # Safe writer/slot branch ref checks under refs/heads/
    if ".." in ref or "//" in ref or "@{" in ref:
        return False
    if ref.endswith("/") or ref.endswith(".") or ref.endswith(".lock"):
        return False
    parts = ref.split("/")
    for part in parts[2:]:
        if not part or part in (".", "..") or part.endswith(".lock"):
            return False
    return True


def validate_and_normalize_origin(
    origin: str, repository: str, *, allow_loopback_origin: bool
) -> tuple[str, tuple[str, str, int, str]]:
    """Return (normalized_origin, (scheme, host, port, upload_pack_path)) or raise ValueError."""
    if not isinstance(origin, str) or not origin:
        raise ValueError("invalid_origin")
    if not isinstance(repository, str) or not REPO_RE.fullmatch(repository):
        raise ValueError("invalid_repository")

    parsed = urllib.parse.urlsplit(origin)
    if parsed.username is not None or parsed.password is not None or parsed.query or parsed.fragment:
        raise ValueError("invalid_origin")

    if parsed.scheme == "https":
        if parsed.netloc != "github.com":
            raise ValueError("disallowed_origin_host")
        expected = f"/{repository}"
        if parsed.path not in (expected, expected + ".git"):
            raise ValueError("origin_repo_mismatch")
        normalized = f"https://github.com/{repository.lower()}"
        return normalized, ("https", "github.com", 443, f"/{repository}.git/git-upload-pack")

    if parsed.scheme == "http" and allow_loopback_origin:
        host = parsed.hostname
        if host not in ("127.0.0.1", "localhost", "::1"):
            raise ValueError("disallowed_origin_host")
        try:
            port = parsed.port or 80
        except ValueError as exc:
            raise ValueError("invalid_origin") from exc
        if not (1 <= port <= 65535):
            raise ValueError("invalid_origin")
        path = parsed.path.rstrip("/")
        if not path:
            upload_path = "/git-upload-pack"
        elif path.endswith("/git-upload-pack"):
            upload_path = path
        elif path.endswith(".git"):
            upload_path = f"{path}/git-upload-pack"
        else:
            upload_path = f"{path}/git-upload-pack"
        host_fmt = f"[{host}]" if ":" in host else host
        normalized = f"http://{host_fmt}:{port}{path.removesuffix('.git').lower()}"
        return normalized, ("http", host, port, upload_path)

    raise ValueError("disallowed_origin")


def parse_ls_refs_response(
    raw: bytes, unique_refs: list[str], *, max_prefix_bleed: int = 256
) -> dict[str, str]:
    """Wire-exact gitprotocol-v2 ls-refs pkt-line parser. Fail closed on any anomaly."""
    unique_set = set(unique_refs)
    parsed: dict[str, str] = {}
    bleed_count = 0
    bleed_limit = max_prefix_bleed * len(unique_refs)
    pos = 0
    total = len(raw)
    saw_flush = False

    while pos < total:
        if pos + 4 > total:
            raise UpstreamProtocolError("truncated pkt-line header")
        hdr = raw[pos:pos + 4]
        if not PKT_LEN_RE.fullmatch(hdr):
            raise UpstreamProtocolError("invalid pkt-line length")
        pkt_len = int(hdr, 16)
        if pkt_len == 0:
            pos += 4
            if pos != total:
                raise UpstreamProtocolError("trailing bytes after 0000 flush-pkt")
            saw_flush = True
            break
        if pkt_len in (1, 2, 3):
            raise UpstreamProtocolError("unexpected control packet")
        if pkt_len == 4:
            raise UpstreamProtocolError("empty 0004 packet")
        if pos + pkt_len > total:
            raise UpstreamProtocolError("truncated pkt-line payload")

        payload = raw[pos + 4:pos + pkt_len]
        pos += pkt_len

        if payload.startswith(b"ERR "):
            raise UpstreamProtocolError("upstream ERR packet")
        if b"\r" in payload:
            raise UpstreamProtocolError("CR byte in packet")
        m = PKT_REF_RE.fullmatch(payload)
        if not m:
            raise UpstreamProtocolError("malformed ref packet")
        oid_b, ref_b = m.groups()
        oid = oid_b.decode("ascii")
        if oid == ZERO_SHA:
            raise UpstreamProtocolError("zero SHA advertised")
        refname = ref_b.decode("ascii")

        if refname in parsed:
            raise UpstreamProtocolError("duplicate ref advertised")
        if refname in unique_set:
            parsed[refname] = oid
        elif any(refname.startswith(req) for req in unique_refs):
            # Prefix-bleed (e.g., refs/heads/main-old when refs/heads/main was requested): ignore up to cap.
            bleed_count += 1
            if bleed_count > bleed_limit:
                raise UpstreamProtocolError("prefix-bleed limit exceeded")
            continue
        else:
            raise UpstreamProtocolError("unexpected ref advertised")

    if not saw_flush:
        raise UpstreamProtocolError("missing terminal 0000 flush-pkt")
    return parsed


class UpstreamTimeoutError(Exception):
    pass


class UpstreamProtocolError(Exception):
    def __init__(
        self,
        message: str,
        *,
        status_code: int | None = None,
        connection_reset: bool = False,
    ) -> None:
        super().__init__(message)
        self.status_code = status_code
        self.connection_reset = connection_reset


class _NoDelayHTTPConnection(http.client.HTTPConnection):
    def connect(self):
        super().connect()
        if self.sock is not None:
            try:
                self.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            except OSError:
                pass


class _NoDelayHTTPSConnection(http.client.HTTPSConnection):
    def connect(self):
        super().connect()
        if self.sock is not None:
            try:
                self.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            except OSError:
                pass


class Metrics:
    def __init__(self) -> None:
        self._lock = threading.Lock()
        self.requests_total = 0
        self.batches_total = 0
        self.upstream_posts = 0
        self.upstream_bytes_sent = 0
        self.upstream_bytes_recv = 0
        self.timeouts = 0
        self.coalesced_requests = 0
        self.pool_reconnects = 0
        self.hedges_fired = 0
        self.hedges_won = 0
        self.hedges_suppressed_cooldown = 0
        self.cooldown_trips = 0
        self.idle_conn_evictions = 0
        self.rejections: dict[str, int] = {}

    def inc(self, field_name: str, amount: int = 1) -> None:
        with self._lock:
            setattr(self, field_name, getattr(self, field_name) + amount)

    def reject(self, reason: str) -> None:
        with self._lock:
            self.rejections[reason] = self.rejections.get(reason, 0) + 1

    def snapshot(self) -> dict:
        with self._lock:
            return {
                "requests_total": self.requests_total,
                "batches_total": self.batches_total,
                "upstream_posts": self.upstream_posts,
                "upstream_bytes_sent": self.upstream_bytes_sent,
                "upstream_bytes_recv": self.upstream_bytes_recv,
                "timeouts": self.timeouts,
                "coalesced_requests": self.coalesced_requests,
                "pool_reconnects": self.pool_reconnects,
                "hedges_fired": self.hedges_fired,
                "hedges_won": self.hedges_won,
                "hedges_suppressed_cooldown": self.hedges_suppressed_cooldown,
                "cooldown_trips": self.cooldown_trips,
                "idle_conn_evictions": self.idle_conn_evictions,
                "rejections": dict(self.rejections),
            }


class UpstreamPool:
    """Bounded worker pool with thread-safe LRU bounded idle keep-alive connections."""

    def __init__(
        self,
        max_workers: int,
        metrics: Metrics,
        *,
        hedge_workers: int = 2,
        max_idle_conns: int = 32,
        max_prefix_bleed: int = 256,
        proxy_url: str | None = None,
    ) -> None:
        # CONNECT proxy for https upstreams (VM/CI egress). Default: HTTPS_PROXY/https_proxy env.
        # Loopback/http upstreams and NO_PROXY hosts always go direct.
        if proxy_url is None:
            proxy_url = os.environ.get("HTTPS_PROXY") or os.environ.get("https_proxy") or ""
        self._proxy = urllib.parse.urlsplit(proxy_url) if proxy_url else None
        if self._proxy is not None and (self._proxy.scheme not in ("http", "https") or not self._proxy.hostname):
            raise ValueError("invalid HTTPS_PROXY")
        self._no_proxy = [h.strip().lower().lstrip(".") for h in
                          (os.environ.get("NO_PROXY") or os.environ.get("no_proxy") or "").split(",") if h.strip()]
        self._executor = ThreadPoolExecutor(max_workers=max_workers, thread_name_prefix="ref-upstream")
        self._hedge_executor = ThreadPoolExecutor(max_workers=hedge_workers, thread_name_prefix="ref-hedge")
        self._metrics = metrics
        self._max_idle_conns = max(0, max_idle_conns)
        self._max_prefix_bleed = max(0, max_prefix_bleed)
        self._idle_lock = threading.Lock()
        self._idle_by_key: dict[tuple[str, str, int], list[http.client.HTTPConnection]] = {}
        self._idle_lru: OrderedDict[int, tuple[tuple[str, str, int], http.client.HTTPConnection]] = OrderedDict()
        self._all_conns_lock = threading.Lock()
        self._all_conns: list[http.client.HTTPConnection] = []

    def _proxied(self, scheme: str, host: str) -> bool:
        if scheme != "https" or self._proxy is None:
            return False
        h = host.lower()
        return not any(h == n or h.endswith("." + n) for n in self._no_proxy)

    def _make_conn(self, scheme: str, host: str, port: int, timeout: float) -> http.client.HTTPConnection:
        if self._proxied(scheme, host):
            proxy = self._proxy
            conn = _NoDelayHTTPSConnection(proxy.hostname, proxy.port or 3128, timeout=timeout)
            headers = {}
            if proxy.username:
                cred = f"{urllib.parse.unquote(proxy.username)}:{urllib.parse.unquote(proxy.password or '')}"
                headers["Proxy-Authorization"] = "Basic " + base64.b64encode(cred.encode()).decode()
            conn.set_tunnel(host, port, headers)
        else:
            cls = _NoDelayHTTPSConnection if scheme == "https" else _NoDelayHTTPConnection
            conn = cls(host, port, timeout=timeout)
        with self._all_conns_lock:
            self._all_conns.append(conn)
        return conn

    def _close_conn(self, conn: http.client.HTTPConnection | None) -> None:
        if conn is not None:
            try:
                conn.close()
            except Exception:
                pass
            with self._all_conns_lock:
                try:
                    self._all_conns.remove(conn)
                except ValueError:
                    pass

    def _checkout_idle_conn(self, key: tuple[str, str, int]) -> http.client.HTTPConnection | None:
        with self._idle_lock:
            lst = self._idle_by_key.get(key)
            if not lst:
                return None
            conn = lst.pop()
            if not lst:
                del self._idle_by_key[key]
            self._idle_lru.pop(id(conn), None)
            return conn

    def _return_idle_conn(self, key: tuple[str, str, int], conn: http.client.HTTPConnection) -> None:
        if self._max_idle_conns <= 0:
            self._close_conn(conn)
            return
        evicted: list[http.client.HTTPConnection] = []
        with self._idle_lock:
            self._idle_by_key.setdefault(key, []).append(conn)
            cid = id(conn)
            self._idle_lru[cid] = (key, conn)
            self._idle_lru.move_to_end(cid)
            while len(self._idle_lru) > self._max_idle_conns:
                _, (ev_key, ev_conn) = self._idle_lru.popitem(last=False)
                lst = self._idle_by_key.get(ev_key)
                if lst:
                    try:
                        lst.remove(ev_conn)
                    except ValueError:
                        pass
                    if not lst:
                        del self._idle_by_key[ev_key]
                evicted.append(ev_conn)
        for ev_conn in evicted:
            self._close_conn(ev_conn)
            self._metrics.inc("idle_conn_evictions")

    def execute(
        self,
        target: tuple[str, str, int, str],
        unique_refs: list[str],
        timeout_s: float,
        max_arrival_ns: int,
        force_fresh: bool = False,
    ) -> dict[str, str]:
        scheme, host, port, upload_path = target
        key = (scheme, host, port)

        body = (
            packet(b"command=ls-refs\n")
            + b"0001"
            + b"".join(packet(f"ref-prefix {r}\n".encode("ascii")) for r in unique_refs)
            + b"0000"
        )
        headers = {
            "Content-Type": "application/x-git-upload-pack-request",
            "Accept": "application/x-git-upload-pack-result",
            "Git-Protocol": "version=2",
            "Cache-Control": "no-cache, no-store",
        }
        max_bytes = min(1048576, max(32768, 1024 * len(unique_refs)))
        deadline = time.monotonic() + timeout_s

        for attempt in range(2):
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise UpstreamTimeoutError("deadline exceeded before send")

            if force_fresh:
                conn = self._make_conn(scheme, host, port, remaining)
                reused = False
            else:
                conn = self._checkout_idle_conn(key)
                reused = conn is not None and conn.sock is not None
                if conn is None:
                    conn = self._make_conn(scheme, host, port, remaining)
                elif conn.sock is None:
                    self._close_conn(conn)
                    conn = self._make_conn(scheme, host, port, remaining)
                    reused = False
                else:
                    conn.timeout = remaining
                    try:
                        conn.sock.settimeout(remaining)
                    except OSError:
                        self._close_conn(conn)
                        conn = self._make_conn(scheme, host, port, remaining)
                        reused = False

            t_upstream_send = time.monotonic_ns()
            if t_upstream_send < max_arrival_ns:
                raise RuntimeError(
                    f"t_upstream_send ({t_upstream_send}) < max_arrival ({max_arrival_ns})"
                )

            try:
                self._metrics.inc("upstream_posts")
                self._metrics.inc("upstream_bytes_sent", len(body))
                conn.request("POST", upload_path, body=body, headers=headers)
                resp = conn.getresponse()
            except (
                http.client.RemoteDisconnected,
                EOFError,
                BrokenPipeError,
                ConnectionResetError,
            ) as exc:
                self._close_conn(conn)
                if reused and attempt == 0:
                    self._metrics.inc("pool_reconnects")
                    continue
                raise UpstreamProtocolError(
                    f"upstream connection closed: {exc}", connection_reset=True
                ) from exc
            except (TimeoutError, socket.timeout) as exc:
                self._close_conn(conn)
                raise UpstreamTimeoutError("upstream timeout") from exc
            except OSError as exc:
                self._close_conn(conn)
                if reused and attempt == 0:
                    self._metrics.inc("pool_reconnects")
                    continue
                raise UpstreamProtocolError(f"upstream socket error: {exc}") from exc
            except http.client.HTTPException as exc:
                self._close_conn(conn)
                raise UpstreamProtocolError(f"upstream HTTP error: {exc}") from exc

            # Response headers received; validate before reading body.
            try:
                if resp.status != 200:
                    raise UpstreamProtocolError(
                        f"upstream HTTP {resp.status}", status_code=resp.status
                    )
                ctype = resp.getheader("Content-Type", "")
                if ctype.strip() != "application/x-git-upload-pack-result":
                    raise UpstreamProtocolError(f"unexpected content-type: {ctype!r}")
                age_hdr = resp.getheader("Age")
                if age_hdr is not None and age_hdr.strip() != "0":
                    raise UpstreamProtocolError(f"stale Age header: {age_hdr!r}")
                warn_hdr = resp.getheader("Warning")
                if warn_hdr is not None and WARNING_STALE_RE.search(warn_hdr):
                    raise UpstreamProtocolError(f"stale Warning header: {warn_hdr!r}")

                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise UpstreamTimeoutError("upstream timeout before body")
                if conn.sock is not None:
                    conn.sock.settimeout(remaining)

                raw = resp.read(max_bytes + 1)
                self._metrics.inc("upstream_bytes_recv", len(raw))
                if len(raw) > max_bytes:
                    raise UpstreamProtocolError("upstream response exceeded max-filesize")
                result = parse_ls_refs_response(
                    raw, unique_refs, max_prefix_bleed=self._max_prefix_bleed
                )
                if force_fresh:
                    self._close_conn(conn)
                else:
                    self._return_idle_conn(key, conn)
                return result
            except (TimeoutError, socket.timeout) as exc:
                self._close_conn(conn)
                raise UpstreamTimeoutError("upstream timeout reading body") from exc
            except UpstreamTimeoutError:
                self._close_conn(conn)
                raise
            except (UpstreamProtocolError, http.client.HTTPException, OSError, ValueError) as exc:
                self._close_conn(conn)
                if isinstance(exc, UpstreamProtocolError):
                    raise
                raise UpstreamProtocolError(str(exc)) from exc

        raise UpstreamProtocolError("upstream retry exhausted")

    async def run(
        self,
        loop: asyncio.AbstractEventLoop,
        target: tuple[str, str, int, str],
        unique_refs: list[str],
        timeout_s: float,
        max_arrival_ns: int,
        force_fresh: bool = False,
    ) -> dict[str, str]:
        executor = self._hedge_executor if force_fresh else self._executor
        return await loop.run_in_executor(
            executor,
            self.execute,
            target,
            unique_refs,
            timeout_s,
            max_arrival_ns,
            force_fresh,
        )

    def shutdown(self) -> None:
        with self._idle_lock:
            self._idle_by_key.clear()
            self._idle_lru.clear()
        with self._all_conns_lock:
            for conn in self._all_conns:
                try:
                    conn.close()
                except Exception:
                    pass
            self._all_conns.clear()
        self._executor.shutdown(wait=False, cancel_futures=True)
        self._hedge_executor.shutdown(wait=False, cancel_futures=True)


@dataclass
class Waiter:
    refs: list[str]
    t_arrival_ns: int
    deadline_mono: float
    future: asyncio.Future
    transport: asyncio.Transport | None = None
    req_seq: int = 0
    client_req_seq: int | None = None
    want_envelope: bool = False

    def is_expired_or_gone(self, now_mono: float) -> bool:
        if self.future.done():
            return True
        if now_mono >= self.deadline_mono:
            return True
        if self.transport is not None and self.transport.is_closing():
            return True
        return False


@dataclass
class RepoQueue:
    target: tuple[str, str, int, str]
    inflight: bool = False
    pending: list[Waiter] = field(default_factory=list)
    timer_handle: asyncio.TimerHandle | None = None
    recent_arrivals: deque[float] = field(default_factory=deque)
    last_batch_had_queued: bool = False


class RefReadService:
    def __init__(
        self,
        *,
        window_ms: float | None = None,
        coalesce_ms: float = 15.0,
        burst_coalesce_ms: float = 30.0,
        max_batch: int = 64,
        pool_size: int | None = None,
        max_workers: int = 12,
        hedge_workers: int = 2,
        max_idle_conns: int = 32,
        hedge_ms: float = 1200.0,
        hedge_cooldown_sec: float = 20.0,
        max_prefix_bleed: int = 256,
        allow_loopback_origin: bool = False,
    ) -> None:
        eff_workers_check = pool_size if pool_size is not None else max_workers
        for name, val, lo, hi in (
            ("coalesce_ms", coalesce_ms, 0, 500),
            ("burst_coalesce_ms", burst_coalesce_ms, 0, 500),
            ("max_batch", max_batch, 1, 256),
            ("max_workers", eff_workers_check, 1, 64),
            ("hedge_workers", hedge_workers, 1, 16),
            ("max_idle_conns", max_idle_conns, 0, 256),
            ("hedge_ms", hedge_ms, 0, 10000),
            ("hedge_cooldown_sec", hedge_cooldown_sec, 0, 3600),
            ("max_prefix_bleed", max_prefix_bleed, 0, 4096),
        ):
            if not (lo <= val <= hi) or (isinstance(val,float) and not math.isfinite(val)):
                raise ValueError(f"invalid {name}: {val!r} (want {lo}..{hi})")
        eff_coalesce_ms = window_ms if window_ms is not None else coalesce_ms
        self.coalesce_s = max(0.0, eff_coalesce_ms / 1000.0)
        self.window_s = self.coalesce_s
        capped_burst_ms = min(500.0, max(0.0, burst_coalesce_ms))
        self.burst_coalesce_s = capped_burst_ms / 1000.0
        self.max_batch = max_batch
        eff_workers = pool_size if pool_size is not None else max_workers
        self.hedge_s = max(0.0, hedge_ms / 1000.0)
        self.hedge_cooldown_sec = max(0.0, hedge_cooldown_sec)
        self.allow_loopback_origin = allow_loopback_origin
        self.metrics = Metrics()
        self.pool = UpstreamPool(
            eff_workers,
            self.metrics,
            hedge_workers=hedge_workers,
            max_idle_conns=max_idle_conns,
            max_prefix_bleed=max_prefix_bleed,
        )
        self.queues: dict[tuple[str, str, str], RepoQueue] = {}
        self._origin_cooldown_until: dict[str, float] = {}
        self._seq = 0

    def _next_seq(self) -> int:
        self._seq += 1
        return self._seq

    def _trip_cooldown(self, norm_origin: str) -> None:
        if self.hedge_cooldown_sec > 0:
            self._origin_cooldown_until[norm_origin] = time.monotonic() + self.hedge_cooldown_sec
            self.metrics.inc("cooldown_trips")

    def _in_cooldown(self, norm_origin: str) -> bool:
        until = self._origin_cooldown_until.get(norm_origin)
        if until is None:
            return False
        if time.monotonic() < until:
            return True
        del self._origin_cooldown_until[norm_origin]
        return False

    def _clear_cooldown(self, norm_origin: str) -> None:
        self._origin_cooldown_until.pop(norm_origin, None)

    def _maybe_trip_on_error(self, norm_origin: str, exc: BaseException) -> None:
        if isinstance(exc, UpstreamProtocolError) and (
            exc.status_code in (429, 503) or exc.connection_reset
        ):
            self._trip_cooldown(norm_origin)

    @staticmethod
    def _record_arrival(q: RepoQueue, now: float) -> None:
        cutoff = now - 0.5
        while q.recent_arrivals and q.recent_arrivals[0] < cutoff:
            q.recent_arrivals.popleft()
        q.recent_arrivals.append(now)

    def _current_coalesce_delay(self, q: RepoQueue, now: float) -> float:
        cutoff = now - 0.5
        while q.recent_arrivals and q.recent_arrivals[0] < cutoff:
            q.recent_arrivals.popleft()
        if len(q.recent_arrivals) >= 2 or q.last_batch_had_queued:
            return self.burst_coalesce_s
        return self.coalesce_s

    def _prune_pending(self, q: RepoQueue) -> None:
        now = time.monotonic()
        kept: list[Waiter] = []
        for w in q.pending:
            if w.is_expired_or_gone(now):
                if not w.future.done():
                    self.metrics.inc("timeouts")
                    w.future.set_exception(UpstreamTimeoutError("waiter deadline expired before dispatch"))
            else:
                kept.append(w)
        q.pending = kept

    def _schedule_dispatch(self, loop: asyncio.AbstractEventLoop, key: tuple[str, str, str]) -> None:
        q = self.queues[key]
        if q.inflight or q.timer_handle is not None:
            return
        delay = self._current_coalesce_delay(q, time.monotonic())
        q.timer_handle = loop.call_later(
            delay,
            lambda: asyncio.ensure_future(self._dispatch_next(loop, key), loop=loop),
        )

    async def _dispatch_next(self, loop: asyncio.AbstractEventLoop, key: tuple[str, str, str]) -> None:
        q = self.queues.get(key)
        if q is None:
            return
        q.timer_handle = None
        if q.inflight:
            return

        self._prune_pending(q)
        if not q.pending:
            return

        # Select batch of waiters up to max_batch unique_refs (unless a single waiter > max_batch).
        batch: list[Waiter] = []
        unique_refs: list[str] = []
        seen_refs: set[str] = set()

        while q.pending:
            w = q.pending[0]
            new_refs = [r for r in w.refs if r not in seen_refs]
            if batch and len(unique_refs) + len(new_refs) > self.max_batch:
                break
            q.pending.pop(0)
            batch.append(w)
            for r in new_refs:
                seen_refs.add(r)
                unique_refs.append(r)

        if len(batch) > 1:
            self.metrics.inc("coalesced_requests", len(batch) - 1)
        self.metrics.inc("batches_total")

        now = time.monotonic()
        remaining_budget = max(w.deadline_mono - now for w in batch)
        if remaining_budget <= 0:
            for w in batch:
                if not w.future.done():
                    self.metrics.inc("timeouts")
                    w.future.set_exception(UpstreamTimeoutError("batch deadline expired"))
            if q.pending:
                asyncio.ensure_future(self._dispatch_next(loop, key), loop=loop)
            return

        max_arrival_ns = max(w.t_arrival_ns for w in batch)
        dispatch_seq = self._next_seq()
        flight_id = f"f{dispatch_seq}"
        upstream_start_ns = time.monotonic_ns()
        q.inflight = True
        try:
            # Never combine two upstream advertisements into one caller reply.
            merged = await self._run_chunk_with_hedge(
                loop, key[0], q.target, unique_refs, remaining_budget, max_arrival_ns, batch
            )

            upstream_end_ns = time.monotonic_ns()
            for w in batch:
                if not w.future.done():
                    env = {
                        "flight_id": flight_id,
                        "req_seq": w.req_seq,
                        "client_req_seq": w.client_req_seq,
                        "dispatch_seq": dispatch_seq,
                        "t_arrival_ns": w.t_arrival_ns,
                        "upstream_start_mono_ns": upstream_start_ns,
                        "upstream_end_mono_ns": upstream_end_ns,
                        "batch_waiters": len(batch),
                    }
                    w.future.set_result(({r: merged[r] for r in w.refs if r in merged}, env))
        except UpstreamTimeoutError as exc:
            self.metrics.inc("timeouts")
            for w in batch:
                if not w.future.done():
                    w.future.set_exception(exc)
        except Exception as exc:
            for w in batch:
                if not w.future.done():
                    w.future.set_exception(exc)
        finally:
            q.inflight = False
            self._prune_pending(q)
            q.last_batch_had_queued = bool(q.pending)
            if q.pending:
                asyncio.ensure_future(self._dispatch_next(loop, key), loop=loop)

    @staticmethod
    def _consume_bg_exception(fut: asyncio.Future) -> None:
        if not fut.cancelled():
            fut.exception()

    async def _run_chunk_with_hedge(
        self,
        loop: asyncio.AbstractEventLoop,
        norm_origin: str,
        target: tuple[str, str, int, str],
        chunk: list[str],
        rem: float,
        max_arrival_ns: int,
        batch: list[Waiter],
    ) -> dict[str, str]:
        if not (self.hedge_s > 0 and rem > self.hedge_s + 0.4):
            t_start = time.monotonic()
            try:
                res = await self.pool.run(loop, target, chunk, rem, max_arrival_ns, force_fresh=False)
            except Exception as exc:
                self._maybe_trip_on_error(norm_origin, exc)
                raise
            if self.hedge_s > 0 and (time.monotonic() - t_start) < self.hedge_s:
                self._clear_cooldown(norm_origin)
            return res

        t1 = asyncio.ensure_future(
            self.pool.run(loop, target, chunk, rem, max_arrival_ns, force_fresh=False)
        )
        done, _ = await asyncio.wait({t1}, timeout=self.hedge_s)
        if t1 in done:
            exc = t1.exception()
            if exc is not None:
                self._maybe_trip_on_error(norm_origin, exc)
                raise exc
            self._clear_cooldown(norm_origin)
            return t1.result()

        if self._in_cooldown(norm_origin):
            self.metrics.inc("hedges_suppressed_cooldown")
            try:
                return await t1
            except Exception as exc:
                self._maybe_trip_on_error(norm_origin, exc)
                raise

        rem2 = max(w.deadline_mono - time.monotonic() for w in batch)
        if rem2 <= 0.4:
            try:
                return await t1
            except Exception as exc:
                self._maybe_trip_on_error(norm_origin, exc)
                raise

        self.metrics.inc("hedges_fired")
        t2 = asyncio.ensure_future(
            self.pool.run(loop, target, chunk, rem2, max_arrival_ns, force_fresh=True)
        )
        done, pending = await asyncio.wait({t1, t2}, return_when=asyncio.FIRST_COMPLETED)

        # Fail closed immediately if any completed task raised a non-timeout error (e.g. UpstreamProtocolError).
        for task in done:
            exc = task.exception()
            if exc is not None and not isinstance(exc, UpstreamTimeoutError):
                self._maybe_trip_on_error(norm_origin, exc)
                for p in pending:
                    p.add_done_callback(self._consume_bg_exception)
                raise exc

        # If any completed task succeeded, return it (incrementing hedges_won if t2 won).
        for task in (t1, t2):
            if task in done and task.exception() is None:
                if task is t2:
                    self.metrics.inc("hedges_won")
                for p in pending:
                    p.add_done_callback(self._consume_bg_exception)
                return task.result()

        # Otherwise all completed task(s) raised UpstreamTimeoutError.
        if pending:
            remaining_task = next(iter(pending))
            try:
                res = await remaining_task
            except UpstreamTimeoutError:
                self._trip_cooldown(norm_origin)
                raise
            except Exception as exc:
                self._maybe_trip_on_error(norm_origin, exc)
                raise
            if remaining_task is t2:
                self.metrics.inc("hedges_won")
            return res

        # Both finished in done and both raised UpstreamTimeoutError.
        self._trip_cooldown(norm_origin)
        raise next(iter(done)).exception()

    def _validate_item(
        self,
        item: dict,
        default_timeout_s: float | None = None,
    ) -> tuple[str, tuple[str, str, int, str], str, list[str], float, bool]:
        if not isinstance(item, dict):
            self.metrics.reject("invalid_json")
            raise ValueError("request item must be a JSON object")

        origin = item.get("origin")
        repository = item.get("repository")
        refs = item.get("refs")
        timeout_s = item.get("timeout_s", default_timeout_s)
        direct = item.get("direct", False)
        want_envelope = item.get("envelope", False)
        client_req_seq = item.get("client_req_seq")

        if not isinstance(want_envelope, bool):
            self.metrics.reject("invalid_envelope")
            raise ValueError("envelope must be a boolean")
        if client_req_seq is not None and (
            not isinstance(client_req_seq, int) or isinstance(client_req_seq, bool)
            or client_req_seq < 0
        ):
            self.metrics.reject("invalid_client_req_seq")
            raise ValueError("invalid client_req_seq")
        if not isinstance(direct, bool):
            self.metrics.reject("invalid_direct")
            raise ValueError("direct must be a boolean")

        if (
            not isinstance(timeout_s, (int, float))
            or isinstance(timeout_s, bool)
            or not math.isfinite(timeout_s)
            or timeout_s <= 0
            or timeout_s > 300
        ):
            self.metrics.reject("invalid_timeout")
            raise ValueError("invalid timeout_s")

        if not isinstance(refs, list) or not refs or any(not is_valid_ref(r) for r in refs):
            self.metrics.reject("invalid_refs")
            raise ValueError("invalid refs")

        try:
            norm_origin, target = validate_and_normalize_origin(
                origin, repository, allow_loopback_origin=self.allow_loopback_origin
            )
        except ValueError as exc:
            self.metrics.reject(str(exc))
            raise

        dedup_refs = list(dict.fromkeys(refs))
        return norm_origin, target, repository.lower(), dedup_refs, float(timeout_s), direct, want_envelope, client_req_seq

    async def _execute_validated_item(
        self,
        loop: asyncio.AbstractEventLoop,
        validated: tuple,
        t_arrival_ns: int,
        transport: asyncio.Transport | None,
    ) -> dict[str, str]:
        self.metrics.inc("requests_total")
        norm_origin, target, repo_lower, dedup_refs, timeout_s, direct, want_envelope, client_req_seq = validated

        req_seq = self._next_seq()
        if direct:
            self.metrics.inc("batches_total")
            dispatch_seq = self._next_seq()
            upstream_start_ns = time.monotonic_ns()
            try:
                t_start = time.monotonic()
                merged = await self.pool.run(loop, target, dedup_refs, timeout_s, t_arrival_ns)
                if self.hedge_s > 0 and (time.monotonic() - t_start) < self.hedge_s:
                    self._clear_cooldown(norm_origin)
            except UpstreamTimeoutError:
                self.metrics.inc("timeouts")
                raise
            except Exception as exc:
                self._maybe_trip_on_error(norm_origin, exc)
                raise
            env = {
                "flight_id": f"f{dispatch_seq}", "req_seq": req_seq,
                "client_req_seq": client_req_seq, "dispatch_seq": dispatch_seq,
                "t_arrival_ns": t_arrival_ns,
                "upstream_start_mono_ns": upstream_start_ns,
                "upstream_end_mono_ns": time.monotonic_ns(),
                "batch_waiters": 1,
            }
            return {r: merged[r] for r in dedup_refs if r in merged}, env

        lane = "fast" if timeout_s <= 4.0 else "group"
        key = (norm_origin, repo_lower, lane)
        q = self.queues.get(key)
        if q is None:
            q = RepoQueue(target=target)
            self.queues[key] = q
        else:
            q.target = target

        now_mono = time.monotonic()
        self._record_arrival(q, now_mono)

        fut = loop.create_future()
        waiter = Waiter(
            refs=dedup_refs,
            t_arrival_ns=t_arrival_ns,
            deadline_mono=now_mono + timeout_s,
            future=fut,
            transport=transport,
            req_seq=req_seq,
            client_req_seq=client_req_seq,
            want_envelope=want_envelope,
        )
        q.pending.append(waiter)
        if not q.inflight:
            self._schedule_dispatch(loop, key)

        def _on_caller_timeout() -> None:
            if not fut.done():
                self.metrics.inc("timeouts")
                fut.set_exception(UpstreamTimeoutError("caller timeout"))

        timeout_handle = loop.call_later(timeout_s, _on_caller_timeout)
        try:
            return await fut
        finally:
            timeout_handle.cancel()

    async def handle_ls_refs(
        self,
        loop: asyncio.AbstractEventLoop,
        payload: dict,
        transport: asyncio.Transport | None,
    ) -> dict:
        t_arrival_ns = time.monotonic_ns()

        if not isinstance(payload, dict):
            self.metrics.reject("invalid_json")
            raise ValueError("request body must be a JSON object")

        if "items" in payload:
            items = payload.get("items")
            if not isinstance(items, list) or not items:
                self.metrics.reject("invalid_items")
                raise ValueError("items must be a non-empty list")

            default_timeout = payload.get("timeout_s")
            if default_timeout is not None and (
                not isinstance(default_timeout, (int, float))
                or isinstance(default_timeout, bool)
                or not math.isfinite(default_timeout)
                or default_timeout <= 0
                or default_timeout > 300
            ):
                self.metrics.reject("invalid_timeout")
                raise ValueError("invalid timeout_s")

            validated_items = [
                self._validate_item(item, default_timeout_s=default_timeout)
                for item in items
            ]
            outcomes = await asyncio.gather(
                *[
                    self._execute_validated_item(loop, v, t_arrival_ns, transport)
                    for v in validated_items
                ],
                return_exceptions=True,
            )
            results: list[dict] = []
            for v, out in zip(validated_items, outcomes):
                if isinstance(out, tuple):
                    entry = {"ok": True, "refs": out[0]}
                    if v[6]:
                        entry["envelope"] = out[1]
                    results.append(entry)
                elif isinstance(out, UpstreamTimeoutError):
                    results.append({"ok": False, "status": 504, "error": str(out)})
                elif isinstance(out, UpstreamProtocolError):
                    results.append({"ok": False, "status": 502, "error": str(out)})
                elif isinstance(out, ValueError):
                    results.append({"ok": False, "status": 400, "error": str(out)})
                else:
                    results.append({"ok": False, "status": 502, "error": str(out)})
            return {"results": results}

        validated = self._validate_item(payload)
        refs_map, env = await self._execute_validated_item(loop, validated, t_arrival_ns, transport)
        resp = {"refs": refs_map}
        if validated[6]:
            resp["envelope"] = env
        return resp


async def _read_http_request(
    reader: asyncio.StreamReader,
) -> tuple[str, str, dict[str, str], bytes] | None:
    try:
        request_line = await asyncio.wait_for(reader.readline(), timeout=5.0)
    except (asyncio.TimeoutError, ConnectionError):
        return None
    if not request_line:
        return None
    parts = request_line.decode("latin-1").rstrip("\r\n").split(" ")
    if len(parts) != 3:
        raise ValueError("malformed request line")
    method, path, _version = parts

    headers: dict[str, str] = {}
    while True:
        line = await asyncio.wait_for(reader.readline(), timeout=5.0)
        if not line or line in (b"\r\n", b"\n"):
            break
        decoded = line.decode("latin-1").rstrip("\r\n")
        if ":" not in decoded:
            raise ValueError("malformed header")
        k, v = decoded.split(":", 1)
        headers[k.strip().lower()] = v.strip()

    content_len = 0
    if "content-length" in headers:
        content_len = int(headers["content-length"])
        if content_len < 0 or content_len > MAX_RESPONSE_BODY_BYTES:
            raise ValueError("invalid content-length")
    body = await asyncio.wait_for(reader.readexactly(content_len), timeout=5.0) if content_len else b""
    return method, path, headers, body


def _send_json(writer: asyncio.StreamWriter, status: int, reason: str, obj: dict) -> None:
    if writer.is_closing():
        return
    data = json.dumps(obj, separators=(",", ":")).encode("utf-8")
    resp = (
        f"HTTP/1.1 {status} {reason}\r\n"
        f"Content-Type: application/json\r\n"
        f"Content-Length: {len(data)}\r\n"
        f"Connection: close\r\n"
        f"\r\n"
    ).encode("ascii") + data
    writer.write(resp)


async def handle_client(
    service: RefReadService,
    reader: asyncio.StreamReader,
    writer: asyncio.StreamWriter,
) -> None:
    sock = writer.transport.get_extra_info("socket")
    if sock is not None:
        try:
            sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        except OSError:
            pass

    loop = asyncio.get_running_loop()
    try:
        req = await _read_http_request(reader)
        if req is None:
            return
        method, path, _headers, body = req
        path_only = path.split("?", 1)[0]

        if method == "GET" and path_only == "/healthz":
            _send_json(writer, 200, "OK", {
                "ok": True, "version": SERVICE_VERSION, "pid": os.getpid(),
                "uptime_s": round(time.monotonic() - _STARTED_MONO, 3)})
        elif method == "GET" and path_only == "/v1/metrics":
            _send_json(writer, 200, "OK", service.metrics.snapshot())
        elif method == "POST" and path_only == "/v1/ls-refs":
            try:
                payload = json.loads(body.decode("utf-8"))
            except (UnicodeDecodeError, json.JSONDecodeError):
                service.metrics.reject("invalid_json")
                _send_json(writer, 400, "Bad Request", {"error": "invalid JSON"})
            else:
                try:
                    response_obj = await service.handle_ls_refs(loop, payload, writer.transport)
                except ValueError as exc:
                    _send_json(writer, 400, "Bad Request", {"error": str(exc)})
                except UpstreamTimeoutError as exc:
                    _send_json(writer, 504, "Gateway Timeout", {"error": str(exc)})
                except UpstreamProtocolError as exc:
                    _send_json(writer, 502, "Bad Gateway", {"error": str(exc)})
                else:
                    _send_json(writer, 200, "OK", response_obj)
        else:
            _send_json(writer, 404, "Not Found", {"error": "not found"})

        await writer.drain()
    except Exception:
        try:
            _send_json(writer, 400, "Bad Request", {"error": "malformed request"})
            await writer.drain()
        except Exception:
            pass
    finally:
        writer.close()


async def serve(args: argparse.Namespace) -> None:
    service = RefReadService(
        coalesce_ms=args.coalesce_ms,
        burst_coalesce_ms=args.burst_coalesce_ms,
        max_batch=args.max_batch,
        max_workers=args.max_workers,
        hedge_workers=args.hedge_workers,
        max_idle_conns=args.max_idle_conns,
        hedge_ms=args.hedge_ms,
        hedge_cooldown_sec=args.hedge_cooldown_sec,
        max_prefix_bleed=args.max_prefix_bleed,
        allow_loopback_origin=args.allow_loopback_origin,
    )
    handlers: set[asyncio.Task] = set()

    def _client(r, w):
        task = asyncio.ensure_future(handle_client(service, r, w))
        handlers.add(task)
        task.add_done_callback(handlers.discard)
        return task

    server = await asyncio.start_server(_client, host=args.host, port=args.port)
    bound_port = server.sockets[0].getsockname()[1]
    if args.port_file:
        pf = Path(args.port_file)
        tmp = pf.with_suffix(".tmp")
        tmp.write_text(f"{bound_port}\n")
        tmp.replace(pf)

    stop_event = asyncio.Event()
    loop = asyncio.get_running_loop()
    for sig in (signal.SIGINT, signal.SIGTERM):
        try:
            loop.add_signal_handler(sig, stop_event.set)
        except NotImplementedError:
            pass

    try:
        await stop_event.wait()
    finally:
        server.close()
        await server.wait_closed()
        # Graceful drain: let in-flight requests finish (bounded), then
        # cancel stragglers. Without this, SIGTERM mid-wave drops callers
        # that a restart/upgrade could have served.
        drain_s = getattr(args, "shutdown_drain_sec", 5.0)
        if handlers and drain_s > 0:
            try:
                await asyncio.wait_for(
                    asyncio.gather(*list(handlers), return_exceptions=True),
                    timeout=drain_s)
            except asyncio.TimeoutError:
                for task in list(handlers):
                    task.cancel()
        service.pool.shutdown()
        # Remove our port file so clients don't chase a stale port after
        # a clean shutdown/upgrade; only if it still names our port.
        if args.port_file:
            try:
                pf = Path(args.port_file)
                if pf.read_text().strip() == str(bound_port):
                    pf.unlink()
            except OSError:
                pass


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Local Git protocol v2 ls-refs batching service")
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=0)
    parser.add_argument("--port-file", default=None)
    parser.add_argument("--coalesce-ms", "--window-ms", dest="coalesce_ms", type=float, default=15.0)
    parser.add_argument("--burst-coalesce-ms", type=float, default=30.0)
    parser.add_argument("--max-batch", type=int, default=64)
    parser.add_argument("--max-workers", "--pool-size", dest="max_workers", type=int, default=12)
    parser.add_argument("--hedge-workers", type=int, default=2)
    parser.add_argument("--max-idle-conns", type=int, default=32)
    parser.add_argument("--hedge-ms", type=float, default=1200.0)
    parser.add_argument("--hedge-cooldown-sec", type=float, default=20.0)
    parser.add_argument("--max-prefix-bleed", type=int, default=256)
    parser.add_argument("--allow-loopback-origin", action="store_true", default=False)
    parser.add_argument("--shutdown-drain-sec", type=float, default=5.0)
    args = parser.parse_args(argv)
    validate_args(parser, args)
    if args.host not in ("127.0.0.1", "localhost", "::1"):
        print(f"warning: binding non-loopback host {args.host!r}; "
              "this service has no auth", file=sys.stderr)
    try:
        asyncio.run(serve(args))
    except KeyboardInterrupt:
        pass
    except OSError as exc:
        # e.g. second daemon on the same port: fail clean and loud,
        # never silently split coalescing across two daemons.
        print(f"error: cannot bind {args.host}:{args.port}: {exc}",
              file=sys.stderr)
        return 2
    return 0


def validate_args(parser, args) -> None:
    for name, val, lo, hi in (
        ("port", args.port, 0, 65535),
        ("coalesce_ms", args.coalesce_ms, 0, 500),
        ("burst_coalesce_ms", args.burst_coalesce_ms, 0, 500),
        ("max_batch", args.max_batch, 1, 256),
        ("max_workers", args.max_workers, 1, 64),
        ("hedge_workers", args.hedge_workers, 1, 16),
        ("max_idle_conns", args.max_idle_conns, 0, 256),
        ("hedge_ms", args.hedge_ms, 0, 10000),
        ("hedge_cooldown_sec", args.hedge_cooldown_sec, 0, 3600),
        ("max_prefix_bleed", args.max_prefix_bleed, 0, 4096),
        ("shutdown_drain_sec", args.shutdown_drain_sec, 0, 60),
    ):
        if not (lo <= val <= hi) or (isinstance(val, float)
                                     and not math.isfinite(val)):
            parser.error(f"invalid --{name.replace('_', '-')}: {val!r} "
                         f"(want {lo}..{hi})")
    if not args.host:
        parser.error("invalid --host: empty")


if __name__ == "__main__":
    sys.exit(main())
