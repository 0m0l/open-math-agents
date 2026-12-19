"""Combined hedged ref-batch reader: proto daemon first, GraphQL hedge.

Pure stdlib. This is the resilience layer over the two existing readers:

* proto  -- tools/ref_read_service.py daemon (Git protocol v2 ls-refs,
  coalesced, one upstream post per batch), and
* gql    -- the landed --api-refs GraphQL path (verify_writer_head.api_refs
  semantics: open, non-draft PR into main whose head branch still points at
  headRefOid; anything else is explicit absence).

Design (Neon resilience brief, 2026-12-16):

* Hedged race. Proto starts first; GraphQL is hedged in after T_hedge
  (650 ms). T_hedge is 0 when the proto breaker is OPEN/HALF_OPEN or in
  --shadow-dual mode. First VALID complete response wins; the loser is
  cancelled (cancel event set, not awaited) in production mode. Shadow-dual
  awaits both and compares them (parity), which is also how HALF_OPEN
  probes are judged.
* Validity is four checks, all must pass to win: clean framing (HTTP 200
  plus pkt-line 0000 flush for proto / no GraphQL errors), 100%
  completeness (every requested ref present as a 40-hex SHA or explicit
  absence ``None``), freshness (arrival-epoch envelope, no stale-cache
  headers), and ref names exactly 1:1 with the request.
* Arrival-epoch freshness. Requests carry a monotonically increasing
  ``req_seq``; a flight gets ``dispatch_seq`` from the same counter when it
  leaves COLLECTING, so dispatch_seq >= every req_seq in the flight.
  Flights go COLLECTING -> IN_FLIGHT -> DONE and a request never attaches
  to an IN_FLIGHT flight. The client asserts the envelope on every
  response; a violation is ERR_STALE_VIOLATION and trips the proto breaker
  OPEN_UPSTREAM. There is no cross-request cache anywhere in this module.
* Proto circuit breaker: CLOSED / OPEN_LOCAL / OPEN_UPSTREAM / HALF_OPEN.
* GraphQL budget gate: HEALTHY / DEGRADED / PAUSED, driven by rateLimit
  remaining/cost and a rolling-60s CPU proxy (elapsed ms; GitHub does not
  report GraphQL CPU time, so elapsed is the honest observable).
* Lanes: CRITICAL (direct, non-coalesced, reserved budget, never the
  daemon), MERGER_WAVE (hedged), BACKGROUND (shed unless proto CLOSED and
  GraphQL HEALTHY with remaining > 800).
* Disagreement (shadow-dual / HALF_OPEN only, where both answers are
  seen): an isolated tie-breaker read classifies BENIGN_ADVANCE (tie-break
  agrees with proto, or a third value: the ref moved), PROTO_WRONG_OR_STALE
  (tie-break agrees with GraphQL against proto: breaker trips), or
  TIEBREAK_FAILED (fail closed).
* One JSONL record per wave with the full state before/after, per-path
  outcomes and parity. See ``CombinedRefReader._log_record``.

Transports and the clock are injectable so the whole state machine is
unit-testable with fakes. Real transports for the daemon and for GraphQL
(via an injectable runner, defaulting to ``gh api graphql``) are at the
bottom, plus a small CLI for shadow runs.

The daemon returns a native arrival-epoch envelope (flight_id, daemon
req_seq, echoed client_req_seq, dispatch_seq, arrival/upstream monotonic
timestamps) when the client sends envelope=true, which ProtoDaemonTransport
always does. validate_response requires it on the proto path and asserts
dispatch_seq >= daemon req_seq, upstream_start >= t_arrival, and the echoed
client_req_seq matches the wave -- end-to-end, no client synthesis.
"""
from __future__ import annotations

import argparse
from collections import deque
from concurrent.futures import Future
from dataclasses import dataclass, field
import http.client
import json
import os
import random
import re
import subprocess
import sys
import threading
import time
import urllib.parse

SHA_RE = re.compile(r"^[0-9a-f]{40}$")
ZERO_SHA = "0" * 40

# Error codes (fail-closed: a wave that errors returns no refs).
ERR_WAVE_TIMEOUT = "ERR_WAVE_TIMEOUT"
ERR_BOTH_THROTTLED = "ERR_BOTH_THROTTLED"
ERR_PROTO_THROTTLED = "ERR_PROTO_THROTTLED"
ERR_GQL_THROTTLED = "ERR_GQL_THROTTLED"
ERR_DAEMON_DOWN = "ERR_DAEMON_DOWN"
ERR_STALE_VIOLATION = "ERR_STALE_VIOLATION"
ERR_SHED_BACKGROUND = "ERR_SHED_BACKGROUND"
ERR_TIEBREAK_FAILED = "ERR_TIEBREAK_FAILED"
ERR_NO_VALID_RESPONSE = "ERR_NO_VALID_RESPONSE"
ERR_PARTIAL_RESPONSE = "ERR_PARTIAL_RESPONSE"

LANE_CRITICAL = "CRITICAL"
LANE_MERGER_WAVE = "MERGER_WAVE"
LANE_BACKGROUND = "BACKGROUND"
LANES = (LANE_CRITICAL, LANE_MERGER_WAVE, LANE_BACKGROUND)

PROTO_CLOSED = "CLOSED"
PROTO_OPEN_LOCAL = "OPEN_LOCAL"
PROTO_OPEN_UPSTREAM = "OPEN_UPSTREAM"
PROTO_HALF_OPEN = "HALF_OPEN"

GQL_HEALTHY = "HEALTHY"
GQL_DEGRADED = "DEGRADED"
GQL_PAUSED = "PAUSED"

FLIGHT_COLLECTING = "COLLECTING"
FLIGHT_IN_FLIGHT = "IN_FLIGHT"
FLIGHT_DONE = "DONE"

BENIGN_ADVANCE = "BENIGN_ADVANCE"
PROTO_WRONG_OR_STALE = "PROTO_WRONG_OR_STALE"
TIEBREAK_FAILED = "TIEBREAK_FAILED"


@dataclass(frozen=True)
class Params:
    """All brief constants in one place; tests override with scaled values."""

    t_hedge_ms: float = 650.0
    t_coalesce_ms: float = 40.0
    n_batch_max: int = 64
    daemon_upstream_inflight: int = 1
    min_post_gap_ms: float = 500.0  # wave mode, between proto upstream posts
    proto_connect_ms: float = 500.0
    proto_hard_ms: float = 3500.0
    gql_inflight: int = 4
    gql_inflight_degraded: int = 2
    gql_pacing_degraded_ms: float = 150.0
    gql_req_ms: float = 4000.0
    gql_req_large_ms: float = 8000.0  # >=16 refs: verify_writer_head group budget
    gql_req_large_refs: int = 16
    gql_wave_ms: float = 8000.0
    wave_hard_ms: float = 10000.0
    proto_local_cooldown_s: float = 15.0
    throttle_cooldown_s: float = 60.0
    throttle_cooldown_cap_s: float = 600.0
    jitter_frac: float = 0.20
    gql_reserve: int = 300  # remaining budget reserved for CRITICAL
    gql_degrade_remaining: int = 500
    gql_pause_remaining: int = 100
    gql_healthy_remaining: int = 600
    gql_background_remaining: int = 800
    gql_cpu_degrade_ms: float = 40000.0  # rolling 60 s
    gql_cpu_healthy_ms: float = 25000.0
    gql_cpu_window_s: float = 60.0
    probe_clean_max_ms: float = 1500.0
    probe_clean_needed: int = 2
    # After a proto timeout/failure, hedge GraphQL at 0 until proto proves
    # it can answer within t_hedge again. Bounds throttled-window overhead
    # vs GraphQL-alone to the first failing wave instead of every wave
    # until the breaker opens.
    degraded_hedge_ms: float = 0.0
    partial_retry_min_left_ms: float = 2500.0



def gql_req_budget_ms(params, n_refs):
    """Per-query GraphQL budget, scaled for large batches.

    16-ref waves already produced 4.03s/5.35s GraphQL reads and 32-ref
    p50 was 5.03s, so a flat 4s cap breaks the fallback floor exactly
    when proto throttling forces reliance on it. >=16 refs get the 8s
    group budget verify_writer_head.py uses.
    """
    if n_refs >= params.gql_req_large_refs:
        return max(params.gql_req_ms, params.gql_req_large_ms)
    return params.gql_req_ms


class RealClock:
    def now_mono(self) -> float:
        return time.monotonic()

    def now_wall(self) -> float:
        return time.time()

    def monotonic_ns(self) -> int:
        return time.monotonic_ns()

    def sleep(self, seconds: float) -> None:
        if seconds > 0:
            time.sleep(seconds)


class FakeClock:
    """Deterministic clock for breaker/gate unit tests (not for races)."""

    def __init__(self, start_mono: float = 1000.0, start_wall: float = 1_700_000_000.0):
        self._mono = start_mono
        self._wall = start_wall
        self._lock = threading.Lock()

    def now_mono(self) -> float:
        with self._lock:
            return self._mono

    def now_wall(self) -> float:
        with self._lock:
            return self._wall

    def monotonic_ns(self) -> int:
        return int(self.now_mono() * 1e9)

    def sleep(self, seconds: float) -> None:
        self.advance(seconds)

    def advance(self, seconds: float) -> None:
        with self._lock:
            self._mono += seconds
            self._wall += seconds


class TransportError(Exception):
    """A transport-level failure. ``kind`` drives breaker/gate transitions.

    kinds: local_socket (daemon unreachable), timeout, http (5xx etc.),
    throttle (429/403), protocol (framing/parse), partial (incomplete).
    """

    def __init__(self, kind: str, message: str = "", *, http_status=None,
                 retry_after_s=None, reset_at=None, remaining=None):
        super().__init__(message or kind)
        self.kind = kind
        self.http_status = http_status
        self.retry_after_s = retry_after_s
        self.reset_at = reset_at
        self.remaining = remaining


@dataclass
class TransportResult:
    refs: dict  # ref -> 40-hex str, or None for explicit absence
    http_status: int | None = 200
    framing_ok: bool = True
    errors: list = field(default_factory=list)
    headers: dict = field(default_factory=dict)
    connect_ms: float | None = None
    ttfb_ms: float | None = None
    total_ms: float | None = None
    nbytes: int | None = None
    gh_request_id: str | None = None
    upstream_posts: int | None = None
    queries: int | None = None
    retries: int = 0
    cost: int | None = None
    remaining: int | None = None
    reset_at: float | None = None
    cpu_ms: float | None = None
    envelope: dict | None = None
    raw: bytes | None = None  # proto pkt-line body, when the transport has it
    absence_reasons: dict = field(default_factory=dict)  # ref -> why absent


@dataclass
class Attempt:
    source: str  # "proto" | "graphql" | "tiebreak" | "critical"
    attempted: bool = False
    outcome: str = "not_attempted"  # ok|invalid|timeout|throttled|local_down|error|cancelled|skipped_*
    result: TransportResult | None = None
    error: TransportError | None = None
    valid: bool = False
    validity_reasons: list = field(default_factory=list)
    stale_violation: bool = False
    started_mono: float | None = None
    ended_mono: float | None = None
    total_ms: float | None = None
    gap_ms: float | None = None
    cancelled: bool = False
    retries: int = 0
    _cancel: object = field(default=None, repr=False)
    _done: object = field(default=None, repr=False)
    _deadline_marked: bool = field(default=False, repr=False)

    def __post_init__(self):
        if self._cancel is None:
            self._cancel = threading.Event()
        if self._done is None:
            self._done = threading.Event()

    @property
    def http_status(self):
        if self.result is not None:
            return self.result.http_status
        if self.error is not None:
            return self.error.http_status
        return None


def validate_response(requested_refs, result: TransportResult, source: str,
                      req_seq: int | None = None):
    """The four validity checks. Returns (ok, reasons, stale_violation)."""
    reasons = []
    stale = False
    # 1. Clean framing.
    if result.http_status != 200:
        reasons.append(f"http_{result.http_status}")
    if source == "proto" and result.raw is not None:
        if not result.raw.endswith(b"0000"):
            reasons.append("missing_pkt_line_0000_flush")
    elif not result.framing_ok:
        reasons.append("framing_not_clean")
    if source == "graphql" and result.errors:
        reasons.append("graphql_errors")
    # Stale-cache headers are a freshness failure on either path.
    age = str(result.headers.get("age", "0")).strip()
    if age not in ("", "0"):
        reasons.append("stale_age_header")
        stale = True
    warn = str(result.headers.get("warning", ""))
    if re.search(r"\b11[01]\b", warn):
        reasons.append("stale_warning_header")
        stale = True
    # 2+4. Completeness and ref names 1:1.
    refs = result.refs if isinstance(result.refs, dict) else {}
    if set(refs) != set(requested_refs):
        reasons.append("ref_names_not_1_to_1")
    for ref in requested_refs:
        if ref not in refs:
            reasons.append(f"missing:{ref}")
            continue
        val = refs[ref]
        if val is None:
            continue  # explicit absence is complete
        if not (isinstance(val, str) and SHA_RE.fullmatch(val) and val != ZERO_SHA):
            reasons.append(f"bad_sha:{ref}")
    # 3. Freshness: arrival-epoch envelope (required on proto path).
    env = result.envelope
    if source == "proto" and env is None:
        reasons.append("missing_envelope")
        stale = True
    if env is not None:
        dispatch_seq = env.get("dispatch_seq")
        env_req = env.get("req_seq")
        # Native daemon envelope: compare in daemon seq space; echoed
        # client_req_seq must match this wave. Legacy/synthetic envelopes
        # without client echo compare against the caller's req_seq.
        if "client_req_seq" in env:
            if req_seq is not None and env.get("client_req_seq") != req_seq:
                reasons.append("client_req_seq_mismatch")
                stale = True
            floor = env_req
        else:
            # Envelope carrying its own req_seq is in daemon seq space.
            floor = env_req if env_req is not None else req_seq
        if dispatch_seq is None or floor is None or dispatch_seq < floor:
            reasons.append("dispatch_seq_before_req_seq")
            stale = True
        t_arr = env.get("t_arrival_ns")
        up_start = env.get("upstream_start_mono_ns")
        up_end = env.get("upstream_end_mono_ns")
        if t_arr is not None and up_start is not None and up_start < t_arr:
            reasons.append("upstream_before_arrival")
            stale = True
        if up_start is not None and up_end is not None and up_end < up_start:
            reasons.append("upstream_end_before_start")
            stale = True
    return (not reasons), reasons, stale


def _jittered(base_s: float, params: Params, rng) -> float:
    if params.jitter_frac <= 0:
        return base_s
    return base_s * (1.0 + rng.uniform(-params.jitter_frac, params.jitter_frac))


class ProtoBreaker:
    """CLOSED / OPEN_LOCAL / OPEN_UPSTREAM / HALF_OPEN.

    * local socket error -> OPEN_LOCAL for proto_local_cooldown_s (15 s)
    * 1x 429/403, 2 consecutive timeouts/5xx, 3 failed waves in the last 5,
      or PROTO_WRONG_OR_STALE -> OPEN_UPSTREAM, throttle cooldown 60 s
      doubling to a 600 s cap, +/-20% jitter
    * cooldown expiry -> HALF_OPEN: exactly one probe in flight, GraphQL
      hedged at 0; 2 clean probes (100% coverage, proto <= 1500 ms, zero
      mismatch) -> CLOSED and backoff resets; any probe failure ->
      OPEN_UPSTREAM with doubled cooldown
    """

    def __init__(self, params: Params, clock, rng):
        self.p = params
        self.clock = clock
        self.rng = rng
        self.state = PROTO_CLOSED
        self.cooldown_until = 0.0
        self.cooldown_s = params.throttle_cooldown_s  # current backoff level
        self.consec_timeout_5xx = 0
        self.recent_waves = deque(maxlen=5)  # True = proto failed that wave
        self.clean_probes = 0
        self.probe_inflight = False
        self.hedge_degraded = False
        self.last_trip_reason = None
        self._lock = threading.Lock()

    def _open_upstream_locked(self, reason: str, *, double: bool = False):
        if double:
            self.cooldown_s = min(self.p.throttle_cooldown_cap_s, self.cooldown_s * 2)
        self.state = PROTO_OPEN_UPSTREAM
        self.last_trip_reason = reason
        self.cooldown_until = self.clock.now_mono() + _jittered(
            self.cooldown_s, self.p, self.rng)
        self.clean_probes = 0
        self.probe_inflight = False

    def before_wave(self):
        """Return (allow_proto, is_probe). Advances OPEN_* -> HALF_OPEN."""
        with self._lock:
            if self.state in (PROTO_OPEN_LOCAL, PROTO_OPEN_UPSTREAM):
                if self.clock.now_mono() >= self.cooldown_until:
                    self.state = PROTO_HALF_OPEN
                    self.clean_probes = 0
                    self.probe_inflight = False
                else:
                    return False, False
            if self.state == PROTO_HALF_OPEN:
                if self.probe_inflight:
                    return False, False  # one probe only; others go GraphQL
                self.probe_inflight = True
                return True, True
            return True, False

    def hedge_ms(self, shadow_dual: bool) -> float:
        if shadow_dual or self.state != PROTO_CLOSED:
            return 0.0
        if self.hedge_degraded:
            return self.p.degraded_hedge_ms
        return self.p.t_hedge_ms

    def record_proto_slow(self):
        """Proto lost the race / failed: hedge at 0 until a fast win."""
        with self._lock:
            self.hedge_degraded = True

    def record_proto_fast(self):
        """Proto answered validly within t_hedge: restore normal hedge."""
        with self._lock:
            self.hedge_degraded = False

    def record_local_error(self):
        with self._lock:
            self.state = PROTO_OPEN_LOCAL
            self.last_trip_reason = "local_socket"
            self.cooldown_until = self.clock.now_mono() + self.p.proto_local_cooldown_s
            self.clean_probes = 0
            self.probe_inflight = False

    def record_throttle(self):
        with self._lock:
            self.hedge_degraded = True
            self._open_upstream_locked("throttle_429_403")

    def record_proto_wrong(self):
        with self._lock:
            self._open_upstream_locked("proto_wrong_or_stale", double=True)

    def record_stale_violation(self):
        with self._lock:
            self._open_upstream_locked("stale_violation", double=True)

    def record_timeout_or_5xx(self):
        """Returns True if this tripped the breaker (2 consecutive)."""
        with self._lock:
            self.hedge_degraded = True
            self.consec_timeout_5xx += 1
            if self.state == PROTO_HALF_OPEN:
                self._open_upstream_locked("probe_failure", double=True)
                return True
            if self.consec_timeout_5xx >= 2:
                self._open_upstream_locked("2_consec_timeout_5xx")
                return True
            return False

    def record_wave_outcome(self, proto_failed: bool, *, is_probe: bool = False,
                            probe_clean: bool = False,
                            probe_unverifiable: bool = False):
        """Per-wave bookkeeping: 3-of-5 rule and HALF_OPEN probe judgement.

        probe_unverifiable: proto answered cleanly but GraphQL did not, so
        parity could not be checked. That neither earns a clean probe nor
        punishes proto for a GraphQL outage; the breaker stays HALF_OPEN.
        """
        with self._lock:
            if proto_failed:
                self.hedge_degraded = True
            self.recent_waves.append(bool(proto_failed))
            if is_probe:
                self.probe_inflight = False
                if probe_unverifiable and not proto_failed:
                    return
                if probe_clean and not proto_failed:
                    self.clean_probes += 1
                    self.consec_timeout_5xx = 0
                    if self.clean_probes >= self.p.probe_clean_needed:
                        self.state = PROTO_CLOSED
                        self.hedge_degraded = False
                        self.cooldown_s = self.p.throttle_cooldown_s
                        self.clean_probes = 0
                        self.recent_waves.clear()
                elif self.state == PROTO_HALF_OPEN:
                    self._open_upstream_locked("probe_failure", double=True)
                return
            if not proto_failed:
                self.consec_timeout_5xx = 0
            if (self.state == PROTO_CLOSED and len(self.recent_waves) == 5
                    and sum(self.recent_waves) >= 3):
                self._open_upstream_locked("3_fails_in_5_waves")

    def snapshot(self) -> str:
        with self._lock:
            return self.state


class GraphQLGate:
    """HEALTHY / DEGRADED / PAUSED budget gate.

    * remaining <= 500 or rolling-60s CPU >= 40000 ms -> DEGRADED
      (inflight 2, 150 ms pacing, background shed)
    * 429/403 or remaining <= 100 -> PAUSED until
      max(Retry-After, rateLimit reset, now+60 s) + jitter; consecutive
      pauses double the floor
    * DEGRADED -> HEALTHY when remaining > 600 and rolling <= 25000 ms
    * PAUSED expiry -> DEGRADED; 2 clean waves there -> HEALTHY
    * non-CRITICAL traffic may not spend the last gql_reserve (300)
    """

    def __init__(self, params: Params, clock, rng):
        self.p = params
        self.clock = clock
        self.rng = rng
        self.state = GQL_HEALTHY
        self.remaining = None
        self.reset_at = None
        self.paused_until_mono = 0.0
        self.consec_pauses = 0
        self.from_pause = False
        self.clean_waves_since_pause = 0
        self._cpu = deque()  # (mono_ts, cpu_ms proxy = elapsed)
        self._cost = deque()  # (mono_ts, rateLimit cost points)
        self._lock = threading.Lock()

    def rolling_cpu_ms(self) -> float:
        now = self.clock.now_mono()
        with self._lock:
            while self._cpu and self._cpu[0][0] < now - self.p.gql_cpu_window_s:
                self._cpu.popleft()
            return sum(v for _, v in self._cpu)

    def _maybe_recover_locked(self):
        if self.state == GQL_PAUSED and self.clock.now_mono() >= self.paused_until_mono:
            self.state = GQL_DEGRADED
            self.from_pause = True
            self.clean_waves_since_pause = 0

    def before_wave(self) -> str:
        with self._lock:
            self._maybe_recover_locked()
            return self.state

    def inflight_limit(self) -> int:
        state = self.before_wave()
        if state == GQL_PAUSED:
            return 0
        if state == GQL_DEGRADED:
            return self.p.gql_inflight_degraded
        return self.p.gql_inflight

    def allow(self, lane: str) -> bool:
        state = self.before_wave()
        if state == GQL_PAUSED:
            return False
        if lane == LANE_BACKGROUND and state != GQL_HEALTHY:
            return False
        if (lane != LANE_CRITICAL and self.remaining is not None
                and self.remaining <= self.p.gql_reserve):
            return False  # reserve is for CRITICAL only
        return True

    def rolling_cost(self) -> float:
        now = self.clock.now_mono()
        with self._lock:
            while self._cost and self._cost[0][0] < now - self.p.gql_cpu_window_s:
                self._cost.popleft()
            return sum(v for _, v in self._cost)

    def record_response(self, remaining=None, cpu_ms=None, reset_at=None,
                        cost=None):
        with self._lock:
            self._maybe_recover_locked()
            if remaining is not None:
                self.remaining = remaining
            if reset_at is not None:
                self.reset_at = reset_at
            if cpu_ms is not None:
                self._cpu.append((self.clock.now_mono(), float(cpu_ms)))
            if cost is not None:
                self._cost.append((self.clock.now_mono(), float(cost)))
            now = self.clock.now_mono()
            while self._cpu and self._cpu[0][0] < now - self.p.gql_cpu_window_s:
                self._cpu.popleft()
            rolling = sum(v for _, v in self._cpu)
            if self.state == GQL_PAUSED:
                return
            if self.remaining is not None and self.remaining <= self.p.gql_pause_remaining:
                self._pause_locked(retry_after_s=None, reset_at=reset_at)
                return
            if ((self.remaining is not None
                    and self.remaining <= self.p.gql_degrade_remaining)
                    or rolling >= self.p.gql_cpu_degrade_ms):
                if self.state == GQL_HEALTHY:
                    self.state = GQL_DEGRADED
                    self.from_pause = False
                return
            if self.state == GQL_DEGRADED and not self.from_pause:
                if ((self.remaining is None
                        or self.remaining > self.p.gql_healthy_remaining)
                        and rolling <= self.p.gql_cpu_healthy_ms):
                    self.state = GQL_HEALTHY

    def _pause_locked(self, retry_after_s, reset_at):
        self.consec_pauses += 1
        floor_s = 60.0 * (2 ** (self.consec_pauses - 1))
        now_mono = self.clock.now_mono()
        now_wall = self.clock.now_wall()
        until = now_mono + floor_s
        if retry_after_s is not None:
            until = max(until, now_mono + float(retry_after_s))
        reset = reset_at if reset_at is not None else self.reset_at
        if reset is not None:
            until = max(until, now_mono + max(0.0, float(reset) - now_wall))
        until += abs(_jittered(1.0, self.p, self.rng) - 1.0) * floor_s
        self.state = GQL_PAUSED
        self.paused_until_mono = until
        self.from_pause = True
        self.clean_waves_since_pause = 0

    def record_throttle(self, retry_after_s=None, reset_at=None, remaining=None):
        with self._lock:
            if remaining is not None:
                self.remaining = remaining
            self._pause_locked(retry_after_s, reset_at)

    def record_clean_wave(self):
        with self._lock:
            self._maybe_recover_locked()
            if self.state == GQL_HEALTHY:
                self.consec_pauses = 0
                return
            if self.state == GQL_DEGRADED and self.from_pause:
                self.clean_waves_since_pause += 1
                rolling = sum(v for _, v in self._cpu)
                if (self.clean_waves_since_pause >= 2
                        and (self.remaining is None
                             or self.remaining > self.p.gql_healthy_remaining)
                        and rolling <= self.p.gql_cpu_healthy_ms):
                    self.state = GQL_HEALTHY
                    self.from_pause = False
                    self.consec_pauses = 0

    def snapshot(self) -> str:
        return self.before_wave()


class WaveError(Exception):
    def __init__(self, error_code: str, record: dict | None = None):
        super().__init__(error_code)
        self.error_code = error_code
        self.record = record


@dataclass
class Flight:
    flight_id: str
    lane: str
    origin: str
    repository: str
    state: str = FLIGHT_COLLECTING
    refs: list = field(default_factory=list)
    req_seqs: list = field(default_factory=list)
    dispatch_seq: int | None = None
    waiters: list = field(default_factory=list)  # (refs, Future)
    timer: threading.Timer | None = None


@dataclass
class WaveResult:
    ok: bool
    refs: dict | None
    winner: str | None
    error_code: str | None
    wave_ms: float
    record: dict
    attempts: dict = field(default_factory=dict)


PULL_HEAD_RE = re.compile(r"^refs/pull/\d+/head$")


def proto_absent_pull_heads(attempt):
    """Pull-head refs proto reported ABSENT.

    ls-refs does not advertise every fork PR head (live: PR 300575)
    while GraphQL headRefOid resolves it, so a proto-only ABSENT on
    refs/pull/N/head is not evidence of absence. Such a result must
    never win the hedged race / cancel GraphQL; GraphQL must confirm.
    """
    if not attempt.valid or attempt.result is None:
        return []
    return [r for r, v in attempt.result.refs.items()
            if v is None and PULL_HEAD_RE.match(r)]


class CombinedRefReader:
    def __init__(self, proto_transport=None, gql_transport=None, *,
                 tiebreak_transport=None, critical_transport=None,
                 params: Params | None = None, clock=None, rng=None,
                 shadow_dual: bool = False, log_path: str | None = None,
                 log_callback=None, origin: str = "", repository: str = ""):
        self.proto_transport = proto_transport
        self.gql_transport = gql_transport
        self.tiebreak_transport = tiebreak_transport or gql_transport
        self.critical_transport = critical_transport or gql_transport
        self.p = params or Params()
        self.clock = clock or RealClock()
        self.rng = rng or random.Random()
        self.shadow_dual = shadow_dual
        self.log_path = log_path
        self.log_callback = log_callback
        self.origin = origin
        self.repository = repository
        self.proto_breaker = ProtoBreaker(self.p, self.clock, self.rng)
        self.gql_gate = GraphQLGate(self.p, self.clock, self.rng)
        self._seq = 0
        self._seq_lock = threading.Lock()
        self._wave_counter = 0
        self._collecting = {}
        self._collect_lock = threading.Lock()
        self._proto_sem = threading.Semaphore(self.p.daemon_upstream_inflight)
        self._proto_post_lock = threading.Lock()
        self._last_proto_post_mono = None
        self._gql_cond = threading.Condition()
        self._gql_inflight_now = 0
        self._last_gql_start_mono = None
        self._log_lock = threading.Lock()
        # Deliberately no result cache: every wave is a fresh upstream read.

    # -- sequencing / flights -------------------------------------------------
    def _next_seq(self) -> int:
        with self._seq_lock:
            self._seq += 1
            return self._seq

    def submit(self, refs, lane=LANE_MERGER_WAVE, origin=None, repository=None):
        """Coalescing entry point. Returns a Future of the refs dict.

        Requests arriving within T_coalesce join the COLLECTING flight for
        (origin, repository, lane); a request arriving while a flight is
        IN_FLIGHT starts a new COLLECTING flight -- it never attaches to
        the in-flight one, so its answer cannot predate its arrival.
        CRITICAL never coalesces and never touches the daemon.
        """
        origin = origin or self.origin
        repository = repository or self.repository
        refs = list(dict.fromkeys(refs))
        req_seq = self._next_seq()
        fut = Future()
        if lane == LANE_CRITICAL:
            threading.Thread(
                target=self._fulfil, args=(fut, refs, lane, origin, repository, req_seq),
                daemon=True).start()
            return fut
        key = (origin, repository, lane)
        dispatch_now = None
        with self._collect_lock:
            flight = self._collecting.get(key)
            if flight is None or flight.state != FLIGHT_COLLECTING:
                flight = Flight(flight_id=f"f{req_seq}", lane=lane,
                                origin=origin, repository=repository)
                self._collecting[key] = flight
                flight.timer = threading.Timer(
                    self.p.t_coalesce_ms / 1000.0, self._dispatch_flight, args=(key,))
                flight.timer.daemon = True
                flight.timer.start()
            flight.req_seqs.append(req_seq)
            for ref in refs:
                if ref not in flight.refs:
                    flight.refs.append(ref)
            flight.waiters.append((refs, fut))
            if len(flight.refs) >= self.p.n_batch_max:
                dispatch_now = key
        if dispatch_now is not None:
            self._dispatch_flight(dispatch_now)
        return fut

    def _fulfil(self, fut, refs, lane, origin, repository, req_seq):
        result = self.resolve_wave(refs, lane=lane, origin=origin,
                                   repository=repository, req_seq=req_seq)
        if result.ok:
            fut.set_result({r: result.refs[r] for r in refs})
        else:
            fut.set_exception(WaveError(result.error_code, result.record))

    def _dispatch_flight(self, key):
        with self._collect_lock:
            flight = self._collecting.get(key)
            if flight is None or flight.state != FLIGHT_COLLECTING:
                return
            flight.state = FLIGHT_IN_FLIGHT
            flight.dispatch_seq = self._next_seq()
            del self._collecting[key]
            if flight.timer is not None:
                flight.timer.cancel()
        result = self.resolve_wave(
            flight.refs, lane=flight.lane, origin=flight.origin,
            repository=flight.repository, req_seq=max(flight.req_seqs),
            flight=flight)
        flight.state = FLIGHT_DONE
        for refs, fut in flight.waiters:
            if fut.done():
                continue
            if result.ok:
                fut.set_result({r: result.refs[r] for r in refs})
            else:
                fut.set_exception(WaveError(result.error_code, result.record))

    # -- attempt execution ----------------------------------------------------
    def _acquire_proto_slot(self, cancel_event, deadline_mono, lane):
        while not cancel_event.is_set():
            remaining = deadline_mono - self.clock.now_mono()
            if remaining <= 0:
                return False, None
            if self._proto_sem.acquire(timeout=min(0.05, remaining)):
                break
        else:
            return False, None
        gap_ms = None
        if lane == LANE_MERGER_WAVE or lane == LANE_BACKGROUND:
            with self._proto_post_lock:
                now = self.clock.now_mono()
                if self._last_proto_post_mono is not None:
                    gap_ms = (now - self._last_proto_post_mono) * 1000.0
                    wait_s = self.p.min_post_gap_ms / 1000.0 - (now - self._last_proto_post_mono)
                    if wait_s > 0:
                        # Hold the inflight slot while pacing: wave-mode
                        # posts are serialised at >= min_post_gap.
                        self.clock.sleep(min(wait_s, max(0.0, deadline_mono - now)))
                        now = self.clock.now_mono()
                        gap_ms = (now - self._last_proto_post_mono) * 1000.0
                self._last_proto_post_mono = now
        return True, gap_ms

    def _acquire_gql_slot(self, cancel_event, deadline_mono, lane):
        if lane == LANE_CRITICAL:
            return True  # reserved slot, beyond the normal inflight limit
        with self._gql_cond:
            while not cancel_event.is_set():
                limit = self.gql_gate.inflight_limit()
                if limit > 0 and self._gql_inflight_now < limit:
                    break
                remaining = deadline_mono - self.clock.now_mono()
                if remaining <= 0:
                    return False
                self._gql_cond.wait(timeout=min(0.05, remaining))
            else:
                return False
            self._gql_inflight_now += 1
            if self.gql_gate.snapshot() == GQL_DEGRADED:
                now = self.clock.now_mono()
                if self._last_gql_start_mono is not None:
                    wait_s = (self.p.gql_pacing_degraded_ms / 1000.0
                              - (now - self._last_gql_start_mono))
                    if wait_s > 0:
                        self.clock.sleep(wait_s)
                self._last_gql_start_mono = self.clock.now_mono()
            else:
                self._last_gql_start_mono = self.clock.now_mono()
            return True

    def _release_gql_slot(self, lane):
        if lane == LANE_CRITICAL:
            return
        with self._gql_cond:
            self._gql_inflight_now = max(0, self._gql_inflight_now - 1)
            self._gql_cond.notify_all()

    def _run_attempt(self, attempt: Attempt, transport, request, done_event):
        source = attempt.source
        lane = request["lane"]
        deadline_mono = request["_deadline_mono"]
        cancel_event = request["cancel_event"]
        acquired = False
        try:
            if source == "proto":
                acquired, gap_ms = self._acquire_proto_slot(
                    cancel_event, deadline_mono, lane)
                attempt.gap_ms = gap_ms
            elif source in ("graphql", "tiebreak", "critical"):
                acquired = self._acquire_gql_slot(cancel_event, deadline_mono, lane)
            else:
                acquired = True
            if not acquired:
                attempt.outcome = "cancelled" if cancel_event.is_set() else "timeout"
                attempt.cancelled = cancel_event.is_set()
                return
            if cancel_event.is_set():
                attempt.outcome = "cancelled"
                attempt.cancelled = True
                return
            attempt.attempted = True
            attempt.started_mono = self.clock.now_mono()
            start_ns = self.clock.monotonic_ns()
            try:
                result = transport(request)
            except TransportError as exc:
                attempt.error = exc
                attempt.outcome = {
                    "local_socket": "local_down",
                    "timeout": "timeout",
                    "throttle": "throttled",
                    "partial": "invalid",
                }.get(exc.kind, "error")
                if exc.http_status in (429, 403):
                    attempt.outcome = "throttled"
                return
            except Exception as exc:  # transport bug: fail this path, not the wave
                attempt.error = TransportError("protocol", f"{type(exc).__name__}: {exc}")
                attempt.outcome = "error"
                return
            if cancel_event.is_set():
                # Loser / deadline-marked path returning late: its answer
                # must not mutate the already-decided wave.
                attempt.cancelled = True
                if not attempt._deadline_marked:
                    attempt.outcome = "cancelled"
                return
            attempt.result = result
            attempt.ended_mono = self.clock.now_mono()
            if result.total_ms is None:
                result.total_ms = (attempt.ended_mono - attempt.started_mono) * 1000.0
            attempt.total_ms = result.total_ms
            if result.envelope is None and source != "proto":
                result.envelope = {
                    "flight_id": request["flight_id"],
                    "req_seq": request["req_seq"],
                    "dispatch_seq": request["dispatch_seq"],
                    "upstream_start_mono_ns": start_ns,
                    "upstream_end_mono_ns": self.clock.monotonic_ns(),
                }
            valid, reasons, stale = validate_response(
                request["refs"], result,
                "proto" if source == "proto" else "graphql",
                req_seq=request["req_seq"])
            attempt.valid = valid
            attempt.validity_reasons = reasons
            attempt.stale_violation = stale
            if valid:
                attempt.outcome = "ok"
            elif result.http_status in (429, 403):
                attempt.outcome = "throttled"
            else:
                attempt.outcome = "invalid"
        finally:
            if attempt.ended_mono is None:
                attempt.ended_mono = self.clock.now_mono()
            if attempt.started_mono is not None and attempt.total_ms is None:
                attempt.total_ms = (attempt.ended_mono - attempt.started_mono) * 1000.0
            if acquired and source == "proto":
                self._proto_sem.release()
            if acquired and source in ("graphql", "tiebreak", "critical"):
                self._release_gql_slot(lane)
            done_event.set()

    # -- the hedged wave --------------------------------------------------------
    def resolve_wave(self, refs, lane=LANE_MERGER_WAVE, origin=None,
                     repository=None, req_seq=None, flight=None) -> WaveResult:
        origin = origin or self.origin
        repository = repository or self.repository
        refs = list(dict.fromkeys(refs))
        if not refs:
            raise ValueError("refs must be non-empty")
        if lane not in LANES:
            raise ValueError(f"unknown lane {lane!r}")
        if len(refs) > self.p.n_batch_max:
            # Split into N_batch_max waves; merge only complete answers.
            merged, records, wave_ms = {}, [], 0.0
            for i in range(0, len(refs), self.p.n_batch_max):
                part = self.resolve_wave(refs[i:i + self.p.n_batch_max], lane=lane,
                                         origin=origin, repository=repository)
                records.append(part.record)
                wave_ms += part.wave_ms
                if not part.ok:
                    return WaveResult(False, None, None, part.error_code,
                                      wave_ms, part.record, part.attempts)
                merged.update(part.refs)
            return WaveResult(True, merged, records[-1]["winner"], None,
                              wave_ms, records[-1], {})

        with self._seq_lock:
            self._wave_counter += 1
            wave_id = self._wave_counter
        if req_seq is None:
            req_seq = self._next_seq()
        if flight is None:
            flight = Flight(flight_id=f"f{req_seq}", lane=lane, origin=origin,
                            repository=repository, refs=refs, req_seqs=[req_seq])
            flight.state = FLIGHT_IN_FLIGHT
            flight.dispatch_seq = self._next_seq()
        dispatch_seq = flight.dispatch_seq
        mode = "shadow-dual" if self.shadow_dual else "production"
        wave_start = self.clock.now_mono()
        wave_deadline = wave_start + self.p.wave_hard_ms / 1000.0
        proto_state_before = self.proto_breaker.snapshot()
        gql_state_before = self.gql_gate.snapshot()
        attempts = {"proto": Attempt("proto"), "graphql": Attempt("graphql")}
        parity = {"compared": 0, "agreed": 0, "mismatches": 0,
                  "tiebreak": None, "details": []}
        winner = None
        winner_refs = None
        error_code = None
        is_probe = False
        retry_attempt = None
        tiebreak_attempt = None

        def finish():
            flight.state = FLIGHT_DONE
            wave_ms = (self.clock.now_mono() - wave_start) * 1000.0
            record = self._log_record(
                wave_id=wave_id, mode=mode, lane=lane, refs=refs,
                proto_before=proto_state_before, gql_before=gql_state_before,
                winner=winner, ok=winner_refs is not None and error_code is None,
                wave_ms=wave_ms, attempts=attempts, parity=parity,
                flight=flight, req_seq=req_seq, error_code=error_code,
                retry_attempt=retry_attempt, tiebreak_attempt=tiebreak_attempt)
            self._emit_log(record)
            return WaveResult(error_code is None and winner_refs is not None,
                              winner_refs if error_code is None else None,
                              winner, error_code, wave_ms, record, attempts)

        # Lane gates that shed before any upstream spend.
        if lane == LANE_BACKGROUND:
            remaining = self.gql_gate.remaining
            if not (proto_state_before == PROTO_CLOSED
                    and gql_state_before == GQL_HEALTHY
                    and remaining is not None
                    and remaining > self.p.gql_background_remaining):
                attempts["proto"].outcome = "skipped_background_shed"
                attempts["graphql"].outcome = "skipped_background_shed"
                error_code = ERR_SHED_BACKGROUND
                return finish()

        if lane == LANE_CRITICAL:
            # Direct, non-coalesced, reserved budget, never the daemon.
            attempts["proto"].outcome = "skipped_critical_lane"
            crit = attempts["graphql"]
            crit.source = "critical"
            if self.critical_transport is None:
                error_code = ERR_NO_VALID_RESPONSE
                return finish()
            self._start_attempt(crit, self.critical_transport, refs, lane,
                                origin, repository, flight, req_seq,
                                timeout_ms=gql_req_budget_ms(self.p, len(refs)),
                                deadline_mono=wave_deadline)
            crit._done.wait(timeout=max(0.0, wave_deadline - self.clock.now_mono()))
            if not crit._done.is_set():
                crit._cancel.set()
                crit.outcome = "timeout"
                error_code = ERR_WAVE_TIMEOUT
            elif crit.stale_violation:
                self.proto_breaker.record_stale_violation()
                error_code = ERR_STALE_VIOLATION
            elif crit.valid:
                winner, winner_refs = "critical", dict(crit.result.refs)
                self._record_gql_side_effects(crit, clean=True)
            else:
                self._record_gql_side_effects(crit, clean=False)
                error_code = (ERR_GQL_THROTTLED if crit.outcome == "throttled"
                              else ERR_NO_VALID_RESPONSE)
            return finish()

        allow_proto, is_probe = self.proto_breaker.before_wave()
        if self.proto_transport is None:
            allow_proto = False
        gql_allowed = self.gql_transport is not None and self.gql_gate.allow(lane)
        hedge_ms = self.proto_breaker.hedge_ms(self.shadow_dual)
        if not allow_proto:
            attempts["proto"].outcome = "skipped_breaker_open"
            hedge_ms = 0.0
        if not gql_allowed:
            attempts["graphql"].outcome = (
                "skipped_gate_paused" if gql_state_before == GQL_PAUSED
                else "skipped_gate_reserve")
        if not allow_proto and not gql_allowed:
            error_code = ERR_BOTH_THROTTLED
            return finish()

        await_both = self.shadow_dual or is_probe
        proto_deadline = wave_start + self.p.proto_hard_ms / 1000.0
        gql_deadline = min(wave_start + max(self.p.gql_wave_ms,
                                             gql_req_budget_ms(self.p, len(refs))) / 1000.0,
                           wave_deadline)
        if allow_proto:
            self._start_attempt(attempts["proto"], self.proto_transport, refs,
                                lane, origin, repository, flight, req_seq,
                                timeout_ms=self.p.proto_hard_ms,
                                deadline_mono=proto_deadline)
        gql_started = False

        def start_gql():
            nonlocal gql_started
            gql_started = True
            self._start_attempt(attempts["graphql"], self.gql_transport, refs,
                                lane, origin, repository, flight, req_seq,
                                timeout_ms=gql_req_budget_ms(self.p, len(refs)),
                                deadline_mono=gql_deadline)

        if gql_allowed and (hedge_ms <= 0 or not allow_proto):
            start_gql()

        # Race loop: first VALID complete response wins (production), or
        # both are awaited (shadow-dual / HALF_OPEN probe).
        while True:
            now = self.clock.now_mono()
            proto, gql = attempts["proto"], attempts["graphql"]
            proto_done = (not allow_proto) or proto._done.is_set()
            gql_done = (not gql_allowed) or (gql_started and gql._done.is_set())
            # Fork-head absence: proto ABSENT on refs/pull/N/head cannot
            # win or cancel GraphQL; fire the hedge immediately to confirm.
            absent_pull = proto_absent_pull_heads(proto) if proto_done else []
            if (gql_allowed and not gql_started and absent_pull):
                start_gql()
                gql_done = False
            # Accelerate the hedge if proto already failed.
            elif (gql_allowed and not gql_started and proto_done
                    and not proto.valid):
                start_gql()
                gql_done = False
            elif (gql_allowed and not gql_started
                    and now - wave_start >= hedge_ms / 1000.0):
                start_gql()
                gql_done = False
            # Hard deadlines mark a still-running path as timed out.
            if allow_proto and not proto._done.is_set() and now >= proto_deadline:
                proto._cancel.set()
                proto.outcome = "timeout"
                proto._deadline_marked = True
                proto_done = True
            gql_req_deadline = (
                gql.started_mono + gql_req_budget_ms(self.p, len(refs)) / 1000.0
                if gql.started_mono is not None else gql_deadline)
            if (gql_started and not gql._done.is_set()
                    and now >= min(gql_deadline, gql_req_deadline)):
                gql._cancel.set()
                gql.outcome = "timeout"
                gql._deadline_marked = True
                gql_done = True
            valids = [a for a in (proto, gql)
                      if a.valid and a._done.is_set()
                      and not (a is proto and absent_pull
                               and not (gql.valid and gql._done.is_set()))]
            if valids and not await_both:
                first = min(valids, key=lambda a: a.ended_mono or now)
                winner, winner_refs = first.source, dict(first.result.refs)
                for a in (proto, gql):
                    if a is not first and not a._done.is_set():
                        a._cancel.set()
                        a.cancelled = True
                        if a.attempted or a is gql and gql_started:
                            a.outcome = "cancelled"
                break
            if (is_probe and not self.shadow_dual and gql.valid
                    and gql._done.is_set() and not proto._done.is_set()
                    and now - wave_start >= self.p.probe_clean_max_ms / 1000.0):
                # A clean probe must answer within probe_clean_max_ms;
                # waiting out proto_hard_ms cannot change the judgement,
                # it only delays a GraphQL-valid resolution. Judge the
                # probe failed now (same verdict, earlier).
                proto._cancel.set()
                proto.cancelled = True
                proto.outcome = "probe_grace_timeout"
                proto._deadline_marked = True
                break
            if proto_done and gql_done:
                break
            if now >= wave_deadline:
                for a in (proto, gql):
                    if not a._done.is_set():
                        a._cancel.set()
                        a.outcome = "timeout"
                        a._deadline_marked = True
                if valids:
                    first = min(valids, key=lambda a: a.ended_mono or now)
                    winner, winner_refs = first.source, dict(first.result.refs)
                else:
                    error_code = ERR_WAVE_TIMEOUT
                break
            self.clock.sleep(0.002)

        proto, gql = attempts["proto"], attempts["graphql"]

        # Partial retry, once, only with >= 2500 ms of wave budget left.
        if (winner_refs is None and error_code is None
                and not (proto.valid or gql.valid)):
            partial = any(a.result is not None and not a.valid
                          and a.http_status == 200
                          and any(r.startswith(("missing:", "bad_sha:"))
                                  or r == "ref_names_not_1_to_1"
                                  for r in a.validity_reasons)
                          for a in (proto, gql))
            left_ms = (wave_deadline - self.clock.now_mono()) * 1000.0
            if partial and left_ms >= self.p.partial_retry_min_left_ms:
                if gql_allowed and gql.outcome != "throttled":
                    src, transport = "graphql", self.gql_transport
                elif allow_proto and proto.outcome != "throttled":
                    src, transport = "proto", self.proto_transport
                else:
                    src = transport = None
                if transport is not None:
                    retry_attempt = Attempt(src)
                    retry_attempt.retries = 1
                    self._start_attempt(
                        retry_attempt, transport, refs, lane, origin,
                        repository, flight, req_seq,
                        timeout_ms=min(gql_req_budget_ms(self.p, len(refs)), left_ms),
                        deadline_mono=wave_deadline, attempt_no=2)
                    retry_attempt._done.wait(
                        timeout=max(0.0, wave_deadline - self.clock.now_mono()))
                    if retry_attempt.valid and not (
                            src == "proto"
                            and proto_absent_pull_heads(retry_attempt)):
                        winner = src
                        winner_refs = dict(retry_attempt.result.refs)

        # Both-valid parity / disagreement (shadow-dual and probes).
        proto_wrong = False
        if proto.valid and gql.valid:
            mismatched = [r for r in refs
                          if proto.result.refs[r] != gql.result.refs[r]]
            parity["compared"] = len(refs)
            parity["agreed"] = len(refs) - len(mismatched)
            parity["mismatches"] = len(mismatched)
            if mismatched and all(proto.result.refs[r] is None
                                   and gql.result.refs[r] is not None
                                   for r in mismatched):
                # Advertisement divergence confirmed by GraphQL itself:
                # resolved answer is GraphQL's, breaker must not trip,
                # and no extra tie-breaker query is needed.
                parity["tiebreak"] = BENIGN_ADVANCE
                parity["details"] = [
                    {"ref": r, "proto": None,
                     "graphql": gql.result.refs[r], "tiebreak": None,
                     "classification": BENIGN_ADVANCE}
                    for r in mismatched]
                winner, winner_refs = "graphql", dict(gql.result.refs)
            elif mismatched:
                tiebreak_attempt, classification, resolved = self._tiebreak(
                    refs, mismatched, proto, gql, lane, origin, repository,
                    flight, req_seq, wave_deadline)
                parity["tiebreak"] = classification
                parity["details"] = [
                    {"ref": r, "proto": proto.result.refs[r],
                     "graphql": gql.result.refs[r],
                     "tiebreak": (tiebreak_attempt.result.refs.get(r)
                                  if tiebreak_attempt.result else None),
                     "classification": classification}
                    for r in mismatched]
                if classification == TIEBREAK_FAILED:
                    winner, winner_refs = None, None
                    error_code = ERR_TIEBREAK_FAILED
                elif classification == PROTO_WRONG_OR_STALE:
                    proto_wrong = True
                    winner, winner_refs = "graphql", resolved
                else:  # BENIGN_ADVANCE: proto saw the newer value
                    winner, winner_refs = "proto", resolved
            else:
                first = min((proto, gql), key=lambda a: a.ended_mono or 0)
                winner, winner_refs = first.source, dict(first.result.refs)
        elif winner_refs is None and error_code is None:
            if proto.valid and not proto_absent_pull_heads(proto):
                winner, winner_refs = "proto", dict(proto.result.refs)
            elif gql.valid:
                winner, winner_refs = "graphql", dict(gql.result.refs)

        # Stale violation anywhere we actually observed fails closed.
        observed = [a for a in (proto, gql, retry_attempt) if a is not None]
        if any(a.stale_violation and a._done.is_set() for a in observed):
            winner, winner_refs = None, None
            error_code = ERR_STALE_VIOLATION

        if winner_refs is None and error_code is None:
            error_code = self._classify_failure(proto, gql, allow_proto,
                                                gql_allowed)

        # Breaker / gate side effects from what was actually observed.
        self._record_proto_side_effects(
            proto, allow_proto=allow_proto, is_probe=is_probe,
            proto_wrong=proto_wrong, gql=gql, parity=parity,
            retry_attempt=retry_attempt)
        gql_clean = bool(gql.valid and winner_refs is not None)
        if gql_started:
            self._record_gql_side_effects(gql, clean=gql_clean)
        if retry_attempt is not None and retry_attempt.source == "graphql":
            self._record_gql_side_effects(
                retry_attempt, clean=bool(retry_attempt.valid))
        if tiebreak_attempt is not None and tiebreak_attempt.result is not None:
            self.gql_gate.record_response(
                remaining=tiebreak_attempt.result.remaining,
                cpu_ms=tiebreak_attempt.result.cpu_ms,
                reset_at=tiebreak_attempt.result.reset_at,
                cost=tiebreak_attempt.result.cost)
        return finish()

    def _start_attempt(self, attempt, transport, refs, lane, origin,
                       repository, flight, req_seq, *, timeout_ms,
                       deadline_mono, attempt_no=1, isolated=False):
        cancel_event = threading.Event()
        done_event = threading.Event()
        attempt._cancel = cancel_event
        attempt._done = done_event
        attempt._deadline_marked = False
        request = {
            "source": attempt.source, "refs": list(refs), "lane": lane,
            "origin": origin, "repository": repository,
            "timeout_ms": timeout_ms, "flight_id": flight.flight_id,
            "req_seq": req_seq, "dispatch_seq": flight.dispatch_seq,
            "cancel_event": cancel_event, "isolated": isolated,
            "attempt_no": attempt_no, "_deadline_mono": deadline_mono,
        }
        thread = threading.Thread(
            target=self._run_attempt,
            args=(attempt, transport, request, done_event), daemon=True)
        thread.start()
        return thread

    def _tiebreak(self, refs, mismatched, proto, gql, lane, origin,
                  repository, flight, req_seq, wave_deadline):
        """Isolated fresh read to classify a proto/GraphQL disagreement."""
        attempt = Attempt("tiebreak")
        if self.tiebreak_transport is None:
            attempt.outcome = "error"
            return attempt, TIEBREAK_FAILED, None
        self._start_attempt(attempt, self.tiebreak_transport, refs, lane,
                            origin, repository, flight, req_seq,
                            timeout_ms=gql_req_budget_ms(self.p, len(refs)),
                            deadline_mono=wave_deadline, isolated=True)
        attempt._done.wait(
            timeout=max(0.0, wave_deadline - self.clock.now_mono()))
        if not attempt._done.is_set() or not attempt.valid:
            if not attempt._done.is_set():
                attempt._cancel.set()
                attempt.outcome = "timeout"
            return attempt, TIEBREAK_FAILED, None
        tb = attempt.result.refs
        # Eligibility-filter divergence: proto returns the Git pull ref,
        # GraphQL omits it because the PR is no longer open-eligible
        # (merged/closed/draft). Proto is not wrong; the ref state
        # advanced. Resolved answer keeps GraphQL absence semantics.
        gql_reasons = gql.result.absence_reasons or {}
        tb_reasons = attempt.result.absence_reasons or {}
        if all(proto.result.refs[r] is not None
               and gql.result.refs[r] is None and tb[r] is None
               and (gql_reasons.get(r) or tb_reasons.get(r))
               for r in mismatched):
            return attempt, BENIGN_ADVANCE, dict(gql.result.refs)
        # Advertisement divergence (live shadow 2026-12-16, PR 300575):
        # fork PR head refs/pull/N/head is not always advertised by
        # ls-refs while GraphQL headRefOid returns it. Proto absence with
        # tie-break confirming GraphQL is semantics, not proto wrongness;
        # resolved answer is GraphQL's and the breaker must not trip.
        if all(proto.result.refs[r] is None
               and gql.result.refs[r] is not None
               and tb[r] == gql.result.refs[r]
               for r in mismatched):
            return attempt, BENIGN_ADVANCE, dict(gql.result.refs)
        # Conservative for proto trust: if the isolated read agrees with
        # GraphQL against proto, proto was wrong or stale (the two are
        # indistinguishable from here, and both must trip the breaker).
        # Agreement with proto, or a third value, means the ref advanced.
        if all(tb[r] == gql.result.refs[r] and tb[r] != proto.result.refs[r]
               for r in mismatched):
            resolved = dict(gql.result.refs)
            for r in mismatched:
                resolved[r] = tb[r]
            return attempt, PROTO_WRONG_OR_STALE, resolved
        resolved = dict(proto.result.refs)
        for r in mismatched:
            resolved[r] = tb[r]
        return attempt, BENIGN_ADVANCE, resolved

    @staticmethod
    def _classify_failure(proto, gql, allow_proto, gql_allowed):
        proto_throttled = proto.outcome == "throttled"
        gql_throttled = gql.outcome == "throttled" or not gql_allowed
        if proto.outcome == "timeout" and gql.outcome == "timeout":
            return ERR_WAVE_TIMEOUT
        if proto_throttled and gql_throttled:
            return ERR_BOTH_THROTTLED
        if proto.outcome == "local_down":
            return ERR_DAEMON_DOWN
        if proto_throttled:
            return ERR_PROTO_THROTTLED
        if gql.outcome == "throttled":
            return ERR_GQL_THROTTLED
        if any(a.result is not None and not a.valid and a.http_status == 200
               for a in (proto, gql)):
            return ERR_PARTIAL_RESPONSE
        return ERR_NO_VALID_RESPONSE

    def _record_proto_side_effects(self, proto, *, allow_proto, is_probe,
                                   proto_wrong, gql, parity, retry_attempt):
        if not allow_proto:
            return
        effective = proto
        if (retry_attempt is not None and retry_attempt.source == "proto"
                and retry_attempt.valid):
            effective = retry_attempt
        if proto.stale_violation and proto._done.is_set():
            self.proto_breaker.record_stale_violation()
        elif proto_wrong:
            self.proto_breaker.record_proto_wrong()
        elif proto.outcome == "local_down":
            self.proto_breaker.record_local_error()
        elif proto.outcome == "throttled":
            self.proto_breaker.record_throttle()
        elif proto.outcome == "timeout" or (
                proto.http_status is not None and proto.http_status >= 500):
            self.proto_breaker.record_timeout_or_5xx()
        if (proto.valid and proto._done.is_set()
                and (proto.total_ms or 0) <= self.p.t_hedge_ms
                and not proto_absent_pull_heads(proto)):
            self.proto_breaker.record_proto_fast()
        proto_failed = not effective.valid and proto.outcome != "cancelled"
        if proto.outcome == "cancelled":
            # Merely slower than the hedge winner: not a breaker failure,
            # but a degradation signal -- hedge at 0 next wave so combined
            # tracks GraphQL-alone until proto proves fast again.
            self.proto_breaker.record_proto_slow()
            if is_probe:
                self.proto_breaker.record_wave_outcome(
                    False, is_probe=True, probe_unverifiable=True)
            return
        probe_clean = bool(
            is_probe and proto.valid and gql.valid
            and parity["mismatches"] == 0
            and (proto.total_ms or 0) <= self.p.probe_clean_max_ms)
        probe_unverifiable = bool(
            is_probe and proto.valid and not gql.valid
            and (proto.total_ms or 0) <= self.p.probe_clean_max_ms)
        self.proto_breaker.record_wave_outcome(
            proto_failed, is_probe=is_probe, probe_clean=probe_clean,
            probe_unverifiable=probe_unverifiable)

    def _record_gql_side_effects(self, attempt, *, clean):
        if attempt.outcome == "throttled":
            err = attempt.error
            self.gql_gate.record_throttle(
                retry_after_s=getattr(err, "retry_after_s", None),
                reset_at=(getattr(err, "reset_at", None)
                          or (attempt.result.reset_at if attempt.result else None)),
                remaining=(getattr(err, "remaining", None)
                           or (attempt.result.remaining if attempt.result else None)))
            return
        if attempt.result is not None:
            self.gql_gate.record_response(
                remaining=attempt.result.remaining,
                cpu_ms=attempt.result.cpu_ms
                if attempt.result.cpu_ms is not None else attempt.total_ms,
                reset_at=attempt.result.reset_at,
                cost=attempt.result.cost)
        if clean:
            self.gql_gate.record_clean_wave()

    # -- JSONL shadow logging ---------------------------------------------------
    def _log_record(self, *, wave_id, mode, lane, refs, proto_before,
                    gql_before, winner, ok, wave_ms, attempts, parity,
                    flight, req_seq, error_code, retry_attempt,
                    tiebreak_attempt):
        proto, gql = attempts["proto"], attempts["graphql"]
        pres, gres = proto.result, gql.result
        env = pres.envelope if pres is not None else None
        gql_queries = (gres.queries if gres is not None and gres.queries is not None
                       else (1 if gql.attempted else 0))
        gql_retries = gql.retries
        if retry_attempt is not None and retry_attempt.source == "graphql":
            gql_queries += 1
            gql_retries += 1
        if tiebreak_attempt is not None and tiebreak_attempt.attempted:
            gql_queries += 1
        return {
            "ts": self.clock.now_wall(),
            "wave_id": wave_id,
            "mode": mode,
            "lane": lane,
            "ref_count": len(refs),
            "proto_state_before": proto_before,
            "proto_state_after": self.proto_breaker.snapshot(),
            "graphql_state_before": gql_before,
            "graphql_state_after": self.gql_gate.snapshot(),
            "winner": winner,
            "combined_ok": bool(ok),
            "error_code": error_code,
            "wave_ms": round(wave_ms, 3),
            "proto": {
                "attempted": proto.attempted,
                "outcome": proto.outcome,
                "http": proto.http_status,
                "connect_ms": pres.connect_ms if pres else None,
                "ttfb_ms": pres.ttfb_ms if pres else None,
                "total_ms": round(proto.total_ms, 3) if proto.total_ms is not None else None,
                "upstream_posts": (pres.upstream_posts if pres else None),
                "gap_ms": round(proto.gap_ms, 3) if proto.gap_ms is not None else None,
                "flight_id": flight.flight_id,
                "flight_state": flight.state,
                "req_seq": req_seq,
                "dispatch_seq": flight.dispatch_seq,
                "freshness": ("stale_violation" if proto.stale_violation
                              else "ok" if proto.valid else "unverified"),
                "bytes": pres.nbytes if pres else None,
                "gh_request_id": pres.gh_request_id if pres else None,
                "envelope": env,
                "validity_reasons": proto.validity_reasons,
            },
            "graphql": {
                "attempted": gql.attempted,
                "outcome": gql.outcome,
                "http": gql.http_status,
                "queries": gql_queries,
                "retries": gql_retries,
                "total_ms": round(gql.total_ms, 3) if gql.total_ms is not None else None,
                "cost": gres.cost if gres else None,
                "remaining": (gres.remaining if gres and gres.remaining is not None
                              else self.gql_gate.remaining),
                "rolling_cpu_ms": round(self.gql_gate.rolling_cpu_ms(), 3),
                "rolling_cost": self.gql_gate.rolling_cost(),
                "bytes": gres.nbytes if gres else None,
                "gh_request_id": gres.gh_request_id if gres else None,
                "validity_reasons": gql.validity_reasons,
            },
            "parity": parity,
        }

    def _emit_log(self, record):
        if self.log_callback is not None:
            self.log_callback(record)
        if self.log_path:
            with self._log_lock:
                with open(self.log_path, "a", encoding="utf-8") as fh:
                    fh.write(json.dumps(record, separators=(",", ":")) + "\n")


# -- real transports -----------------------------------------------------------

class ProtoDaemonTransport:
    """POST one batch to the ref_read_service daemon.

    The daemon validates pkt-line framing upstream and omits absent refs;
    omission in a complete daemon response is explicit absence here, so
    missing requested refs are filled with None. upstream_posts is the
    daemon metrics delta across the call (local requests only).
    """

    def __init__(self, service_url: str, *, connect_ms: float = 500.0,
                 metrics: bool = True):
        parsed = urllib.parse.urlsplit(service_url)
        if parsed.scheme not in ("http", "https") or not parsed.hostname:
            raise ValueError("invalid service url")
        self.parsed = parsed
        self.connect_ms = connect_ms
        self.metrics = metrics

    def _conn(self, timeout_s):
        cls = (http.client.HTTPSConnection if self.parsed.scheme == "https"
               else http.client.HTTPConnection)
        port = self.parsed.port or (443 if self.parsed.scheme == "https" else 80)
        return cls(self.parsed.hostname, port, timeout=timeout_s)

    def _metrics_posts(self):
        try:
            conn = self._conn(2.0)
            conn.request("GET", "/v1/metrics")
            resp = conn.getresponse()
            data = json.loads(resp.read().decode("utf-8"))
            conn.close()
            return data.get("upstream_posts")
        except Exception:
            return None

    def __call__(self, request):
        refs = request["refs"]
        timeout_s = max(0.1, request["timeout_ms"] / 1000.0)
        posts_before = self._metrics_posts() if self.metrics else None
        body = json.dumps({
            "origin": request["origin"], "repository": request["repository"],
            "refs": refs, "timeout_s": timeout_s,
            "envelope": True, "client_req_seq": request.get("req_seq"),
        }).encode("utf-8")
        conn = self._conn(timeout_s + 1.0)
        t0 = time.monotonic()
        try:
            conn.connect()
            connect_ms = (time.monotonic() - t0) * 1000.0
            if connect_ms > self.connect_ms and self.parsed.hostname in (
                    "127.0.0.1", "localhost", "::1"):
                # Local daemon connect budget blown: treat as local failure.
                raise TransportError("local_socket",
                                     f"daemon connect {connect_ms:.0f}ms")
            conn.request("POST", "/v1/ls-refs", body=body,
                         headers={"Content-Type": "application/json"})
            resp = conn.getresponse()
            ttfb_ms = (time.monotonic() - t0) * 1000.0
            raw = resp.read()
        except TransportError:
            raise
        except (ConnectionRefusedError, FileNotFoundError) as exc:
            raise TransportError("local_socket", f"daemon down: {exc}") from exc
        except (TimeoutError, ) as exc:
            raise TransportError("timeout", "daemon timeout") from exc
        except OSError as exc:
            raise TransportError("local_socket", f"daemon socket: {exc}") from exc
        except http.client.HTTPException as exc:
            raise TransportError("protocol", f"daemon http: {exc}") from exc
        finally:
            conn.close()
        total_ms = (time.monotonic() - t0) * 1000.0
        posts_after = self._metrics_posts() if self.metrics else None
        upstream_posts = (posts_after - posts_before
                          if posts_before is not None and posts_after is not None
                          else None)
        if resp.status in (429, 403):
            raise TransportError("throttle", f"proto http {resp.status}",
                                 http_status=resp.status)
        if resp.status == 504:
            raise TransportError("timeout", "proto upstream timeout",
                                 http_status=504)
        if resp.status != 200:
            raise TransportError("http", f"proto http {resp.status}",
                                 http_status=resp.status)
        try:
            data = json.loads(raw.decode("utf-8"))
            refs_map = data["refs"]
            envelope = data.get("envelope")
        except Exception as exc:
            raise TransportError("protocol", f"daemon bad json: {exc}") from exc
        out = {ref: refs_map.get(ref) for ref in refs}
        return TransportResult(
            refs=out, http_status=200, framing_ok=True,
            connect_ms=round(connect_ms, 3), ttfb_ms=round(ttfb_ms, 3),
            total_ms=round(total_ms, 3), nbytes=len(raw),
            upstream_posts=upstream_posts, envelope=envelope,
            gh_request_id=resp.getheader("x-github-request-id"))


def build_graphql_query(repository: str, refs):
    """One query for the whole wave, api_refs semantics + rateLimit."""
    numbers = sorted({int(r.split("/")[2]) for r in refs
                      if r.startswith("refs/pull/")})
    fields = [f"p{n}:pullRequest(number:{n})"
              "{number state isDraft baseRefName headRefOid "
              "headRefName headRef{name target{__typename oid}}}"
              for n in numbers]
    owner, name = repository.split("/")
    query = ("query($owner:String!,$name:String!){rateLimit{cost remaining resetAt} "
             "repository(owner:$owner,name:$name){nameWithOwner "
             'main:ref(qualifiedName:"refs/heads/main"){name target{__typename oid}} '
             + " ".join(fields) + "}}")
    return json.dumps({"query": query,
                       "variables": {"owner": owner, "name": name}})


def parse_graphql_response(repository: str, refs, payload: dict):
    """Return (refs_map, rate_limit, errors, absence_reasons).

    Absence reasons matter for parity: GraphQL omits a pull ref when the
    PR is closed/merged/draft/not-into-main, while the Git ref itself
    still exists and proto correctly returns its SHA. That divergence is
    eligibility filtering, not proto wrongness.
    """
    errors = payload.get("errors") or []
    data = payload.get("data") or {}
    rate = data.get("rateLimit") or {}
    repo = data.get("repository") or {}
    if errors or repo.get("nameWithOwner") != repository:
        return {}, rate, errors or [{"message": "incomplete repository response"}], {}
    out = {ref: None for ref in refs}
    absence_reasons = {}
    main = repo.get("main")
    main_ok = bool(main and main.get("name") == "main"
                   and (main.get("target") or {}).get("__typename") == "Commit"
                   and SHA_RE.fullmatch((main.get("target") or {}).get("oid") or ""))
    if "refs/heads/main" in out:
        if not main_ok:
            return {}, rate, [{"message": "main unreadable"}], {}
        out["refs/heads/main"] = main["target"]["oid"]
    for ref in refs:
        if not ref.startswith("refs/pull/"):
            continue
        n = int(ref.split("/")[2])
        pr = repo.get(f"p{n}")
        if not pr:
            absence_reasons[ref] = "pr_not_found"
            continue
        head, source = pr.get("headRefOid"), pr.get("headRef")
        if (pr.get("number") == n and pr.get("state") == "OPEN"
                and pr.get("isDraft") is False
                and pr.get("baseRefName") == "main"
                and isinstance(head, str) and SHA_RE.fullmatch(head)
                and source and pr.get("headRefName")
                and source.get("name") == pr.get("headRefName")
                and (source.get("target") or {}).get("__typename") == "Commit"
                and (source.get("target") or {}).get("oid") == head):
            out[ref] = head
        elif pr.get("state") != "OPEN":
            absence_reasons[ref] = f"pr_{str(pr.get('state')).lower()}"
        elif pr.get("isDraft"):
            absence_reasons[ref] = "pr_draft"
        elif pr.get("baseRefName") != "main":
            absence_reasons[ref] = "base_not_main"
        else:
            absence_reasons[ref] = "head_moved_or_unreadable"
    return out, rate, [], absence_reasons


def _gh_graphql_runner(body: str):
    """Default runner: gh api graphql. Returns (status, headers, text)."""
    proc = subprocess.run(
        ["bash", "-c", "gh api graphql --hostname github.com --input -"],
        input=body, capture_output=True, text=True, timeout=30)
    if proc.returncode != 0:
        # gh prints the error body on stdout for HTTP errors in some
        # versions and stderr in others; surface a throttle if named.
        text = proc.stdout or proc.stderr
        if "429" in text or "rate limit" in text.lower():
            return 429, {}, text
        raise TransportError("http", f"gh graphql failed: {text[:200]}")
    return 200, {}, proc.stdout


class GraphQLTransport:
    """GraphQL wave read via an injectable runner.

    runner(body_json) -> (http_status, headers_dict, response_text).
    """

    def __init__(self, runner=None):
        self.runner = runner or _gh_graphql_runner

    def __call__(self, request):
        refs = request["refs"]
        body = build_graphql_query(request["repository"], refs)
        t0 = time.monotonic()
        status, headers, text = self.runner(body)
        total_ms = (time.monotonic() - t0) * 1000.0
        headers = {str(k).lower(): v for k, v in (headers or {}).items()}
        retry_after = headers.get("retry-after")
        if status in (429, 403):
            raise TransportError(
                "throttle", f"graphql http {status}", http_status=status,
                retry_after_s=float(retry_after) if retry_after else None)
        if status != 200:
            raise TransportError("http", f"graphql http {status}",
                                 http_status=status)
        try:
            payload = json.loads(text)
        except Exception as exc:
            raise TransportError("protocol", f"graphql bad json: {exc}") from exc
        refs_map, rate, errors, absence_reasons = parse_graphql_response(
            request["repository"], refs, payload)
        reset_at = None
        if rate.get("resetAt"):
            try:
                import datetime
                reset_at = datetime.datetime.fromisoformat(
                    rate["resetAt"].replace("Z", "+00:00")).timestamp()
            except Exception:
                reset_at = None
        return TransportResult(
            refs=refs_map, http_status=200, framing_ok=not errors,
            errors=errors, headers=headers, total_ms=round(total_ms, 3),
            nbytes=len(text.encode("utf-8")), queries=1,
            cost=rate.get("cost"), remaining=rate.get("remaining"),
            reset_at=reset_at, cpu_ms=round(total_ms, 3),
            gh_request_id=headers.get("x-github-request-id"),
            absence_reasons=absence_reasons)


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Combined hedged proto/GraphQL ref reader (shadow runs)")
    parser.add_argument("--service-url", default=os.environ.get(
        "OMA_REF_SERVICE_URL", "http://127.0.0.1:18766"))
    parser.add_argument("--repo", default="lefttosolve2/open-math-agents")
    parser.add_argument("--origin", default=None)
    parser.add_argument("--shadow-dual", action="store_true")
    parser.add_argument("--lane", default=LANE_MERGER_WAVE, choices=LANES)
    parser.add_argument("--waves", type=int, default=1)
    parser.add_argument("--interval-s", type=float, default=2.0)
    parser.add_argument("--pr-numbers", default="",
                        help="comma-separated open PR numbers; refs are "
                             "main + rotating PR heads up to --wave-refs")
    parser.add_argument("--wave-refs", type=int, default=16)
    parser.add_argument("--refs", default="",
                        help="comma-separated explicit refs (overrides PRs)")
    parser.add_argument("--log", default=None, help="JSONL log path")
    parser.add_argument("--stop-remaining", type=int, default=800,
                        help="stop shadow if GraphQL remaining <= this")
    args = parser.parse_args(argv)
    origin = args.origin or f"https://github.com/{args.repo}"
    reader = CombinedRefReader(
        ProtoDaemonTransport(args.service_url), GraphQLTransport(),
        shadow_dual=args.shadow_dual, log_path=args.log,
        origin=origin, repository=args.repo)
    prs = [int(x) for x in args.pr_numbers.split(",") if x.strip()]
    explicit = [r for r in args.refs.split(",") if r.strip()]
    failures = 0
    for wave in range(args.waves):
        if explicit:
            refs = explicit
        else:
            refs = ["refs/heads/main"]
            for i in range(max(0, args.wave_refs - 1)):
                if prs:
                    refs.append(f"refs/pull/{prs[(wave + i) % len(prs)]}/head")
            refs = list(dict.fromkeys(refs))
        result = reader.resolve_wave(refs, lane=args.lane)
        rec = result.record
        print(json.dumps({
            "wave": wave, "ok": result.ok, "winner": result.winner,
            "error": result.error_code, "wave_ms": round(result.wave_ms, 1),
            "proto": rec["proto"]["outcome"],
            "proto_ms": rec["proto"]["total_ms"],
            "graphql": rec["graphql"]["outcome"],
            "graphql_ms": rec["graphql"]["total_ms"],
            "remaining": rec["graphql"]["remaining"],
            "parity": rec["parity"],
        }), flush=True)
        if not result.ok:
            failures += 1
        # Hard stop on any 429, from either path.
        if rec["proto"]["http"] == 429 or rec["graphql"]["http"] == 429:
            print("STOP: 429 observed", flush=True)
            break
        remaining = rec["graphql"]["remaining"]
        if remaining is not None and remaining <= args.stop_remaining:
            print(f"STOP: graphql remaining {remaining} <= {args.stop_remaining}",
                  flush=True)
            break
        if wave + 1 < args.waves and args.interval_s > 0:
            time.sleep(args.interval_s)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
