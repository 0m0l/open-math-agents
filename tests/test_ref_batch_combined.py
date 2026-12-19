"""Tests for tools/ref_batch_combined.py: hedged proto/GraphQL reader.

All transports/clocks are fakes; race tests use scaled-down real timings.
Fault injection covered: daemon kill (local socket), tarpit (proto slower
than its hard deadline), GraphQL 429 with Retry-After, synthetic SHA
mismatch, stale arrival-epoch envelope, partial answers.
"""
import json
from pathlib import Path
import random
import sys
import tempfile
import threading
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import ref_batch_combined as c  # noqa: E402

MAIN = "refs/heads/main"
PR1 = "refs/pull/1/head"
REFS = [MAIN, PR1]
SHA_A = "a" * 40
SHA_B = "b" * 40
SHA_C = "c" * 40
ORIGIN = "https://github.com/lefttosolve2/open-math-agents"
REPO = "lefttosolve2/open-math-agents"


class FixedRng:
    def uniform(self, lo, hi):
        return 0.0


def scaled_params(**over):
    base = dict(
        t_hedge_ms=60.0, t_coalesce_ms=30.0, min_post_gap_ms=0.0,
        proto_hard_ms=600.0, gql_req_ms=600.0, gql_wave_ms=900.0,
        wave_hard_ms=1200.0, jitter_frac=0.0,
        partial_retry_min_left_ms=100.0,
    )
    base.update(over)
    return c.Params(**base)


ENV = {"flight_id": "f1", "req_seq": 0, "dispatch_seq": 1}


def ok_result(refs, sha=SHA_A, **kw):
    kw.setdefault("envelope", {"flight_id": "f1", "req_seq": 0,
                               "dispatch_seq": 1})
    return c.TransportResult(refs={r: sha for r in refs}, **kw)


class FakeTransport:
    """handler(request, call_no) -> TransportResult or raises TransportError."""

    def __init__(self, handler, delay_s=0.0):
        self.handler = handler
        self.delay_s = delay_s
        self.calls = []
        self.starts = []
        self.lock = threading.Lock()
        self.started = threading.Event()

    def __call__(self, request):
        with self.lock:
            n = len(self.calls)
            self.calls.append(request)
            self.starts.append(time.monotonic())
        self.started.set()
        if self.delay_s:
            time.sleep(self.delay_s)
        return self.handler(request, n)


def reader(proto, gql, *, shadow=False, params=None, tiebreak=None, logs=None):
    return c.CombinedRefReader(
        proto, gql, tiebreak_transport=tiebreak,
        params=params or scaled_params(), rng=FixedRng(),
        shadow_dual=shadow, origin=ORIGIN, repository=REPO,
        log_callback=(logs.append if logs is not None else None))


def valid_fake(sha=SHA_A, delay_s=0.01, **result_kw):
    return FakeTransport(
        lambda req, n: ok_result(req["refs"], sha, **result_kw), delay_s)


class TestParamsAndValidity(unittest.TestCase):
    def test_brief_defaults(self):
        p = c.Params()
        self.assertEqual(p.t_hedge_ms, 650)
        self.assertEqual(p.t_coalesce_ms, 40)
        self.assertEqual(p.n_batch_max, 64)
        self.assertEqual(p.daemon_upstream_inflight, 1)
        self.assertEqual(p.min_post_gap_ms, 500)
        self.assertEqual(p.proto_connect_ms, 500)
        self.assertEqual(p.proto_hard_ms, 3500)
        self.assertEqual((p.gql_inflight, p.gql_inflight_degraded), (4, 2))
        self.assertEqual((p.gql_req_ms, p.gql_wave_ms, p.wave_hard_ms),
                         (4000, 8000, 10000))
        self.assertEqual(p.proto_local_cooldown_s, 15)
        self.assertEqual((p.throttle_cooldown_s, p.throttle_cooldown_cap_s), (60, 600))
        self.assertEqual(p.gql_reserve, 300)
        self.assertEqual(p.gql_cpu_degrade_ms, 40000)

    def test_validity_four_checks(self):
        good = ok_result(REFS)
        self.assertTrue(c.validate_response(REFS, good, "proto", req_seq=1)[0])
        # explicit absence is complete
        absent = c.TransportResult(refs={MAIN: SHA_A, PR1: None})
        self.assertTrue(c.validate_response(REFS, absent, "graphql")[0])
        # framing: proto raw without 0000 flush
        raw = c.TransportResult(refs={r: SHA_A for r in REFS}, raw=b"003fabc")
        ok, reasons, _ = c.validate_response(REFS, raw, "proto")
        self.assertFalse(ok)
        self.assertIn("missing_pkt_line_0000_flush", reasons)
        # framing: graphql errors
        err = ok_result(REFS, errors=[{"message": "boom"}], framing_ok=False)
        self.assertFalse(c.validate_response(REFS, err, "graphql")[0])
        # completeness + 1:1 names
        missing = c.TransportResult(refs={MAIN: SHA_A})
        ok, reasons, _ = c.validate_response(REFS, missing, "proto")
        self.assertFalse(ok)
        self.assertIn(f"missing:{PR1}", reasons)
        extra = c.TransportResult(refs={MAIN: SHA_A, PR1: SHA_A, "refs/pull/9/head": SHA_A})
        self.assertFalse(c.validate_response(REFS, extra, "proto")[0])
        # bad / zero SHA
        for bad in ("xyz", "0" * 40, SHA_A.upper()):
            r = c.TransportResult(refs={MAIN: bad, PR1: SHA_A})
            self.assertFalse(c.validate_response(REFS, r, "proto")[0], bad)
        # http not 200
        self.assertFalse(c.validate_response(
            REFS, ok_result(REFS, http_status=502), "proto")[0])

    def test_validity_freshness(self):
        stale_env = ok_result(REFS, envelope={"flight_id": "f1", "req_seq": 5,
                                              "dispatch_seq": 3})
        ok, reasons, stale = c.validate_response(REFS, stale_env, "proto", req_seq=5)
        self.assertFalse(ok)
        self.assertTrue(stale)
        self.assertIn("dispatch_seq_before_req_seq", reasons)
        aged = ok_result(REFS, headers={"age": "30"})
        ok, _, stale = c.validate_response(REFS, aged, "graphql")
        self.assertFalse(ok)
        self.assertTrue(stale)


class TestProtoBreaker(unittest.TestCase):
    def breaker(self, **over):
        clock = c.FakeClock()
        return c.ProtoBreaker(scaled_params(**over), clock, FixedRng()), clock

    def test_local_open_then_half_open(self):
        b, clock = self.breaker()
        b.record_local_error()
        self.assertEqual(b.state, c.PROTO_OPEN_LOCAL)
        self.assertEqual(b.before_wave(), (False, False))
        clock.advance(15)
        self.assertEqual(b.before_wave(), (True, True))
        self.assertEqual(b.state, c.PROTO_HALF_OPEN)
        # one probe only
        self.assertEqual(b.before_wave(), (False, False))

    def test_throttle_cooldown_jitter_bounds_and_cap(self):
        clock = c.FakeClock()
        b = c.ProtoBreaker(c.Params(), clock, random.Random(7))
        b.record_throttle()
        self.assertEqual(b.state, c.PROTO_OPEN_UPSTREAM)
        cooldown = b.cooldown_until - clock.now_mono()
        self.assertTrue(48 <= cooldown <= 72, cooldown)  # 60s +/-20%

    def test_two_consec_timeouts_trip_one_does_not(self):
        b, _ = self.breaker()
        self.assertFalse(b.record_timeout_or_5xx())
        self.assertEqual(b.state, c.PROTO_CLOSED)
        self.assertTrue(b.record_timeout_or_5xx())
        self.assertEqual(b.state, c.PROTO_OPEN_UPSTREAM)

    def test_three_fails_in_five_waves(self):
        b, _ = self.breaker()
        for failed in (True, False, True, False):
            b.record_wave_outcome(failed)
            self.assertEqual(b.state, c.PROTO_CLOSED)
        b.record_wave_outcome(True)
        self.assertEqual(b.state, c.PROTO_OPEN_UPSTREAM)

    def test_half_open_two_clean_probes_close_and_reset(self):
        b, clock = self.breaker(throttle_cooldown_s=60)
        b.record_throttle()
        clock.advance(61)
        self.assertEqual(b.before_wave(), (True, True))
        b.record_wave_outcome(False, is_probe=True, probe_clean=True)
        self.assertEqual(b.state, c.PROTO_HALF_OPEN)
        self.assertEqual(b.before_wave(), (True, True))
        b.record_wave_outcome(False, is_probe=True, probe_clean=True)
        self.assertEqual(b.state, c.PROTO_CLOSED)
        self.assertEqual(b.cooldown_s, 60)

    def test_probe_failure_reopens_with_doubled_cooldown(self):
        b, clock = self.breaker(throttle_cooldown_s=60)
        b.record_throttle()
        clock.advance(61)
        b.before_wave()
        b.record_wave_outcome(True, is_probe=True, probe_clean=False)
        self.assertEqual(b.state, c.PROTO_OPEN_UPSTREAM)
        self.assertEqual(b.cooldown_s, 120)
        self.assertAlmostEqual(b.cooldown_until - clock.now_mono(), 120, places=3)

    def test_cooldown_doubling_caps_at_600(self):
        b, clock = self.breaker(throttle_cooldown_s=60)
        for _ in range(10):
            b.record_proto_wrong()
        self.assertEqual(b.cooldown_s, 600)


class TestGraphQLGate(unittest.TestCase):
    def gate(self):
        clock = c.FakeClock()
        return c.GraphQLGate(scaled_params(), clock, FixedRng()), clock

    def test_degrade_on_remaining_and_cpu(self):
        g, clock = self.gate()
        g.record_response(remaining=500, cpu_ms=0)
        self.assertEqual(g.state, c.GQL_DEGRADED)
        self.assertEqual(g.inflight_limit(), 2)
        g2, clock2 = self.gate()
        g2.record_response(remaining=5000, cpu_ms=40000)
        self.assertEqual(g2.state, c.GQL_DEGRADED)
        clock2.advance(61)  # rolling window drains
        g2.record_response(remaining=5000, cpu_ms=0)
        self.assertEqual(g2.state, c.GQL_HEALTHY)

    def test_degraded_recovers_when_remaining_and_cpu_healthy(self):
        g, _ = self.gate()
        g.record_response(remaining=500, cpu_ms=0)
        g.record_response(remaining=600, cpu_ms=0)
        self.assertEqual(g.state, c.GQL_DEGRADED)  # needs > 600
        g.record_response(remaining=601, cpu_ms=0)
        self.assertEqual(g.state, c.GQL_HEALTHY)

    def test_pause_on_low_remaining_and_expiry_via_degraded(self):
        g, clock = self.gate()
        g.record_response(remaining=100, cpu_ms=0)
        self.assertEqual(g.state, c.GQL_PAUSED)
        self.assertEqual(g.inflight_limit(), 0)
        clock.advance(61)
        self.assertEqual(g.before_wave(), c.GQL_DEGRADED)
        g.remaining = 5000
        g.record_clean_wave()
        self.assertEqual(g.state, c.GQL_DEGRADED)  # needs 2 clean waves
        g.record_clean_wave()
        self.assertEqual(g.state, c.GQL_HEALTHY)

    def test_throttle_pause_uses_max_retry_after_reset_floor(self):
        g, clock = self.gate()
        g.record_throttle(retry_after_s=30, reset_at=clock.now_wall() + 300)
        self.assertEqual(g.state, c.GQL_PAUSED)
        self.assertAlmostEqual(g.paused_until_mono - clock.now_mono(), 300, places=3)
        g2, clock2 = self.gate()
        g2.record_throttle(retry_after_s=120)
        self.assertAlmostEqual(g2.paused_until_mono - clock2.now_mono(), 120, places=3)
        # consecutive pause doubles the floor
        clock2.advance(121)
        g2.before_wave()
        g2.record_throttle()
        self.assertAlmostEqual(g2.paused_until_mono - clock2.now_mono(), 120, places=3)

    def test_reserve_and_background_rules(self):
        g, _ = self.gate()
        g.remaining = 300
        self.assertFalse(g.allow(c.LANE_MERGER_WAVE))
        self.assertTrue(g.allow(c.LANE_CRITICAL))
        g.remaining = 301
        self.assertTrue(g.allow(c.LANE_MERGER_WAVE))
        g.state = c.GQL_DEGRADED
        self.assertFalse(g.allow(c.LANE_BACKGROUND))


class TestHedgedRace(unittest.TestCase):
    def test_proto_fast_wins_graphql_never_fires(self):
        proto, gql = valid_fake(delay_s=0.01), valid_fake(delay_s=0.01)
        r = reader(proto, gql).resolve_wave(REFS)
        self.assertTrue(r.ok)
        self.assertEqual(r.winner, "proto")
        self.assertEqual(len(gql.calls), 0)
        self.assertFalse(r.record["graphql"]["attempted"])

    def test_hedge_fires_after_t_hedge_first_valid_wins_loser_cancelled(self):
        proto = valid_fake(delay_s=0.30)
        gql = valid_fake(sha=SHA_B, delay_s=0.01)
        t0 = time.monotonic()
        r = reader(proto, gql).resolve_wave(REFS)
        elapsed = time.monotonic() - t0
        self.assertTrue(r.ok)
        self.assertEqual(r.winner, "graphql")
        self.assertEqual(r.refs[MAIN], SHA_B)
        self.assertLess(elapsed, 0.25)  # did not wait for proto
        self.assertGreaterEqual(gql.starts[0] - proto.starts[0], 0.05)
        self.assertEqual(r.record["proto"]["outcome"], "cancelled")
        self.assertTrue(proto.calls[0]["cancel_event"].is_set())

    def test_proto_failure_accelerates_hedge(self):
        def boom(req, n):
            raise c.TransportError("http", "502", http_status=502)
        proto = FakeTransport(boom, delay_s=0.005)
        gql = valid_fake(delay_s=0.01)
        t0 = time.monotonic()
        r = reader(proto, gql).resolve_wave(REFS)
        self.assertTrue(r.ok)
        self.assertEqual(r.winner, "graphql")
        self.assertLess(time.monotonic() - t0, 0.06)  # beat the 60ms hedge

    def test_invalid_proto_does_not_win(self):
        proto = FakeTransport(lambda req, n: c.TransportResult(
            refs={MAIN: SHA_A}, envelope=dict(ENV)), delay_s=0.005)  # partial: PR1 missing
        gql = valid_fake(delay_s=0.01)
        r = reader(proto, gql).resolve_wave(REFS)
        self.assertTrue(r.ok)
        self.assertEqual(r.winner, "graphql")

    def test_shadow_dual_awaits_both_and_reports_parity(self):
        proto, gql = valid_fake(delay_s=0.01), valid_fake(delay_s=0.15)
        t0 = time.monotonic()
        r = reader(proto, gql, shadow=True).resolve_wave(REFS)
        self.assertGreaterEqual(time.monotonic() - t0, 0.14)
        self.assertTrue(r.ok)
        self.assertEqual(r.record["mode"], "shadow-dual")
        self.assertEqual(r.record["parity"]["compared"], 2)
        self.assertEqual(r.record["parity"]["agreed"], 2)
        # hedge is 0 in shadow-dual: both start together
        self.assertLess(abs(gql.starts[0] - proto.starts[0]), 0.04)

    def test_no_cross_request_cache(self):
        shas = [SHA_A, SHA_B]
        proto = FakeTransport(lambda req, n: ok_result(req["refs"], shas[n]),
                              delay_s=0.005)
        rd = reader(proto, valid_fake())
        self.assertEqual(rd.resolve_wave(REFS).refs[MAIN], SHA_A)
        self.assertEqual(rd.resolve_wave(REFS).refs[MAIN], SHA_B)
        self.assertEqual(len(proto.calls), 2)

    def test_batch_split_at_64(self):
        refs = [MAIN] + [f"refs/pull/{i}/head" for i in range(1, 70)]
        proto = valid_fake(delay_s=0.005)
        r = reader(proto, valid_fake()).resolve_wave(refs)
        self.assertTrue(r.ok)
        self.assertEqual(len(r.refs), 70)
        self.assertEqual([len(call["refs"]) for call in proto.calls], [64, 6])

    def test_min_post_gap_wave_mode(self):
        proto = valid_fake(delay_s=0.005)
        rd = reader(proto, valid_fake(),
                    params=scaled_params(min_post_gap_ms=200.0,
                                         t_hedge_ms=500.0))
        rd.resolve_wave(REFS)
        r2 = rd.resolve_wave(REFS)
        self.assertGreaterEqual(proto.starts[1] - proto.starts[0], 0.19)
        self.assertGreaterEqual(r2.record["proto"]["gap_ms"], 190)


class TestFailureMatrix(unittest.TestCase):
    def test_daemon_down_falls_back_and_opens_local(self):
        def down(req, n):
            raise c.TransportError("local_socket", "connection refused")
        rd = reader(FakeTransport(down), valid_fake(delay_s=0.01))
        r = rd.resolve_wave(REFS)
        self.assertTrue(r.ok)
        self.assertEqual(r.winner, "graphql")
        self.assertEqual(rd.proto_breaker.state, c.PROTO_OPEN_LOCAL)
        self.assertEqual(r.record["proto_state_after"], c.PROTO_OPEN_LOCAL)
        # next wave: proto skipped, GraphQL at hedge 0
        r2 = rd.resolve_wave(REFS)
        self.assertTrue(r2.ok)
        self.assertEqual(r2.record["proto"]["outcome"], "skipped_breaker_open")

    def test_daemon_down_and_graphql_down_is_err_daemon_down(self):
        def down(req, n):
            raise c.TransportError("local_socket", "refused")
        def gdown(req, n):
            raise c.TransportError("http", "500", http_status=500)
        r = reader(FakeTransport(down), FakeTransport(gdown)).resolve_wave(REFS)
        self.assertFalse(r.ok)
        self.assertIsNone(r.refs)
        self.assertEqual(r.error_code, c.ERR_DAEMON_DOWN)

    def test_tarpit_proto_hedged_graphql_wins(self):
        # 4s tarpit scaled: proto ignores cancellation for 0.8s.
        proto = valid_fake(delay_s=0.8)
        gql = valid_fake(sha=SHA_B, delay_s=0.01)
        t0 = time.monotonic()
        r = reader(proto, gql).resolve_wave(REFS)
        self.assertTrue(r.ok)
        self.assertEqual(r.winner, "graphql")
        self.assertLess(time.monotonic() - t0, 0.4)

    def test_proto_throttled_opens_upstream_graphql_carries(self):
        def throttled(req, n):
            raise c.TransportError("throttle", "429", http_status=429)
        rd = reader(FakeTransport(throttled), valid_fake(delay_s=0.01))
        r = rd.resolve_wave(REFS)
        self.assertTrue(r.ok)
        self.assertEqual(rd.proto_breaker.state, c.PROTO_OPEN_UPSTREAM)

    def test_graphql_429_retry_after_pauses_then_proto_only(self):
        def g429(req, n):
            raise c.TransportError("throttle", "429", http_status=429,
                                   retry_after_s=120)
        proto = valid_fake(delay_s=0.15)
        gql = FakeTransport(g429)
        rd = reader(proto, gql)
        r = rd.resolve_wave(REFS)  # hedge fires, 429s, proto still wins
        self.assertTrue(r.ok)
        self.assertEqual(r.winner, "proto")
        self.assertEqual(rd.gql_gate.state, c.GQL_PAUSED)
        self.assertGreater(rd.gql_gate.paused_until_mono - time.monotonic(), 100)
        proto.delay_s = 0.01
        r2 = rd.resolve_wave(REFS)  # proto-only serialized while paused
        self.assertTrue(r2.ok)
        self.assertEqual(r2.winner, "proto")
        self.assertEqual(len(gql.calls), 1)
        self.assertEqual(r2.record["graphql"]["outcome"], "skipped_gate_paused")

    def test_both_throttled(self):
        def throttled(req, n):
            raise c.TransportError("throttle", "429", http_status=429)
        r = reader(FakeTransport(throttled),
                   FakeTransport(throttled)).resolve_wave(REFS)
        self.assertFalse(r.ok)
        self.assertIsNone(r.refs)
        self.assertEqual(r.error_code, c.ERR_BOTH_THROTTLED)

    def test_both_slow_wave_timeout_fail_closed(self):
        proto = valid_fake(delay_s=0.8)
        gql = valid_fake(delay_s=0.8)
        params = scaled_params(proto_hard_ms=200, gql_wave_ms=300,
                               gql_req_ms=300, wave_hard_ms=500)
        t0 = time.monotonic()
        r = reader(proto, gql, params=params).resolve_wave(REFS)
        self.assertFalse(r.ok)
        self.assertIsNone(r.refs)
        self.assertEqual(r.error_code, c.ERR_WAVE_TIMEOUT)
        self.assertLess(time.monotonic() - t0, 0.7)

    def test_partial_retry_once_when_budget_allows(self):
        proto = FakeTransport(lambda req, n: c.TransportResult(
            refs={MAIN: SHA_A}, envelope=dict(ENV)), delay_s=0.005)

        def gql_handler(req, n):
            if n == 0:
                return c.TransportResult(refs={MAIN: SHA_A}, queries=1)
            return ok_result(req["refs"], SHA_B, queries=1)
        gql = FakeTransport(gql_handler, delay_s=0.005)
        r = reader(proto, gql).resolve_wave(REFS)
        self.assertTrue(r.ok)
        self.assertEqual(r.winner, "graphql")
        self.assertEqual(r.refs[MAIN], SHA_B)
        self.assertEqual(r.record["graphql"]["retries"], 1)
        self.assertEqual(r.record["graphql"]["queries"], 2)

    def test_partial_no_retry_without_budget(self):
        proto = FakeTransport(lambda req, n: c.TransportResult(
            refs={MAIN: SHA_A}, envelope=dict(ENV)), delay_s=0.005)
        gql = FakeTransport(lambda req, n: c.TransportResult(
            refs={MAIN: SHA_A}), delay_s=0.005)
        params = scaled_params(partial_retry_min_left_ms=999999)
        r = reader(proto, gql, params=params).resolve_wave(REFS)
        self.assertFalse(r.ok)
        self.assertEqual(r.error_code, c.ERR_PARTIAL_RESPONSE)
        self.assertEqual(len(gql.calls), 1)

    def test_stale_violation_fails_closed_and_trips_breaker(self):
        proto = FakeTransport(lambda req, n: ok_result(
            req["refs"], envelope={"flight_id": "old", "req_seq": 1,
                                   "dispatch_seq": 0}), delay_s=0.005)
        rd = reader(proto, valid_fake(delay_s=0.01), shadow=True)
        r = rd.resolve_wave(REFS)
        self.assertFalse(r.ok)
        self.assertIsNone(r.refs)
        self.assertEqual(r.error_code, c.ERR_STALE_VIOLATION)
        self.assertEqual(rd.proto_breaker.state, c.PROTO_OPEN_UPSTREAM)
        self.assertEqual(r.record["proto"]["freshness"], "stale_violation")


class TestDisagreement(unittest.TestCase):
    def run_shadow(self, proto_sha, gql_sha, tiebreak):
        proto = valid_fake(sha=proto_sha, delay_s=0.005)
        gql = valid_fake(sha=gql_sha, delay_s=0.01)
        rd = reader(proto, gql, shadow=True, tiebreak=tiebreak)
        return rd, rd.resolve_wave(REFS)

    def test_benign_advance_proto_saw_newer(self):
        rd, r = self.run_shadow(SHA_B, SHA_A, valid_fake(sha=SHA_B, delay_s=0.005))
        self.assertTrue(r.ok)
        self.assertEqual(r.winner, "proto")
        self.assertEqual(r.refs[MAIN], SHA_B)
        self.assertEqual(r.record["parity"]["tiebreak"], c.BENIGN_ADVANCE)
        self.assertEqual(r.record["parity"]["mismatches"], 2)
        self.assertEqual(rd.proto_breaker.state, c.PROTO_CLOSED)

    def test_synthetic_sha_mismatch_proto_wrong_trips_breaker(self):
        rd, r = self.run_shadow(SHA_B, SHA_A, valid_fake(sha=SHA_A, delay_s=0.005))
        self.assertTrue(r.ok)  # GraphQL answer still resolves the wave
        self.assertEqual(r.winner, "graphql")
        self.assertEqual(r.refs[MAIN], SHA_A)
        self.assertEqual(r.record["parity"]["tiebreak"], c.PROTO_WRONG_OR_STALE)
        self.assertEqual(rd.proto_breaker.state, c.PROTO_OPEN_UPSTREAM)

    def test_third_value_is_benign_advance(self):
        rd, r = self.run_shadow(SHA_B, SHA_A, valid_fake(sha=SHA_C, delay_s=0.005))
        self.assertTrue(r.ok)
        self.assertEqual(r.refs[MAIN], SHA_C)
        self.assertEqual(r.record["parity"]["tiebreak"], c.BENIGN_ADVANCE)

    def test_merged_pr_absence_divergence_is_not_proto_wrong(self):
        # Proto returns the Git pull ref; GraphQL omits it because the PR
        # merged. Eligibility filtering, not proto wrongness.
        proto = FakeTransport(lambda req, n: c.TransportResult(
            refs={MAIN: SHA_A, PR1: SHA_B}, envelope=dict(ENV)), delay_s=0.005)
        absent = lambda req, n: c.TransportResult(  # noqa: E731
            refs={MAIN: SHA_A, PR1: None},
            absence_reasons={PR1: "pr_merged"})
        gql = FakeTransport(absent, delay_s=0.01)
        rd = reader(proto, gql, shadow=True,
                    tiebreak=FakeTransport(absent, delay_s=0.005))
        r = rd.resolve_wave(REFS)
        self.assertTrue(r.ok)
        self.assertIsNone(r.refs[PR1])
        self.assertEqual(r.record["parity"]["tiebreak"], c.BENIGN_ADVANCE)
        self.assertEqual(rd.proto_breaker.state, c.PROTO_CLOSED)

    def test_fork_head_absence_divergence_is_not_proto_wrong(self):
        # ls-refs does not advertise some fork refs/pull/N/head refs;
        # GraphQL headRefOid does. Absence != wrong, no breaker trip.
        proto = FakeTransport(lambda req, n: c.TransportResult(
            refs={MAIN: SHA_A, PR1: None}, envelope=dict(ENV)), delay_s=0.005)
        gql = valid_fake(delay_s=0.01)
        rd = reader(proto, gql, shadow=True, tiebreak=valid_fake(delay_s=0.005))
        r = rd.resolve_wave(REFS)
        self.assertTrue(r.ok)
        self.assertEqual(r.refs[PR1], SHA_A)
        self.assertEqual(r.record["parity"]["tiebreak"], c.BENIGN_ADVANCE)
        self.assertEqual(rd.proto_breaker.state, c.PROTO_CLOSED)

    def test_tiebreak_failed_fails_closed(self):
        def boom(req, n):
            raise c.TransportError("timeout", "tiebreak timeout")
        rd, r = self.run_shadow(SHA_B, SHA_A, FakeTransport(boom))
        self.assertFalse(r.ok)
        self.assertIsNone(r.refs)
        self.assertEqual(r.error_code, c.ERR_TIEBREAK_FAILED)
        self.assertEqual(r.record["parity"]["tiebreak"], c.TIEBREAK_FAILED)


class TestHalfOpenProbeIntegration(unittest.TestCase):
    def test_probe_waves_close_breaker_after_two_clean(self):
        state = {"throttle": True}

        def proto_handler(req, n):
            if state["throttle"]:
                raise c.TransportError("throttle", "429", http_status=429)
            return ok_result(req["refs"], total_ms=10.0)
        proto = FakeTransport(proto_handler, delay_s=0.01)
        gql = valid_fake(delay_s=0.01, remaining=5000)
        params = scaled_params(throttle_cooldown_s=0.2)
        rd = reader(proto, gql, params=params)
        r1 = rd.resolve_wave(REFS)
        self.assertTrue(r1.ok)
        self.assertEqual(rd.proto_breaker.state, c.PROTO_OPEN_UPSTREAM)
        state["throttle"] = False
        time.sleep(0.25)  # cooldown expires -> HALF_OPEN probe
        gql_before = len(gql.calls)
        r2 = rd.resolve_wave(REFS)
        self.assertTrue(r2.ok)
        self.assertEqual(r2.record["proto_state_before"], c.PROTO_OPEN_UPSTREAM)
        # probe: GraphQL hedged at 0, parity checked, one clean probe banked
        self.assertEqual(len(gql.calls), gql_before + 1)
        self.assertEqual(r2.record["parity"]["agreed"], 2)
        self.assertEqual(rd.proto_breaker.state, c.PROTO_HALF_OPEN)
        r3 = rd.resolve_wave(REFS)
        self.assertTrue(r3.ok)
        self.assertEqual(rd.proto_breaker.state, c.PROTO_CLOSED)


class TestLanesAndCoalescing(unittest.TestCase):
    def test_critical_never_daemon(self):
        proto = valid_fake(delay_s=0.005)
        gql = valid_fake(sha=SHA_B, delay_s=0.01)
        rd = reader(proto, gql)
        r = rd.resolve_wave(REFS, lane=c.LANE_CRITICAL)
        self.assertTrue(r.ok)
        self.assertEqual(r.winner, "critical")
        self.assertEqual(len(proto.calls), 0)
        self.assertEqual(r.record["proto"]["outcome"], "skipped_critical_lane")

    def test_background_shed_unless_healthy_and_remaining_high(self):
        proto, gql = valid_fake(delay_s=0.005), valid_fake(delay_s=0.005)
        rd = reader(proto, gql)
        r = rd.resolve_wave(REFS, lane=c.LANE_BACKGROUND)
        self.assertFalse(r.ok)
        self.assertEqual(r.error_code, c.ERR_SHED_BACKGROUND)
        self.assertEqual(len(proto.calls), 0)
        rd.gql_gate.remaining = 801
        r2 = rd.resolve_wave(REFS, lane=c.LANE_BACKGROUND)
        self.assertTrue(r2.ok)
        rd.gql_gate.remaining = 800
        r3 = rd.resolve_wave(REFS, lane=c.LANE_BACKGROUND)
        self.assertEqual(r3.error_code, c.ERR_SHED_BACKGROUND)

    def test_coalescing_one_flight_union_refs(self):
        proto = valid_fake(delay_s=0.05)
        logs = []
        rd = reader(proto, valid_fake(), logs=logs)
        f1 = rd.submit([MAIN])
        f2 = rd.submit([PR1])
        self.assertEqual(f1.result(timeout=5), {MAIN: SHA_A})
        self.assertEqual(f2.result(timeout=5), {PR1: SHA_A})
        self.assertEqual(len(proto.calls), 1)
        self.assertEqual(set(proto.calls[0]["refs"]), {MAIN, PR1})
        self.assertEqual(len(logs), 1)
        self.assertGreaterEqual(logs[0]["proto"]["dispatch_seq"],
                                logs[0]["proto"]["req_seq"])

    def test_never_attach_to_in_flight_flight(self):
        proto = valid_fake(delay_s=0.2)
        logs = []
        rd = reader(proto, valid_fake(), logs=logs,
                    params=scaled_params(t_hedge_ms=5000))
        f1 = rd.submit([MAIN])
        self.assertTrue(proto.started.wait(timeout=5))  # flight IN_FLIGHT
        f2 = rd.submit([PR1])  # must start a new flight, not attach
        self.assertEqual(f1.result(timeout=5), {MAIN: SHA_A})
        self.assertEqual(f2.result(timeout=5), {PR1: SHA_A})
        self.assertEqual(len(proto.calls), 2)
        self.assertEqual(proto.calls[0]["refs"], [MAIN])
        self.assertEqual(proto.calls[1]["refs"], [PR1])
        self.assertGreater(proto.calls[1]["dispatch_seq"],
                           proto.calls[0]["dispatch_seq"])
        self.assertGreaterEqual(proto.calls[1]["dispatch_seq"],
                                proto.calls[1]["req_seq"])


class TestLoggingAndTransports(unittest.TestCase):
    def test_jsonl_record_schema(self):
        logs = []
        proto = FakeTransport(lambda req, n: ok_result(
            req["refs"], connect_ms=1.0, ttfb_ms=5.0, nbytes=100,
            upstream_posts=1, gh_request_id="REQ1"), delay_s=0.005)
        gql = valid_fake(delay_s=0.005, remaining=4999, cost=1, queries=1)
        rd = reader(proto, gql, shadow=True, logs=logs)
        rd.resolve_wave(REFS)
        rec = logs[0]
        for key in ("ts", "wave_id", "mode", "lane", "ref_count",
                    "proto_state_before", "proto_state_after",
                    "graphql_state_before", "graphql_state_after", "winner",
                    "combined_ok", "wave_ms", "proto", "graphql", "parity"):
            self.assertIn(key, rec)
        for key in ("attempted", "outcome", "http", "connect_ms", "ttfb_ms",
                    "total_ms", "upstream_posts", "gap_ms", "flight_id",
                    "req_seq", "dispatch_seq", "freshness", "bytes",
                    "gh_request_id"):
            self.assertIn(key, rec["proto"])
        for key in ("attempted", "outcome", "http", "queries", "retries",
                    "total_ms", "cost", "remaining", "rolling_cpu_ms", "bytes"):
            self.assertIn(key, rec["graphql"])
        for key in ("compared", "agreed", "mismatches", "tiebreak", "details"):
            self.assertIn(key, rec["parity"])
        self.assertEqual(rec["proto"]["upstream_posts"], 1)
        self.assertEqual(rec["graphql"]["remaining"], 4999)

    def test_jsonl_file_written(self):
        with tempfile.TemporaryDirectory() as td:
            path = str(Path(td) / "shadow.jsonl")
            rd = c.CombinedRefReader(
                valid_fake(delay_s=0.005), valid_fake(delay_s=0.005),
                params=scaled_params(), rng=FixedRng(), shadow_dual=True,
                log_path=path, origin=ORIGIN, repository=REPO)
            rd.resolve_wave(REFS)
            lines = Path(path).read_text().splitlines()
            self.assertEqual(len(lines), 1)
            self.assertTrue(json.loads(lines[0])["combined_ok"])

    def test_graphql_transport_parse_and_rate_limit(self):
        payload = {"data": {
            "rateLimit": {"cost": 2, "remaining": 4990,
                          "resetAt": "2026-12-17T06:00:00Z"},
            "repository": {
                "nameWithOwner": REPO,
                "main": {"name": "main",
                         "target": {"__typename": "Commit", "oid": SHA_A}},
                "p1": {"number": 1, "state": "OPEN", "isDraft": False,
                       "baseRefName": "main", "headRefOid": SHA_B,
                       "headRefName": "feat",
                       "headRef": {"name": "feat", "target": {
                           "__typename": "Commit", "oid": SHA_B}}},
            }}}
        transport = c.GraphQLTransport(
            runner=lambda body: (200, {"x-github-request-id": "R1"},
                                 json.dumps(payload)))
        result = transport({"refs": REFS, "repository": REPO})
        self.assertEqual(result.refs, {MAIN: SHA_A, PR1: SHA_B})
        self.assertEqual((result.cost, result.remaining), (2, 4990))
        self.assertIsNotNone(result.reset_at)
        self.assertTrue(result.framing_ok)

    def test_graphql_transport_closed_pr_is_explicit_absence(self):
        payload = {"data": {"rateLimit": {"cost": 1, "remaining": 4999},
                            "repository": {
                                "nameWithOwner": REPO,
                                "main": {"name": "main", "target": {
                                    "__typename": "Commit", "oid": SHA_A}},
                                "p1": {"number": 1, "state": "CLOSED",
                                       "isDraft": False, "baseRefName": "main",
                                       "headRefOid": SHA_B, "headRefName": "x",
                                       "headRef": None}}}}
        transport = c.GraphQLTransport(
            runner=lambda body: (200, {}, json.dumps(payload)))
        result = transport({"refs": REFS, "repository": REPO})
        self.assertEqual(result.refs, {MAIN: SHA_A, PR1: None})

    def test_graphql_transport_429_retry_after(self):
        transport = c.GraphQLTransport(
            runner=lambda body: (429, {"retry-after": "90"}, "rate limited"))
        with self.assertRaises(c.TransportError) as ctx:
            transport({"refs": REFS, "repository": REPO})
        self.assertEqual(ctx.exception.kind, "throttle")
        self.assertEqual(ctx.exception.retry_after_s, 90.0)

    def test_proto_daemon_transport_against_stub(self):
        from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
        posts = {"n": 10}

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_GET(self):
                body = json.dumps({"upstream_posts": posts["n"]}).encode()
                self.send_response(200)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def do_POST(self):
                length = int(self.headers.get("Content-Length", "0"))
                req = json.loads(self.rfile.read(length))
                posts["n"] += 1
                body = json.dumps({"refs": {MAIN: SHA_A}}).encode()
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

        server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            transport = c.ProtoDaemonTransport(
                f"http://127.0.0.1:{server.server_address[1]}")
            result = transport({"refs": REFS, "origin": ORIGIN,
                                "repository": REPO, "timeout_ms": 3000})
            # PR1 omitted by daemon = explicit absence
            self.assertEqual(result.refs, {MAIN: SHA_A, PR1: None})
            self.assertEqual(result.upstream_posts, 1)
        finally:
            server.shutdown()

    def test_proto_daemon_transport_down_is_local_socket(self):
        transport = c.ProtoDaemonTransport("http://127.0.0.1:1", metrics=False)
        with self.assertRaises(c.TransportError) as ctx:
            transport({"refs": REFS, "origin": ORIGIN, "repository": REPO,
                       "timeout_ms": 1000})
        self.assertEqual(ctx.exception.kind, "local_socket")




class TestForkHeadAbsenceProduction(unittest.TestCase):
    """Proto ABSENT on refs/pull/N/head must not win/cancel GraphQL."""

    def _proto_absent(self, delay=0.005):
        return FakeTransport(lambda req, n: c.TransportResult(
            refs={MAIN: SHA_A, PR1: None}, envelope=dict(ENV)), delay_s=delay)

    def test_hedged_mode_returns_graphql_sha_when_proto_omits_fork_head(self):
        proto = self._proto_absent()
        gql = FakeTransport(lambda req, n: c.TransportResult(
            refs={MAIN: SHA_A, PR1: SHA_B}, queries=1), delay_s=0.01)
        t0 = time.monotonic()
        r = reader(proto, gql).resolve_wave(REFS)  # production, hedge=60ms scaled
        self.assertTrue(r.ok, r.record)
        self.assertEqual(r.refs[PR1], SHA_B)  # GraphQL SHA, not false ABSENT
        self.assertEqual(len(gql.calls), 1)  # hedge fired, not cancelled
        # fired on absence, not after full hedge delay
        self.assertLess(gql.starts[0] - t0, 0.055)
        self.assertEqual(r.record["parity"]["tiebreak"], c.BENIGN_ADVANCE)
        # breaker not tripped by advertisement divergence
        rd_state = r.record["proto_state_after"]
        self.assertEqual(rd_state, c.PROTO_CLOSED)

    def test_graphql_confirms_absence_then_absence_stands(self):
        proto = self._proto_absent()
        gql = FakeTransport(lambda req, n: c.TransportResult(
            refs={MAIN: SHA_A, PR1: None}, queries=1), delay_s=0.01)
        r = reader(proto, gql).resolve_wave(REFS)
        self.assertTrue(r.ok, r.record)
        self.assertIsNone(r.refs[PR1])
        self.assertEqual(len(gql.calls), 1)

    def test_unconfirmed_absence_fails_closed_not_false_absent(self):
        proto = self._proto_absent()
        def boom(req, n):
            raise c.TransportError("http", "502", http_status=502)
        gql = FakeTransport(boom, delay_s=0.005)
        r = reader(proto, gql).resolve_wave(REFS)
        self.assertFalse(r.ok)
        self.assertIsNone(r.refs)

    def test_gql_budget_scales_for_large_batches(self):
        p = c.Params()
        self.assertEqual(c.gql_req_budget_ms(p, 2), 4000)
        self.assertEqual(c.gql_req_budget_ms(p, 15), 4000)
        self.assertEqual(c.gql_req_budget_ms(p, 16), 8000)
        self.assertEqual(c.gql_req_budget_ms(p, 32), 8000)
        self.assertEqual(c.gql_req_budget_ms(p, 64), 8000)
        # transport actually receives scaled timeout at 32 refs
        refs = [MAIN] + [f"refs/pull/{i}/head" for i in range(1, 32)]
        gql = valid_fake(delay_s=0.005)
        rd = reader(FakeTransport(lambda req, n: (_ for _ in ()).throw(
            c.TransportError("local_socket", "down"))), gql,
            params=scaled_params(gql_req_large_ms=8000.0,
                                 wave_hard_ms=20000.0, gql_wave_ms=8000.0))
        r = rd.resolve_wave(refs)
        self.assertTrue(r.ok, r.record)
        self.assertEqual(gql.calls[0]["timeout_ms"], 8000.0)

    def test_degraded_hedge_after_proto_failure_until_fast_win(self):
        # Wave1: proto tarpits, pays hedge delay. Wave2: hedge at 0, so
        # combined ~= GraphQL-alone. Fast proto win restores normal hedge.
        proto = valid_fake(delay_s=0.25)
        gql = valid_fake(sha=SHA_B, delay_s=0.01)
        rd = reader(proto, gql)
        r1 = rd.resolve_wave(REFS)
        self.assertTrue(r1.ok)
        self.assertTrue(rd.proto_breaker.hedge_degraded)
        t0 = time.monotonic()
        r2 = rd.resolve_wave(REFS)
        self.assertTrue(r2.ok)
        self.assertLess(time.monotonic() - t0, 0.05)  # no 60ms hedge delay
        time.sleep(0.3)  # drain single-inflight proto slot
        proto.delay_s = 0.005
        r3 = rd.resolve_wave(REFS)
        self.assertTrue(r3.ok)
        self.assertFalse(rd.proto_breaker.hedge_degraded)

    def test_probe_grace_does_not_wait_out_proto_hard(self):
        state = {"mode": "throttle"}
        def proto_handler(req, n):
            if state["mode"] == "throttle":
                raise c.TransportError("throttle", "429", http_status=429)
            return ok_result(req["refs"])
        proto = FakeTransport(proto_handler, delay_s=0.01)
        gql = valid_fake(delay_s=0.01, remaining=5000)
        params = scaled_params(throttle_cooldown_s=0.2,
                               probe_clean_max_ms=100.0,
                               proto_hard_ms=600.0)
        rd = reader(proto, gql, params=params)
        self.assertTrue(rd.resolve_wave(REFS).ok)
        self.assertEqual(rd.proto_breaker.state, c.PROTO_OPEN_UPSTREAM)
        state["mode"] = "tarpit"
        proto.delay_s = 0.8  # probe proto cannot be clean (>100ms)
        time.sleep(0.25)
        t0 = time.monotonic()
        r = rd.resolve_wave(REFS)
        elapsed = time.monotonic() - t0
        self.assertTrue(r.ok)
        self.assertEqual(r.winner, "graphql")
        self.assertLess(elapsed, 0.35)  # grace ~100ms, not 600ms hard
        self.assertEqual(rd.proto_breaker.state, c.PROTO_OPEN_UPSTREAM)

    def test_rolling_cost_tracked_from_rate_limit(self):
        gate = c.GraphQLGate(scaled_params(), c.FakeClock(), FixedRng())
        gate.record_response(remaining=4999, cpu_ms=100.0, cost=1)
        gate.record_response(remaining=4996, cpu_ms=200.0, cost=3)
        self.assertEqual(gate.rolling_cost(), 4)
        self.assertEqual(gate.rolling_cpu_ms(), 300.0)


if __name__ == "__main__":
    unittest.main()
