#!/usr/bin/env python3
"""Socket-free feeder tests. HTTP, credentials and clocks are synthetic; SIGTERM is real.

Run: python3 -I tests/test_accept_lane_feeder.py
"""
import contextlib
import email.message
import importlib.util
import io
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
CLAIM = "c20261223120000hzl01234567"
TOKEN = "synthetic-site-credential-for-offline-tests-only"
SECRET = "synthetic-gateway-credential-for-offline-tests-only"


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


lane = load("lane", ROOT / "tools/accept_lane.py")
F = load("feeder", ROOT / "tools/accept_lane_feeder.py")


def env_for(directory, **extra):
    return {"ACCEPT_LANE_ENABLED": "1", "ACCEPT_LANE_SITE": "https://site.invalid",
            "ACCEPT_LANE_SITE_KEY_FILE": str(Path(directory) / "site.key"),
            "LEANFAST_URL": "https://gateway.invalid", "LEANFAST_SECRET_FILE": str(Path(directory) / "gateway.key"),
            "ACCEPT_LANE_STATE_DIR": str(directory), **extra}


def configure(directory, loop=False, **extra):
    original_open = open

    def credential_open(path, *args, **kwargs):
        if str(path) == str(Path(directory) / "site.key"):
            return io.StringIO(TOKEN)
        return original_open(path, *args, **kwargs)

    with mock.patch.dict(os.environ, env_for(directory, **extra), clear=True), \
         mock.patch("builtins.open", side_effect=credential_open), \
         mock.patch.object(lane.LF, "_secret_file", return_value=SECRET), \
         mock.patch.object(lane, "pinned_receipt_keys", return_value={"fixture": b""}):
        return lane.config(loop=loop)


def stats():
    return {"credited": 0, "given_back": 0, "rejected": 0, "site_429": 0}


def events_body(events=None, next_after=0, batch_done=False):
    return {"events": events or [], "next_after": next_after, "batch_done": batch_done}


def job_event():
    return {"event_id": 7, "type": "job.done", "batch_id": "fixture",
            "data": {"id": "s1", "job_id": "j1", "path": "proofs/fixture1.lean", "state": "done",
                     "result": {"verdict": "accepted"}}}


class Response:
    def __init__(self, body, status=200, headers=None):
        self.status, self.body, self.headers = status, body, headers or {}

    def __enter__(self):
        return self

    def __exit__(self, *args):
        pass

    def read(self):
        return json.dumps(self.body).encode()


class FeederTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name)
        self.output = io.StringIO()
        self.capture = contextlib.redirect_stdout(self.output)
        self.capture.__enter__()
        self.addCleanup(self.capture.__exit__, None, None, None)
        lane.STOP.clear()
        lane.STOP_AT.update(t=None, budget=90)
        lane.EXIT["code"] = 0
        lane.RESERVED_ROOM.clear()
        lane.HELD_CLAIMS.clear()
        lane.ADMITTING.clear()
        lane.FEEDER = None
        lane.REDACTIONS = ()
        self.addCleanup(setattr, lane, "FEEDER", None)
        for sig in (signal.SIGTERM, signal.SIGINT):
            self.addCleanup(signal.signal, sig, signal.getsignal(sig))

    def cfg(self, loop=True, **values):
        cfg = configure(self.directory, loop=loop, **values)
        self.assertIsNotNone(cfg)
        return cfg

    def feeder(self, cfg=None):
        feeder = F.Feeder(cfg or self.cfg(), lane.STOP, lane.stop_left, lane.log)
        self.addCleanup(feeder.close)
        lane.FEEDER_LIB = F
        return feeder

    def test_actions_defaults_unchanged(self):
        for loop in (False, True):
            cfg = self.cfg(loop=loop)
            self.assertEqual((cfg.inflight, cfg.idle_only, cfg.order_last), (1, True, True))

    def files(self, count=1):
        return [{"seq": n, "path": f"proofs/fixture{n}.lean", "content": "fixture",
                 "gitBlob": lane.git_blob(b"fixture")} for n in range(1, count + 1)]

    def test_backoff_default_max_cannot_clamp_explicit_base(self):
        self.assertIsNone(configure(self.directory, loop=True, OMA_ACCEPT_LANE_BACKOFF_BASE="120"))
        cfg = self.cfg(OMA_ACCEPT_LANE_BACKOFF_BASE="120", OMA_ACCEPT_LANE_BACKOFF_MAX="120")
        self.assertEqual((cfg.backoff_base, cfg.backoff_max), (120, 120))

    def test_held_limit_defaults_and_bounds(self):
        for loop in (False, True):
            self.assertEqual(self.cfg(loop=loop, OMA_ACCEPT_LANE_KEYS="1").max_held, 800)
            for limit in (1, 5000):
                self.assertEqual(self.cfg(loop=loop, OMA_ACCEPT_LANE_KEYS="1",
                                          OMA_ACCEPT_LANE_MAX_HELD=str(limit)).max_held, limit)

    def test_key_defaults_do_not_claim_with_checker_queue(self):
        for loop in (False, True):
            cfg = self.cfg(loop=loop, OMA_ACCEPT_LANE_KEYS="1")
            site = mock.Mock()
            with mock.patch.object(lane, "gateway_call", return_value={"status": 200, "body": {
                    "room": 200, "queued_all": 1, "free_slots": 4}}):
                self.assertEqual(lane.run_claim(cfg, site, 1, stats()), "idle")
            site.post.assert_not_called()

    def test_restart_crash_streak_is_durable_growing_and_capped(self):
        now = [1000.0]
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            self.assertEqual(f.restart_left(), 0)
            for count, delay in enumerate((60, 120, 240, 480, 960, 1920, 3600, 3600), 1):
                f.finish(clean=False)
                f.close()  # No clean marker, just like a hard kill or exit 3.
                now[0] += 60  # systemd RestartSec does not reset the streak.
                f = self.feeder()
                self.assertEqual(f.data["restart"]["failures"], count)
                self.assertEqual(f.restart_left(), delay)
                self.assertTrue(json.loads(Path(f.cfg.feeder_state).read_text())["restart"]["active"])
            f.finish(clean=True)
            f.close()
            f = self.feeder()
            self.assertEqual(f.data["restart"]["failures"], 0)
            self.assertEqual(f.restart_left(), 0)

    def test_pending_claim_prevents_clean_restart_marker(self):
        f = self.feeder()
        f.remember(CLAIM, "live", [1])
        f.finish(clean=True)
        f.close()
        f = self.feeder()
        self.assertEqual(f.data["restart"]["failures"], 1)
        self.assertIn(CLAIM, f.pending())

    def test_restart_state_validation(self):
        cfg = self.cfg()
        for restart in ({}, {"active": 1, "failures": 0, "until": 0},
                        {"active": True, "failures": -1, "until": 0},
                        {"active": True, "failures": 0, "until": "bad"}):
            Path(cfg.feeder_state).write_text(json.dumps({"cooldowns": {}, "pending": {}, "restart": restart}))
            with self.assertRaises(ValueError):
                self.feeder(cfg)

    def test_startup_releases_before_restart_delay_and_new_work(self):
        cfg = self.cfg()
        f = self.feeder(cfg)
        f.remember(CLAIM, "live", [1])
        f.close()
        order = []
        site = mock.Mock()

        def post(body, **kw):
            order.append(body["action"])
            if body["action"] == "renew":
                return 200, {"held": [1]}
            self.assertEqual(body["action"], "report")
            self.assertEqual(body["results"][0]["outcome"], "defer")
            return 200, {"results": [{"seq": 1, "ok": True}]}

        def wait(feeder, seconds, **kw):
            self.assertFalse(feeder.pending())
            self.assertGreater(seconds, 59)
            order.append("delay")
            lane.STOP.set()
            return False

        site.post.side_effect = post
        with mock.patch.dict(os.environ, {"ACCEPT_LANE_ENABLED": "1"}), \
             mock.patch.object(lane, "config", return_value=cfg), \
             mock.patch.object(lane, "Site", return_value=site), \
             mock.patch.object(F.Feeder, "wait", wait), \
             mock.patch.object(lane, "run_claim") as run:
            self.assertEqual(lane.main(["--loop"]), 0)
        self.assertEqual(order, ["renew", "report", "delay"])
        run.assert_not_called()

    def test_worker_crash_and_auth_exit_release_before_exit(self):
        for error, code in ((RuntimeError("synthetic"), 3), (lane.SiteRefused("refused", status=401), 2)):
            with self.subTest(code=code):
                lane.STOP.clear()
                lane.STOP_AT["t"] = None
                lane.EXIT["code"] = 0
                cfg = self.cfg()
                # Each case starts a separate clean service lifetime.
                Path(cfg.feeder_state).unlink(missing_ok=True)
                site = mock.Mock()
                site.post.return_value = (200, {"results": [{"seq": 1, "ok": True}]})

                def crash(*args):
                    lane.FEEDER.remember(CLAIM, "live", [1])
                    raise error

                with mock.patch.dict(os.environ, {"ACCEPT_LANE_ENABLED": "1"}), \
                     mock.patch.object(lane, "config", return_value=cfg), \
                     mock.patch.object(lane, "Site", return_value=site), \
                     mock.patch.object(lane, "run_claim", side_effect=crash):
                    self.assertEqual(lane.main(["--loop"]), code)
                site.post.assert_called_once()
                self.assertEqual(site.post.call_args.args[0]["action"], "report")
                saved = json.loads(Path(cfg.feeder_state).read_text())
                self.assertFalse(saved["pending"])
                self.assertTrue(saved["restart"]["active"])

    def test_main_exception_releases_pending_claim_before_exit(self):
        cfg = self.cfg()
        site = mock.Mock()
        site.post.return_value = (200, {"results": [{"seq": 1, "ok": True}]})

        def fail_start(*args):
            lane.FEEDER.remember(CLAIM, "live", [1])
            raise RuntimeError("synthetic thread startup failure")

        with mock.patch.dict(os.environ, {"ACCEPT_LANE_ENABLED": "1"}), \
             mock.patch.object(lane, "config", return_value=cfg), \
             mock.patch.object(lane, "Site", return_value=site), \
             mock.patch.object(threading.Thread, "start", side_effect=fail_start):
            self.assertEqual(lane.main(["--loop"]), 3)
        site.post.assert_called_once()
        self.assertEqual(site.post.call_args.args[0]["action"], "report")
        self.assertFalse(json.loads(Path(cfg.feeder_state).read_text())["pending"])

    def test_held_limit_shrinks_claims_after_batch_ack_and_reopens_on_release(self):
        for loop in (False, True):
            with self.subTest(loop=loop):
                cfg = self.cfg(loop=loop, OMA_ACCEPT_LANE_KEYS="1", OMA_ACCEPT_LANE_MAX_HELD="5",
                               ACCEPT_LANE_MAX_FILES="3")
                lane.FEEDER = self.feeder(cfg) if loop else None
                site = mock.Mock()
                claims, errors = [], []
                entered = {slot: threading.Event() for slot in (1, 2, 3)}
                release = {slot: threading.Event() for slot in (1, 2, 3)}

                def post(body, **kw):
                    if body["action"] == "main_state":
                        return 200, {"state": {"commit": "a" * 40}, "acceptMode": "live"}
                    if body["action"] == "report":
                        return 200, {"results": [{"seq": r["seq"], "ok": True} for r in body["results"]]}
                    self.assertEqual(body["action"], "claim")
                    claims.append(body["n"])
                    return 200, {"files": [{**f, "seq": 100 * len(claims) + f["seq"]} for f in self.files(body["n"])]}

                def check(cfg, site, slot, claim, commit, files, st, mode):
                    if lane.FEEDER is not None:
                        lane.FEEDER.remember(claim, mode, [f["seq"] for f in files])
                    with lane.RESERVATION_LOCK:
                        lane.RESERVED_ROOM.pop(slot, None)  # Checker ACK is not a site release.
                    entered[slot].set()
                    self.assertTrue(release[slot].wait(5))
                    lane.give_back(cfg, site, slot, claim, files, [], {}, set(), st, mode)
                    return "busy"

                def run(slot):
                    try:
                        lane.run_claim(cfg, site, slot, stats())
                    except BaseException as ex:
                        errors.append(ex)

                site.post.side_effect = post
                workers = []
                with mock.patch.object(lane, "gateway_call", return_value={"status": 200, "body": {
                        "room": 1000, "queued_all": 0, "free_slots": 1000}}), \
                     mock.patch.object(lane, "check_claim", side_effect=check):
                    try:
                        for slot in (1, 2):
                            t = threading.Thread(target=run, args=(slot,))
                            workers.append(t)
                            t.start()
                            self.assertTrue(entered[slot].wait(2))
                        self.assertEqual(claims, [3, 2])
                        self.assertEqual(lane.held_room(cfg), 0)
                        self.assertEqual(lane.run_claim(cfg, site, 3, stats()), "idle")
                        self.assertEqual(claims, [3, 2])
                        release[1].set()
                        workers[0].join(2)
                        self.assertEqual(lane.held_room(cfg), 3)
                        release[3].set()
                        self.assertEqual(lane.run_claim(cfg, site, 3, stats()), "busy")
                        self.assertEqual(claims, [3, 2, 3])
                    finally:
                        for event in release.values():
                            event.set()
                        for t in workers:
                            t.join(5)
                self.assertFalse(errors)
                self.assertEqual(lane.held_room(cfg), 5)
                if lane.FEEDER is not None:
                    lane.FEEDER.finish(clean=True)
                    lane.FEEDER.close()
                    lane.FEEDER = None

    def test_uncertain_held_reservation_survives_restart_and_partial_release(self):
        cfg = self.cfg(OMA_ACCEPT_LANE_KEYS="1", OMA_ACCEPT_LANE_MAX_HELD="3")
        f = self.feeder(cfg)
        f.remember(CLAIM, "live", [], uncertain=True, reserved=3)
        f.reconciled(CLAIM, [1])
        f.released(CLAIM, [1])
        f.close()
        lane.FEEDER = self.feeder(cfg)
        self.assertEqual(lane.held_room(cfg), 0)
        site = mock.Mock()
        site.post.return_value = (200, {"state": {"commit": "a" * 40}, "acceptMode": "live"})
        with mock.patch.object(lane, "gateway_call", return_value={"status": 200, "body": {
                "room": 100, "queued_all": 0, "free_slots": 100}}):
            self.assertEqual(lane.run_claim(cfg, site, 1, stats()), "idle")
        self.assertEqual([c.args[0]["action"] for c in site.post.call_args_list], ["main_state"])

    def test_key_mode_failed_release_and_uncertain_claim_keep_held_room(self):
        cfg = self.cfg(loop=False, OMA_ACCEPT_LANE_KEYS="1", OMA_ACCEPT_LANE_MAX_HELD="2")
        site = mock.Mock()
        site.post.side_effect = [(200, {"state": {"commit": "a" * 40}, "acceptMode": "live"}), (0, None)]
        with mock.patch.object(lane, "gateway_call", return_value={"status": 200, "body": {
                "room": 100, "queued_all": 0, "free_slots": 100}}):
            self.assertEqual(lane.run_claim(cfg, site, 1, stats()), "error")
        self.assertEqual(site.post.call_args.args[0]["n"], 2)
        self.assertEqual(lane.held_room(cfg), 0)
        lane.HELD_CLAIMS.clear()
        lane.HELD_CLAIMS[CLAIM] = {"seqs": {1, 2}, "reserved": 0, "until": time.time() + 3600}
        site.post.side_effect = [(503, {}), (200, {"results": [{"seq": 1, "ok": True}]})]
        lane.give_back(cfg, site, 1, CLAIM, self.files(2), [1, 2], {}, set(), stats(), "live")
        self.assertEqual(lane.held_room(cfg), 0)
        lane.give_back(cfg, site, 1, CLAIM, self.files(2), [1, 2], {}, set(), stats(), "live")
        self.assertEqual(lane.held_room(cfg), 1)
        with mock.patch.object(lane.time, "time", return_value=time.time() + 3700):
            self.assertEqual(lane.held_room(cfg), 2)

    def test_key_held_deadline_covers_every_lost_renewal_attempt(self):
        self.cfg(loop=False, OMA_ACCEPT_LANE_KEYS="1")
        site = lane.Site("https://site.invalid", "unused", stats())
        now = [1000.0]
        deadlines = []
        lane.HELD_CLAIMS[CLAIM] = {"seqs": {1}, "reserved": 0, "until": 4600}

        def send(*args, **kw):
            deadlines.append(lane.HELD_CLAIMS[CLAIM]["until"])
            now[0] += 60
            raise OSError("synthetic lost response")

        def pause(seconds, must):
            now[0] += seconds
            return True

        with mock.patch.object(lane.time, "time", side_effect=lambda: now[0]), \
             mock.patch.object(site, "_token", return_value=TOKEN), \
             mock.patch.object(lane.OPENER, "open", side_effect=send), \
             mock.patch.object(lane, "pause", side_effect=pause):
            self.assertEqual(site.post({"action": "renew", "claim": CLAIM}), (0, None))
        self.assertEqual(deadlines, [4660, 4725, 4795])

    def test_unknown_cli_arguments_refused_without_echo(self):
        with mock.patch.object(lane, "config") as config:
            for args in (["--lop"], ["--loop=1"], ["--loop", "--loop"], [TOKEN]):
                self.assertEqual(lane.main(args), 2)
        config.assert_not_called()
        self.assertNotIn(TOKEN, self.output.getvalue())

    def test_loop_only_settings_refused_in_key_mode_without_loop(self):
        for name in ("OMA_ACCEPT_LANE_BACKOFF_BASE", "OMA_ACCEPT_LANE_BACKOFF_MAX",
                     "OMA_ACCEPT_LANE_HEARTBEAT_FILE", "OMA_ACCEPT_LANE_STOP_FILE"):
            self.assertIsNone(configure(self.directory, OMA_ACCEPT_LANE_KEYS="1", **{name: TOKEN}))
        self.assertNotIn(TOKEN, self.output.getvalue())

    def test_late_assignment_survives_empty_renew_restart_and_consumes_slot(self):
        now = [1000.0]
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            f.remember(CLAIM, "live", [], uncertain=True)
            lane.FEEDER = f
            site = mock.Mock()
            site.post.return_value = (200, {"held": []})
            self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
            f.close()
            f = self.feeder()
            lane.FEEDER = f
            site.post.reset_mock()
            with mock.patch.object(lane, "gateway_call", return_value={"status": 200, "body": {"room": 10, "queued_all": 0, "free_slots": 10}}):
                self.assertEqual(lane.run_claim(f.cfg, site, 1, stats()), "idle")
            site.post.assert_not_called()
            now[0] += 10
            site.post.side_effect = [(200, {"held": [7]}), (200, {"results": [{"seq": 7, "ok": True}]})]
            self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
            self.assertIn(CLAIM, f.pending())  # More assignments may still follow this partial observation.
            now[0] = f.pending()[CLAIM]["lease_until"] + 1
            site.post.reset_mock()
            self.assertTrue(lane.recover_claims(f.cfg, site, stats()))
            site.post.assert_not_called()
            self.assertEqual(len(f.data["abandoned"]["claims"]), 1)

    def test_recovery_renewal_deadline_survives_repeated_restarts(self):
        now = [1000.0]
        site = mock.Mock()
        site.post.side_effect = lambda b, **kw: ((200, {"held": [1]}) if b["action"] == "renew" else (503, {}))
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            f.remember(CLAIM, "live", [1])
            for instant in (1000, 1050, 1091, 1200):
                now[0] = instant
                lane.FEEDER = f
                site.post.reset_mock()
                self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
                self.assertEqual(f.pending()[CLAIM]["renew_until"], 1090)
                actions = [c.args[0]["action"] for c in site.post.call_args_list]
                self.assertEqual(actions.count("renew"), int(instant < 1090))
                self.assertFalse(f.data["abandoned"]["claims"])  # Renewal cutoff is not a lapse.
                f.close()
                f = self.feeder()
            lane.FEEDER = f
            now[0] = f.pending()[CLAIM]["lease_until"] + 1
            site.post.reset_mock()
            self.assertTrue(lane.recover_claims(f.cfg, site, stats()))
            site.post.assert_not_called()
            self.assertEqual(len(f.data["abandoned"]["claims"]), 1)
        self.assertIn("renewal deadline reached", self.output.getvalue())

    def test_old_uncertain_journal_upgraded_once(self):
        cfg = self.cfg()
        Path(cfg.feeder_state).write_text(json.dumps({"cooldowns": {}, "pending": {CLAIM: {"mode": "live", "seqs": []}}}))
        f = self.feeder(cfg)
        before = f.pending()
        self.assertGreater(before[CLAIM]["intent_until"], time.time() + 3600)
        f.reconciled(CLAIM, [])
        self.assertFalse(f.pending()[CLAIM]["settled"])
        f.close()
        self.assertEqual(self.feeder(cfg).pending(), before)

    def test_unknown_receipts_survive_original_intent_expiry_and_restart(self):
        now = [1000.0]
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            f.remember(CLAIM, "live", [], uncertain=True)
            now[0] += 60
            self.assertTrue(f.renew(CLAIM, recovery=True))  # Response lost.
            until = f.pending()[CLAIM]["lease_until"]
            now[0] = f.pending()[CLAIM]["intent_until"] + 1
            self.assertLess(now[0], until)
            lane.FEEDER = f
            site = mock.Mock()
            self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
            site.post.assert_not_called()  # Recovery budget exhausted, ids still unknown.
            f.close()
            f = self.feeder()
            self.assertIn(CLAIM, f.pending())
            self.assertFalse(f.data["abandoned"]["claims"])  # Full possible lease has not expired.
            now[0] = until + 1
            self.assertTrue(f.expired(CLAIM))
            self.assertFalse(f.pending())
            self.assertEqual(len(f.data["abandoned"]["claims"]), 1)  # Count once.

    def test_unknown_receipts_discovered_and_released_after_original_intent(self):
        now = [1000.0]
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            f.remember(CLAIM, "live", [], uncertain=True)
            now[0] += 60
            f.renew(CLAIM)  # A lost renewal extended ownership beyond the original intent.
            now[0] = f.pending()[CLAIM]["intent_until"] + 1
            lane.FEEDER = f
            site = mock.Mock()
            site.post.side_effect = [(200, {"held": [7], "detail": [{"seq": 7}]}),
                                     (200, {"results": [{"seq": 7, "ok": True}]})]
            self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
            self.assertEqual(site.post.call_args_list[0].args[0],
                             {"action": "renew", "claim": CLAIM, "detail": True})
            released = site.post.call_args_list[1].args[0]
            self.assertEqual((released["action"], released["results"][0]["seq"],
                              released["results"][0]["outcome"]), ("report", 7, "defer"))
            self.assertFalse(f.data["abandoned"]["claims"])
            self.assertFalse(f.pending()[CLAIM]["reply_received"])
            self.assertFalse(f.pending()[CLAIM]["settled"])
            self.assertEqual(f.pending()[CLAIM]["intent_until"], 0)
            now[0] = f.pending()[CLAIM]["lease_until"]
            self.assertTrue(f.expired(CLAIM))
            self.assertEqual(f.data["abandoned"]["claims"], {CLAIM: now[0]})
            f.released(CLAIM, [7])  # Late/repeated acknowledgements cannot un-count it.
            f.close()
            f = self.feeder()
            self.assertFalse(f.pending())
            self.assertEqual(f.data["abandoned"]["claims"], {CLAIM: now[0]})

    def test_empty_discovery_after_original_intent_retains_abandonment_risk(self):
        now = [1000.0]
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            f.remember(CLAIM, "live", [], uncertain=True)
            now[0] += 60
            f.renew(CLAIM)
            now[0] = f.pending()[CLAIM]["intent_until"] + 1
            lane.FEEDER = f
            site = mock.Mock()
            site.post.return_value = 200, {"held": [], "detail": []}
            self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
            self.assertFalse(f.pending()[CLAIM]["settled"])
            now[0] = f.pending()[CLAIM]["lease_until"] + 1
            self.assertTrue(f.expired(CLAIM))
            self.assertEqual(len(f.data["abandoned"]["claims"]), 1)

    def test_empty_recovery_never_settles_regardless_of_timing(self):
        for delay, response_delay in ((60, 0), (3479, 180), (3480, 0), (3599, 0), (3601, 0)):
            with self.subTest(delay=delay), tempfile.TemporaryDirectory(dir=self.directory) as directory, \
                 mock.patch.object(F.time, "time") as clock:
                now = [1000.0]
                clock.side_effect = lambda: now[0]
                cfg = configure(directory, loop=True)
                f = self.feeder(cfg)
                f.remember(CLAIM, "live", [], uncertain=True)
                f.close()
                now[0] += delay
                f = self.feeder(cfg)
                lane.FEEDER = f

                def post(*args, **kw):
                    now[0] += response_delay
                    return 200, {"held": [], "detail": []}

                site = mock.Mock()
                site.post.side_effect = post
                self.assertFalse(lane.recover_claims(cfg, site, stats()))
                self.assertFalse(f.pending()[CLAIM]["settled"])
                f.close()
                f = self.feeder(cfg)
                now[0] = f.pending()[CLAIM]["lease_until"] + 1
                self.assertTrue(f.expired(CLAIM))
                self.assertEqual(len(f.data["abandoned"]["claims"]), 1)

    def test_late_empty_keeps_known_receipts_until_explicit_release(self):
        now = [1000.0]
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            f.remember(CLAIM, "live", [], uncertain=True)
            now[0] += 30
            f.remember(CLAIM, "live", [7])
            f.reconciled(CLAIM, [])  # Even an early empty reply cannot erase known files.
            self.assertEqual(f.pending()[CLAIM]["seqs"], [7])
            now[0] = 4601
            f.renew(CLAIM)
            f.reconciled(CLAIM, [])
            self.assertEqual(f.pending()[CLAIM]["seqs"], [7])
            f.released(CLAIM, [7])
            self.assertFalse(f.pending())
            self.assertFalse(f.data["abandoned"]["claims"])

    def test_legacy_empty_confirmation_cannot_settle_on_upgrade(self):
        for with_started in (False, True):
            with self.subTest(with_started=with_started), tempfile.TemporaryDirectory(dir=self.directory) as directory, \
                 mock.patch.object(F.time, "time") as clock:
                now = [1000.0]
                clock.side_effect = lambda: now[0]
                cfg = configure(directory, loop=True)
                f = self.feeder(cfg)
                f.remember(CLAIM, "live", [], uncertain=True)
                now[0] += 60
                f.renew(CLAIM)
                f.close()
                saved = json.loads(Path(cfg.feeder_state).read_text())
                row = saved["pending"][CLAIM]
                del row["settled"]
                del row["reply_received"]
                row["confirmed"] = True  # An old early-empty reply is ambiguous.
                if with_started:
                    row["claim_started"] = 1000
                F.atomic_json(cfg.feeder_state, saved)
                f = self.feeder(cfg)
                self.assertFalse(f.pending()[CLAIM]["settled"])
                self.assertNotIn("claim_started", f.pending()[CLAIM])
                f.reconciled(CLAIM, [])
                f.close()
                f = self.feeder(cfg)
                now[0] = f.pending()[CLAIM]["lease_until"]
                self.assertTrue(f.expired(CLAIM))
                self.assertEqual(len(f.data["abandoned"]["claims"]), 1)

    def test_partial_discovery_cannot_erase_unacknowledged_files(self):
        now = [1000.0]
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            f.remember(CLAIM, "live", [1, 2])
            f.reconciled(CLAIM, [2, 3])
            f.released(CLAIM, [2, 3])
            self.assertEqual(f.pending()[CLAIM]["seqs"], [1])
            self.assertFalse(f.pending()[CLAIM]["settled"])
            now[0] = f.pending()[CLAIM]["lease_until"]
            self.assertTrue(f.expired(CLAIM))
            self.assertEqual(len(f.data["abandoned"]["claims"]), 1)

    def test_empty_discovery_preserves_acknowledged_settlement(self):
        now = [1000.0]
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            f.remember(CLAIM, "live", [7])
            batch = {"id": "fixture", "commit": "a" * 40, "seqs": [7], "lease": 600,
                     "try_timeout": 60, "order_last": True, "counted": True}
            f.batch(CLAIM, batch)  # Keep the settled journal for restart/empty-discovery checks.
            f.released(CLAIM, [7])
            f.reconciled(CLAIM, [])
            self.assertTrue(f.pending()[CLAIM]["settled"])
            f.close()
            f = self.feeder()
            self.assertTrue(f.pending()[CLAIM]["reply_received"])
            f.batch(CLAIM, None)
            now[0] = f.pending()[CLAIM]["lease_until"]
            self.assertTrue(f.expired(CLAIM))
            self.assertFalse(f.data["abandoned"]["claims"])

    def test_empty_discovery_retries_known_files_without_settling_failed_release(self):
        now = [1000.0]
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            f.remember(CLAIM, "live", [7])
            lane.FEEDER = f
            site = mock.Mock()
            site.post.side_effect = [(200, {"held": []}), (503, {})]
            self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
            report = site.post.call_args_list[1].args[0]
            self.assertEqual((report["action"], report["results"][0]["seq"]), ("report", 7))
            self.assertFalse(f.pending()[CLAIM]["settled"])
            now[0] = f.pending()[CLAIM]["lease_until"]
            self.assertTrue(f.expired(CLAIM))
            self.assertEqual(len(f.data["abandoned"]["claims"]), 1)

    def test_lost_claim_release_after_renewal_cutoff_and_restart_still_counts(self):
        now = [1000.0]
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            f.remember(CLAIM, "live", [], uncertain=True)
            lane.FEEDER = f
            site = mock.Mock()
            site.post.side_effect = [(200, {"held": [7]}), (503, {})]
            self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
            now[0] += f.cfg.recovery_budget + 1
            f.close()
            f = self.feeder()
            lane.FEEDER = f
            site.post.reset_mock()
            site.post.side_effect = [(200, {"results": [{"seq": 7, "ok": True}]})]
            self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
            self.assertEqual([c.args[0]["action"] for c in site.post.call_args_list], ["report"])
            self.assertFalse(f.data["abandoned"]["claims"])
            f.close()
            f = self.feeder()
            now[0] = f.pending()[CLAIM]["lease_until"] + 1
            self.assertTrue(f.expired(CLAIM))
            self.assertEqual(len(f.data["abandoned"]["claims"]), 1)

    def test_partial_release_counts_only_when_remaining_receipts_expire(self):
        now = [1000.0]
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            f.remember(CLAIM, "live", [1, 2])
            f.renew(CLAIM, recovery=True)
            now[0] += f.cfg.recovery_budget + 1
            self.assertFalse(f.renew(CLAIM, recovery=True))
            f.released(CLAIM, [1])
            self.assertFalse(f.data["abandoned"]["claims"])
            now[0] = f.pending()[CLAIM]["lease_until"]
            self.assertTrue(f.expired(CLAIM))
            self.assertEqual(f.data["abandoned"]["claims"], {CLAIM: now[0]})

    def assert_benign_claim_recovery(self, response, assigned=False):
        cfg = self.cfg()
        lane.FEEDER_LIB = F
        now = [1000.0]
        state = {"claims": 0, "reports": 0, "held": set(), "until": 0, "lapses": 0, "waits": 0}

        def post(body, **kw):
            action = body["action"]
            if action == "main_state":
                return 200, {"state": {"commit": "a" * 40}, "acceptMode": "live"}
            if action == "claim":
                self.assertFalse(state["held"])
                state["claims"] += 1
                if state["claims"] == 3:
                    lane.STOP.set()
                    return 200, {"files": [], "claimState": "empty"}
                if assigned:
                    state.update(held={7}, until=now[0] + F.SITE_LEASE)
                return response
            if action == "renew":
                self.assertTrue(body["detail"])
                if state["held"]:
                    state["until"] = now[0] + F.SITE_LEASE
                return 200, {"held": sorted(state["held"])}
            self.assertEqual(action, "report")
            self.assertEqual([(r["seq"], r["outcome"]) for r in body["results"]], [(7, "defer")])
            state["reports"] += 1
            state["held"].clear()
            return 200, {"results": [{"seq": 7, "ok": True}]}

        def wait(feeder, seconds, **kw):
            if feeder.stopping():
                return False
            state["waits"] += 1
            self.assertLess(state["waits"], 200, "benign recovery stalled")
            now[0] += seconds
            if state["held"] and now[0] > state["until"]:
                state["lapses"] += 1
                state["held"].clear()
            return True

        site = mock.Mock()
        site.post.side_effect = post
        with mock.patch.dict(os.environ, {"ACCEPT_LANE_ENABLED": "1"}), \
             mock.patch.object(lane, "config", return_value=cfg), \
             mock.patch.object(lane, "Site", return_value=site), \
             mock.patch.object(lane, "gateway_call", return_value={"status": 200, "body": {
                 "running": 0, "workers": 1, "room": 1, "queued_all": 0, "free_slots": 1}}), \
             mock.patch.object(F.time, "time", side_effect=lambda: now[0]), \
             mock.patch.object(F.Feeder, "wait", wait):
            for expected in (3, 3, 3):
                lane.STOP.clear()
                lane.STOP_AT["t"] = None
                lane.EXIT["code"] = 0
                self.assertEqual(lane.main(["--loop"]), expected)
                saved = json.loads(Path(cfg.feeder_state).read_text())
                now[0] += 60
            self.assertEqual((state["claims"], state["lapses"]), (2, 0))
            self.assertTrue(saved["abandoned"]["blocked"])
            self.assertEqual(len(saved["abandoned"]["claims"]), 2)
            # Lost claim replies count even after acknowledged deferrals, but never latch.
            resumes = min(saved["abandoned"]["claims"].values()) + F.ABANDON_WINDOW
            for instant, expected in ((resumes - 1, 3), (resumes, 0)):
                now[0] = instant
                lane.STOP.clear()
                lane.STOP_AT["t"] = None
                lane.EXIT["code"] = 0
                self.assertEqual(lane.main(["--loop"]), expected)
            saved = json.loads(Path(cfg.feeder_state).read_text())
            self.assertFalse(saved["abandoned"]["blocked"])
            self.assertEqual(len(saved["abandoned"]["claims"]), 1)
        self.assertFalse(saved["pending"])
        self.assertEqual((state["claims"], state["lapses"], state["reports"]), (3, 0, 2 if assigned else 0))

    def test_main_two_benign_503_claims_block_only_until_window_expires(self):
        self.assert_benign_claim_recovery((503, {}))

    def test_main_two_unconfirmed_claims_block_only_until_window_expires(self):
        self.assert_benign_claim_recovery((200, {"files": [], "claimState": "unconfirmed", "unserved": 1}))

    def test_main_two_lost_claims_cleanly_deferred_still_block(self):
        self.assert_benign_claim_recovery((0, None), assigned=True)

    def test_abandonment_write_failure_retains_journal_for_counted_replay(self):
        now = [1000.0]
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            f.remember(CLAIM, "live", [], uncertain=True)
            now[0] = f.pending()[CLAIM]["lease_until"] + 1
            with mock.patch.object(F.os, "replace", side_effect=OSError("synthetic interruption")), \
                 self.assertRaises(OSError):
                f.expired(CLAIM)
            saved = json.loads(Path(f.cfg.feeder_state).read_text())
            self.assertIn(CLAIM, saved["pending"])
            self.assertFalse(saved["abandoned"]["claims"])
            f.close()
            lane.STOP.clear()
            f = self.feeder()
            self.assertTrue(f.expired(CLAIM))
            f.close()
            f = self.feeder()
            self.assertFalse(f.pending())
            self.assertEqual(len(f.data["abandoned"]["claims"]), 1)

    def test_abandonment_rolling_window_and_operator_clear(self):
        now = [1000.0]
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            for index in range(3):
                claim = CLAIM[:-8] + f"{index:08x}"
                f.remember(claim, "live", [1])
                now[0] = f.pending()[claim]["lease_until"] + 1
                self.assertTrue(f.expired(claim))
                self.assertEqual(f.blocked(), index == 2)
                if index == 0:
                    now[0] += F.ABANDON_WINDOW + 1
            f.finish(clean=True)
            f.close()
            lane.STOP.clear()
            f = self.feeder()
            self.assertTrue(f.blocked())
            with self.assertRaises(F.Stopped):
                f.remember(CLAIM, "live", [], uncertain=True)
            # Unblock as soon as only one timestamp remains, in-process and on disk.
            first, second = sorted(f.data["abandoned"]["claims"].values())
            pause = first + F.ABANDON_WINDOW - second
            self.assertEqual(pause, F.ABANDON_WINDOW - (F.SITE_LEASE + F.SITE_TIMEOUT + 1))
            now[0] = first + F.ABANDON_WINDOW - 1
            self.assertTrue(f.blocked())
            now[0] += 1
            self.assertFalse(f.blocked())
            self.assertEqual(len(f.data["abandoned"]["claims"]), 1)
            f.close()
            lane.STOP.clear()
            f = self.feeder()
            self.assertFalse(f.blocked())
            self.assertFalse(lane.STOP.is_set())
            f.remember(CLAIM, "live", [1])
            now[0] = f.pending()[CLAIM]["lease_until"]
            f.expired(CLAIM)
            self.assertTrue(f.blocked())
            f.close()
            saved = json.loads(Path(f.cfg.feeder_state).read_text())
            saved["abandoned"] = {"claims": {}, "blocked": False}  # Documented operator reset.
            F.atomic_json(f.cfg.feeder_state, saved)
            lane.STOP.clear()
            f = self.feeder()
            self.assertFalse(f.blocked())
            self.assertFalse(lane.STOP.is_set())

    def test_abandonment_state_validation(self):
        f = self.feeder()
        saved, cfg = f.data.copy(), f.cfg
        f.close()
        for value in ({}, {"claims": [], "blocked": False}, {"claims": {}, "blocked": 1},
                      {"claims": {CLAIM: float("nan")}, "blocked": False},
                      {"claims": {"invalid": 1000}, "blocked": False}):
            Path(cfg.feeder_state).write_text(json.dumps({**saved, "abandoned": value}))
            with self.assertRaises(ValueError):
                self.feeder(cfg)

    def test_round1_pending_marks_are_recovered_without_blocking(self):
        now = [1000.0]
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder()
            claims = [CLAIM[:-8] + f"{n:08x}" for n in (1, 2)]
            for claim in claims:
                f.remember(claim, "live", [], uncertain=True)
                f.reconciled(claim, [7])
                f.renew(claim, recovery=True)
            f.close()
            saved = json.loads(Path(f.cfg.feeder_state).read_text())
            for row in saved["pending"].values():
                del row["settled"]  # Round-1 schema counted at the renewal cutoff.
                del row["reply_received"]
            now[0] += f.cfg.recovery_budget + 1
            saved["abandoned"] = {"claims": {claim: now[0] for claim in claims}, "blocked": True}
            F.atomic_json(f.cfg.feeder_state, saved)
            f = self.feeder()
            lane.FEEDER = f
            self.assertFalse(f.blocked())
            self.assertFalse(lane.STOP.is_set())
            site = mock.Mock()
            site.post.return_value = 200, {"results": [{"seq": 7, "ok": True}]}
            self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
            self.assertEqual([c.args[0]["action"] for c in site.post.call_args_list], ["report", "report"])
            f.close()
            f = self.feeder()
            lane.FEEDER = f
            now[0] = max(row["lease_until"] for row in f.pending().values()) + 1
            self.assertTrue(lane.recover_claims(f.cfg, site, stats()))
            self.assertEqual(f.data["abandoned"], {"claims": {claim: now[0] - 1 for claim in claims}, "blocked": True})

    def test_pending_settlement_state_validation(self):
        f = self.feeder()
        f.remember(CLAIM, "live", [], uncertain=True)
        f.close()
        saved = json.loads(Path(f.cfg.feeder_state).read_text())
        for changes in ({"settled": 1}, {"reply_received": 1}, {"settled": True}):
            with self.subTest(changes=changes):
                saved["pending"][CLAIM].update(settled=False, reply_received=False)
                saved["pending"][CLAIM].update(changes)
                F.atomic_json(f.cfg.feeder_state, saved)
                with self.assertRaises(ValueError):
                    self.feeder()

    def test_discovery_settlement_journal_cannot_prove_claim_reply_on_upgrade(self):
        for intent_cleared in (False, True):
            with self.subTest(intent_cleared=intent_cleared), tempfile.TemporaryDirectory(dir=self.directory) as directory, \
                 mock.patch.object(F.time, "time") as clock:
                now = [1000.0]
                clock.side_effect = lambda: now[0]
                cfg = configure(directory, loop=True)
                f = self.feeder(cfg)
                f.remember(CLAIM, "live", [], uncertain=True)
                f.close()
                saved = json.loads(Path(cfg.feeder_state).read_text())
                row = saved["pending"][CLAIM]
                del row["reply_received"]
                row["settled"] = True  # Old releases could falsely settle a discovery snapshot.
                if intent_cleared:
                    row.update(intent_until=0, reserved=0)
                F.atomic_json(cfg.feeder_state, saved)
                f = self.feeder(cfg)
                self.assertFalse(f.pending()[CLAIM]["reply_received"])
                self.assertFalse(f.pending()[CLAIM]["settled"])
                for seq in (7, 8):
                    f.reconciled(CLAIM, [seq])
                    f.released(CLAIM, [seq])
                    f.reconciled(CLAIM, [])
                    self.assertFalse(f.pending()[CLAIM]["settled"])
                    f.close()
                    f = self.feeder(cfg)
                now[0] = f.pending()[CLAIM]["lease_until"]
                self.assertTrue(f.expired(CLAIM))
                f.released(CLAIM, [7, 8])
                f.close()
                f = self.feeder(cfg)
                self.assertFalse(f.pending())
                self.assertEqual(f.data["abandoned"]["claims"], {CLAIM: now[0]})

    def test_repeated_crashes_with_lost_claim_and_renew_responses_stop_before_four_lapses(self):
        self.assert_crashes_stop_before_four_lapses(delayed_restart=False)

    def test_claim_reply_crash_restart_at_3601_seconds_stops_before_four_lapses(self):
        self.assert_crashes_stop_before_four_lapses(delayed_restart=True)

    def test_early_empty_then_late_assignment_and_lost_renew_stops_at_two_lapses(self):
        self.assert_crashes_stop_before_four_lapses(delayed_restart=False, late_assignment=True)

    def test_helper_release_then_late_target_assignment_and_lost_renew_stops_at_two_lapses(self):
        self.assert_crashes_stop_before_four_lapses(delayed_restart=False, partial_discovery=True)

    def assert_crashes_stop_before_four_lapses(self, delayed_restart, late_assignment=False, partial_discovery=False):
        cfg = self.cfg(ACCEPT_LANE_STATUS_FILE=str(self.directory / "status.json"))
        lane.FEEDER_LIB = F
        now = [1000.0]
        state = {"claim": None, "until": 0, "claims": 0, "lapses": 0, "reports": 0, "healthy": False,
                 "assignment": None, "started": 0, "empty_replies": 0, "late_assignments": 0, "lost_renews": 0,
                 "helper": None, "helper_reports": 0, "helper_lapses": 0}

        def sweep():
            if state["assignment"] and now[0] >= state["started"] + 70:
                state["claim"], state["assignment"] = state["assignment"], None
                state["until"] = state["started"] + F.SITE_LEASE
                state["late_assignments"] += 1  # Original request assigns at +70, after the +60 discovery.
            if state["helper"] and now[0] > state["until"]:
                state["helper_lapses"] += 1
                state["helper"] = None
            if state["claim"] and now[0] > state["until"]:
                state["lapses"] += 1
                state["claim"] = None

        def post(body, **kw):
            sweep()
            action = body["action"]
            if action == "main_state":
                return 200, {"state": {"commit": "a" * 40}, "acceptMode": "live"}
            if action == "claim":
                self.assertIsNone(state["claim"])
                self.assertLess(state["lapses"], 4, "oldest receipt was quarantined")
                if state["healthy"]:
                    state["claims"] += 1
                    lane.STOP.set()
                    return 200, {"files": [], "claimState": "empty"}
                # Reproduce two partial discoveries, then ordinary lost claims if admission incorrectly continues.
                delayed = late_assignment or (partial_discovery and state["claims"] < 2)
                state.update(claim=None if delayed else body["claim"], until=now[0] + F.SITE_LEASE,
                             assignment=body["claim"] if delayed else None, started=now[0],
                             helper=body["claim"] if partial_discovery and delayed else None,
                             claims=state["claims"] + 1)
                raise RuntimeError("crash after site assignment; response lost")
            if action == "renew":
                self.assertTrue(body["detail"])
                if delayed_restart:
                    self.assertIsNone(state["claim"])
                    return 200, {"held": [], "detail": []}
                if state["assignment"]:
                    self.assertEqual(now[0] - state["started"], 60)
                    if state["helper"]:
                        state["until"] = now[0] + F.SITE_LEASE
                        return 200, {"held": [7], "detail": [{"seq": 7}]}
                    state["empty_replies"] += 1
                    return 200, {"held": [], "detail": []}
                if state["claim"] == body["claim"]:
                    state["until"] = now[0] + F.SITE_LEASE
                if late_assignment or (partial_discovery and state["claims"] <= 2):
                    self.assertEqual(now[0] - state["started"], 120)
                    state["lost_renews"] += 1
                raise RuntimeError("crash after site renewal; response lost")
            if action == "report" and partial_discovery:
                self.assertEqual(now[0] - state["started"], 60)
                self.assertEqual(state["helper"], body["claim"])
                self.assertIsNone(state["claim"])  # Target has not been assigned yet.
                self.assertEqual([(r["seq"], r["outcome"]) for r in body["results"]], [(7, "defer")])
                state["helper"] = None
                state["helper_reports"] += 1
                return 200, {"results": [{"seq": 7, "ok": True}]}
            state["reports"] += 1
            raise AssertionError("receipt ids were never received")

        def wait(feeder, seconds, **kw):
            if feeder.stopping():
                return False
            if feeder.pending() and not delayed_restart:
                raise RuntimeError("crash during recovery wait")
            now[0] += seconds  # Let the real admission backoff run to completion.
            sweep()
            return True

        site = mock.Mock()
        site.post.side_effect = post
        with mock.patch.dict(os.environ, {"ACCEPT_LANE_ENABLED": "1"}), \
             mock.patch.object(lane, "config", return_value=cfg), \
             mock.patch.object(lane, "Site", return_value=site), \
             mock.patch.object(lane, "gateway_call", return_value={"status": 200, "body": {
                 "running": 0, "workers": 1, "room": 1, "queued_all": 0, "free_slots": 1}}), \
             mock.patch.object(F.time, "time", side_effect=lambda: now[0]), \
             mock.patch.object(F.Feeder, "wait", wait):
            for restart in range(300):
                lane.STOP.clear()
                lane.STOP_AT["t"] = None
                lane.EXIT["code"] = 0
                code = lane.main(["--loop"])
                self.assertEqual(code, 3)
                if partial_discovery:
                    self.assertLess(state["lapses"], 4, "target reached four-lapse quarantine")
                else:
                    self.assertLessEqual(state["lapses"], 2)
                if json.loads(Path(cfg.feeder_state).read_text())["abandoned"]["blocked"]:
                    break
                now[0] += 3601 if delayed_restart else 60  # Same on-disk journal across restarts.
                sweep()
            else:
                self.fail("crash loop never stopped at the abandonment cap")
            if not delayed_restart:
                self.assertGreater(restart, 4)
            self.assertEqual(state["claims"], 2)
            self.assertEqual(state["reports"], 0)
            if late_assignment:
                self.assertEqual((state["empty_replies"], state["late_assignments"], state["lost_renews"]), (2, 2, 2))
            if partial_discovery:
                self.assertEqual((state["helper_reports"], state["late_assignments"], state["lost_renews"]), (2, 2, 2))
                self.assertEqual(state["helper_lapses"], 0)
            saved = json.loads(Path(cfg.feeder_state).read_text())
            self.assertTrue(saved["abandoned"]["blocked"])
            self.assertEqual(len(saved["abandoned"]["claims"]), 2)
            # Automatic restarts cannot admit more claims while the cap is active.
            for advance in (60, F.SITE_LEASE + F.SITE_TIMEOUT):
                now[0] += advance
                sweep()
                lane.STOP.clear()
                lane.STOP_AT["t"] = None
                lane.EXIT["code"] = 0
                self.assertEqual(lane.main(["--loop"]), 3)
            self.assertEqual((state["claims"], state["lapses"], state["reports"]), (2, 2, 0))
            self.assertEqual(json.loads(Path(cfg.heartbeat_file).read_text())["state"], "blocked")
            status = json.loads(Path(cfg.status_file).read_text())
            self.assertEqual((status["state"], status["abandoned_claims"]), ("blocked", 2))
            now[0] += F.ABANDON_WINDOW + 1
            state["healthy"] = True
            lane.STOP.clear()
            lane.STOP_AT["t"] = None
            lane.EXIT["code"] = 0
            self.assertEqual(lane.main(["--loop"]), 0)
            saved = json.loads(Path(cfg.feeder_state).read_text())
            self.assertEqual(saved["abandoned"], {"claims": {}, "blocked": False})
            self.assertEqual((state["claims"], state["lapses"]), (3, 2))
        self.assertIn("CRITICAL feeder", self.output.getvalue())

    def test_concurrent_gateway_poll_does_not_block_renew_or_cancel(self):
        f = self.feeder()
        entered, unblock = threading.Event(), threading.Event()
        errors, completed = [], []

        def send(method, path, payload=None, **kw):
            if "events" in path:
                entered.set()
                unblock.wait(3)
            return 200, b'{}', {}

        def call(method, path):
            try:
                f.gateway_call(lane.LF, method, path)
                completed.append(path)
            except BaseException as ex:
                errors.append(type(ex).__name__)

        with mock.patch.object(lane.LF, "_signed", side_effect=send):
            slow = threading.Thread(target=call, args=("GET", "/events"))
            slow.start()
            self.assertTrue(entered.wait(1))
            peers = [threading.Thread(target=call, args=args) for args in (("POST", "/renew"), ("DELETE", "/batch"))]
            try:
                for t in peers:
                    t.start()
                for t in peers:
                    t.join(1)
                self.assertEqual(set(completed), {"/renew", "/batch"})
            finally:
                unblock.set()
                slow.join(3)
                for t in peers:
                    t.join(3)
        self.assertFalse(errors)

    def test_cleanup_retry_sleep_does_not_block_sibling_release(self):
        f = self.feeder()
        sleeping, unblock, released = threading.Event(), threading.Event(), threading.Event()

        def wait(*a, **kw):
            sleeping.set()
            unblock.wait(3)
            return False

        with mock.patch.object(f, "wait", side_effect=wait):
            slow = threading.Thread(target=lambda: f.request("site", lambda: (503, b'{}', {}), must=True))
            slow.start()
            self.assertTrue(sleeping.wait(1))
            lane.STOP.set()
            peer = threading.Thread(target=lambda: (f.request("site", lambda: (200, b'{}', {}), must=True), released.set()))
            peer.start()
            try:
                self.assertTrue(released.wait(1))
            finally:
                unblock.set()
                slow.join(3)
                peer.join(3)

    def test_delete_skips_cooldown_and_bounds_transient_retries(self):
        f = self.feeder()
        f.data["cooldowns"]["gateway"] = {"until": time.time() + 1200, "delay": 300}
        with mock.patch.object(f, "wait") as wait, mock.patch.object(lane.LF, "_signed") as send:
            self.assertEqual(f.gateway_call(lane.LF, "DELETE", "/batch")["status"], 429)
            wait.assert_not_called()
            send.assert_not_called()
        f.data["cooldowns"].clear()
        with mock.patch.object(f, "wait", return_value=True) as wait, \
             mock.patch.object(lane.LF, "_signed", return_value=(503, b'{}', {})) as send:
            self.assertEqual(f.gateway_call(lane.LF, "DELETE", "/batch")["status"], 503)
        self.assertEqual(send.call_count, 3)
        self.assertTrue(all(c.args[0] <= 2 for c in wait.call_args_list))

    def test_nonrate_probe_responses_clear_reservation(self):
        f = self.feeder()
        for source, status, body in (("site", 403, b'{"error":"lane_outcome_refused"}'),
                                     ("gateway", 404, b'{}')):
            f.data["cooldowns"][source] = {"until": 0, "delay": 300}
            self.assertEqual(f.request(source, lambda: (status, body, {}))["status"], status)
            self.assertNotIn(source, f.data["cooldowns"])
            self.assertEqual(f.request(source, lambda: (200, b'{}', {}))["status"], 200)

    def test_old_success_cannot_clear_sibling_rate_limit(self):
        f = self.feeder()
        def send():
            with self.assertRaises(F.CoolingDown):
                f.request("gateway", lambda: (429, b'{}', {}))
            return 200, b'{}', {}
        f.request("gateway", send)
        self.assertGreater(f.cooldown_left(), 299)

    def test_expired_gate_has_one_probe_even_while_network_is_blocked(self):
        f = self.feeder()
        f.data["cooldowns"]["gateway"] = {"until": 0, "delay": 300}
        entered, unblock = threading.Event(), threading.Event()
        def send():
            entered.set()
            unblock.wait(3)
            return 200, b'{}', {}
        slow = threading.Thread(target=lambda: f.request("gateway", send))
        slow.start()
        try:
            self.assertTrue(entered.wait(1))
            for _ in range(4):
                with self.assertRaises(F.CoolingDown):
                    f.request("gateway", lambda: self.fail("second probe"))
        finally:
            unblock.set()
            slow.join(3)

    def test_lost_batch_response_retries_same_payload_and_counts_once(self):
        f = self.feeder()
        lane.FEEDER = f
        submissions, actions = [], []
        site = mock.Mock()
        site.post.side_effect = lambda b, **kw: (actions.append(b["action"]) or (200, {"results": [{"seq": 1, "ok": True}]}))
        def send(method, path, payload=None, **kw):
            if method == "POST":
                self.assertIsNotNone(f.pending()[CLAIM]["batch"])
                submissions.append(json.loads(json.dumps(payload)))
                return (0, b'', {}) if len(submissions) == 1 else (200, b'{"batch_id":"fixture"}', {})
            if method == "DELETE":
                actions.append("cancel")
                return 202, b'{}', {}
            return 200, json.dumps(events_body(batch_done=True)).encode(), {}
        with mock.patch.object(lane.LF, "_signed", side_effect=send), mock.patch.object(f, "wait", return_value=True):
            lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, self.files(), stats(), "live")
        self.assertEqual(submissions[0], submissions[1])
        self.assertEqual(f.cfg.checks.count(1, "live"), 1)
        self.assertEqual(actions, ["cancel", "report"])
        self.assertFalse(f.pending())

    def test_uncertain_batch_survives_restart_until_idempotent_recovery_and_cancel(self):
        f = self.feeder()
        lane.FEEDER = f
        site = mock.Mock()
        with mock.patch.object(lane.LF, "_signed", return_value=(503, b'{}', {})) as send, \
             mock.patch.object(f, "wait", return_value=True):
            self.assertEqual(lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, self.files(), stats(), "live"), "error")
        self.assertEqual(send.call_count, 3)
        site.post.assert_not_called()
        self.assertIsNone(f.pending()[CLAIM]["batch"]["id"])
        self.assertNotIn('"content"', Path(f.cfg.feeder_state).read_text())
        f.close()
        lane.STOP.clear()
        f = self.feeder()
        lane.FEEDER = f
        actions = []
        def post(b, **kw):
            actions.append(b["action"])
            if b["action"] == "renew":
                return 200, {"held": [1]}
            if b["action"] == "claim":
                return 200, {"files": self.files()}
            return 200, {"results": [{"seq": 1, "ok": True}]}
        site.post.side_effect = post
        def send(method, path, payload=None, **kw):
            actions.append(method)
            if method == "POST":
                self.assertEqual(payload["client_batch_id"], CLAIM + "-p1")
                self.assertEqual(payload["files"][0]["content"], "fixture")
                return 200, b'{"batch_id":"fixture","duplicate":true}', {}
            return 202, b'{}', {}
        with mock.patch.object(lane.LF, "_signed", side_effect=send):
            self.assertTrue(lane.recover_claims(f.cfg, site, stats()))
        self.assertEqual(actions, ["renew", "claim", "POST", "DELETE", "report"])
        self.assertEqual(f.cfg.checks.count(1, "live"), 1)

    def test_failed_batch_cancel_keeps_site_claim(self):
        f = self.feeder()
        lane.FEEDER = f
        site = mock.Mock()
        def send(method, path, payload=None, **kw):
            if method == "POST":
                return 202, b'{"batch_id":"fixture"}', {}
            return (503, b'{}', {}) if method == "DELETE" else (404, b'{}', {})
        with mock.patch.object(lane.LF, "_signed", side_effect=send), mock.patch.object(f, "wait", return_value=True):
            lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, self.files(), stats(), "live")
        site.post.assert_not_called()
        self.assertEqual(f.pending()[CLAIM]["batch"]["id"], "fixture")
        self.assertTrue(lane.STOP.is_set())

    def test_uncertain_batch_missing_original_files_is_never_released(self):
        f = self.feeder()
        lane.FEEDER = f
        f.remember(CLAIM, "live", [1])
        f.batch(CLAIM, {"id": None, "commit": "a" * 40, "seqs": [1], "lease": 900,
                        "try_timeout": 1800, "order_last": True, "counted": False})
        site = mock.Mock()
        site.post.side_effect = [(200, {"held": []}), (200, {"files": []})]
        with mock.patch.object(lane.LF, "_signed") as send:
            self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
        send.assert_not_called()
        self.assertEqual([c.args[0]["action"] for c in site.post.call_args_list], ["renew", "claim"])
        self.assertIsNotNone(f.pending()[CLAIM]["batch"])

    def test_known_batch_cancel_recovery_does_not_double_count(self):
        f = self.feeder()
        lane.FEEDER = f
        f.remember(CLAIM, "live", [1])
        f.batch(CLAIM, {"id": "fixture", "commit": "a" * 40, "seqs": [1], "lease": 900,
                        "try_timeout": 1800, "order_last": True, "counted": False})
        site = mock.Mock()
        site.post.side_effect = lambda b, **kw: ((200, {"held": [1]}) if b["action"] == "renew"
                                               else (200, {"results": [{"seq": 1, "ok": True}]}))
        with mock.patch.object(lane.LF, "_signed", return_value=(503, b'{}', {})), \
             mock.patch.object(f, "wait", return_value=True):
            self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
        self.assertEqual(f.cfg.checks.count(1, "live"), 1)
        f.close()
        f = self.feeder()
        lane.FEEDER = f
        with mock.patch.object(lane.LF, "_signed", return_value=(404, b'{}', {})):
            self.assertTrue(lane.recover_claims(f.cfg, site, stats()))
        self.assertEqual(f.cfg.checks.count(1, "live"), 1)

    def test_events_retry_preserves_completed_results_and_cursor(self):
        f = self.feeder()
        lane.FEEDER = f
        polls, accepts = [], []
        site = mock.Mock()
        def post(b, **kw):
            if b["action"] == "accept":
                accepts.extend(x["seq"] for x in b["files"])
                return 200, {"results": [{"seq": x["seq"], "credited": True} for x in b["files"]]}
            return 200, {"results": [{"seq": 2, "ok": True}]}
        site.post.side_effect = post
        replies = iter([(200, events_body([job_event()], 7)), (0, {}), (502, {}),
                        (200, events_body(next_after=7, batch_done=True))])
        def send(method, path, payload=None, **kw):
            if method == "POST":
                return 202, b'{"batch_id":"fixture"}', {}
            if method == "DELETE":
                return 202, b'{}', {}
            polls.append(path)
            status, body = next(replies)
            return status, json.dumps(body).encode(), {}
        with mock.patch.object(lane.LF, "_signed", side_effect=send), \
             mock.patch.object(f, "wait", return_value=True) as wait, \
             mock.patch.object(lane, "verify_receipt", return_value=(True, "", {})):
            lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, self.files(2), stats(), "live")
        self.assertEqual(accepts, [1])
        self.assertEqual(len(polls), 4)
        self.assertTrue(all("after=7" in p for p in polls[1:]))
        self.assertEqual(wait.call_count, 2)
        self.assertFalse(f.pending())

    def test_events_transient_retries_are_bounded(self):
        f = self.feeder()
        lane.FEEDER = f
        site = mock.Mock()
        site.post.return_value = 200, {"results": [{"seq": 1, "ok": True}]}
        polls = []
        def send(method, path, payload=None, **kw):
            if method == "POST":
                return 202, b'{"batch_id":"fixture"}', {}
            if method == "DELETE":
                return 202, b'{}', {}
            polls.append(path)
            return 503, b'{}', {}
        with mock.patch.object(lane.LF, "_signed", side_effect=send), mock.patch.object(f, "wait", return_value=True):
            lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, self.files(), stats(), "live")
        self.assertEqual(len(polls), 3)
        self.assertFalse(f.pending())

    def test_capacity_reserves_claims_until_batch_submission(self):
        for loop in (False, True):
            cfg = self.cfg(loop=loop, OMA_ACCEPT_LANE_KEYS="1")
            entered, unblock = threading.Event(), threading.Event()
            claims, outcomes = [], []
            site = mock.Mock()
            def post(b, **kw):
                if b["action"] == "main_state":
                    return 200, {"state": {"commit": "a" * 40}, "acceptMode": "live"}
                claims.append(b)
                return 200, {"files": self.files(2)}
            site.post.side_effect = post
            def check(*a):
                entered.set()
                unblock.wait(3)
                return "busy"
            with mock.patch.object(lane, "gateway_call", return_value={"status": 200, "body": {"room": 2, "queued_all": 0, "free_slots": 2}}), \
                 mock.patch.object(lane, "check_claim", side_effect=check):
                slow = threading.Thread(target=lambda: outcomes.append(lane.run_claim(cfg, site, 1, stats())))
                slow.start()
                try:
                    self.assertTrue(entered.wait(1))
                    self.assertEqual(lane.run_claim(cfg, site, 2, stats()), "idle")
                    self.assertEqual(len(claims), 1)
                finally:
                    unblock.set()
                    slow.join(3)
            self.assertEqual(outcomes, ["busy"])
            self.assertFalse(lane.RESERVED_ROOM)

    def test_capacity_reservations_apply_before_per_claim_cap(self):
        cfg = self.cfg(OMA_ACCEPT_LANE_KEYS="1")
        cap = {"status": 200, "body": {"room": 500, "key": {"room": 400}}}
        self.assertEqual(lane.room_of(cap, cfg, reserved=200), 200)
        self.assertEqual(lane.room_of(cap, cfg, reserved=350), 50)
        self.assertEqual(lane.room_of(cap, cfg, reserved=400), 0)

    def test_slow_admission_does_not_block_sibling_renewal_or_stop_cleanup(self):
        for phase in ("capacity", "main_state", "claim"):
            with self.subTest(phase=phase):
                lane.STOP.clear()
                f = self.feeder(self.cfg(OMA_ACCEPT_LANE_KEYS="1", ACCEPT_LANE_LEASE="60"))
                lane.FEEDER = f
                entered, unblock = threading.Event(), threading.Event()
                actions, errors = [], []
                now = [time.time()]
                site = mock.Mock()

                def block():
                    entered.set()
                    self.assertTrue(unblock.wait(3))

                def post(b, **kw):
                    if b["action"] == phase:
                        block()
                    if b["action"] == "main_state":
                        return 200, {"state": {"commit": "a" * 40}, "acceptMode": "live"}
                    if b["action"] == "claim":
                        return 200, {"files": []}
                    actions.append(b["action"])
                    return 200, {"results": [{"seq": 1, "ok": True}]}

                def send(method, path, payload=None, **kw):
                    if path == "/v1/capacity":
                        if phase == "capacity":
                            block()
                        return 200, b'{"room":10,"queued_all":0,"free_slots":10}', {}
                    if path == "/v1/health":
                        return 200, b'{}', {}
                    if path == "/v1/batches":
                        return 202, b'{"batch_id":"fixture"}', {}
                    if path.endswith("/renew"):
                        actions.append("batch_renew")
                        return 200, b'{"batch_id":"fixture","lease_until":2000}', {}
                    if method == "DELETE":
                        actions.append("cancel")
                        return 202, b'{}', {}
                    if "poll" in actions:
                        lane.STOP.set()
                    else:
                        actions.append("poll")
                        now[0] += f.cfg.lease / 3 + 1
                    return 200, json.dumps(events_body()).encode(), {}

                def call(fn, *args):
                    try:
                        fn(*args)
                    except BaseException as ex:
                        errors.append(repr(ex))

                site.post.side_effect = post
                with mock.patch.object(lane.LF, "_signed", side_effect=send), \
                     mock.patch.object(lane.time, "time", side_effect=lambda: now[0]):
                    slow = threading.Thread(target=call, args=(lane.run_claim, f.cfg, site, 1, stats()))
                    slow.start()
                    peer = None
                    try:
                        self.assertTrue(entered.wait(1))
                        self.assertEqual(lane.run_claim(f.cfg, site, 3, stats()), "idle")
                        lane.RESERVED_ROOM[2] = 1
                        peer = threading.Thread(target=call, args=(lane.check_claim, f.cfg, site, 2, CLAIM,
                                                                  "a" * 40, self.files(), stats(), "live"))
                        peer.start()
                        peer.join(1)
                        self.assertFalse(peer.is_alive(), "cleanup blocked on admission HTTP")
                        self.assertEqual(actions, ["poll", "batch_renew", "cancel", "report"])
                        self.assertNotIn(CLAIM, f.pending())
                        self.assertNotIn(2, lane.RESERVED_ROOM)
                    finally:
                        unblock.set()
                        slow.join(3)
                        if peer is not None:
                            peer.join(3)
                self.assertFalse(errors)
                self.assertFalse(lane.ADMITTING)
                f.close()

    def test_capacity_keeps_reservation_acknowledged_during_snapshot(self):
        cfg = self.cfg(loop=False, OMA_ACCEPT_LANE_KEYS="1")
        lane.RESERVED_ROOM[2] = 2
        site = mock.Mock()

        def gateway(method, path, **kw):
            if path == "/v1/capacity":
                with lane.RESERVATION_LOCK:
                    lane.RESERVED_ROOM.pop(2)
            return {"status": 200, "body": {"room": 2, "queued_all": 0, "free_slots": 2}}

        with mock.patch.object(lane, "gateway_call", side_effect=gateway):
            self.assertEqual(lane.run_claim(cfg, site, 1, stats()), "idle")
        site.post.assert_not_called()

    def test_malformed_responses_are_transient_for_both_services(self):
        f = self.feeder()
        for source in ("site", "gateway"):
            for raw in (b'<html>unavailable</html>', b'{"events":', b'\xff', b'', b'null', b'[]'):
                with self.subTest(source=source, raw=raw):
                    self.assertEqual(f.request(source, lambda: (200, raw, {}))["status"], 0)
        f.data["cooldowns"]["gateway"] = {"until": 0, "delay": 300}
        self.assertEqual(f.request("gateway", lambda: (200, b'<html>', {}))["status"], 0)
        self.assertGreater(f.cooldown_left(), 299)  # A malformed probe cannot reopen traffic.
        self.assertEqual(f.request("site", lambda: (204, b'', {}))["status"], 204)
        self.assertEqual(f.request("site", lambda: (401, b'<html>', {}))["status"], 401)
        with self.assertRaises(F.CoolingDown):
            f.request("site", lambda: (429, b'<html>', {"Retry-After": "900"}))
        self.assertGreater(f.cooldown_left("site"), 899)

    def test_malformed_events_retry_twice_then_release(self):
        f = self.feeder()
        lane.FEEDER = f
        site = mock.Mock()
        site.post.return_value = 200, {"results": [{"seq": 1, "ok": True}]}
        polls = []

        def send(method, path, payload=None, **kw):
            if method == "POST":
                return 202, b'{"batch_id":"fixture"}', {}
            if method == "DELETE":
                return 202, b'{}', {}
            polls.append(path)
            return 200, b'<html>upstream unavailable</html>', {}

        with mock.patch.object(lane.LF, "_signed", side_effect=send), \
             mock.patch.object(f, "wait", return_value=True) as wait:
            self.assertEqual(lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, self.files(), stats(), "live"), "error")
        self.assertEqual(len(polls), 3)
        self.assertEqual(wait.call_count, 2)
        self.assertTrue(all(0 < c.args[0] <= f.cfg.backoff_max for c in wait.call_args_list))
        self.assertFalse(f.pending())

    def test_malformed_site_release_uses_bounded_transient_retries(self):
        f = self.feeder()
        send = mock.Mock(return_value=(200, b'{"results":', {}))
        with mock.patch.object(f, "wait", return_value=True) as wait:
            self.assertEqual(f.request("site", send, must=True)["status"], 0)
        self.assertEqual((send.call_count, wait.call_count), (8, 7))

    def test_schema_invalid_events_retry_twice_without_advancing(self):
        f = self.feeder()
        lane.FEEDER = f
        site = mock.Mock()
        site.post.return_value = 200, {"results": [{"seq": 1, "ok": True}]}
        bad = [{}, *({**events_body(), "events": value} for value in
                    (None, "unavailable", {}, [None], ["event"], [{}])),
               *({**events_body(), "next_after": value} for value in (None, True, "7", 1.5)),
               *({**events_body(), "batch_done": value} for value in (None, 0, "false"))]
        for key in events_body():
            bad.append({k: v for k, v in events_body().items() if k != key})
        for key in job_event():
            bad.append(events_body([{k: v for k, v in job_event().items() if k != key}], 99))
        for data in (None, [], "data", {**job_event()["data"], "result": []},
                     {**job_event()["data"], "id": []}):
            bad.append(events_body([{**job_event(), "data": data}], 99))
        for body in bad:
            with self.subTest(body=body):
                polls = []

                def send(method, path, payload=None, **kw):
                    if method == "POST":
                        return 202, b'{"batch_id":"fixture"}', {}
                    if method == "DELETE":
                        return 204, b'', {}
                    polls.append(path)
                    self.assertLessEqual(len(polls), 3)  # Fail a storm without hanging the suite.
                    return 200, json.dumps(body).encode(), {}

                with mock.patch.object(lane.LF, "_signed", side_effect=send), \
                     mock.patch.object(f.cfg.checks, "count", return_value=0), \
                     mock.patch.object(f, "wait", return_value=True) as wait:
                    self.assertEqual(lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40,
                                                     self.files(), stats(), "live"), "error")
                self.assertEqual((len(polls), wait.call_count), (3, 2))
                self.assertTrue(all("after=0&" in path for path in polls))
                self.assertTrue(all(0 < c.args[0] <= f.cfg.backoff_max for c in wait.call_args_list))
                self.assertFalse(f.pending())
                self.assertEqual(lane.EXIT["code"], 0)

    def test_events_validate_whole_page_before_results_and_reset(self):
        f = self.feeder()
        lane.FEEDER = f
        site = mock.Mock()
        site.post.side_effect = lambda b, **kw: (200, {"results": [
            {"seq": row["seq"], "credited": True, "ok": True}
            for row in b.get("files", b.get("results", []))]})
        mixed = events_body([job_event(), {"type": "job.done", "data": []}], 99)
        replies = iter([mixed, mixed, events_body([job_event()], 7), mixed, mixed,
                        events_body(next_after=7, batch_done=True)])
        polls = []

        def send(method, path, payload=None, **kw):
            if method == "POST":
                return 202, b'{"batch_id":"fixture"}', {}
            if method == "DELETE":
                return 204, b'', {}
            polls.append(path)
            return 200, json.dumps(next(replies)).encode(), {}

        st = stats()
        with mock.patch.object(lane.LF, "_signed", side_effect=send), \
             mock.patch.object(f, "wait", return_value=True) as wait, \
             mock.patch.object(lane, "verify_receipt", return_value=(True, "", {})):
            lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, self.files(2), st, "live")
        self.assertEqual((len(polls), wait.call_count), (6, 4))
        self.assertTrue(all("after=0&" in path for path in polls[:3]))
        self.assertTrue(all("after=7&" in path for path in polls[3:]))
        self.assertEqual((st["credited"], st["given_back"]), (1, 1))
        self.assertFalse(f.pending())

    def test_endpoint_schemas_validate_before_clearing_probe(self):
        f = self.feeder()
        lane.FEEDER = f
        site = lane.Site("https://site.invalid", "unused")
        cases = [
            ("site", "main_state", {"state": [], "acceptMode": "live"},
             {"state": {"commit": "a" * 40}, "acceptMode": "live"}),
            ("site", "main_state", {"state": {"commit": "a" * 40}, "acceptMode": []},
             {"state": {"commit": "a" * 40}, "acceptMode": "shadow"}),
            ("site", "claim", {"files": [{"seq": True}]}, {"files": self.files()}),
            ("site", "claim", {"files": [{"seq": 1}]}, {"files": []}),
            ("site", "renew", {"held": [True]}, {"held": []}),
            ("site", "renew", {"held": "1"}, {"held": [1]}),
            ("site", "report", {"results": "bad"}, {"results": [{"seq": 1, "ok": True}]}),
            ("site", "accept", {"results": [{"seq": [], "credited": True}]},
             {"results": [{"seq": 1, "credited": True}]}),
            ("gateway", "/v1/health", {}, {"running": 0, "workers": 4}),
            ("gateway", "/v1/capacity", {"room": True}, {"room": 4}),
            ("gateway", "/v1/capacity", {"room": 4, "key": {"room": "4"}},
             {"room": 4, "key": {"room": 2}, "queued_all": 0, "free_slots": 2}),
            ("gateway", "/v1/capacity", {"room": 4, "queued_all": []}, {"room": 4}),
            ("gateway", "/v1/batches", {"batch_id": "bad/id"}, {"batch_id": "fixture"}),
            ("gateway", "/v1/batches/fixture/renew", {"batch_id": "fixture", "lease_until": True},
             {"batch_id": "fixture", "lease_until": 2000}),
            ("gateway", "/v1/batches/fixture/events?after=0", {"events": "bad"},
             events_body([job_event()], 7)),
        ]
        for source, endpoint, bad, good in cases:
            with self.subTest(source=source, endpoint=endpoint, bad=bad):
                for body, expected in ((bad, 0), (good, 200)):
                    f.data["cooldowns"][source] = {"until": 0, "delay": 300}
                    with mock.patch.object(site, "_token", return_value=TOKEN), \
                         mock.patch.object(lane.OPENER, "open", return_value=Response(body)), \
                         mock.patch.object(lane.LF, "_signed", return_value=(200, json.dumps(body).encode(), {})):
                        if source == "site":
                            status, answer = site.post({"action": endpoint})
                        else:
                            method = "POST" if endpoint == "/v1/batches" or endpoint.endswith("/renew") else "GET"
                            result = f.gateway_call(lane.LF, method, endpoint)
                            status, answer = result["status"], result["body"]
                    self.assertEqual(status, expected)
                    if expected == 0:
                        self.assertIsNone(answer)
                        self.assertGreater(f.cooldown_left(source), 299)
                    else:
                        self.assertNotIn(source, f.data["cooldowns"])

    def test_malformed_batch_ack_retries_idempotently_before_counting(self):
        f = self.feeder()
        lane.FEEDER = f
        site = mock.Mock()
        site.post.return_value = 200, {"results": [{"seq": 1, "ok": True}]}
        submissions = []

        def send(method, path, payload=None, **kw):
            if method == "POST":
                self.assertEqual(f.cfg.checks.count(1, "live"), 0)
                self.assertIsNone(f.pending()[CLAIM]["batch"]["id"])
                submissions.append(payload)
                replies = [(200, {"batch_id": "bad/id"}), (202, {"batch_id": []}),
                           (202, {"batch_id": "fixture"})]
                status, body = replies[len(submissions) - 1]
                return status, json.dumps(body).encode(), {}
            if method == "DELETE":
                return 204, b'', {}
            return 200, json.dumps(events_body(batch_done=True)).encode(), {}

        with mock.patch.object(lane.LF, "_signed", side_effect=send), \
             mock.patch.object(f, "wait", return_value=True) as wait:
            lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, self.files(), stats(), "live")
        self.assertEqual((len(submissions), wait.call_count), (3, 2))
        self.assertTrue(all(payload == submissions[0] for payload in submissions))
        self.assertEqual(f.cfg.checks.count(1, "live"), 1)
        self.assertFalse(f.pending())

    def test_sibling_deletes_wait_for_local_probe_then_release(self):
        for stopping, limited in ((False, False), (True, False), (False, True), (True, True)):
            with self.subTest(stopping=stopping, limited=limited):
                lane.STOP.clear()
                lane.STOP_AT.update(t=None, budget=90)
                f = self.feeder()
                lane.FEEDER = f
                f.data["cooldowns"]["gateway"] = {"until": 0, "delay": 300}
                if stopping:
                    lane.STOP.set()
                entered, unblock = threading.Event(), threading.Event()
                waiting = [threading.Event() for _ in range(3)]
                calls, errors = [], []
                real_wait = f.wait
                site = mock.Mock()
                site.post.return_value = 200, {"results": [{"seq": 1, "ok": True}]}

                def wait(seconds, must=False):
                    self.assertLessEqual(seconds, 0.25)
                    waiting[int(threading.current_thread().name) - 1].set()
                    return real_wait(seconds, must)

                def send(method, path, payload=None, **kw):
                    self.assertEqual(method, "DELETE")
                    calls.append(path)
                    if len(calls) == 1:
                        entered.set()
                        self.assertTrue(unblock.wait(3))
                    return (429, b'{}', {}) if limited else (204, b'', {})

                def cleanup(claim):
                    try:
                        if lane.cancel_feeder_batch(claim):
                            lane.give_back(f.cfg, site, 1, claim, self.files(), [1], {}, set(), stats(), "live")
                    except F.CoolingDown:
                        if not limited:
                            errors.append("unexpected cooldown")
                    except BaseException as ex:
                        errors.append(type(ex).__name__)

                claims = [CLAIM[:-1] + str(n) for n in range(4)]
                for n, claim in enumerate(claims):
                    f.remember(claim, "live", [1])
                    f.batch(claim, {"id": f"b{n}", "commit": "a" * 40, "seqs": [1], "lease": 900,
                                    "try_timeout": 1800, "order_last": True, "counted": True})
                threads = [threading.Thread(target=cleanup, args=(claim,), name=str(n))
                           for n, claim in enumerate(claims)]
                with mock.patch.object(lane.LF, "_signed", side_effect=send), \
                     mock.patch.object(f, "wait", side_effect=wait):
                    threads[0].start()
                    try:
                        self.assertTrue(entered.wait(1))
                        for thread in threads[1:]:
                            thread.start()
                        self.assertTrue(all(event.wait(1) for event in waiting))
                        self.assertEqual(len(calls), 1)
                    finally:
                        unblock.set()
                        for thread in threads:
                            if thread.ident is not None:
                                thread.join(2)
                self.assertFalse(any(thread.is_alive() for thread in threads))
                self.assertFalse(errors)
                self.assertEqual(len(calls), 1 if limited else 4)
                self.assertEqual(len(f.pending()), 4 if limited else 0)
                self.assertEqual(site.post.call_count, 0 if limited else 4)
                self.assertEqual(lane.EXIT["code"], 0)
                f.close()
                Path(f.cfg.feeder_state).unlink()

    def test_sibling_give_backs_wait_for_local_probe_before_real_cooldown(self):
        for stopping, limited in ((False, False), (True, False), (True, True)):
            with self.subTest(stopping=stopping, limited=limited):
                lane.STOP.clear()
                lane.STOP_AT.update(t=None, budget=90)
                f = self.feeder()
                lane.FEEDER = f
                f.data["cooldowns"]["site"] = {"until": 0, "delay": 300}
                if stopping:
                    lane.STOP.set()
                entered, unblock, waiting = threading.Event(), threading.Event(), threading.Event()
                calls, errors = [], []
                site = mock.Mock()
                real_wait = f.wait

                def wait(seconds, must=False):
                    if "site" in f.probes:
                        self.assertLessEqual(seconds, 0.25)
                        waiting.set()
                    return real_wait(seconds, must)

                def post(b, **kw):
                    def send():
                        calls.append(b["claim"])
                        if len(calls) == 1:
                            entered.set()
                            self.assertTrue(unblock.wait(3))
                        return ((429, b'{}', {}) if limited else
                                (200, b'{"results":[{"seq":1,"ok":true}]}', {}))
                    ans = f.request("site", send, must=True)
                    return ans["status"], ans["body"]

                def release(claim):
                    try:
                        lane.give_back(f.cfg, site, 1, claim, self.files(), [1], {}, set(), stats(), "live")
                    except BaseException as ex:
                        errors.append(repr(ex))

                claims = [CLAIM[:-1] + str(n) for n in range(4)]
                for claim in claims:
                    f.remember(claim, "live", [1])
                site.post.side_effect = post
                threads = [threading.Thread(target=release, args=(c,)) for c in claims]
                with mock.patch.object(f, "wait", side_effect=wait):
                    threads[0].start()
                    try:
                        self.assertTrue(entered.wait(1))
                        for t in threads[1:]:
                            t.start()
                        self.assertTrue(waiting.wait(1))
                        self.assertEqual(len(calls), 1)
                    finally:
                        unblock.set()
                        for t in threads:
                            if t.ident is not None:
                                t.join(2)
                self.assertFalse(any(t.is_alive() for t in threads))
                self.assertFalse(errors)
                self.assertEqual(len(calls), 1 if limited else 4)
                self.assertEqual(len(f.pending()), 4 if limited else 0)
                f.close()
                Path(f.cfg.feeder_state).unlink()

    def test_first_batch_limit_or_stop_clears_intent_and_releases(self):
        for outcome in (429, 403, "stop"):
            with self.subTest(outcome=outcome):
                lane.STOP.clear()
                f = self.feeder()
                lane.FEEDER = f
                site = mock.Mock()
                site.post.return_value = 200, {"results": [{"seq": 1, "ok": True}]}

                def send(*args, **kw):
                    self.assertIsNone(f.pending()[CLAIM]["batch"]["id"])
                    if outcome == "stop":
                        lane.STOP.set()
                        raise F.Stopped()
                    return outcome, b'{"error":"rate_limited"}', {}

                with mock.patch.object(lane.LF, "_signed", side_effect=send) as signed, \
                     self.assertRaises(F.Stopped if outcome == "stop" else F.CoolingDown):
                    lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, self.files(), stats(), "live")
                self.assertEqual(signed.call_count, 1)
                self.assertEqual(site.post.call_args.args[0]["action"], "report")
                self.assertFalse(f.pending())
                self.assertEqual(f.cfg.checks.count(1, "live"), 0)
                self.assertEqual(lane.EXIT["code"], 0)
                self.assertEqual(lane.STOP.is_set(), outcome == "stop")
                f.close()
                f = self.feeder()
                self.assertFalse(f.pending())
                f.close()
                Path(f.cfg.feeder_state).unlink()

    def test_batch_limit_after_uncertain_attempt_retains_intent(self):
        f = self.feeder()
        lane.FEEDER = f
        site = mock.Mock()
        with mock.patch.object(lane.LF, "_signed", side_effect=[(503, b'{}', {}), (429, b'{}', {})]), \
             mock.patch.object(f, "wait", return_value=True), self.assertRaises(F.CoolingDown):
            lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, self.files(), stats(), "live")
        self.assertIsNone(f.pending()[CLAIM]["batch"]["id"])
        site.post.assert_not_called()
        self.assertEqual(lane.EXIT["code"], 3)

    def test_active_gateway_limits_preserve_results_and_do_not_stop_siblings(self):
        for phase, status in (("events", 429), ("renew", 429), ("events", 403)):
            with self.subTest(phase=phase, status=status):
                f = self.feeder(self.cfg(ACCEPT_LANE_LEASE="60"))
                lane.FEEDER = f
                now, actions, waits, polls = [1000.0], [], [], []
                sibling = CLAIM[:-1] + "8"
                f.remember(sibling, "live", [9])
                sibling_before = f.pending()[sibling]
                st = stats()
                site = mock.Mock()

                def post(b, **kw):
                    self.assertEqual(b["claim"], CLAIM)
                    actions.append(b["action"])
                    if b["action"] == "accept":
                        return 200, {"results": [{"seq": 1, "credited": True}]}
                    return 200, {"held": [2], "results": [{"seq": 2, "ok": True}]}

                def send(method, path, payload=None, **kw):
                    if path == "/v1/batches":
                        return 202, b'{"batch_id":"fixture"}', {}
                    if method == "DELETE":
                        actions.append("cancel")
                        return 202, b'{}', {}
                    if path.endswith("/renew"):
                        self.assertEqual(phase, "renew")
                        return status, b'{"error":"rate_limited"}', {}
                    polls.append(path)
                    if len(polls) == 1:
                        if phase == "renew":
                            now[0] += f.cfg.lease / 3 + 1
                        return 200, json.dumps(events_body([job_event()], 7)).encode(), {}
                    return status, b'{"error":"rate_limited"}', {}

                def wait(seconds, **kw):
                    self.assertFalse(lane.STOP.is_set())
                    self.assertEqual(lane.EXIT["code"], 0)
                    self.assertIn("accept", actions)
                    self.assertEqual(f.pending()[sibling], sibling_before)
                    self.assertEqual(f.request("site", lambda: (200, b'{}', {}))["status"], 200)
                    self.assertGreaterEqual(seconds, 300)
                    waits.append(seconds)
                    now[0] += seconds
                    return True

                site.post.side_effect = post
                with mock.patch.object(lane.time, "time", side_effect=lambda: now[0]), \
                     mock.patch.object(lane.LF, "_signed", side_effect=send), \
                     mock.patch.object(f, "wait", side_effect=wait), \
                     mock.patch.object(lane, "verify_receipt", return_value=(True, "", {})):
                    lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, self.files(2), st, "live")
                self.assertEqual(actions, ["accept", "renew", "cancel", "report"])
                self.assertEqual(len(waits), 1)
                self.assertEqual(len(polls), 1 if phase == "renew" else 2)
                self.assertEqual((st["credited"], st["given_back"]), (1, 1))
                self.assertEqual(f.pending(), {sibling: sibling_before})
                self.assertFalse(lane.STOP.is_set())
                self.assertEqual(lane.EXIT["code"], 0)
                f.close()
                Path(f.cfg.feeder_state).unlink()

    def test_active_cooldown_cleanup_bounds_recovery_renewals_and_honors_stop(self):
        f = self.feeder()
        lane.FEEDER = f
        now, waits = [1000.0], []
        site = mock.Mock()
        site.post.return_value = 200, {"held": [1]}

        def send(method, path, payload=None, **kw):
            if path == "/v1/batches":
                return 202, b'{"batch_id":"fixture"}', {}
            return 429, b'{}', {}

        def wait(seconds, **kw):
            waits.append(seconds)
            self.assertFalse(lane.STOP.is_set())
            self.assertEqual(f.pending()[CLAIM]["renew_until"], 1090)
            if len(waits) == 2:
                lane.STOP.set()
                return False
            now[0] += seconds
            return True

        with mock.patch.object(lane.time, "time", side_effect=lambda: now[0]), \
             mock.patch.object(lane.LF, "_signed", side_effect=send), \
             mock.patch.object(f, "wait", side_effect=wait):
            self.assertEqual(lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, self.files(), stats(), "live"), "error")
        self.assertEqual(waits, [300, 600])
        self.assertEqual([c.args[0]["action"] for c in site.post.call_args_list], ["renew"])
        self.assertEqual(f.pending()[CLAIM]["batch"]["id"], "fixture")
        self.assertEqual(lane.EXIT["code"], 3)

    def test_cancel_limit_is_retried_if_sibling_clears_gate_before_cleanup_wait(self):
        f = self.feeder()
        lane.FEEDER = f
        site = mock.Mock()
        site.post.return_value = 200, {"held": [1], "results": [{"seq": 1, "ok": True}]}
        real_gateway = lane.gateway_call

        def gateway(method, *args, **kw):
            answer = real_gateway(method, *args, **kw)
            if method == "DELETE" and answer.get("rate_limited"):
                # A sibling's successful probe clears the gate just after this
                # cancellation observes it. The response still requires retry.
                f.data["cooldowns"].pop("gateway")
            return answer

        def send(method, path, payload=None, **kw):
            if path == "/v1/batches":
                return 202, b'{"batch_id":"fixture"}', {}
            return (202, b'{}', {}) if method == "DELETE" else (429, b'{}', {})

        def wait(seconds, **kw):
            self.assertFalse(lane.STOP.is_set())
            return True

        with mock.patch.object(lane.LF, "_signed", side_effect=send), \
             mock.patch.object(lane, "gateway_call", side_effect=gateway), \
             mock.patch.object(f, "wait", side_effect=wait) as waited:
            self.assertEqual(lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, self.files(), stats(), "live"), "error")
        waited.assert_called_once()
        self.assertFalse(f.pending())
        self.assertFalse(lane.STOP.is_set())
        self.assertEqual(lane.EXIT["code"], 0)

    def test_recovery_does_not_replay_site_claim_during_gateway_cooldown(self):
        f = self.feeder()
        lane.FEEDER = f
        f.remember(CLAIM, "live", [1])
        f.batch(CLAIM, {"id": None, "commit": "a" * 40, "seqs": [1], "lease": 900,
                        "try_timeout": 1800, "order_last": True, "counted": False})
        f.data["cooldowns"]["gateway"] = {"until": time.time() + 300, "delay": 300}
        site = mock.Mock()
        site.post.return_value = 200, {"held": [1]}
        with mock.patch.object(lane.LF, "_signed") as send:
            self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
        send.assert_not_called()
        self.assertEqual([c.args[0]["action"] for c in site.post.call_args_list], ["renew"])

    def test_startup_recovery_waits_for_persisted_cooldown(self):
        cfg = self.cfg(OMA_ACCEPT_LANE_BACKOFF_BASE="1", OMA_ACCEPT_LANE_BACKOFF_MAX="2")
        f = self.feeder(cfg)
        f.remember(CLAIM, "live", [1])
        f.data["cooldowns"]["gateway"] = {"until": time.time() + 300, "delay": 300}
        f._save()
        f.close()
        waits = []

        def wait(feeder, seconds, **kw):
            waits.append(seconds)
            lane.STOP.set()
            return False

        with mock.patch.dict(os.environ, {"ACCEPT_LANE_ENABLED": "1"}), \
             mock.patch.object(lane, "config", return_value=cfg), \
             mock.patch.object(lane, "Site"), \
             mock.patch.object(lane, "recover_claims", return_value=False) as recover, \
             mock.patch.object(F.Feeder, "wait", wait):
            self.assertEqual(lane.main(["--loop"]), 3)
        self.assertEqual(recover.call_count, 2)  # Startup, then the bounded exit cleanup pass.
        self.assertEqual(len(waits), 1)
        self.assertGreater(waits[0], 299)

    def test_concurrent_stats_and_status_writes_are_serialized_and_atomic(self):
        cfg = self.cfg(ACCEPT_LANE_STATUS_FILE=str(self.directory / "status.json"))
        st, temps, errors = stats(), [], []
        barrier = threading.Barrier(8)
        replace = os.replace
        def recording_replace(src, dst):
            self.assertNotEqual(src, cfg.status_file + ".tmp")
            temps.append(src)
            self.assertIsInstance(json.loads(Path(src).read_text()), dict)
            replace(src, dst)
        site = lane.Site("https://site.invalid", "unused", st)
        def worker():
            try:
                barrier.wait(3)
                for _ in range(10):
                    lane.give_back(cfg, site, 1, CLAIM, [], [], {}, {1}, st, "live")
                    site._on_429("report", {})
            except BaseException as ex:
                errors.append(type(ex).__name__)
        with mock.patch.object(lane.FEEDER_LIB.os, "replace", side_effect=recording_replace):
            threads = [threading.Thread(target=worker) for _ in range(8)]
            for t in threads:
                t.start()
            for t in threads:
                t.join(5)
                self.assertFalse(t.is_alive())
        lane.write_status(cfg, st)
        self.assertFalse(errors)
        self.assertEqual((st["credited"], st["site_429"]), (80, 80))
        self.assertEqual(len(set(temps)), 80)
        self.assertEqual(json.loads(Path(cfg.status_file).read_text())["credited"], 80)

    def test_legacy_clamp_and_output_unchanged(self):
        cfg = self.cfg(loop=False, ACCEPT_LANE_INFLIGHT="9")
        self.assertEqual(cfg.inflight, 1)
        self.assertTrue(self.output.getvalue().endswith("ACCEPT_LANE_INFLIGHT ignored: one claim in flight\n"))

    def test_key_mode_defaults_without_loop(self):
        cfg = self.cfg(loop=False, OMA_ACCEPT_LANE_KEYS="1")
        self.assertEqual((cfg.inflight, cfg.idle_only, cfg.order_last), (4, True, True))
        self.assertFalse(cfg.loop)
        self.assertIsNone(lane.FEEDER)

    def test_key_mode_defaults_with_loop(self):
        cfg = self.cfg(OMA_ACCEPT_LANE_KEYS="1")
        self.assertEqual((cfg.inflight, cfg.idle_only, cfg.order_last), (4, True, True))

    def test_explicit_settings(self):
        for loop in (False, True):
            cfg = self.cfg(loop=loop, OMA_ACCEPT_LANE_KEYS="1", OMA_ACCEPT_LANE_INFLIGHT="7",
                           OMA_ACCEPT_LANE_IDLE_ONLY="0", OMA_ACCEPT_LANE_ORDER="normal")
            self.assertEqual((cfg.inflight, cfg.idle_only, cfg.order_last), (7, False, False))

    def test_new_settings_require_opt_in(self):
        self.assertIsNone(configure(self.directory, OMA_ACCEPT_LANE_INFLIGHT="4"))
        self.assertIsNone(configure(self.directory, OMA_ACCEPT_LANE_MAX_HELD="800"))

    def test_opt_in_honors_existing_conservative_settings(self):
        cfg = self.cfg(OMA_ACCEPT_LANE_KEYS="1", ACCEPT_LANE_INFLIGHT="1", ACCEPT_LANE_IDLE_ONLY="1")
        self.assertEqual((cfg.inflight, cfg.idle_only), (1, True))
        cfg = self.cfg(ACCEPT_LANE_INFLIGHT="3", OMA_ACCEPT_LANE_INFLIGHT="3", ACCEPT_LANE_IDLE_ONLY="0")
        self.assertEqual((cfg.inflight, cfg.idle_only), (3, False))

    def test_opt_in_rejects_invalid_or_conflicting_aliases(self):
        for values in ({"ACCEPT_LANE_INFLIGHT": "bad"}, {"ACCEPT_LANE_IDLE_ONLY": "2"},
                       {"ACCEPT_LANE_INFLIGHT": "1", "OMA_ACCEPT_LANE_INFLIGHT": "4"},
                       {"ACCEPT_LANE_IDLE_ONLY": "1", "OMA_ACCEPT_LANE_IDLE_ONLY": "0"}):
            self.assertIsNone(configure(self.directory, loop=True, **values))

    def test_setting_validation_never_clamps_or_echoes_values(self):
        invalid = {
            "OMA_ACCEPT_LANE_INFLIGHT": ("", "0", "33", "-1", "1.5", " 4", TOKEN),
            "OMA_ACCEPT_LANE_MAX_HELD": ("", "0", "5001", "-1", "1.5", " 800", TOKEN),
            "OMA_ACCEPT_LANE_KEYS": ("", "true", "2", TOKEN),
            "OMA_ACCEPT_LANE_IDLE_ONLY": ("", "-1", "2", "yes", TOKEN),
            "OMA_ACCEPT_LANE_ORDER": ("", "first", "LAST", TOKEN),
            "OMA_ACCEPT_LANE_BACKOFF_BASE": ("", "0", "3601", TOKEN),
            "OMA_ACCEPT_LANE_BACKOFF_MAX": ("", "0", "4", "3601", TOKEN),
        }
        for name, values in invalid.items():
            for value in values:
                with self.subTest(name=name, value_index=values.index(value)):
                    self.assertIsNone(configure(self.directory, loop=True, **{name: value}))
        self.assertNotIn(TOKEN, self.output.getvalue())

    def test_loop_requires_durable_state(self):
        for value in ("", "relative", str(self.directory / "absent")):
            self.assertIsNone(configure(self.directory, loop=True, ACCEPT_LANE_STATE_DIR=value))

    def test_loop_conflicts_with_once(self):
        self.assertIsNone(configure(self.directory, loop=True, ACCEPT_LANE_ONCE="1"))

    def test_path_validation(self):
        for value in ("", "relative", str(self.directory), str(self.directory / "absent/beat"),
                      str(self.directory / "feeder.json"), str(self.directory / "site.key")):
            self.assertIsNone(configure(self.directory, loop=True, OMA_ACCEPT_LANE_HEARTBEAT_FILE=value))
        cfg = self.cfg(OMA_ACCEPT_LANE_HEARTBEAT_FILE=str(self.directory / "custom.json"),
                       OMA_ACCEPT_LANE_STOP_FILE=str(self.directory / "custom-stop"))
        self.assertEqual(cfg.stop_file, str(self.directory / "custom-stop"))

    def test_backoff_bounds_and_cap(self):
        for failures in range(1, 100):
            ceiling = min(60, 5 * 2 ** min(failures - 1, 20))
            for _ in range(10):
                self.assertTrue(ceiling / 2 <= F.backoff(5, 60, failures) <= ceiling)

    def test_loop_backoff_resets_after_work(self):
        cfg = self.cfg()
        f = self.feeder(cfg)
        lane.FEEDER = f
        waits = []
        outcomes = iter(("idle", "error", "busy", "idle"))

        def work(*args):
            result = next(outcomes)
            if len([w for w in waits if w > 0]) == 2 and result == "idle":
                lane.STOP.set()
            return result

        with mock.patch.object(lane, "run_claim", side_effect=work), \
             mock.patch.object(f, "wait", side_effect=lambda w: waits.append(w) or True), \
             mock.patch.object(lane.FEEDER_LIB.random, "uniform", side_effect=lambda lo, hi: hi):
            lane.slot_loop(cfg, None, 1, stats())
        self.assertEqual([w for w in waits if w > 0], [5, 10, 5])

    def test_429_cooldown_survives_restart_and_caps(self):
        cfg = self.cfg()
        now = [1000.0]
        send = mock.Mock(return_value=(429, b'{}', {}))
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder(cfg)
            with self.assertRaises(F.CoolingDown):
                f.request("site", send)
            self.assertEqual(f.data["cooldowns"]["site"], {"until": 1300, "delay": 300})
            f.close()
            f = self.feeder(cfg)
            now[0] = 1299
            with self.assertRaises(F.CoolingDown):
                f.request("site", send)
            self.assertEqual(send.call_count, 1)
            for instant in (1300, 1900, 2500):
                now[0] = instant
                with self.assertRaises(F.CoolingDown):
                    f.request("site", send)
                self.assertEqual(f.data["cooldowns"]["site"], {"until": instant + 600, "delay": 600})
            self.assertEqual(send.call_count, 4)

    def test_probe_reservation_is_persisted_before_send(self):
        f = self.feeder()
        f.data["cooldowns"]["site"] = {"until": 0, "delay": 300}

        def send():
            persisted = json.loads(Path(f.cfg.feeder_state).read_text())
            self.assertGreater(persisted["cooldowns"]["site"]["until"], time.time() + 299)
            return 200, b'{}', {}

        f.request("site", send)
        self.assertEqual(f.data["cooldowns"], {})

    def test_concurrent_slots_make_only_one_probe(self):
        f = self.feeder()
        f.data["cooldowns"]["site"] = {"until": 0, "delay": 300}
        send = mock.Mock(return_value=(429, b'{}', {}))
        barrier = threading.Barrier(8)
        errors = []

        def call():
            try:
                barrier.wait(timeout=3)
                with self.assertRaises(F.CoolingDown):
                    f.request("site", send)
            except BaseException as ex:
                errors.append(type(ex).__name__)

        threads = [threading.Thread(target=call) for _ in range(8)]
        for t in threads:
            t.start()
        for t in threads:
            t.join(timeout=4)
            self.assertFalse(t.is_alive())
        self.assertEqual(send.call_count, 1)
        self.assertFalse(errors)

    def test_403_rate_and_secondary_limits(self):
        for body in ({"error": "rate_limited"}, {"message": "You exceeded a secondary rate limit"},
                     {"message": "abuse detection mechanism"}):
            self.assertTrue(F.rate_limited(403, {}, body))
        self.assertTrue(F.rate_limited(403, {"X-RateLimit-Remaining": "0"}, {}))
        self.assertFalse(F.rate_limited(403, {}, {"error": "lane_action_refused"}))
        f = self.feeder()
        with self.assertRaises(F.CoolingDown):
            f.request("site", lambda: (403, b'{"message":"secondary rate limit"}', {}))
        self.assertGreater(f.cooldown_left(), 299)

    def test_retry_after_seconds_date_and_body_not_capped(self):
        for status, headers, body in (
                (429, {"Retry-After": "1200"}, {}),
                (403, {"Retry-After": "Thu, 01 Jan 1970 00:36:40 GMT"}, {}),
                (429, {}, {"retry_after": 1200}),
                (403, {"X-RateLimit-Remaining": "0", "X-RateLimit-Reset": "2200"}, {})):
            with self.subTest(status=status, headers=headers):
                f = self.feeder()
                with mock.patch.object(F.time, "time", return_value=1000), self.assertRaises(F.CoolingDown):
                    f.request("gateway", lambda: (status, json.dumps(body).encode(), headers))
                self.assertEqual(f.data["cooldowns"]["gateway"]["until"], 2200)
                f.close()
                Path(f.cfg.feeder_state).unlink()

    def test_http_error_retry_after_header(self):
        import urllib.error
        f = self.feeder()
        headers = email.message.Message()
        headers["Retry-After"] = "900"
        error = urllib.error.HTTPError("https://fixture.invalid", 429, "fixture", headers, io.BytesIO(b'{}'))
        with self.assertRaises(F.CoolingDown):
            f.request("site", mock.Mock(side_effect=error))
        self.assertGreater(f.cooldown_left(), 899)

    def test_stop_does_not_shorten_cooldown_to_retry_release(self):
        f = self.feeder()
        lane.STOP.set()
        send = mock.Mock(return_value=(429, b'{}', {"Retry-After": "1200"}))
        self.assertEqual(f.request("site", send, must=True)["status"], 429)
        self.assertEqual(send.call_count, 1)
        self.assertGreater(f.cooldown_left(), 1199)

    def test_rate_limited_403_cleanup_is_not_an_auth_refusal(self):
        f = self.feeder()
        lane.FEEDER = f
        site = lane.Site("https://site.invalid", "unused")
        lane.STOP.set()
        with mock.patch.object(site, "_token", return_value=TOKEN), \
             mock.patch.object(lane.OPENER, "open", return_value=Response({"error": "secondary_rate_limit"}, 403)):
            status, _ = site.post({"action": "report"}, must=True)
        self.assertEqual(status, 403)
        self.assertGreater(f.cooldown_left(), 299)

    def test_auth_refusals_still_raise_without_cooldown(self):
        f = self.feeder()
        lane.FEEDER = f
        site = lane.Site("https://site.invalid", "unused")
        for status in (401, 403):
            with mock.patch.object(site, "_token", return_value=TOKEN), \
                 mock.patch.object(lane.OPENER, "open", return_value=Response({"error": "lane_action_refused"}, status)), \
                 self.assertRaises(lane.SiteRefused) as error:
                site.post({"action": "claim"})
            self.assertEqual(error.exception.status, status)
        self.assertEqual(f.data["cooldowns"], {})

    def test_corrupt_state_refuses_start(self):
        cfg = self.cfg()
        for value in ("invalid", '{"cooldowns":{},"pending":[]}',
                      '{"cooldowns":{"site":{"until":NaN,"delay":300}},"pending":{}}'):
            Path(cfg.feeder_state).write_text(value)
            with self.assertRaises((ValueError, AttributeError)):
                F.Feeder(cfg, lane.STOP, lane.stop_left, lane.log)

    def test_process_lock_prevents_duplicate_feeder(self):
        f = self.feeder()
        with self.assertRaises(BlockingIOError):
            F.Feeder(f.cfg, lane.STOP, lane.stop_left, lane.log)

    def test_heartbeat_atomic_contents_and_refresh(self):
        f = self.feeder()
        with mock.patch.object(F.os, "replace", wraps=F.os.replace) as replace:
            f.heartbeat(state="backoff", result="idle", force=True)
        heartbeat = json.loads(Path(f.cfg.heartbeat_file).read_text())
        self.assertEqual(set(heartbeat), {"time", "pid", "state", "last_result", "pending_claims"})
        self.assertEqual((heartbeat["pid"], heartbeat["state"], heartbeat["last_result"]), (os.getpid(), "backoff", "idle"))
        self.assertRegex(heartbeat["time"], r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$")
        replace.assert_called_once()
        self.assertEqual(Path(f.cfg.heartbeat_file).stat().st_mode & 0o777, 0o600)
        self.assertFalse(list(self.directory.glob(".feeder-*")))
        with mock.patch.object(F.time, "time", return_value=time.time() + 11):
            f.heartbeat()
        self.assertNotEqual(json.loads(Path(f.cfg.heartbeat_file).read_text())["time"], heartbeat["time"])

    def test_stop_file_interrupts_sleep(self):
        f = self.feeder()
        timer = threading.Timer(0.05, Path(f.cfg.stop_file).touch)
        timer.start()
        start = time.monotonic()
        self.assertFalse(f.wait(600))
        timer.join()
        self.assertLess(time.monotonic() - start, 1)
        self.assertTrue(lane.STOP.is_set())

    def test_existing_stop_file_prevents_any_request(self):
        cfg = self.cfg()
        Path(cfg.stop_file).touch()
        with mock.patch.object(lane, "config", return_value=cfg), \
             mock.patch.dict(os.environ, {"ACCEPT_LANE_ENABLED": "1"}), \
             mock.patch.object(lane, "run_claim") as claim:
            self.assertEqual(lane.main(["--loop"]), 0)
        claim.assert_not_called()

    def test_heartbeat_refreshed_during_sleep(self):
        f = self.feeder()
        f.last_beat = 0
        with mock.patch.object(f, "heartbeat", wraps=f.heartbeat) as beat:
            self.assertTrue(f.wait(0.01))
        self.assertGreaterEqual(beat.call_count, 2)
        self.assertGreater(f.last_beat, 0)

    def test_heartbeat_failure_stops_wait(self):
        f = self.feeder()
        f.last_beat = 0
        with mock.patch.object(F, "atomic_json", side_effect=OSError("fixture")):
            self.assertFalse(f.wait(100))
        self.assertTrue(f.failed)
        self.assertTrue(lane.STOP.is_set())

    def test_storage_failure_does_not_prevent_http_release(self):
        f = self.feeder()
        lane.FEEDER = f
        f.remember(CLAIM, "live", [1])
        site = mock.Mock()
        site.post.return_value = 200, {"results": [{"seq": 1, "ok": True}]}
        with mock.patch.object(F, "atomic_json", side_effect=OSError("fixture")):
            lane.give_back(f.cfg, site, 1, CLAIM, [{"seq": 1}], [1], {}, set(), stats(), "live")
        self.assertEqual(site.post.call_args.args[0]["action"], "report")
        self.assertTrue(f.failed)
        self.assertTrue(lane.STOP.is_set())

    def test_stop_checked_between_claim_items(self):
        f = self.feeder()
        lane.FEEDER = f

        class StopContent(str):
            def encode(self, *args, **kwargs):
                Path(f.cfg.stop_file).touch()
                return super().encode(*args, **kwargs)

        files = [{"seq": n, "path": f"proofs/fixture{n}.lean", "content": StopContent("fixture"),
                  "gitBlob": lane.git_blob(b"fixture")} for n in (1, 2)]
        site = mock.Mock()
        site.post.return_value = 200, {"results": [{"seq": n, "ok": True} for n in (1, 2)]}
        with mock.patch.object(lane.LF, "_signed") as send, self.assertRaises(F.Stopped):
            lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, files, stats(), "live")
        send.assert_not_called()
        self.assertEqual(len(site.post.call_args.args[0]["results"]), 2)
        self.assertFalse(f.pending())

    def test_persisted_claim_recovery_retains_unacknowledged_receipts(self):
        f = self.feeder()
        f.remember(CLAIM, "live", [1, 2])
        f.close()
        f = self.feeder()
        lane.FEEDER = f
        site = mock.Mock()
        site.post.side_effect = [(200, {"held": [2]}), (200, {"results": [{"seq": 2, "ok": True}]})]
        self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
        self.assertEqual([x["seq"] for x in site.post.call_args.args[0]["results"]], [1, 2])
        self.assertEqual(f.pending()[CLAIM]["seqs"], [1])
        f.close()
        f = self.feeder()
        lane.FEEDER = f
        site.post.side_effect = [(200, {"held": []}), (200, {"results": [{"seq": 1, "ok": True}]})]
        self.assertTrue(lane.recover_claims(f.cfg, site, stats()))
        self.assertEqual([x["seq"] for x in site.post.call_args.args[0]["results"]], [1])
        self.assertFalse(f.pending())

    def test_lost_claim_response_recovered_from_intent(self):
        f = self.feeder()
        f.remember(CLAIM, "shadow", [], uncertain=True)
        lane.FEEDER = f
        site = mock.Mock()
        site.post.side_effect = [(200, {"held": [7]}), (200, {"results": [{"seq": 7, "ok": True}]})]
        self.assertFalse(lane.recover_claims(f.cfg, site, stats()))
        self.assertEqual([x["seq"] for x in site.post.call_args.args[0]["results"]], [7])
        self.assertIn(CLAIM, f.pending())

    def test_no_secrets_in_logs_or_persisted_state(self):
        cfg = self.cfg(OMA_ACCEPT_LANE_KEYS="1")
        f = self.feeder(cfg)
        with self.assertRaises(F.CoolingDown):
            f.request("site", lambda: (429, json.dumps({"error": TOKEN, "message": SECRET}).encode(), {}))
        lane.log("refusal: " + lane.safe(TOKEN) + " " + SECRET)
        f.request("gateway", mock.Mock(side_effect=OSError(TOKEN + SECRET)))
        text = self.output.getvalue() + Path(cfg.feeder_state).read_text() + Path(cfg.heartbeat_file).read_text()
        self.assertNotIn(TOKEN, text)
        self.assertNotIn(SECRET, text)
        self.assertNotIn(TOKEN[:20], text)

    def test_inflight_n_respected_through_claim_lifecycle(self):
        cfg = self.cfg(OMA_ACCEPT_LANE_KEYS="1", OMA_ACCEPT_LANE_INFLIGHT="3")
        active = peak = count = 0
        lock, barrier = threading.Lock(), threading.Barrier(3)
        site = mock.Mock()

        def post(body, **kwargs):
            nonlocal count
            if body["action"] == "main_state":
                return 200, {"state": {"commit": "a" * 40}, "acceptMode": "live"}
            self.assertEqual(body["action"], "claim")
            count += 1
            return 200, {"files": [{"seq": count}]}

        def check(cfg, site, slot, claim, commit, files, st, mode):
            nonlocal active, peak
            with lock:
                active += 1
                peak = max(peak, active)
            barrier.wait(timeout=5)
            lane.FEEDER.remember(claim, mode, [])
            lane.FEEDER.released(claim, [])
            lane.STOP.set()
            with lock:
                active -= 1
            return "busy"

        real_wait = lane.FEEDER_LIB.Feeder.wait
        site.post.side_effect = post
        with mock.patch.object(lane, "config", return_value=cfg), \
             mock.patch.dict(os.environ, {"ACCEPT_LANE_ENABLED": "1"}), \
             mock.patch.object(lane, "Site", return_value=site), \
             mock.patch.object(lane, "gateway_call", return_value={"status": 200, "body": {"room": 10, "queued_all": 0, "free_slots": 10}}), \
             mock.patch.object(lane, "check_claim", side_effect=check), \
             mock.patch.object(lane.FEEDER_LIB.Feeder, "wait", lambda f, s, must=False: True if s == 5 else real_wait(f, s, must)):
            self.assertEqual(lane.main(["--loop"]), 0)
        self.assertEqual((count, peak, active), (3, 3, 0))

    def test_legacy_cycle_matches_base_byte_for_byte(self):
        source = subprocess.run(["git", "show", "dc3e425:tools/accept_lane.py"], cwd=ROOT,
                                env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
                                capture_output=True, text=True, check=True).stdout
        import types
        baseline = types.ModuleType("baseline")
        baseline.__file__ = str(ROOT / "tools/accept_lane.py")
        exec(compile(source, baseline.__file__, "exec"), baseline.__dict__)
        cfg = self.cfg(loop=False)

        def run(module):
            calls, out = [], io.StringIO()
            cfg.checks, cfg.syncs = module.Checks(""), module.Checks("", "syncs.json")
            site = mock.Mock()
            site.post.side_effect = [(200, {"state": {"commit": "a" * 40}, "acceptMode": "live"}),
                                     (200, {"files": [{"seq": 1, "path": "proofs/fixture.lean", "content": "fixture",
                                                       "gitBlob": module.git_blob(b"fixture")}]}),
                                     (200, {"results": [{"seq": 1, "ok": True}]})]

            def gateway(method, path, payload=None, **kw):
                calls.append((method, path, payload, kw))
                if method == "POST":
                    return {"status": 202, "body": {"batch_id": "fixture"}}
                if "/events?" in path:
                    return {"status": 200, "body": {"batch_done": True}}
                return {"status": 200, "body": {"room": 10, "queued_all": 0, "free_slots": 10}}

            with contextlib.redirect_stdout(out), mock.patch.object(module.LF, "call", side_effect=gateway), \
                 mock.patch.object(module.secrets, "token_hex", return_value="01234567"), \
                 mock.patch.object(module.time, "strftime", return_value="20261223120000"):
                result = module.run_claim(cfg, site, 1, stats())
            return result, out.getvalue(), calls, site.post.call_args_list

        self.assertEqual(run(baseline), run(lane))

    def test_order_defaults_last_and_explicit_normal_omits_field(self):
        for key_mode, order in (("0", None), ("1", None), ("1", "normal")):
            cfg = self.cfg(loop=False, OMA_ACCEPT_LANE_KEYS=key_mode,
                           **({"OMA_ACCEPT_LANE_ORDER": order} if order else {}))
            sent = []

            def gateway(method, path, payload=None, **kw):
                if method == "POST":
                    sent.append(payload)
                    return {"status": 202, "body": {"batch_id": "fixture"}}
                return {"status": 200, "body": {"batch_done": True}}

            site = mock.Mock()
            site.post.return_value = (200, {"results": [{"seq": 1, "ok": True}]})
            files = [{"seq": 1, "path": "proofs/fixture.lean", "content": "fixture", "gitBlob": lane.git_blob(b"fixture")}]
            with mock.patch.object(lane, "gateway_call", side_effect=gateway):
                lane.check_claim(cfg, site, 1, CLAIM, "a" * 40, files, stats(), "live")
            if order == "normal":
                self.assertNotIn("order", sent[0]["files"][0])
            else:
                self.assertEqual(sent[0]["files"][0]["order"], lane.ORDER_LAST)

    def child_stop(self, mechanism):
        proc = subprocess.Popen([sys.executable, "-I", __file__, "--child", str(self.directory), mechanism],
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        def cleanup():
            if proc.poll() is None:
                proc.kill()
            proc.communicate()
        self.addCleanup(cleanup)
        ready = self.directory / "ready"
        end = time.monotonic() + 8
        while not ready.exists() and proc.poll() is None and time.monotonic() < end:
            time.sleep(0.02)
        self.assertTrue(ready.exists(), "stub child did not reach the in-flight item")
        if mechanism == "stop":
            (self.directory / "STOP").touch()
        else:
            proc.send_signal(signal.SIGKILL if mechanism == "kill" else signal.SIGTERM)
        stdout, stderr = proc.communicate(timeout=8)
        self.assertEqual(proc.returncode, -signal.SIGKILL if mechanism == "kill" else 3 if mechanism == "limited" else 0, stderr)
        self.assertNotIn(TOKEN, stdout + stderr)
        self.assertNotIn(SECRET, stdout + stderr)
        records = [json.loads(s) for s in (self.directory / "calls.jsonl").read_text().splitlines()]
        actions = [r["action"] for r in records]
        self.assertEqual(actions.count("claim"), 1)
        if mechanism == "kill":
            self.assertNotIn("cancel", actions)
            self.assertNotIn("report", actions)
            f = self.feeder(self.cfg(OMA_ACCEPT_LANE_KEYS="1", OMA_ACCEPT_LANE_INFLIGHT="1"))
            lane.FEEDER = f
            self.assertEqual(f.data["restart"]["failures"], 1)
            self.assertEqual(f.held_count(), 1)
            site = mock.Mock()
            site.post.side_effect = [(200, {"held": [1]}), (200, {"results": [{"seq": 1, "ok": True}]})]
            with mock.patch.object(lane, "gateway_call", return_value={"status": 204}) as gateway:
                self.assertTrue(lane.recover_claims(f.cfg, site, stats()))
            self.assertEqual(gateway.call_args.args[:2], ("DELETE", "/v1/batches/fixture"))
            self.assertEqual([c.args[0]["action"] for c in site.post.call_args_list], ["renew", "report"])
            self.assertGreater(f.restart_left(), 0)
            return
        self.assertEqual(actions.count("report"), 1)
        self.assertLess(actions.index("cancel"), actions.index("report"))
        heartbeat = json.loads((self.directory / "heartbeat.json").read_text())
        self.assertEqual(heartbeat["state"], "stopped")
        self.assertEqual(heartbeat["pending_claims"], int(mechanism == "limited"))
        if mechanism == "limited":
            self.assertIn("recovery required", stdout)

    def test_stop_file_cancels_before_releasing_inflight(self):
        self.child_stop("stop")

    def test_sigterm_cancels_before_releasing_inflight(self):
        self.child_stop("signal")

    def test_sigterm_rate_limited_release_is_journaled_not_abandoned(self):
        self.child_stop("limited")

    def test_sigkill_retains_journal_for_release_before_restart_backoff(self):
        self.child_stop("kill")


def child(directory, mechanism):
    cfg = configure(directory, loop=True, OMA_ACCEPT_LANE_KEYS="1", OMA_ACCEPT_LANE_INFLIGHT="1")
    directory = Path(directory)

    def record(action):
        with (directory / "calls.jsonl").open("a") as f:
            f.write(json.dumps({"action": action}) + "\n")

    def site_open(req, **kwargs):
        body = json.loads(req.data)
        action = body["action"]
        record(action)
        if action == "main_state":
            return Response({"state": {"commit": "a" * 40}, "acceptMode": "live"})
        if action == "claim":
            return Response({"files": [{"seq": 1, "path": "proofs/fixture.lean", "content": "fixture",
                                        "gitBlob": lane.git_blob(b"fixture")}]})
        if action == "report":
            if mechanism == "limited":
                return Response({"error": "rate_limited"}, 429)
            return Response({"results": [{"seq": 1, "ok": True}]})
        raise AssertionError("unexpected site action")

    def gateway(method, path, payload=None, timeout=90):
        if path == "/v1/health":
            return 200, b'{"running":0,"workers":4}', {}
        if path == "/v1/capacity":
            return 200, b'{"room":4,"queued_all":0,"free_slots":4}', {}
        if method == "DELETE":
            record("cancel")
            return 204, b'{}', {}
        if method == "POST":
            return 202, b'{"batch_id":"fixture"}', {}
        (directory / "ready").touch()
        while not lane.STOP.wait(0.02):
            pass
        return 200, json.dumps(events_body()).encode(), {}

    with mock.patch.object(lane, "config", return_value=cfg), \
         mock.patch.dict(os.environ, {"ACCEPT_LANE_ENABLED": "1"}), \
         mock.patch.object(lane.Site, "_token", return_value=TOKEN), \
         mock.patch.object(lane.OPENER, "open", side_effect=site_open), \
         mock.patch.object(lane.LF, "_signed", side_effect=gateway):
        return lane.main(["--loop"])


if __name__ == "__main__":
    if sys.argv[1:2] == ["--child"]:
        sys.exit(child(*sys.argv[2:]))
    unittest.main()
