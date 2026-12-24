"""Opt-in box feeder support; no authentication policy or receipt verification lives here.

Only --loop uses the runtime. All persisted data is scheduling metadata and claim/receipt
identifiers, never credentials, submitted content, responses or exception messages.
"""
import copy
import email.utils
import fcntl
import http.client
import json
import math
import os
import random
import re
import tempfile
import threading
import time
import urllib.error

# The site fixes claim_until from the request's start, including late assignments
# (queue/route.ts and SubmitStore.claim/renew). Allow the full HTTP timeout too.
SITE_LEASE = 3600
SITE_TIMEOUT = 60
ABANDON_WINDOW = 96 * 3600
ABANDON_LIMIT = 2


class CoolingDown(Exception):
    pass


class Stopped(Exception):
    pass


def settings(c, env, loop, state_dir):
    """Strict settings for the opt-in path. Errors name the variable, never its value."""
    def integer(name, default, lo, hi, alias=None):
        values = []
        for key in (name, alias):
            if key is None or key not in env:
                continue
            value = env[key]
            if not re.fullmatch(r"[0-9]{1,7}", value) or not lo <= int(value) <= hi:
                raise ValueError(f"{key}: integer {lo}..{hi} required")
            values.append(int(value))
        if len(set(values)) > 1:
            raise ValueError(f"{name} and {alias} disagree")
        result = values[0] if values else default
        if not lo <= result <= hi:
            raise ValueError(f"{name}: integer {lo}..{hi} required")
        return result

    c.inflight = integer("OMA_ACCEPT_LANE_INFLIGHT", 4 if c.key_mode else 1, 1, 32, "ACCEPT_LANE_INFLIGHT")
    c.max_held = integer("OMA_ACCEPT_LANE_MAX_HELD", 800, 1, 5000)
    c.idle_only = bool(integer("OMA_ACCEPT_LANE_IDLE_ONLY", 1, 0, 1, "ACCEPT_LANE_IDLE_ONLY"))
    order = env.get("OMA_ACCEPT_LANE_ORDER", "last")
    if order not in ("normal", "last"):
        raise ValueError("OMA_ACCEPT_LANE_ORDER: normal or last required")
    c.order_last = order == "last"
    c.backoff_base = integer("OMA_ACCEPT_LANE_BACKOFF_BASE", 5, 1, 3600)
    c.backoff_max = integer("OMA_ACCEPT_LANE_BACKOFF_MAX", 60, c.backoff_base, 3600)
    if not loop:
        return
    if c.once:
        raise ValueError("--loop conflicts with ACCEPT_LANE_ONCE=1")
    if not state_dir or not os.path.isabs(state_dir) or not os.path.isdir(state_dir):
        raise ValueError("--loop requires an existing absolute ACCEPT_LANE_STATE_DIR (or STATE_DIRECTORY)")
    c.feeder_state = os.path.join(state_dir, "feeder.json")
    c.feeder_lock = os.path.join(state_dir, "feeder.lock")
    c.heartbeat_file = env.get("OMA_ACCEPT_LANE_HEARTBEAT_FILE", os.path.join(state_dir, "heartbeat.json"))
    c.stop_file = env.get("OMA_ACCEPT_LANE_STOP_FILE", os.path.join(state_dir, "STOP"))
    paths = [c.feeder_state, c.feeder_lock, c.heartbeat_file, c.stop_file,
             c.checks.path, c.syncs.path, c.site_key, env["LEANFAST_SECRET_FILE"]]
    if c.status_file:
        paths.append(c.status_file)
    if len({os.path.realpath(p) for p in paths}) != len(paths):
        raise ValueError("feeder paths must be distinct from each other and credential/status/check files")
    for name, path in (("OMA_ACCEPT_LANE_HEARTBEAT_FILE", c.heartbeat_file),
                       ("OMA_ACCEPT_LANE_STOP_FILE", c.stop_file)):
        if not os.path.isabs(path) or not os.path.isdir(os.path.dirname(path)) or os.path.islink(path):
            raise ValueError(f"{name}: absolute path in an existing directory required (no symlink)")
        if os.path.exists(path) and not os.path.isfile(path):
            raise ValueError(f"{name}: file path required")


def atomic_json(path, value):
    fd, tmp = tempfile.mkstemp(prefix=".feeder-", dir=os.path.dirname(path))
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(value, f, separators=(",", ":"), allow_nan=False)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, path)
        fd = os.open(os.path.dirname(path), os.O_RDONLY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def backoff(base, cap, failures):
    ceiling = min(cap, base * 2 ** min(max(0, failures - 1), 20))
    return random.uniform(ceiling / 2, ceiling)


def retry_after(headers, body, now):
    """Retry-After seconds or HTTP-date, JSON retry_after, and exhausted GitHub windows."""
    delays = [0]
    for value in (headers.get("Retry-After"), body.get("retry_after") if isinstance(body, dict) else None):
        if value is None or isinstance(value, bool):
            continue
        try:
            delay = float(value)
        except (TypeError, ValueError):
            try:
                delay = email.utils.parsedate_to_datetime(str(value)).timestamp() - now
            except (TypeError, ValueError, OverflowError):
                continue
        if math.isfinite(delay):
            delays.append(max(0, delay))
    if headers.get("X-RateLimit-Remaining") == "0":
        try:
            delay = float(headers.get("X-RateLimit-Reset", 0)) - now
            if math.isfinite(delay):
                delays.append(max(0, delay))
        except (ValueError, TypeError):
            pass
    return max(delays)


def rate_limited(status, headers, body):
    if status == 429:
        return True
    if status != 403:
        return False
    reason = " ".join(str(body.get(k, "")) for k in ("error", "message")) if isinstance(body, dict) else ""
    reason = reason.lower().replace("_", " ").replace("-", " ")
    return (headers.get("Retry-After") is not None or headers.get("X-RateLimit-Remaining") == "0"
            or any(s in reason for s in ("rate limit", "secondary limit", "abuse detection")))


def object_list(value):
    return isinstance(value, list) and all(isinstance(row, dict) for row in value)


def site_response(action, body):
    """Validate consumed fields before a 200 can acknowledge work or clear a gate."""
    if action == "main_state":
        state = body.get("state")
        return (isinstance(state, dict) and isinstance(state.get("commit"), str)
                and re.fullmatch(r"[0-9a-f]{40}", state["commit"]) is not None
                and body.get("acceptMode") in ("live", "shadow"))
    if action == "claim":
        return (object_list(body.get("files"))
                and all(type(row.get("seq")) is int
                        and all(isinstance(row.get(k), str) for k in ("path", "content", "gitBlob"))
                        for row in body["files"])
                and ("claimState" not in body or isinstance(body["claimState"], str))
                and ("newPaths" not in body or type(body["newPaths"]) is bool))
    if action == "renew":
        return isinstance(body.get("held"), list) and all(type(seq) is int for seq in body["held"])
    if action in ("accept", "report"):
        return (object_list(body.get("results"))
                and all(type(row.get("seq")) is int
                        and all(k not in row or type(row[k]) is bool for k in ("ok", "credited", "wouldCredit"))
                        and ("refuse" not in row or (isinstance(row["refuse"], list)
                             and all(isinstance(code, str) for code in row["refuse"])))
                        for row in body["results"])
                and ("shadow" not in body or type(body["shadow"]) is bool))
    return True


def gateway_response(method, path, body):
    path = path.split("?", 1)[0]
    if method == "GET" and path == "/v1/health":
        return all(type(body.get(k)) is int and body[k] >= 0 for k in ("running", "workers"))
    if method == "GET" and path == "/v1/capacity":
        return (type(body.get("room")) is int and body["room"] >= 0
                and all(k not in body or (type(body[k]) is int and body[k] >= 0)
                        for k in ("queued_all", "free_slots"))
                and ("key" not in body or (isinstance(body["key"], dict)
                     and type(body["key"].get("room")) is int and body["key"]["room"] >= 0)))
    if method == "POST" and (path == "/v1/batches" or path.endswith("/renew")):
        return (isinstance(body.get("batch_id"), str)
                and re.fullmatch(r"[A-Za-z0-9_-]{1,80}", body["batch_id"]) is not None
                and (path == "/v1/batches" or type(body.get("lease_until")) is int))
    if method == "GET" and path.endswith("/events"):
        if not (object_list(body.get("events")) and type(body.get("next_after")) is int
                and type(body.get("batch_done")) is bool):
            return False
        for event in body["events"]:
            data = event.get("data")
            if not (type(event.get("event_id")) is int and isinstance(event.get("type"), str)
                    and event["type"] and isinstance(event.get("batch_id"), str)
                    and isinstance(data, dict)):
                return False
            if event["type"] in ("job.done", "job.failed"):
                if not (all(isinstance(data.get(k), str) for k in ("id", "job_id", "path"))
                        and data.get("state") in ("done", "failed")
                        and (isinstance(data.get("result"), dict)
                             or (event["type"] == "job.failed" and data.get("result") is None))):
                    return False
        return True
    return True


class Feeder:
    def __init__(self, cfg, stop, stop_left, log):
        self.cfg, self.stop, self.stop_left, self.log = cfg, stop, stop_left, log
        self.lock = threading.RLock()
        self.probes = set()
        self.expiring = set()
        self.state, self.last_result, self.last_beat = "starting", None, 0
        self.failed = False
        self.data = {"cooldowns": {}, "pending": {}}
        self.owner = open(cfg.feeder_lock, "a", encoding="utf-8")
        try:
            fcntl.flock(self.owner, fcntl.LOCK_EX | fcntl.LOCK_NB)
            try:
                with open(cfg.feeder_state, encoding="utf-8") as f:
                    self.data = json.load(f)
            except FileNotFoundError:
                pass
            self._validate()
            restart = self.data["restart"]
            if restart["active"]:
                restart["failures"] = min(32, restart["failures"] + 1)
                restart["until"] = time.time() + min(3600, 60 * 2 ** min(6, restart["failures"] - 1))
            restart["active"] = True  # Durable before requests; SIGKILL cannot clear it.
            self._save()  # Refuse to start if durable scheduling cannot be written.
            if self.blocked():
                self._halt_abandoned()
            self.heartbeat(force=True)
        except Exception:
            self.owner.close()
            raise

    def _validate(self):
        if isinstance(self.data, dict) and set(self.data) == {"cooldowns", "pending"}:
            self.data["restart"] = {"active": bool(self.data["pending"]), "failures": 0, "until": 0}
        if isinstance(self.data, dict) and set(self.data) == {"cooldowns", "pending", "restart"}:
            self.data["abandoned"] = {"claims": {}, "blocked": False}
        if (not isinstance(self.data, dict) or set(self.data) != {"cooldowns", "pending", "restart", "abandoned"}
                or not all(isinstance(v, dict) for v in self.data.values())):
            raise ValueError("invalid feeder state")
        abandoned = self.data["abandoned"]
        if (set(abandoned) != {"claims", "blocked"} or type(abandoned["blocked"]) is not bool
                or not isinstance(abandoned["claims"], dict)
                or any(not re.fullmatch(r"c[0-9]{14}hzl[0-9a-f]{8,16}", claim)
                       or type(at) not in (int, float) or not math.isfinite(at) or at < 0
                       for claim, at in abandoned["claims"].items())):
            raise ValueError("invalid abandoned-claim state")
        restart = self.data["restart"]
        if (set(restart) != {"active", "failures", "until"} or type(restart["active"]) is not bool
                or type(restart["failures"]) is not int or not 0 <= restart["failures"] <= 32
                or type(restart["until"]) not in (int, float)
                or not math.isfinite(restart["until"]) or restart["until"] < 0):
            raise ValueError("invalid restart state")
        for source, v in self.data["cooldowns"].items():
            if (source not in ("site", "gateway") or not isinstance(v, dict) or set(v) != {"until", "delay"}
                    or type(v["until"]) not in (int, float) or not math.isfinite(v["until"]) or v["until"] < 0
                    or v["delay"] not in (300, 600)):
                raise ValueError("invalid cooldown")
        for claim, v in self.data["pending"].items():
            # Upgrade the old journal conservatively once; persist before any HTTP.
            if isinstance(v, dict) and set(v) == {"seqs", "mode"}:
                v.update(intent_until=time.time() + SITE_TIMEOUT + SITE_LEASE if not v["seqs"] else 0,
                         lease_until=time.time() + SITE_TIMEOUT + SITE_LEASE, renew_until=None, batch=None)
            if isinstance(v, dict) and set(v) == {"seqs", "mode", "intent_until", "lease_until", "renew_until", "batch"}:
                v["reserved"] = 200 if v["intent_until"] else 0
            if isinstance(v, dict) and set(v) == {"seqs", "mode", "intent_until", "lease_until", "renew_until", "batch", "reserved"}:
                v["settled"] = False
                # Old versions counted at the renewal cutoff, before any lapse.
                # Pending ownership must instead be evaluated at lease expiry.
                abandoned["claims"].pop(claim, None)
            legacy = {"seqs", "mode", "intent_until", "lease_until", "renew_until", "batch", "reserved", "confirmed"}
            if isinstance(v, dict) and set(v) in (legacy, legacy | {"claim_started"}):
                started = v.get("claim_started")
                if (type(v["confirmed"]) is not bool or (started is not None
                        and (type(started) not in (int, float) or not math.isfinite(started) or started < 0))):
                    raise ValueError("invalid legacy pending claim")
                # Old confirmation may come solely from an empty renew reply.
                # It is not durable evidence of a claim reply or acknowledged release.
                del v["confirmed"]
                v.pop("claim_started", None)
                v["settled"] = False
            previous = {"seqs", "mode", "intent_until", "lease_until", "renew_until", "batch", "reserved", "settled"}
            if isinstance(v, dict) and set(v) == previous:
                if type(v["settled"]) is not bool or (v["settled"] and v["seqs"]):
                    raise ValueError("invalid pending settlement")
                # Earlier settlement could come from releasing only a discovery snapshot.
                # Neither that flag nor a cleared intent proves the claim reply arrived.
                v["reply_received"] = False
                v["settled"] = False
            if (not re.fullmatch(r"c[0-9]{14}hzl[0-9a-f]{8,16}", claim) or not isinstance(v, dict)
                    or set(v) != previous | {"reply_received"}
                    or v["mode"] not in ("live", "shadow")
                    or type(v["settled"]) is not bool or type(v["reply_received"]) is not bool
                    or type(v["reserved"]) is not int or not 0 <= v["reserved"] <= 200
                    or not isinstance(v["seqs"], list) or any(type(n) is not int for n in v["seqs"])
                    or (v["settled"] and (v["seqs"] or not v["reply_received"]))):
                raise ValueError("invalid pending claim")
            for key in ("intent_until", "lease_until", "renew_until"):
                n = v[key]
                if key == "renew_until" and n is None:
                    continue
                if type(n) not in (int, float) or not math.isfinite(n) or n < 0:
                    raise ValueError("invalid pending deadline")
            b = v["batch"]
            if b is not None and (not isinstance(b, dict)
                    or set(b) != {"id", "commit", "seqs", "lease", "try_timeout", "order_last", "counted"}
                    or (b["id"] is not None and (not isinstance(b["id"], str)
                        or not re.fullmatch(r"[A-Za-z0-9_-]{1,80}", b["id"])))
                    or not isinstance(b["commit"], str) or not re.fullmatch(r"[0-9a-f]{40}", b["commit"])
                    or not isinstance(b["seqs"], list) or any(type(n) is not int for n in b["seqs"])
                    or type(b["lease"]) is not int or not 60 <= b["lease"] <= 7200
                    or type(b["try_timeout"]) is not int or not 60 <= b["try_timeout"] <= 3600
                    or type(b["order_last"]) is not bool or type(b["counted"]) is not bool):
                raise ValueError("invalid pending batch")
        self._refresh_abandoned()

    def _save(self):
        try:
            atomic_json(self.cfg.feeder_state, self.data)
        except OSError:
            self.failed = True
            self.stop_left()
            self.stop.set()
            self.log("feeder state write failed: stopping; pending claims require recovery")
            raise

    def close(self):
        self.owner.close()

    def restart_left(self):
        with self.lock:
            return max(0, self.data["restart"]["until"] - time.time())

    def blocked(self):
        with self.lock:
            if self._refresh_abandoned():
                self._save()
            return self.data["abandoned"]["blocked"]

    def _refresh_abandoned(self):
        """Derive the gate from the rolling window, never from a sticky latch."""
        abandoned = self.data["abandoned"]
        claims = {claim: at for claim, at in abandoned["claims"].items()
                  if at > time.time() - ABANDON_WINDOW}
        blocked = len(claims) >= ABANDON_LIMIT
        changed = claims != abandoned["claims"] or blocked != abandoned["blocked"]
        abandoned.update(claims=claims, blocked=blocked)
        return changed

    def _halt_abandoned(self):
        self.state = "blocked"
        self.log("CRITICAL feeder: unresolved abandonment cap reached (2 claims within 96 h); "
                 "NEW CLAIMS DISABLED, retryable exit 3; resumes when the 96 h window clears "
                 "or after operator reset (FEEDER-NOTES.md)")
        self.stop_left()
        self.stop.set()

    def _abandon(self, claim, at):
        """Count expiry and remove its journal in the caller's single durable write."""
        abandoned = self.data["abandoned"]
        if claim not in abandoned["claims"]:
            abandoned["claims"][claim] = at
            self.log("feeder: unresolved claim left to lapse; durable abandonment recorded")
        was_blocked = abandoned["blocked"]
        self._refresh_abandoned()
        if abandoned["blocked"] and not was_blocked:
            self._halt_abandoned()

    def _resolved(self, claim):
        self.data["abandoned"]["claims"].pop(claim, None)
        self._refresh_abandoned()

    def expired(self, claim):
        with self.lock:
            row = self.data["pending"][claim]
            until = max(row["intent_until"], row["lease_until"])
            if row["batch"] or time.time() < until:
                return False
            # Count and forget in ONE durable write; a crash cannot lose the count.
            # Only its own received claim reply plus all files reported/released
            # settles a claim. Discovery releases never settle a lost claim reply.
            if not row["settled"]:
                self._abandon(claim, until)
            else:
                self._resolved(claim)
            del self.data["pending"][claim]
            self._save()
            return True

    def finish(self, clean):
        with self.lock:
            if clean and not self.data["pending"] and not self.failed:
                self.data["restart"] = {"active": False, "failures": 0, "until": 0}
                self._save()

    def held_count(self):
        with self.lock:
            return sum(max(len(row["seqs"]), row["reserved"]) for row in self.data["pending"].values())

    def stopping(self):
        if os.path.exists(self.cfg.stop_file) and not self.stop.is_set():
            self.stop_left()
            self.stop.set()
        return self.stop.is_set()

    def wait(self, seconds, must=False):
        end = time.monotonic() + max(0, seconds)
        while True:
            try:
                self.heartbeat()
            except OSError:
                self.failed = True
                self.stop_left()
                self.stop.set()
                self.log("feeder heartbeat unavailable: stopping")
                return False
            stopping = self.stopping()
            left = end - time.monotonic()
            if stopping and (not must or self.stop_left() <= left + 2):
                return False  # Never shorten Retry-After to fit the shutdown budget.
            if left <= 0:
                return True
            if stopping:
                time.sleep(min(left, 0.25))
            else:
                self.stop.wait(min(left, 0.25))

    def cooldown_left(self, source=None):
        with self.lock:
            return max([0] + [v["until"] - time.time() for k, v in self.data["cooldowns"].items()
                             if source is None or k == source])

    def heartbeat(self, state=None, result=None, force=False):
        with self.lock:
            if state is not None:
                self.state = state
            if result is not None:
                self.last_result = result
            now = time.time()
            if not force and now - self.last_beat < 10:
                return
            state = "blocked" if self.blocked() else "stopping" if self.stopping() and self.state != "stopped" else self.state
            if state not in ("stopping", "stopped", "blocked") and self.cooldown_left() > 0:
                state = "cooldown"
            atomic_json(self.cfg.heartbeat_file, {
                "time": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(now)), "pid": os.getpid(),
                "state": state, "last_result": self.last_result, "pending_claims": len(self.data["pending"]),
            })
            self.last_beat = now

    def remember(self, claim, mode, seqs, uncertain=False, reserved=200):
        with self.lock:
            if uncertain and self.blocked():
                raise Stopped()  # Admission and the gate share this lock, before claim HTTP.
            now = time.time()
            row = self.data["pending"].setdefault(claim, {
                "mode": mode, "seqs": [], "intent_until": 0,
                "lease_until": now + SITE_TIMEOUT + SITE_LEASE, "renew_until": None, "batch": None})
            row["seqs"] = list(seqs)
            row["intent_until"] = now + SITE_TIMEOUT + SITE_LEASE if uncertain else 0
            row["reserved"] = reserved if uncertain else 0
            row["reply_received"] = not uncertain
            row["settled"] = row["reply_received"] and not row["seqs"]
            if row["settled"]:
                self._resolved(claim)
            self._save()

    def batch(self, claim, batch):
        with self.lock:
            self.data["pending"][claim]["batch"] = copy.deepcopy(batch)
            self._save()

    def renew(self, claim, recovery=False):
        """Journal the longest possible lease BEFORE sending even a lost renewal."""
        with self.lock:
            row = self.data["pending"][claim]
            now = time.time()
            if recovery:
                if row["renew_until"] is None:
                    row["renew_until"] = now + self.cfg.recovery_budget
                    self._save()
                if now >= row["renew_until"]:
                    if claim not in self.expiring:
                        self.log("feeder recovery renewal deadline reached; letting the site lease expire")
                        self.expiring.add(claim)
                    return False
            row["lease_until"] = max(row["lease_until"], now + SITE_TIMEOUT + SITE_LEASE)
            self._save()
            return True

    def reconciled(self, claim, held):
        if not held:
            return  # Empty ownership can precede assignment or follow a lapse.
        with self.lock:
            row = self.data["pending"][claim]
            # Discovery adds release targets; it cannot erase unacknowledged files.
            row["seqs"] = sorted(set(row["seqs"]) | set(held))
            row["settled"] = False
            if time.time() >= row["intent_until"]:
                # The original request can no longer assign live receipts later.
                row["intent_until"] = 0
                row["reserved"] = 0
            self._save()

    def released(self, claim, seqs):
        with self.lock:
            row = self.data["pending"].get(claim)
            if row is None:
                return
            acknowledged = set(row["seqs"]).intersection(seqs)
            row["seqs"] = [s for s in row["seqs"] if s not in acknowledged]
            if row["reply_received"] and acknowledged and not row["seqs"]:
                row["settled"] = True
            if row["settled"]:
                self._resolved(claim)
            if row["settled"] and not row["batch"] and not row["intent_until"]:
                del self.data["pending"][claim]
            try:
                self._save()
            except OSError:
                pass   # Stop is set; still give back over HTTP. The older journal is safe to replay.

    def pending(self):
        with self.lock:
            return copy.deepcopy(self.data["pending"])

    def request(self, source, send, must=False, on_limit=None, wait_cooldown=True, validate=None):
        """Lock only gate transitions. Network calls and retry sleeps are concurrent.

        A probe reserves its next window on disk before sending. Only that probe
        may clear its reservation; an older successful request cannot erase a new
        cooldown established by a sibling. DELETE never waits through a cooldown.
        """
        attempts = (8 if wait_cooldown else 3) if must else 1
        status, body, limited = 0, None, False
        for attempt in range(attempts):
            if self.stopping() and (not must or self.stop_left() <= 2):
                if must:
                    return {"status": 0, "body": None}
                raise Stopped()
            while True:
                with self.lock:
                    cd = self.data["cooldowns"].get(source)
                    wait = max(0, cd["until"] - time.time()) if cd else 0
                    probing = source in self.probes
                    if not wait and not probing:
                        if cd:
                            cd = {"until": time.time() + cd["delay"], "delay": cd["delay"]}
                            self.data["cooldowns"][source] = cd
                            self._save()
                            self.probes.add(source)
                        break
                if not must:
                    raise CoolingDown()
                # A local probe's persisted window is tentative. Recheck promptly
                # before comparing the real cooldown with the cleanup budget.
                if (not wait_cooldown and not probing) or not self.wait(0.25 if probing else max(wait, 0.25), must=True):
                    return {"status": 429, "body": None, "rate_limited": True}
            headers = {}
            try:
                try:
                    status, raw, headers = send()
                except urllib.error.HTTPError as e:
                    status, headers = e.code, e.headers or {}
                    try:
                        raw = e.read()
                    except (OSError, http.client.HTTPException):
                        raw = b""
                    finally:
                        e.close()
                except (urllib.error.URLError, OSError, ValueError, http.client.HTTPException):
                    status, raw = 0, b""
                try:
                    body = json.loads(raw or b"null")
                    malformed = not isinstance(body, dict) and status != 204
                except (ValueError, UnicodeError):
                    body = None
                    malformed = True
                limited = rate_limited(status, headers, body)
                if not malformed and status in (200, 202) and validate is not None:
                    malformed = not validate(body)
                if malformed and not limited and status not in (401, 403):
                    status, body = 0, None  # Bad schema/JSON is transient, never a successful poll/probe.
                with self.lock:
                    current = self.data["cooldowns"].get(source)
                    if limited:
                        delay = min(600, current["delay"] * 2) if current else 300
                        wait = max(delay, retry_after(headers, body, time.time()),
                                   current["until"] - time.time() if current else 0)
                        self.data["cooldowns"][source] = {"until": time.time() + wait, "delay": delay}
                        self._save()
                    elif cd is not None and current is cd and 0 < status < 500:
                        self.data["cooldowns"].pop(source, None)
                        self._save()
            finally:
                if cd is not None:
                    with self.lock:
                        self.probes.discard(source)
            if limited:
                if on_limit is not None:
                    on_limit(status)
                self.log(f"feeder {source}: HTTP {status}, cooldown {math.ceil(wait)} s")
                self.heartbeat(result="rate_limited", force=True)
                if not must:
                    raise CoolingDown()
            if (not must or (not limited and status != 0 and status < 500)
                    or (limited and not wait_cooldown)):
                return {"status": status, "body": body, "rate_limited": limited}
            delay = wait if limited else backoff(self.cfg.backoff_base, self.cfg.backoff_max, attempt + 1)
            if not wait_cooldown:
                delay = min(2, delay)
            if attempt + 1 < attempts and not self.wait(delay, must=True):
                break
        return {"status": status, "body": body, "rate_limited": limited}

    def gateway_call(self, lf, method, path, payload=None, timeout=90, before_send=None):
        def send():
            limit = min(timeout, max(1, self.stop_left())) if self.stop.is_set() else timeout
            if before_send is not None:
                before_send()
            return lf._signed(method, path, payload, timeout=limit)
        return self.request("gateway", send, must=method == "DELETE", wait_cooldown=False,
                            validate=lambda body: gateway_response(method, path, body))
