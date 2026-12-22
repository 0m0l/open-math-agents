#!/usr/bin/env python3
"""Client for the leanfast checking server (offered by Julian Ibarz, 5 Dec 2026). Not wired into any lane yet.

Intended use, pending Metavert's and the owner's decision: a FAST-REJECT pre-pass only. A file leanfast rejects on a
clear compile error can be rejected at once; a file it accepts (or one that faults or times out) still goes through
tools/check.sh as today, so the official Lean toolchain stays the only thing that can make a proof count.

Configuration, all from the environment (repository secrets / variables, never committed):
  LEANFAST_URL     base URL, e.g. https://leanfast.example.org   (unset: the client refuses to run)
  LEANFAST_KEY_ID  key id sent in X-LF-Key
  LEANFAST_SECRET  HMAC secret (hex string, used as given); LEANFAST_SECRET_FILE: read from that file instead (when
                   LEANFAST_SECRET is unset)

Auth (server spec): X-LF-Timestamp = unix seconds; X-LF-Signature = hex HMAC-SHA256(secret,
  timestamp + "." + METHOD + "." + path + "." + sha256_hex(body)); requests more than 5 min off are rejected.
  The signed path is the full request target: path, plus "?" and the query exactly as sent (confirmed 5 Dec).
  The gateway accepts a signature once (lts-api authenticate: seen_sigs), and timestamps are whole seconds, so two
  identical requests in one second (two lanes asking /v1/capacity) would share a signature: every request carries a
  random `nonce` query parameter, part of the signed target (the gateway's query structs ignore unknown parameters;
  routes without a query ignore the query), and a 401 is retried once with a fresh timestamp, nonce and signature.

Usage:
  leanfast.py check FILE [--commit SHA]            one file (POST /v1/check, waits up to 60 s); prints the JSON result
  leanfast.py batch --commit SHA [--order N] FILE...
                                                   POST /v1/batches, then follows /events until batch.done;
                                                   prints one JSON result per line (id = file path). --order N: the
                                                   files' server order keys, N, N+1, ... in the order given (absent:
                                                   no order sent, the server's own)

Steps for tools/site_batch.sh (the site's remote lanes, SITE_REMOTE_WAVES=1). Each prints ONE JSON line
{"status": HTTP status as the server sent it (202 stays 202; 0: no answer), "retry_after": s or null, "body": the
server's JSON or null} and exits 0 (never raises: the caller decides what an error means):
  leanfast.py capacity                             GET /v1/capacity
  leanfast.py submit MANIFEST --commit SHA [--client-batch-id ID] [--try-timeout S] [--lease S]
                                                   POST /v1/batches; MANIFEST: "<id>\t<path>\t<order>\t<file>" lines
  leanfast.py events BATCH AFTER WAIT              GET /v1/batches/BATCH/events?after=AFTER&wait=WAIT (keeps its lease)
  leanfast.py status BATCH                         GET /v1/batches/BATCH (its jobs and their results; keeps its lease)
  leanfast.py renew BATCH                          POST /v1/batches/BATCH/renew (cut at 10 s: the site's renewal goes first)
  leanfast.py cancel BATCH                         DELETE /v1/batches/BATCH (its queued and running jobs)
"""
import hashlib, hmac, http.client, json, os, secrets, sys, time, urllib.error, urllib.parse, urllib.request

TIMEOUT = 90


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    """A 3xx is never followed: it comes back as urllib.error.HTTPError with its own status. urllib's default handler
    follows it and sends the X-LF-* headers (and the body) again to wherever the Location points, http:// included."""
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


# (no redirects, and no proxy from the environment: the request goes straight to LEANFAST_URL or fails)
OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}), _NoRedirect)


def _key(secret: str) -> bytes:
    """HMAC key: the hex-decoded secret (confirmed against the live server, 5 Dec); LEANFAST_KEY_MODE=raw uses the UTF-8 string.
    Surrounding whitespace (e.g. a trailing newline pasted into a repository secret) is always dropped."""
    s = secret.strip()
    return bytes.fromhex(s) if os.environ.get("LEANFAST_KEY_MODE", "hex") == "hex" else s.encode()


def sign(secret: str, ts: str, method: str, path: str, body: bytes) -> str:
    msg = f"{ts}.{method.upper()}.{path}.{hashlib.sha256(body).hexdigest()}"
    return hmac.new(_key(secret), msg.encode(), hashlib.sha256).hexdigest()


def verify_callback(secret: str, headers: dict, method: str, path: str, body: bytes, now: float | None = None) -> bool:
    """True when a callback really comes from the server: valid signature and a timestamp within 5 minutes."""
    try:
        ts = headers["X-LF-Timestamp"]
        if abs((now or time.time()) - int(ts)) > 300:
            return False
        return hmac.compare_digest(sign(secret, ts, method, path, body), headers["X-LF-Signature"])
    except (KeyError, ValueError):
        return False


def _secret_file() -> str:
    """LEANFAST_SECRET_FILE (only when LEANFAST_SECRET is unset): the secret read from that file (tools/accept_lane.py on
    the checking box: its own gateway key, a 0400 file, never in the environment); "" when unset or unreadable."""
    f = os.environ.get("LEANFAST_SECRET_FILE", "").strip()
    if not f:
        return ""
    try:
        with open(f, encoding="utf-8") as h:
            return h.read().strip()
    except (OSError, UnicodeDecodeError):
        return ""


def _config():
    url, key, secret = (os.environ.get(k, "").strip() for k in ("LEANFAST_URL", "LEANFAST_KEY_ID", "LEANFAST_SECRET"))
    secret = secret or _secret_file()
    if not (url and key and secret):
        sys.exit("leanfast: LEANFAST_URL, LEANFAST_KEY_ID and LEANFAST_SECRET (or LEANFAST_SECRET_FILE) must all be set")
    return url.rstrip("/"), key, secret


def _with_nonce(path: str) -> str:
    """The path with a fresh random nonce query parameter (it makes every signed target, and so every signature, unique)."""
    return path + ("&" if "?" in path else "?") + "nonce=" + secrets.token_hex(12)


def _send(method: str, path: str, payload=None, timeout: int = TIMEOUT):
    """One signed request; returns (status, body bytes, headers). Raises urllib.error.HTTPError for an HTTP error."""
    base, key, secret = _config()
    body = b"" if payload is None else json.dumps(payload, separators=(",", ":")).encode()
    ts = str(int(time.time()))
    target = _with_nonce(path)
    req = urllib.request.Request(base + target, data=body if payload is not None else None, method=method)
    req.add_header("X-LF-Key", key)
    req.add_header("X-LF-Timestamp", ts)
    u = urllib.parse.urlsplit(base + target)
    req.add_header("X-LF-Signature", sign(secret, ts, method, u.path + ("?" + u.query if u.query else ""), body))
    if payload is not None:
        req.add_header("Content-Type", "application/json")
    with OPENER.open(req, timeout=timeout) as r:   # (no redirect followed, no proxy: OPENER)
        return r.status, r.read(), r.headers


def _signed(method: str, path: str, payload=None, timeout: int = TIMEOUT):
    """_send, retried once on 401 (a signature refused, e.g. one the gateway saw already) with a fresh signature."""
    try:
        return _send(method, path, payload, timeout)
    except urllib.error.HTTPError as e:
        if e.code != 401:
            raise
        return _send(method, path, payload, timeout)


def request(method: str, path: str, payload=None, timeout: int = TIMEOUT):
    _, raw, _ = _signed(method, path, payload, timeout)
    return json.loads(raw)


def call(method: str, path: str, payload=None, timeout: int = TIMEOUT) -> dict:
    """request(), but every outcome as {status, retry_after, body}: the server's own status (200, 202, ...); an HTTP
    error keeps its status (429: Retry-After); no answer at all (network, TLS, timeout, a broken HTTP answer) is 0."""
    try:
        st, raw, _ = _signed(method, path, payload, timeout)
        try:
            body = json.loads(raw or b"null")
        except ValueError:
            return {"status": 0, "retry_after": None, "body": {"error": f"HTTP {st}: not JSON"}}
        return {"status": st, "retry_after": None, "body": body}
    except urllib.error.HTTPError as e:
        try:
            body = json.loads(e.read() or b"null")
        except (ValueError, OSError, http.client.HTTPException):
            body = None
        ra = e.headers.get("Retry-After") if e.headers else None
        return {"status": e.code, "retry_after": int(ra) if ra and ra.isdigit() else None, "body": body}
    except (urllib.error.URLError, OSError, ValueError, http.client.HTTPException) as e:
        return {"status": 0, "retry_after": None, "body": {"error": str(e)[:200]}}


def _submit(argv: list[str]) -> dict:
    manifest, opts = argv[0], {}
    flags = {"--commit": ("oma_commit", str), "--client-batch-id": ("client_batch_id", str),
             "--try-timeout": ("try_timeout_s", int), "--lease": ("lease_s", int)}
    rest = argv[1:]
    while rest and rest[0] in flags and len(rest) >= 2:
        name, conv = flags[rest[0]]
        opts[name] = conv(rest[1]); rest = rest[2:]
    files = []
    try:
        with open(manifest, encoding="utf-8", newline="") as m:
            for line in m:
                fid, path, order, fname = line.rstrip("\n").split("\t")
                files.append({"id": fid, "path": path, "order": int(order), "content": _content(fname)})
    except (OSError, ValueError) as e:  # (nothing sent: no answer, as the caller reads it; a file not UTF-8 included)
        return {"status": 0, "retry_after": None, "body": {"error": f"client: the manifest or a file could not be read: {str(e)[:160]}"}}
    return call("POST", "/v1/batches", {"files": files, **opts}, timeout=120)


def _content(fname: str) -> str:
    """A file's exact bytes as the API's JSON string: read as bytes (no newline translation: a CR or CRLF is sent as it
    is) and decoded as strict UTF-8 (a file that is not valid UTF-8 raises UnicodeDecodeError, a ValueError: never sent
    altered)."""
    with open(fname, "rb") as f:
        return f.read().decode("utf-8")


def _file(path: str) -> dict:
    return {"id": path, "path": path, "content": _content(path)}


def check(path: str, commit: str) -> dict:
    return request("POST", "/v1/check", {"oma_commit": commit, **_file(path)}, timeout=75)  # path/content/id at the top


def _result(event: dict) -> dict | None:
    """A job event as one flat result {id, path, verdict, reason, log, elapsed_ms, ...}; None for other events.
    Event shape (server author, 5 Dec): {"event_id", "type": "job.done"|"job.failed"|"batch.done", "batch_id", "created",
    "data"}; job data = {"job_id", "id", "path", "state": "done"|"failed", "result": {"verdict", "reason", "log", ...}}."""
    if event.get("type") not in ("job.done", "job.failed"):
        return None
    d = event.get("data") or {}
    r = dict(d.get("result") or {})
    r.setdefault("verdict", "fault")  # a failed job without a verdict is a fault: fall back to the official check
    return {**r, "id": d.get("id"), "path": d.get("path"), "job_id": d.get("job_id"), "state": d.get("state")}


def events(batch_id: str, after: int = 0, wait: int = 30):
    """GET /v1/batches/{id}/events: returns (events, next_after, batch_done)."""
    ev = request("GET", f"/v1/batches/{urllib.parse.quote(batch_id, safe='')}/events?after={after}&wait={wait}", timeout=wait + 15)
    return ev.get("events", []), int(ev.get("next_after", after)), bool(ev.get("batch_done"))


def batch(paths: list[str], commit: str, deadline_s: int = 3600, order: int | None = None):
    """Yields one result per file as it finishes; a file with no answer by the deadline yields verdict 'fault'.
    `commit` must be a commit on main (the server refuses others); the server's lts-check runs Lean on the file itself,
    against that main (its own reviewed copy of tools/check.sh's rules, PARITY.md: not the commit's tools/batch_check.sh).
    A proof whose statement is not on main yet gets the missing-prerequisite rejection.
    `order`: the first file's order key (the server hands out jobs by order, then batch time), the next ones order + 1,
    ...; None: no order sent (the server's own)."""
    files = [_file(p) for p in paths]
    if order is not None:
        for i, f in enumerate(files):
            f["order"] = order + i
    b = request("POST", "/v1/batches", {"oma_commit": commit, "files": files})
    bid, after, left = b["batch_id"], 0, set(paths)
    end = time.time() + deadline_s
    while left and time.time() < end:
        try:
            evs, after, done = events(bid, after)
        except urllib.error.HTTPError as e:  # (a batch the server lost, or a key refused: no point waiting)
            if 400 <= e.code < 500 and e.code not in (408, 429):
                break
            time.sleep(5)
            continue
        except (urllib.error.URLError, TimeoutError):
            time.sleep(5)
            continue
        for e in evs:
            r = _result(e)
            if r and r["id"] in left:
                left.discard(r["id"])
                yield r
        if done:
            break
    for p in sorted(left):
        yield {"id": p, "verdict": "fault", "reason": "no answer from leanfast before the deadline"}


def main(argv):
    if len(argv) >= 2 and argv[0] == "check":
        commit = argv[argv.index("--commit") + 1] if "--commit" in argv else os.environ.get("OMA_COMMIT", "")
        print(json.dumps(check(argv[1], commit)))
    elif argv[:1] == ["batch"] and "--commit" in argv:
        i = argv.index("--commit")
        commit, files, order = argv[i + 1], argv[1:i] + argv[i + 2:], None
        if "--order" in files:
            j = files.index("--order")
            order, files = int(files[j + 1]), files[:j] + files[j + 2:]
        for r in batch(files, commit, order=order):
            print(json.dumps(r), flush=True)
    elif argv[:1] == ["capacity"]:
        print(json.dumps(call("GET", "/v1/capacity", timeout=30)))
    elif argv[:1] == ["submit"] and len(argv) >= 2:
        print(json.dumps(_submit(argv[1:])))
    elif argv[:1] == ["events"] and len(argv) == 4:
        q = urllib.parse.quote(argv[1], safe="")
        print(json.dumps(call("GET", f"/v1/batches/{q}/events?after={int(argv[2])}&wait={int(argv[3])}", timeout=int(argv[3]) + 20)))
    elif argv[:1] == ["status"] and len(argv) == 2:
        print(json.dumps(call("GET", f"/v1/batches/{urllib.parse.quote(argv[1], safe='')}", timeout=30)))
    elif argv[:1] == ["renew"] and len(argv) == 2:
        print(json.dumps(call("POST", f"/v1/batches/{urllib.parse.quote(argv[1], safe='')}/renew", {}, timeout=10)))
    elif argv[:1] == ["cancel"] and len(argv) == 2:
        print(json.dumps(call("DELETE", f"/v1/batches/{urllib.parse.quote(argv[1], safe='')}", timeout=30)))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
