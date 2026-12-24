#!/usr/bin/env python3
"""tools/leanfast.py: the request signature follows the server's spec, and callbacks are verified the same way."""
import hashlib, hmac, importlib.util, pathlib
spec = importlib.util.spec_from_file_location("leanfast", pathlib.Path(__file__).resolve().parent.parent / "tools/leanfast.py")
lf = importlib.util.module_from_spec(spec); spec.loader.exec_module(lf)
secret, ts, body = "00" * 32, "1796500000", b'{"a":1}'
want = hmac.new(bytes.fromhex(secret), f"{ts}.POST./v1/batches.{hashlib.sha256(body).hexdigest()}".encode(), hashlib.sha256).hexdigest()
assert lf.sign(secret, ts, "post", "/v1/batches", body) == want
empty = hashlib.sha256(b"").hexdigest()
assert lf.sign(secret, ts, "GET", "/v1/batches/x/events?after=0&wait=30", b"") == hmac.new(
    bytes.fromhex(secret), f"{ts}.GET./v1/batches/x/events?after=0&wait=30.{empty}".encode(), hashlib.sha256).hexdigest()
h = {"X-LF-Timestamp": ts, "X-LF-Signature": want}
assert lf.verify_callback(secret, h, "POST", "/v1/batches", body, now=int(ts) + 10)
assert not lf.verify_callback(secret, h, "POST", "/v1/batches", body, now=int(ts) + 301)      # too old
assert not lf.verify_callback(secret, h, "POST", "/v1/batches", body + b" ", now=int(ts))     # body changed
assert not lf.verify_callback(secret, {}, "POST", "/v1/batches", body)                         # no headers
# the key is the hex-decoded secret; LEANFAST_KEY_MODE=raw uses the string itself; surrounding whitespace is dropped
assert lf.sign(secret + "\n", ts, "POST", "/v1/batches", body) == want
import os
os.environ["LEANFAST_KEY_MODE"] = "raw"
assert lf.sign(secret, ts, "POST", "/v1/batches", body) == hmac.new(
    secret.encode(), f"{ts}.POST./v1/batches.{hashlib.sha256(body).hexdigest()}".encode(), hashlib.sha256).hexdigest()
del os.environ["LEANFAST_KEY_MODE"]
print("sign ok")
# events: job results are flattened from data.result; other events are skipped; a failed job without a verdict is a fault
ev = {"event_id": 3, "type": "job.done", "batch_id": "b_x", "created": "t",
      "data": {"job_id": "j1", "id": "f1", "path": "proofs/a.lean", "state": "done", "result": {"verdict": "accepted", "reason": "", "elapsed_ms": 5}}}
r = lf._result(ev)
assert r["id"] == "f1" and r["verdict"] == "accepted" and r["job_id"] == "j1" and r["elapsed_ms"] == 5
assert lf._result({"type": "batch.done", "data": {"states": {}}}) is None
assert lf._result({"type": "job.failed", "data": {"id": "f2", "state": "failed"}})["verdict"] == "fault"
print("events ok")
# every request target carries a fresh nonce (the gateway accepts a signature once; timestamps are whole seconds)
a, b = lf._with_nonce("/v1/capacity"), lf._with_nonce("/v1/capacity")
assert a != b and a.startswith("/v1/capacity?nonce=") and len(a) == len("/v1/capacity?nonce=") + 24
e = lf._with_nonce("/v1/batches/x/events?after=3&wait=20")
assert e.startswith("/v1/batches/x/events?after=3&wait=20&nonce=")
print("nonce ok")
# batch(): order=N sends the files' order keys N, N+1, ... in the order given; no order: none sent (the server's own)
import tempfile
sent, real = [], lf.request
lf.request = lambda m, p, payload=None, timeout=lf.TIMEOUT: sent.append(payload) or {"batch_id": "b"} if m == "POST" else {}
lf.events = lambda bid, after=0, wait=30: ([{"type": "job.done", "data": {"id": x, "path": x, "state": "done", "result": {"verdict": "accepted"}}}
                                            for x in (fa, fb)], 1, True)
with tempfile.TemporaryDirectory() as d:
    fa, fb = os.path.join(d, "a.lean"), os.path.join(d, "b.lean")
    for f in (fa, fb):
        open(f, "w").write("x\n")
    assert {r["id"] for r in lf.batch([fa, fb], "c" * 40, order=0)} == {fa, fb}
    assert [f["order"] for f in sent[-1]["files"]] == [0, 1]
    list(lf.batch([fa, fb], "c" * 40, order=1734700000000000))
    assert [f["order"] for f in sent[-1]["files"]] == [1734700000000000, 1734700000000001]
    list(lf.batch([fa], "c" * 40))
    assert "order" not in sent[-1]["files"][0]
lf.request = real
print("batch order ok")
