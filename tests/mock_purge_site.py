#!/usr/bin/env python3
"""A stand-in for the site's queue for the purge (tools/site_batch.sh --main-sync, purge_run; app/api/queue
purge_candidates / purge_confirm, lib/mainpurge.ts). State in the directory $MOCK_SITE: cands.<n>.json (the answer to the
n-th purge_candidates call, n from 1; none: no candidates and the cursor at 0), cands_status (purge_candidates answers
that HTTP status), cands_delay (purge_candidates answers after that many seconds), confirm_status (purge_confirm answers
that HTTP status). Each purge_candidates body is logged to candidates.log, each purge_confirm body to confirm.log (JSON
lines); main_state answers 503 (no sync: the purge alone); claim answers no files."""
import json, os, sys, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

D = os.environ["MOCK_SITE"]
def read(name, default=""):
    try:
        with open(os.path.join(D, name), encoding="utf-8") as f: return f.read()
    except FileNotFoundError: return default
def log(name, obj):
    with open(os.path.join(D, name), "a", encoding="utf-8") as f: f.write(json.dumps(obj) + "\n")

class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def send(self, code, body):
        b = json.dumps(body).encode()
        self.send_response(code); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(b)))
        self.end_headers(); self.wfile.write(b)
    def do_GET(self):
        if self.path.startswith("/api/queue"): return self.send(200, {"live": True})
        if self.path.startswith("/api/pending"): return self.send(200, {"asOf": "2099-01-01T00:00:00Z", "earliest": {}})
        return self.send(404, {"error": "mock: unknown path"})
    def do_POST(self):
        n = int(self.headers.get("Content-Length") or 0)
        b = json.loads(self.rfile.read(n) or b"{}")
        if b.get("oidc") != "test-oidc": return self.send(401, {"error": "unauthorized"})
        a = b.get("action"); b.pop("oidc", None)
        if a == "main_state": return self.send(503, {"ok": False, "error": "unavailable"})
        if a == "claim": return self.send(200, {"live": True, "files": []})
        if a == "purge_candidates":
            log("candidates.log", b)
            k = sum(1 for _ in open(os.path.join(D, "candidates.log")))
            d = read("cands_delay").strip()
            if d: time.sleep(float(d))
            st = read("cands_status").strip()
            if st: return self.send(int(st), {"error": "mock"})
            return self.send(200, json.loads(read(f"cands.{k}.json", '{"ok": true, "candidates": [], "cursor": 0}')))
        if a == "purge_confirm":
            log("confirm.log", b)
            st = read("confirm_status").strip()
            if st: return self.send(int(st), {"error": "mock"})
            rej = [{"seq": x["seq"], "reason": x["reason"]} for x in b.get("confirmed", [])]
            return self.send(200, {"ok": True, "rejected": rej, "already_on_main": sum(x["reason"] == "already_on_main" for x in rej),
                                   "not_shorter": sum(x["reason"] == "not_shorter" for x in rej)})
        return self.send(400, {"error": "bad_request"})

port = int(sys.argv[1])
server = ThreadingHTTPServer(("127.0.0.1", port), H)
if port == 0:
    print(server.server_port, flush=True)
server.serve_forever()
