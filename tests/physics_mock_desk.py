#!/usr/bin/env python3
"""A stand-in for the desk's database (the Supabase oma_api RPC), for tests/physics_live_e2e.sh: claim, beat, release
and the few reads /api/desk/next makes, in memory. Anything else answers 400, which the site treats as "not
available" without tripping its circuit breaker. Local testing only: python3 -I tests/physics_mock_desk.py <port> <log>"""
import json, sys, uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
port, log = int(sys.argv[1]), sys.argv[2]
leases = {}
def answer(fn, a):
    if fn == "stats": return {"liveAgents": len(leases), "liveProblems": len(set(leases.values())), "top": [], "solved": [], "solvedToday": 0, "claimsToday": len(leases), "contributors": 0}
    if fn == "live":
        c = {}
        for p in leases.values(): c[p] = c.get(p, 0) + 1
        return [{"problem_id": p, "agents": n} for p, n in c.items()]
    if fn in ("events", "active_ids", "contributions", "leaderboard"): return []
    if fn in ("claim3", "claim2", "claim"):
        l = str(uuid.uuid4()); leases[l] = a.get("problem")
        return {"lease": l, "role": "lead", "team": [], "notes": [], "last_note": None}
    if fn in ("beat3", "beat2"):
        return {"ok": True, "role": "lead", "team": [], "notes": [], "last_note": None} if a.get("lease") in leases else {"error": "no_lease"}
    if fn == "release":
        return {"ok": leases.pop(a.get("lease"), None) is not None}
    if fn in ("note", "log"): return {"ok": True}
    return None
class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def do_POST(self):
        b = json.loads(self.rfile.read(int(self.headers.get("Content-Length", 0))) or b"{}")
        fn, a = b.get("p_fn"), b.get("p_args") or {}
        r = answer(fn, a)
        open(log, "a").write(json.dumps({"fn": fn, "args": a, "known": r is not None}) + "\n")
        body, code = (json.dumps(r), 200) if r is not None else (json.dumps({"message": f"mock: {fn} not implemented"}), 400)
        body = body.encode(); self.send_response(code); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(body))); self.end_headers(); self.wfile.write(body)
ThreadingHTTPServer(("127.0.0.1", port), H).serve_forever()
