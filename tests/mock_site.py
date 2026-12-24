#!/usr/bin/env python3
"""A stand-in for the site's queue (app/api/queue), its list of open pull requests (/api/pending?view=earliest) and its
ledger (/api/verdict), for testing tools/site_batch.sh. State in the directory $MOCK_SITE: live ("true"/"false"),
main.json and main_files.json (the index of main: its record and the files on main; main_state and main_sync as
lib/submitstore.ts keeps them, main_state listing the proofs of unknown normLen as unknownLens, main_sync calls logged to
main_sync.log and their bodies to main_sync.bodies; main_state_error: main_state answers 503; main_drop_answer: the chunk
of that seq is applied and answered 500, once; main_state_delay: main_state answers after that many seconds; main_swap.json (and main_swap.cmd): see main_state; GET /oidc:
a token endpoint, token_slow "<n> <seconds>": the calls after the first n answered that late), claim.json (the files of
the next claim, served once; without it, claimq/: one file a claim, in name order, each served once), notrecorded (receipt numbers a report answers ok: false for, once), accepts.log (the shadow 'accept' calls; rechecks.log, the 'recheck' results; accept_off, accept_killed, accept_fail,
accept_slow, accept_credit: see the action; the accept lane's bearer path: see do_POST; body_max: the body
cap, default 512000, as the site: 413), omitrows (receipt
numbers a report's answer leaves out of its results, not recorded, once), renewslow (seconds the next renewal takes,
once; this server answers one request at a time), renew503 ("<from> <to>", epoch seconds: renewals then answer 503,
logged to renew503.log; renew503n: the next <n> renewals answer 503 desk_unavailable; renew_status "<code>": every
renewal answers that code), report_releases (a report drops the receipts it recorded from the claim's held), report503 (the next <n> reports, the
file's number, empty: 1, answer 503 and record nothing), nonolocal (a claim's noLocal is not echoed: an older site), nonewpaths (newPaths likewise), claim_local.json (the files of the next claim with needsLocalOnly, served once; nolocalonly: an older site, ignored), owed.json (the sweep's files), earliest.json; every request is logged
to requests.log, reports to reports.log, credit states to credits.log, ledger calls to verdicts.log (JSON lines).
GitHub mirror API GET fixtures: github_compare.json / github_commits.json, github_status (default 200),
github_headers.json (optional response headers). Requests are also logged to github_requests.log; only the bounded
compare page (per_page=1&page=2) and commits page (sha=<LIVE>&per_page=100) are accepted."""
import json, os, re, sys, time, urllib.parse
from http.server import BaseHTTPRequestHandler, HTTPServer

D = os.environ["MOCK_SITE"]
def read(name, default):
    try:
        with open(os.path.join(D, name), encoding="utf-8") as f: return f.read()
    except FileNotFoundError: return default
def log(name, obj):
    with open(os.path.join(D, name), "a", encoding="utf-8") as f: f.write(json.dumps(obj) + "\n")

def iso(t): return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t))
def iso_epoch(s):
    import calendar
    return calendar.timegm(time.strptime(s[:19], "%Y-%m-%dT%H:%M:%S"))
def main_state():
    st = {"commit": None, "syncedAt": None, "observedAt": None, "observedCommit": None, "gen": 0, "pending": None, "pendingAt": None, "syncId": None, "seq": 0}
    st.update(json.loads(read("main.json", "{}")))
    if st["observedAt"] and not st["observedCommit"]: st["observedCommit"] = st["commit"]   # (a record written by a test)
    return st
def fresh(st, c, observed):   # as lib/submitstore.ts mainFresh: the record's observation older, or the same second and commit
    o = st.get("observedAt")
    return not o or o < observed or o == observed and st.get("observedCommit") == c

class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def send(self, code, body, headers=None):
        b = json.dumps(body).encode()
        self.send_response(code); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(b)))
        for key, value in (headers or {}).items(): self.send_header(key, str(value))
        self.end_headers(); self.wfile.write(b)
    def redirected(self):
        """redirect (a URL): every request but /leak is answered 302 to it, logged to redirects.log; /leak logs the names
        of the credential headers it was sent (never their values) to leak.log. The accept lane and tools/leanfast.py
        must not follow a redirect (tests/test_accept_lane.sh case 19): leak.log stays absent."""
        u = urllib.parse.urlparse(self.path)
        if u.path == "/leak":
            log("leak.log", {"method": self.command, "path": u.path, "headers": sorted(k for k in self.headers.keys()
                                                                                     if k.lower() in ("authorization", "x-lf-key", "x-lf-signature", "x-lf-timestamp"))})
            self.send(200, {"ok": True, "files": []}); return True
        to = read("redirect", "").strip()
        if not to: return False
        log("redirects.log", {"method": self.command, "path": u.path, "to": to})
        self.send_response(302); self.send_header("Location", to); self.send_header("Content-Length", "0"); self.end_headers()
        return True
    def do_DELETE(self):
        n = int(self.headers.get("Content-Length") or 0)
        if n: self.rfile.read(n)
        if not self.redirected(): self.send(404, {"error": "mock: unknown path"})
    def do_GET(self):
        u = urllib.parse.urlparse(self.path); q = dict(urllib.parse.parse_qsl(u.query))
        log("requests.log", {"method": "GET", "path": u.path, "q": q})
        if self.redirected(): return
        if u.path.startswith("/repos/"):
            log("github_requests.log", {"path": u.path, "query": q})
            params = urllib.parse.parse_qs(u.query, keep_blank_values=True)
            repo = r"/repos/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+"
            if re.fullmatch(repo + r"/compare/[0-9a-f]{40}\.\.\.[0-9a-f]{40}", u.path):
                valid = params == {"per_page": ["1"], "page": ["2"]}
                fixture, default = "github_compare.json", "{}"
            elif re.fullmatch(repo + r"/commits", u.path):
                valid = (set(params) == {"sha", "per_page"} and params["per_page"] == ["100"] and
                         len(params["sha"]) == 1 and re.fullmatch(r"[0-9a-f]{40}", params["sha"][0]) is not None)
                fixture, default = "github_commits.json", "[]"
            else:
                return self.send(404, {"error": "mock: unknown GitHub path"})
            if not valid: return self.send(400, {"error": "mock: unbounded or invalid GitHub page"})
            return self.send(int(read("github_status", "200").strip()), json.loads(read(fixture, default)),
                             json.loads(read("github_headers.json", "{}")))
        if u.path == "/api/queue":   # counts.json (optional): the public counts, e.g. {"queued": 12000}
            body = {"live": read("live", "false").strip() == "true"}
            if os.path.exists(os.path.join(D, "counts.json")): body["counts"] = json.loads(read("counts.json", "{}"))
            return self.send(200, body)
        if u.path == "/oidc":   # a GitHub OIDC token endpoint: token_slow ("<after> <seconds>"): calls after the first <after> answer that late
            k = int(read("token_calls", "0") or 0) + 1
            with open(os.path.join(D, "token_calls"), "w") as f: f.write(str(k))
            w = read("token_slow", "").split()
            if len(w) == 2 and k > int(w[0]): time.sleep(float(w[1]))
            return self.send(200, {"value": "test-oidc"})
        if u.path == "/api/pending" and q.get("view") == "earliest":
            return self.send(200, json.loads(read("earliest.json", '{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}')))
        return self.send(404, {"error": "mock: unknown path"})
    def do_POST(self):
        u = urllib.parse.urlparse(self.path)
        n = int(self.headers.get("Content-Length") or 0)
        # (the site reads 512 KB of a body at most, QUEUE_BODY_MAX: over it, 413 and nothing done; the file body_max (or
        # MOCK_SITE_BODY_MAX) lowers it for a test; logged to toolarge.log. Applied to the lane's requests and while body_max
        # exists only, so the older tests' bodies are read as before)
        capped = os.path.exists(os.path.join(D, "body_max")) or (os.environ.get("MOCK_SITE_LANE_TOKEN") and self.headers.get("Authorization") is not None)
        if capped and n > int(read("body_max", "").strip() or os.environ.get("MOCK_SITE_BODY_MAX") or 512000):
            self.rfile.read(n); log("toolarge.log", {"path": u.path, "bytes": n}); return self.send(413, {"error": "too_large"})
        raw = self.rfile.read(n)
        if self.redirected(): return   # (before the body is parsed: any body)
        b = json.loads(raw or b"{}")
        log("requests.log", {"method": "POST", "path": u.path, "action": b.get("action"), "claim": b.get("claim"), "oidc": b.get("oidc"), "n": b.get("n"),
                                 "results": len(b["results"]) if isinstance(b.get("results"), list) else None, "t": time.time(), "noLocal": b.get("noLocal"), "needsLocalOnly": b.get("needsLocalOnly"),
                                 **({"newPaths": b["newPaths"]} if "newPaths" in b else {}),
                                 **({"main": b["main"]} if "main" in b else {}), **({"dead": b["dead"]} if "dead" in b else {}),
                                 **({"limit": b.get("limit"), "after": b.get("after")} if b.get("action") == "mirror_pending" else {})})
        # (MOCK_SITE_LANE_TOKEN: the accept lane's bearer token, as lib/acceptlane.ts: a body without oidc and with an
        # Authorization header is the lane's: a wrong token 401; outside claim, renew, report, accept and main_state, 403;
        # a claim id not c<14 digits>hzl<hex>, 403. The mode: accept_mode "live" (else shadow), accept_off: off (renew and
        # report only, the rest 404); accept_off_at_accept: the accept goes off at the lane's accept (mid-claim). report:
        # shadow/off a defer released at once only, no slow/runnerFault, no rejection; live a delayed defer (60 s to 6 h)
        # and rejected unless lane_reject_off or accept_killed. lane_429 "<n>": the next n lane requests 429 (retry_after
        # 1). main_state answers acceptMode. lane_immediate_s: the "at once" threshold (default 60). A defer with laneSkip
        # (released at once in any mode) marks the receipt (lane_skip.json) and later lane claims leave it out; a lane claim
        # never serves more than n files; a live "rejected" without a signed receipt becomes a defer (+900 s), as the site
        # (which also verifies the signature: tests/acceptlane.test.mjs). Every lane request logged to lane.log, never the token)
        tok, authz = os.environ.get("MOCK_SITE_LANE_TOKEN", ""), self.headers.get("Authorization")
        lane_mode = None
        if tok and "oidc" not in b and authz is not None:
            a0 = b.get("action")
            ex = lambda x: os.path.exists(os.path.join(D, x))
            if authz != "Bearer " + tok:
                log("lane.log", {"action": a0, "auth": False}); return self.send(401, {"error": "unauthorized"})
            if a0 not in ("claim", "renew", "report", "accept", "main_state"):
                log("lane.log", {"action": a0, "auth": True, "refused": "lane_action_refused"}); return self.send(403, {"error": "lane_action_refused"})
            if a0 == "accept" and ex("accept_off_at_accept"): open(os.path.join(D, "accept_off"), "w").close()
            mode = "off" if ex("accept_off") else ("live" if read("accept_mode", "").strip() == "live" else "shadow")
            if mode == "off" and a0 not in ("renew", "report"):
                log("lane.log", {"action": a0, "auth": True, "refused": "accept_shadow_disabled"}); return self.send(404, {"error": "accept_shadow_disabled"})
            import re as _re
            if a0 != "main_state" and not _re.fullmatch(r"c[0-9]{14}hzl[0-9a-f]{8,16}", str(b.get("claim"))):
                log("lane.log", {"action": a0, "auth": True, "refused": "lane_claim_refused"}); return self.send(403, {"error": "lane_claim_refused"})
            if read("lane_403", "").strip() == a0:   # lane_403: the lane action the site refuses (403), e.g. claim
                log("lane.log", {"action": a0, "auth": True, "refused": "lane_action_refused"}); return self.send(403, {"error": "lane_action_refused"})
            if a0 == "report":
                why = None
                imm = int(read("lane_immediate_s", "").strip() or 60)
                for r in b.get("results", []):
                    o, away = r.get("outcome"), iso_epoch(str(r.get("retryAt") or "1970-01-01T00:00:00Z")) - time.time()
                    if o == "defer":
                        if r.get("keep") is not None or r.get("needsLocal") or r.get("slowPassed") or away > 6 * 3600: why = "defer"
                        elif r.get("laneSkip") is not None and (r.get("laneSkip") is not True or away > imm): why = "laneSkip delayed"
                        elif r.get("laneSkip") and (r.get("slow") or r.get("runnerFault")): why = "laneSkip with a mark"
                        elif mode != "live" and (away > imm or r.get("slow") or r.get("runnerFault")): why = "shadow: delayed"
                        elif mode == "live" and away <= imm and not r.get("laneSkip"): why = "live: immediate"
                    elif o == "rejected":
                        if mode != "live" or ex("lane_reject_off") or ex("accept_killed"): why = "rejected"
                    else: why = "outcome"
                if why:
                    log("lane.log", {"action": a0, "auth": True, "mode": mode, "refused": "lane_outcome_refused", "why": why})
                    return self.send(403, {"error": "lane_outcome_refused", "why": why})
                held0 = set(json.loads(read("held.json", "[]")))
                mf = "lane_skip.json" if mode == "live" else "lane_skip_shadow.json"   # (marks per mode: live ignores shadow's)
                marks = set(json.loads(read(mf, "[]"))) | {r["seq"] for r in b.get("results", []) if r.get("laneSkip") is True and r.get("seq") in held0}
                with open(os.path.join(D, mf), "w") as f: json.dump(sorted(marks), f)
                for r in b.get("results", []):
                    if r.get("outcome") == "rejected" and not (isinstance(r.get("receipt"), dict) and r["receipt"].get("sig")):
                        q0 = r.get("seq"); r.clear(); r.update({"seq": q0, "outcome": "defer", "retryAt": iso(time.time() + 900), "reason": "accept lane: rejection receipt refused at the site (unsigned)"})
                    r.pop("receipt", None)
            k = read("lane_429", "").strip()
            if k.isdigit() and int(k) > 0:
                open(os.path.join(D, "lane_429"), "w").write(str(int(k) - 1))
                log("lane.log", {"action": a0, "auth": True, "throttled": True}); return self.send(429, {"error": "rate_limited", "retry_after": 1})
            if a0 == "claim": b["noLocal"] = True
            lane_mode = mode
            log("lane.log", {"action": a0, "auth": True, "n": b.get("n"), "mode": mode, "claim": b.get("claim"),
                             **({"bytes": n, "files": len(b.get("files") or [])} if a0 == "accept" else {})})
        elif b.get("oidc") != "test-oidc": return self.send(401, {"error": "unauthorized"})
        if u.path == "/api/verdict":
            log("verdicts.log", {"receipt": b.get("receipt"), "mergeSha": b.get("mergeSha"), "status": b.get("status"), "mergedAt": b.get("mergedAt")})
            err = read("verdict_error", "").strip()   # the ledger's refusal, e.g. unknown_problem (409)
            if err: return self.send(409, {"error": err})
            return self.send(200, {"ok": True})
        if u.path != "/api/queue": return self.send(404, {"error": "mock: unknown path"})
        a = b.get("action")
        if a == "claim":
            if os.path.exists(os.path.join(D, "main_swap.json")): open(os.path.join(D, "main_swap.armed"), "w").close()
            if os.path.exists(os.path.join(D, "paused")): return self.send(200, {"live": False, "files": []})   # (the site's submitLive off)
            # (needsLocalOnly: only claim_local.json, the files marked needsLocal, served once; echoed unless
            # "nolocalonly" exists: an older site, which serves claim.json as any claim)
            # (the same claim id again, as the site's sub_claim_ids: only what it still holds, as first served)
            if b.get("claim") and read("claimid", "").strip() == b.get("claim"):
                held = [] if os.path.exists(os.path.join(D, "lapsed")) else json.loads(read("held.json", "[]"))
                files = [x for x in json.loads(read("claimfiles.json", "[]")) if x["seq"] in held]
                return self.send(200, {"live": True, "claim": b.get("claim"), "files": files})
            lo = b.get("needsLocalOnly") is True and not os.path.exists(os.path.join(D, "nolocalonly"))
            src = "claim_local.json" if lo else "claim.json"
            if not lo and not os.path.exists(os.path.join(D, src)) and os.path.isdir(os.path.join(D, "claimq")):
                q = sorted(os.listdir(os.path.join(D, "claimq")))   # (claimq/: the claims in turn, e.g. one per lane slot)
                if q: src = os.path.join("claimq", q[0])
            files = json.loads(read(src, "[]"))
            if lane_mode:   # (the lane's claim: marked receipts' submissions left out, never more than n: as the site)
                marked = set(json.loads(read("lane_skip.json", "[]"))) | (set(json.loads(read("lane_skip_shadow.json", "[]"))) if lane_mode != "live" else set())
                skip_subs = {x.get("submission") for x in files if x["seq"] in marked}
                files = [x for x in files if x.get("submission") not in skip_subs][:max(1, int(b.get("n") or 1))]
            if src.startswith("claimq"): os.remove(os.path.join(D, src))
            elif os.path.exists(os.path.join(D, src)): os.rename(os.path.join(D, src), os.path.join(D, src.replace(".json", ".served")))
            if files:
                with open(os.path.join(D, "held.json"), "w") as f: json.dump([x["seq"] for x in files], f)
                with open(os.path.join(D, "claimfiles.json"), "w") as f: json.dump(files, f)
                with open(os.path.join(D, "claimid"), "w") as f: f.write(str(b.get("claim") or ""))
            # (noLocal: echoed, as the site does, unless "nonolocal" exists: an older site that ignores it)
            nl = {"noLocal": True} if b.get("noLocal") is True and not os.path.exists(os.path.join(D, "nonolocal")) else {}
            if lo: nl["needsLocalOnly"] = True
            # (newPaths: echoed, as the site does, unless "nonewpaths" exists: an older site that ignores it; the files
            # served are claim.json's as set by the test, which stands for the site's filter)
            if b.get("newPaths") is True and not os.path.exists(os.path.join(D, "nonewpaths")): nl["newPaths"] = True
            return self.send(200, {"live": True, "claim": b.get("claim"), "files": files, **nl})
        if a == "renew":   # "lapsed" in the state directory: the claim holds nothing any more
            slow = read("renewslow", "").strip()   # renewslow: seconds the next renewal takes (once)
            if slow:
                os.remove(os.path.join(D, "renewslow")); time.sleep(float(slow))
            w = read("renew503", "").split()   # renew503 "<from> <to>" (epoch seconds): the renewals in that window answer 503
            if len(w) == 2 and float(w[0]) <= time.time() < float(w[1]):
                log("renew503.log", {"t": time.time()}); return self.send(503, {"error": "unavailable"})
            if os.path.exists(os.path.join(D, "renew503n")):   # (renew503n: the next <n> renewals (empty: 1) answer 503 desk_unavailable, logged to renew503.log)
                k = read("renew503n", "").strip(); k = int(k) if k.isdigit() else 1
                if k <= 1: os.remove(os.path.join(D, "renew503n"))
                else: open(os.path.join(D, "renew503n"), "w").write(str(k - 1))
                log("renew503.log", {"t": time.time()}); return self.send(503, {"error": "desk_unavailable"})
            st = read("renew_status", "").strip()   # (renew_status "<code>": every renewal answers that HTTP code, claim_unknown)
            if st.isdigit(): return self.send(int(st), {"error": "claim_unknown"})
            held = [] if os.path.exists(os.path.join(D, "lapsed")) else json.loads(read("held.json", "[]"))
            # (detail: as the site's heldDetail; "nodetail": an older site without it)
            if b.get("detail") is True and not os.path.exists(os.path.join(D, "nodetail")):
                cid = read("claimid", "").strip()
                det = [{"seq": x["seq"], "path": x["path"], "gitBlob": x["gitBlob"], "needsLocal": x.get("needsLocal") is True,
                        "claims": sorted(set(x.get("claims", []) + ([cid] if cid else [])))}
                       for x in json.loads(read("claimfiles.json", "[]")) if x["seq"] in held]
                return self.send(200, {"ok": True, "held": held, "detail": det})
            return self.send(200, {"ok": True, "held": held})
        if a == "report":   # notrecorded (optional): receipt numbers answered ok: false, once (the file is then removed)
            if os.path.exists(os.path.join(D, "report503")):   # (report503: the next <n> reports lost (empty: 1), answered 503, nothing recorded)
                k = read("report503", "").strip(); k = int(k) if k.isdigit() else 1
                if k <= 1: os.remove(os.path.join(D, "report503"))
                else: open(os.path.join(D, "report503"), "w").write(str(k - 1))
                return self.send(503, {"error": "mock: report lost"})
            bad = read("notrecorded", "").split()
            if bad: os.remove(os.path.join(D, "notrecorded"))
            omit = read("omitrows", "").split()
            if omit: os.remove(os.path.join(D, "omitrows"))
            for r in b.get("results", []):
                if str(r["seq"]) not in bad + omit: log("reports.log", dict(r, claim=b.get("claim")))
            if os.path.exists(os.path.join(D, "report_releases")):   # (the claim no longer holds a receipt it reported)
                done = {r["seq"] for r in b.get("results", []) if str(r["seq"]) not in bad + omit}
                held = [x for x in json.loads(read("held.json", "[]")) if x not in done]
                with open(os.path.join(D, "held.json"), "w") as f: json.dump(held, f)
            return self.send(200, {"ok": True, "results": [{"seq": r["seq"], "ok": str(r["seq"]) not in bad} for r in b.get("results", []) if str(r["seq"]) not in omit]})
        if a == "credit":
            if os.path.exists(os.path.join(D, "credit503")):   # (credit503: the next <n> credits lost (empty: 1), answered 503, nothing recorded)
                k = read("credit503", "").strip(); k = int(k) if k.isdigit() else 1
                if k <= 1: os.remove(os.path.join(D, "credit503"))
                else: open(os.path.join(D, "credit503"), "w").write(str(k - 1))
                return self.send(503, {"error": "mock: credit lost"})
            for r in b.get("results", []): log("credits.log", r)
            return self.send(200, {"ok": True, "updated": len(b.get("results", []))})
        if a == "owed": return self.send(200, {"ok": True, "files": json.loads(read("owed.json", "[]"))})
        if a == "accept":   # (the shadow of credit at the checking server's accept, lib/acceptshadow.ts: logged to accepts.log;
            # accept_off: 404 as the site with OMA_ACCEPT_SHADOW off; accept_fail: 500; accept_slow: seconds before the answer)
            log("accepts.log", {"claim": b.get("claim"), "files": b.get("files"), "t": time.time()})
            slow = read("accept_slow", "").strip()
            if slow: time.sleep(float(slow))
            if os.path.exists(os.path.join(D, "accept_off")): return self.send(404, {"error": "accept_shadow_disabled"})
            if os.path.exists(os.path.join(D, "accept_killed")): return self.send(503, {"error": "accept_killed", "kill": "OMA_ACCEPT_KILL"})
            if os.path.exists(os.path.join(D, "accept_fail")): return self.send(500, {"error": "mock_accept_failed"})
            # (accept_credit: receipt numbers the site credits at acceptance, OMA_ACCEPT_CREDIT: answered credited, and
            # dropped from the claim's held, as the site's state 'accepted' is no longer claimed)
            cr = {int(x) for x in read("accept_credit", "").split() if x.isdigit()}
            if cr:
                held = [x for x in json.loads(read("held.json", "[]")) if x not in cr]
                with open(os.path.join(D, "held.json"), "w") as f: json.dump(held, f)
            return self.send(200, {"ok": True, "shadow": (lane_mode != "live") if lane_mode else not cr, "results": [{"seq": f.get("seq"), "wouldCredit": True, "wouldCreditSansLedger": True, "refuse": [], "sigOk": False,
                                                                          "credited": f.get("seq") in cr} for f in b.get("files", [])]})
        if a == "recheck":   # (the lane's sampled re-checks of the checking server's accepts, RECHECK_ONE_IN: rechecks.log)
            # (every call's results, in order, refused or not: recheck_calls.log, one line a call)
            fl = os.path.exists(os.path.join(D, "recheck_fail"))
            log("recheck_calls.log", {"code": 503 if fl else 200, "results": [[r.get("seq"), r.get("match")] for r in b.get("results", []) if isinstance(r, dict)]})
            if fl: return self.send(503, {"error": "mock_recheck_failed"})   # (nothing logged in rechecks.log)
            for r in b.get("results", []): log("rechecks.log", r)
            return self.send(200, {"ok": True, "updated": len(b.get("results", [])), "mismatches": sum(1 for r in b.get("results", []) if not r.get("match"))})
        if a == "mirror_pending":   # (tools/accept_mirror.sh) mirror_pending.json: the accepted rows, mirror_state 'pending'
            # unless a 'mirrored' call named them; seq ascending, seq > after, at most limit; mirror_off: 404 (an older site);
            # mirror_kill: 409 with its text as the error (empty: accept_killed), the site's kill switch or OMA_ACCEPT_CREDIT off
            # (app/api/queue/route.ts: 409 accept_killed / accept_credit_off; mirror_kill_403: 403 instead, an older site)
            if os.path.exists(os.path.join(D, "mirror_off")): return self.send(404, {"error": "mirror_disabled"})
            if os.path.exists(os.path.join(D, "mirror_kill")): return self.send(403 if os.path.exists(os.path.join(D, "mirror_kill_403")) else 409, {"error": read("mirror_kill", "").strip() or "accept_killed"})
            done = {int(x) for x in read("mirrored.done", "").split()}
            requeued = json.loads(read("mirror_identities.done", "[]"))
            # (a row that is no object: served as it is, first, to test the tool's parse)
            rows = sorted((r for r in json.loads(read("mirror_pending.json", "[]")) if not isinstance(r, dict) or (r["seq"] not in done and r.get("acceptance") not in requeued and r["seq"] > int(b.get("after") or 0))), key=lambda r: r["seq"] if isinstance(r, dict) else 0)
            lim = max(1, int(b.get("limit") or 100))
            return self.send(200, {"ok": True, "files": rows[:lim], **({"more": True} if len(rows) > lim else {})})
        if a == "mirror_requeue":
            if os.path.exists(os.path.join(D, "mirror_off")): return self.send(404, {"error": "mirror_disabled"})
            if os.path.exists(os.path.join(D, "mirror_kill")): return self.send(403 if os.path.exists(os.path.join(D, "mirror_kill_403")) else 409, {"error": read("mirror_kill", "").strip() or "accept_killed"})
            identities = b.get("acceptances")
            seqs = b.get("seqs")
            safe_int = lambda x: type(x) in (int, float) and abs(x) <= 9007199254740991 and x == int(x)
            nullable_text = lambda x: x is None or isinstance(x, str) and len(x) <= 128
            if (not isinstance(seqs, list) or not 1 <= len(seqs) <= 2000 or not all(safe_int(x) and x > 0 for x in seqs)
                or not isinstance(identities, list) or len(identities) != len(seqs)
                or any(not isinstance(x, dict) or set(("seq", "claim", "hzKeyId", "hzSeq", "acceptedAt")) - x.keys()
                       or not safe_int(x["seq"]) or x["seq"] != seqs[i]
                       or not nullable_text(x["claim"]) or not nullable_text(x["hzKeyId"])
                       or not (x["hzSeq"] is None or safe_int(x["hzSeq"]))
                       or not isinstance(x["acceptedAt"], str) or not 1 <= len(x["acceptedAt"]) <= 40
                       for i, x in enumerate(identities))):
                return self.send(400, {"error": "bad_request"})
            if not isinstance(b.get("reason"), str) or not b["reason"].strip() or len(b["reason"]) > 240:
                return self.send(400, {"error": "bad_request"})
            identities = [{k: x[k] for k in ("seq", "claim", "hzKeyId", "hzSeq", "acceptedAt")} for x in identities]
            current = json.loads(read("mirror_pending.json", "[]"))
            completed = json.loads(read("mirror_identities.done", "[]"))
            landed = {int(x) for x in read("mirrored.done", "").split()}
            matching = []
            for x in identities:
                if x not in matching and x not in completed and x["seq"] not in landed and any(isinstance(r, dict) and r.get("acceptance") == x for r in current): matching.append(x)
            if os.path.exists(os.path.join(D, "mirror_requeue_fail")): return self.send(503, {"error": "unavailable"})
            seqs = [x["seq"] for x in matching]
            with open(os.path.join(D, "mirror_identities.done"), "w") as f: json.dump(completed + matching, f)
            reason = b["reason"].strip()
            queue_reason = "already proved: " + reason[len("already_proved:"):].strip() if reason.startswith("already_proved:") else "mirror: " + reason
            log("mirror_requeued.log", {"seqs": seqs, "acceptances": matching, "reason": reason, "queueReason": queue_reason})
            with open(os.path.join(D, "mirror_requeued.done"), "a") as f: f.write(" ".join(str(x) for x in seqs) + "\n")
            return self.send(200, {"ok": True, "updated": len(seqs)})
        if a == "mirrored":   # logged to mirrored.log; its seqs no longer pending (mirrored.done); mirror_kill as above
            if os.path.exists(os.path.join(D, "mirror_kill")): return self.send(403 if os.path.exists(os.path.join(D, "mirror_kill_403")) else 409, {"error": read("mirror_kill", "").strip() or "accept_killed"})
            if os.path.exists(os.path.join(D, "mirrored_fail")): return self.send(503, {"error": "unavailable"})   # (a report lost)
            log("mirrored.log", {"seqs": b.get("seqs"), "mirror_sha": b.get("mirror_sha"), "already": b.get("already", False), "lagSeconds": b.get("lagSeconds")})
            with open(os.path.join(D, "mirrored.done"), "a") as f: f.write(" ".join(str(x) for x in b.get("seqs", [])) + "\n")
            return self.send(200, {"ok": True, "updated": len(b.get("seqs", []))})
        if a == "main_state":
            if os.path.exists(os.path.join(D, "main_state_error")): return self.send(503, {"ok": False, "error": "unavailable"})
            d = read("main_state_delay", "").strip()
            if d: time.sleep(float(d))
            st = main_state()
            if st["commit"] and not st["pending"]:
                files = json.loads(read("main_files.json", "{}"))
                st["unknownLens"] = [{"path": p, "blob": e["blob"]} for p, e in sorted(files.items())
                                     if p.startswith("proofs/") and e.get("normLen") is None][:500]
            self.send(200, {"ok": True, "state": st, **({"acceptMode": lane_mode} if lane_mode else {})})
            # main_swap.json: the index moves once a claim was served, right after the first main_state answered then
            # (main.json becomes it; main_swap.cmd, if any, is run first: e.g. another lane's push to main)
            if os.path.exists(os.path.join(D, "main_swap.armed")):
                os.remove(os.path.join(D, "main_swap.armed"))
                if os.path.exists(os.path.join(D, "main_swap.cmd")):
                    import subprocess
                    subprocess.run(["bash", os.path.join(D, "main_swap.cmd")], check=False)
                os.replace(os.path.join(D, "main_swap.json"), os.path.join(D, "main.json"))
            return
        if a == "main_sync":   # as lib/submitstore.ts mainSync
            st = main_state()
            files = json.loads(read("main_files.json", "{}"))
            c, base, sid, k = b.get("commit"), b.get("base"), b.get("syncId"), b.get("seq")
            log("main_sync.log", {x: b.get(x) for x in ("commit", "base", "expect", "expectSync", "syncId", "seq", "observedAt", "reset", "more")}
                | {"added": len(b.get("added", [])), "removed": len(b.get("removed", [])), "bytes": n})
            log("main_sync.bodies", b)
            if "gone" in b: return self.send(400, {"error": "bad_request", "hint": "gone"})
            now = time.time()
            es = b.get("expectSync")
            if b.get("reset"):
                ok = st["commit"] is None and st["pending"] is None or st["pending"] is None and es is None and st["commit"] == b.get("expect") or \
                    st["pending"] is not None and st["pendingAt"] is not None and iso_epoch(st["pendingAt"]) < now - 15 * 60 and \
                    es is not None and st["syncId"] == es.get("syncId") and st["seq"] == es.get("seq")
            elif k == 1: ok = st["pending"] is None and bool(base) and st["commit"] == base
            else: ok = st["pending"] == c and st["syncId"] == sid and st["seq"] == k - 1
            # (observations strictly ordered: a sync that does not keep the commit, observed before the record's or in
            # the same second of another commit, is refused)
            observed = min((b.get("observedAt") or "")[:19] + "Z", iso(now))
            if (b.get("reset") or st["commit"] != c) and not fresh(st, c, observed): ok = False
            dup = st["syncId"] == sid and st["seq"] == k and (st["pending"] == c or st["pending"] is None and st["commit"] == c)
            if not ok or dup:
                return self.send(200, {"ok": dup, "result": "ok" if dup else "base_mismatch", "state": st})
            def observe():
                if not (st.get("observedAt") and st["observedAt"] > observed): st.update(observedAt=observed, observedCommit=c)
            if b.get("reset"):
                files = {}; st.update(commit=None, syncedAt=None, gen=st["gen"] + 1); observe()
            elif k == 1 and st["commit"] != c: observe()
            for p in b.get("removed", []): files.pop(p, None)
            for e in b.get("added", []): files[e["path"]] = {x: e[x] for x in ("blob", "normLen", "addedAt")}
            st.update(pending=c, pendingAt=iso(now), syncId=sid, seq=k)
            if not b.get("more"):
                same = not b.get("reset") and k == 1 and base == c and not b.get("added") and not b.get("removed")
                observe()
                st.update(commit=c, syncedAt=iso(now), gen=st["gen"] + (0 if same else 1), pending=None, pendingAt=None)
            with open(os.path.join(D, "main_files.json"), "w") as f: json.dump(files, f)
            with open(os.path.join(D, "main.json"), "w") as f: json.dump(st, f)
            if read("main_drop_answer", "").strip() == str(k):
                os.remove(os.path.join(D, "main_drop_answer")); return self.send(500, {"error": "mock: the answer is lost"})
            return self.send(200, {"ok": True, "result": "ok", "state": st})
        if a == "main_invalidate":   # as lib/submitstore.ts mainInvalidate
            st = main_state()
            log("main_sync.log", {"invalidate": True} | {x: b.get(x) for x in ("commit", "gen", "main", "observedAt")})
            observed = min((b.get("observedAt") or "")[:19] + "Z", iso(time.time()))
            if st["pending"] is None and st["commit"] == b.get("commit") and st["gen"] == b.get("gen") and b.get("main") != b.get("commit") \
                    and fresh(st, b.get("main"), observed):
                st.update(commit=None, syncedAt=None, gen=st["gen"] + 1, observedAt=observed, observedCommit=b.get("main"))
                with open(os.path.join(D, "main.json"), "w") as f: json.dump(st, f)
                return self.send(200, {"ok": True, "result": "ok", "state": st})
            dup = st["commit"] is None and st["pending"] is None and st.get("observedCommit") == b.get("main") and st.get("observedAt") == observed
            return self.send(200, {"ok": dup, "result": "ok" if dup else "base_mismatch", "state": st})
        return self.send(400, {"error": "bad_request"})

# (MOCK_THREADS=1: requests answered at once, each in its own thread: a slow answer does not hold the next one)
from http.server import ThreadingHTTPServer
# (port 0: a free port of the system's choosing, written to the file MOCK_PORT_FILE names once it is bound)
srv = (ThreadingHTTPServer if os.environ.get("MOCK_THREADS") == "1" else HTTPServer)(("127.0.0.1", int(sys.argv[1])), H)
if os.environ.get("MOCK_PORT_FILE"):
    with open(os.environ["MOCK_PORT_FILE"] + ".tmp", "w") as f:
        f.write(str(srv.server_address[1]))
    os.replace(os.environ["MOCK_PORT_FILE"] + ".tmp", os.environ["MOCK_PORT_FILE"])
srv.serve_forever()
