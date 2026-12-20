#!/usr/bin/env python3
"""tools/status_snapshot.py (the credit-check cron, .github/workflows/credit-check.yml): the snapshot builder and the
red/green rule, with the reads replaced by stubs (no network, no database). A read failure is red with null counts,
never "0 bad"; a credited-twice receipt is red; a landed receipt whose credit is still owed is pending, not bad; the
snapshot is written even when red (one upsert into sub_meta, an allowed key only); bad[] is capped under 64,000 chars;
the sender's fields and the pr-ingest log parsing. Problem ids and links: EXAMPLES.
Run: python3 -I tests/test_status_snapshot.py
"""
import datetime as dt, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "tools"))
import status_snapshot as ss   # noqa: E402

NOW = dt.datetime(2026, 12, 20, 12, 0, 0, tzinfo=dt.timezone.utc)
SINCE = "2026-12-20T00:00:00.000Z"
IN = "2026-12-20T06:00:00.000Z"
SITE = "https://lefttosolve.com"
FAILS = []
CREDIT_KEYS = {"updated_at", "since", "rows_checked", "bad_count", "bad", "awards_last_hour", "red", "error"}
SENDER_KEYS = {"updated_at", "rewind_hold", "caught_up_through", "from_sweep", "caught_up_sweep", "last_run", "error"}


def fail(msg):
    FAILS.append(msg)
    print(f"FAIL: {msg}", file=sys.stderr)


def ok(cond, msg, detail=""):
    if cond:
        print(f"ok: {msg}")
    else:
        fail(f"{msg}: {detail}")


def exp(seq, path, state="landed", credit="ok"):
    """a D1_SQL row: a receipt credited at acceptance inside the window"""
    return {"seq": seq, "path": path, "would_credit": 1, "accepted_at": IN, "credit_at": IN, "state": state, "credit": credit}


def award(i, seq, problem, source="solution"):
    path = f"proofs/{problem}.lean"
    return {"award_id": f"log:{i}", "source": source, "problem_id": problem, "link": f"{SITE}/r/{seq}#{path}"}


def stub_awards(rows, log=True):
    def read(paths):
        return [ss.cc.award_row(r) for r in rows], log
    return read


def raises(msg):
    def f(*a):
        raise ss.ReadError(msg)
    return f


def stats(n=3, any_row=True):
    return lambda: (n, any_row)


def snap_of(d1_rows, awards, log=True, st=None, since=SINCE):
    return ss.credit_snapshot(NOW, since, lambda s: d1_rows, stub_awards(awards, log), st or stats())


# --- green: every expected receipt credited once ---------------------------------------------------------------------
s, rows, pend = snap_of([exp(1, "proofs/alpha.lean")], [award(1, 1, "alpha")])
ok(set(s) == CREDIT_KEYS and not s["red"] and s["bad_count"] == 0 and s["rows_checked"] == 2 and s["error"] is None
   and s["since"] == SINCE and s["awards_last_hour"] == 3 and s["bad"] == [], "a clean window is green", s)

# --- bad row: a receipt credited twice (a receipt award and a PR award on its path) -> red ----------------------------
twice = [award(1, 1, "beta"), {"award_id": "log:2", "source": "solution", "problem_id": "beta",
                                "link": "https://github.com/example/open-math-agents/pull/9"}]
s, rows, _ = snap_of([exp(1, "proofs/beta.lean")], twice)
ok(s["red"] and s["bad_count"] == 1 and s["bad"] == [{"scope": "path", "path": "proofs/beta.lean", "seq": None,
                                                       "expected": 1, "actual": 2}] and s["error"] is None,
   "a path credited twice is red, with its bad row", s)
s, _, _ = snap_of([exp(1, "proofs/gamma.lean")], [award(1, 1, "gamma"), award(2, 1, "gamma", "closed")])
ok(s["red"] and s["bad_count"] >= 1, "a receipt and a #closed parent credit on one path is red", s)

# --- missing award, nothing pending -> bad; still owed -> pending, not bad --------------------------------------------
s, _, _ = snap_of([exp(5, "proofs/delta.lean", "landed", "ok")], [])
ok(s["red"] and s["bad_count"] == 2 and {b["scope"] for b in s["bad"]} == {"receipt", "path"},
   "a landed, credited receipt with no award is bad (receipt and path rows)", s)
s, _, pend = snap_of([exp(6, "proofs/eps.lean", "landed", "owed"), exp(7, "proofs/zeta.lean", "claimed", None),
                      exp(8, "proofs/eta.lean", "queued", None)], [])
ok(not s["red"] and s["bad_count"] == 0 and pend == 6 and s["rows_checked"] == 6,
   "landed with credit 'owed', claimed and queued: pending, not bad (green)", (s, pend))
ok(any("6 pending" in x for x in ss.credit_summary(s, pend)), "the summary shows the pending count", ss.credit_summary(s, pend))
s, _, _ = snap_of([{"seq": 9, "path": "proofs/theta.lean", "would_credit": 1, "accepted_at": IN, "credit_at": None,
                    "state": None, "credit": None}], [])
ok(s["red"] and s["bad_count"] == 2, "a receipt with no sub_queue row (unknown) counts bad", s)

# --- read failures: red, counts null, never "0 bad" ------------------------------------------------------------------
s, _, _ = ss.credit_snapshot(NOW, SINCE, raises("D1 HTTP 500"), stub_awards([]), stats())
ok(s["red"] and s["bad_count"] is None and s["rows_checked"] is None and "D1 HTTP 500" in (s["error"] or ""),
   "a D1 read failure is red with null counts", s)
s, _, _ = ss.credit_snapshot(NOW, SINCE, lambda x: [exp(1, "proofs/a.lean")], raises("credit store: connection failed"), stats())
ok(s["red"] and s["bad_count"] is None and "credit store" in (s["error"] or ""), "an awards read failure is red", s)
s, _, _ = ss.credit_snapshot(NOW, SINCE, lambda x: [exp(1, "proofs/a.lean")], stub_awards([award(1, 1, "a")]),
                             raises("credit store: ERROR: permission denied for table oma_credit_awards"))
ok(s["red"] and s["awards_last_hour"] is None and s["bad_count"] == 0 and "permission denied" in s["error"],
   "a failed award count read is red even with 0 bad", s)
s, _, _ = snap_of([exp(1, "proofs/a.lean")], [], st=stats(0, False))
ok(s["red"] and s["bad_count"] is None and "reads empty" in (s["error"] or ""),
   "an award log that reads empty (RLS) is red, with no count", s)
s, _, _ = snap_of([exp(1, "proofs/a.lean")], [award(1, 1, "a")], log=False)
ok(s["red"] and s["bad_count"] is None and "marker" in (s["error"] or ""), "an export without the log's marker is red", s)
s, _, _ = snap_of([], [], since="yesterday")
ok(s["red"] and s["since"] is None and "since" in (s["error"] or ""), "a bad --since is red", s)
s, _, _ = snap_of([exp(1, "proofs/a.lean")], [award(1, 1, "a"), award(1, 1, "a")])
ok(s["red"] and s["bad_count"] is None and "award_id" in (s["error"] or ""), "a repeated award_id (credit_check die) is red", s)
# the real read_awards (credit_check's awards_sql and load_awards) over a stubbed psql
SQL_SEEN = []
CSV = ("award_id,source,problem_id,link,created_at\r\norigin:log,origin,log,,2026-12-20 12:00:00+00\r\n"
       f"log:1,solution,iota,{SITE}/r/11#proofs/iota.lean,2026-12-20 06:00:00+00\r\n")
real_psql, real_env = ss.psql, ss.credit_env
ss.psql = lambda sql, env, what, csv_out=False: SQL_SEEN.append((sql, csv_out)) or CSV
ss.credit_env = lambda: {}
s, _, _ = ss.credit_snapshot(NOW, SINCE, lambda x: [exp(11, "proofs/iota.lean")], ss.read_awards, stats())
ok(not s["red"] and s["bad_count"] == 0 and SQL_SEEN and SQL_SEEN[0][1] and SQL_SEEN[0][0].startswith("SET TRANSACTION READ ONLY;")
   and "'iota'" in SQL_SEEN[0][0] and "public.oma_credit_awards" in SQL_SEEN[0][0], "read_awards: credit_check's read-only SELECT, its CSV", (s, SQL_SEEN))
s, _, _ = ss.credit_snapshot(NOW, SINCE, lambda x: [exp(1, "notes/x.txt")], ss.read_awards, stats())
ok(s["red"] and s["bad_count"] is None and "cannot key" in (s["error"] or ""), "a path the store cannot key (awards_sql die) is red", s)
ss.psql = lambda sql, env, what, csv_out=False: "award_id,source,problem_id,link,created_at\norigin:log,origin,log,,x\nlog:1,weird,a,b,x\n"
s, _, _ = ss.credit_snapshot(NOW, SINCE, lambda x: [exp(1, "proofs/a.lean")], ss.read_awards, stats())
ok(s["red"] and s["bad_count"] is None and "unknown award source" in (s["error"] or ""), "an award row credit_check cannot read is red", s)
ss.psql, ss.credit_env = real_psql, real_env
for w in ("INSERT", "UPDATE", "DELETE", "DROP", "ALTER", "TRUNCATE"):
    if w in ss.AWARD_STATS_SQL.upper() or w in ss.LEDGER_SQL.upper():
        fail(f"a read query contains {w}")
ok(ss.AWARD_STATS_SQL.startswith("SET TRANSACTION READ ONLY;") and ss.LEDGER_SQL.startswith("SET TRANSACTION READ ONLY;"),
   "every Postgres read is a READ ONLY transaction")

# --- since: default window and normalization -------------------------------------------------------------------------
ok(ss.parse_since("", NOW) == "2026-12-19T12:00:00.000Z" and ss.parse_since("2026-12-19T14:43Z", NOW) == "2026-12-19T14:43:00.000Z",
   "since: 24 h by default, normalized to milliseconds", (ss.parse_since("", NOW), ss.parse_since("2026-12-19T14:43Z", NOW)))

# --- cap: 4,000 bad rows stay under 64,000 chars, bad_count keeps the full count -------------------------------------
many = [exp(i, f"proofs/p{i:05d}_{'x' * 30}.lean") for i in range(1, 2001)]
s, _, _ = snap_of(many, [])
v = json.dumps(s, separators=(",", ":"), sort_keys=True)
ok(s["bad_count"] == 4000 and 0 < len(s["bad"]) < 4000 and len(v) <= ss.CAP_CHARS, "bad[] is capped under the size limit",
   (s["bad_count"], len(s["bad"]), len(v)))

# --- the write: one upsert, allowed keys only, written even when red -------------------------------------------------
calls = []
real_query = ss.d1_query
ss.d1_query = lambda sql, params=None: calls.append((sql, params)) or []
try:
    ss.write_snapshot("accept_kill", {})
    fail("write_snapshot accepted a key outside KEYS")
except ValueError:
    print("ok: write_snapshot refuses any other sub_meta key")
ss.read_d1_expected = raises("D1 HTTP 503")
ss.read_award_stats = stats()
os.environ.pop("GITHUB_STEP_SUMMARY", None)
rc = ss.main(["credit", "--since", SINCE], now=NOW)
ok(rc == 1 and len(calls) == 1 and calls[0][0] == ss.UPSERT_SQL and calls[0][1][0] == "credit_check_last"
   and json.loads(calls[0][1][1])["red"] is True and json.loads(calls[0][1][1])["bad_count"] is None,
   "a red check is still written (one upsert), then exits 1", (rc, calls))
ok(ss.UPSERT_SQL.startswith("INSERT INTO sub_meta (k, v) VALUES (?, ?) ON CONFLICT (k) DO UPDATE SET v = excluded.v")
   and all(w not in ss.UPSERT_SQL.upper() for w in ("DELETE", "SUB_ACCEPT", "CREDIT")), "the one write touches sub_meta only")
ss.d1_query = lambda sql, params=None: (_ for _ in ()).throw(ss.ReadError("D1 HTTP 403 (10000: Authentication error)"))
rc = ss.main(["credit", "--since", SINCE], now=NOW)
ok(rc == 3, "a failed snapshot write exits 3", rc)
ss.d1_query = real_query
ok(ss.d1_results({"success": True, "result": [{"success": True, "results": [{"seq": 1}]}]}) == [{"seq": 1}],
   "d1_results reads the API's rows")
for bad_answer in ({"success": False, "errors": [{"code": 7500, "message": "no such table: sub_accept"}]}, {"success": True, "result": []}):
    try:
        ss.d1_results(bad_answer)
        fail(f"d1_results accepted {bad_answer}")
    except ss.ReadError as e:
        print(f"ok: d1_results refuses an off answer ({e})")

# --- psql errors name no host -----------------------------------------------------------------------------------------
e = ss.pg_error('psql: error: connection to server at "db.secret-host.example" (10.0.0.1), port 5432 failed: timeout', "credit store")
ok(e == "credit store: connection failed" and "secret-host" not in e, "a connection error names no host", e)
e = ss.pg_error('psql:/tmp/x.sql:3: ERROR:  relation "public.oma_credit_awards" does not exist', "credit store")
ok("does not exist" in e, "an SQL error is kept", e)
for url in ("", "mysql://u:p@h/db", "postgresql://u@h/db", "postgresql://u:p@h/db?sslmode=disable"):
    try:
        ss.pg_env(url, "", "credit store")
        fail(f"pg_env accepted {url!r}")
    except ss.ReadError:
        pass
env = ss.pg_env("postgresql://ro_user:p%40ss@h.example:6543/postgres?sslmode=require", "", "credit store")
ok(env["PGPASSWORD"] == "p@ss" and env["PGSSLMODE"] == "verify-full" and env["PGPORT"] == "6543"
   and not any(k.startswith("OMA_") for k in env), "pg_env: verified TLS, credentials in the environment only")

# --- sender_status ----------------------------------------------------------------------------------------------------
NEXT_LOG = """2026-12-20T11:00:00.0000000Z ##[group]Run set -euo pipefail
2026-12-20T11:00:00.0000000Z echo "PR ledger: next run in ${wait}s (exit '${RC}')"
2026-12-20T11:00:00.0000000Z 6) echo "PR ledger: migration 040 missing: no dispatch (the schedule retries)"; exit 0 ;;
2026-12-20T11:00:00.0000000Z ##[endgroup]
2026-12-20T11:00:01.0000000Z PR ledger: next run in 300s (exit '5')
"""
LEDGER_LOG = """2026-12-20T10:59:00.0000000Z ##[group]Run python3 tools/pr_ledger.py
2026-12-20T10:59:00.0000000Z ##[endgroup]
2026-12-20T10:59:58.0000000Z ALERT PR ledger: the invalidate (not-caught-up) was not acknowledged: the site may read the last seed until it ages out
2026-12-20T10:59:59.0000000Z ALERT PR ledger: the invalidate (not-caught-up) was not acknowledged: the site may read the last seed until it ages out
"""
ok(ss.next_exit(NEXT_LOG) == (5, None), "the next job's exit code, not the echoed script", ss.next_exit(NEXT_LOG))
ok(ss.next_exit(NEXT_LOG.replace("(exit '5')", "(exit '')"))[0] is None, "an empty exit code reads null")
ok(ss.next_exit("x ##[group]a\nx ##[endgroup]\n2026-12-20T11:00:01.0000000Z PR ledger: migration 040 missing: no dispatch (the schedule retries)\n")[0] == 6,
   "rc 6's own line reads 6")
ok(ss.next_exit(NEXT_LOG.split("##[endgroup]")[0] + "##[endgroup]\n")[0] is None, "the script's own text is never read as output")
ok(ss.owed_doubts(LEDGER_LOG) == ["not-caught-up"] and ss.owed_doubts("") == [], "owed doubts, deduplicated")

RUNS = {"workflow_runs": [{"id": 30}, {"id": 20}]}
JOBS = {30: {"jobs": [{"name": "ledger", "id": 301, "status": "completed", "completed_at": "2026-12-20T11:40:00Z"},
                      {"name": "next", "id": 302, "status": "in_progress"}]},
        20: {"jobs": [{"name": "ledger", "id": 201, "status": "completed", "completed_at": "2026-12-20T10:59:59Z"},
                      {"name": "next", "id": 202, "status": "completed", "conclusion": "success"}]}}


def gh(path, raw=False):
    if "/workflows/" in path:
        return RUNS
    if "/runs/" in path:
        return JOBS[int(path.split("/runs/")[1].split("/")[0])]
    return {"/jobs/202/logs": NEXT_LOG, "/jobs/201/logs": LEDGER_LOG}[path[path.index("/jobs/"):]]


os.environ["GITHUB_REPOSITORY"] = "example/open-math-agents"
last, notes = ss.read_last_run(gh)
ok(last == {"at": "2026-12-20T10:59:59.000Z", "exit_code": 5, "owed_doubts": ["not-caught-up"]} and notes == [],
   "last_run: the newest run whose next job finished", (last, notes))

row = {"rewind_hold": False, "caught_up_through": "2026-12-20T11:58:00.5+00:00", "from_sweep": 41, "caught_up_sweep": 42,
       "main_tip": "abc"}
s, red = ss.sender_snapshot(NOW, lambda: row, lambda: (last, []))
ok(set(s) == SENDER_KEYS and not red and s["rewind_hold"] is False and s["caught_up_through"] == "2026-12-20T11:58:00.500Z"
   and s["from_sweep"] == 41 and s["caught_up_sweep"] == 42 and s["last_run"]["exit_code"] == 5 and s["error"] is None
   and "main_tip" not in s, "sender_status from the ledger row and the last run", s)
s, red = ss.sender_snapshot(NOW, raises("writer store: connection failed"), raises("GitHub HTTP 403 on /repos"))
ok(red and s["rewind_hold"] is None and s["caught_up_through"] is None and s["last_run"]["exit_code"] is None
   and "writer store" in s["error"] and "GitHub" in s["error"], "unreadable sender fields are null with an error, red", s)
s, red = ss.sender_snapshot(NOW, lambda: {"from_sweep": 3}, lambda: (last, []))
ok(red and s["from_sweep"] == 3 and s["rewind_hold"] is None and "rewind_hold" in s["error"],
   "a missing column is null with a note, never a guess", s)

if FAILS:
    print(f"{len(FAILS)} failure(s)", file=sys.stderr)
    sys.exit(1)
print("status snapshot: all cases passed")
