#!/usr/bin/env python3
"""tools/credit_check.py (credited exactly once, Julian 19 Dec 2026 21:09Z) against a synthetic D1 (SQLite, the real
sub_accept / sub_accept_double DDL from migrations/submissions 0002 and 0011, the store's sub_queue) and a synthetic
credit store export (the rows tools/credit_check.py awards-sql selects from Supabase). Codex's four cases, which the
shadow scorecard reported as "agreement", must each come back bad; a clean window must come back clean; a missing award
whose credit is still pending is reported, not bad; a receipt first evaluated before the window but credited inside it
is checked; --mode shadow checks the would-credit side against pull request awards. Problem ids, handles, links: EXAMPLES.
Run: python3 -I tests/test_credit_check.py
"""
import csv, json, os, sqlite3, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TOOL = os.path.join(ROOT, "tools", "credit_check.py")
SINCE = "2026-12-19T14:43:00.000Z"
IN, BEFORE = "2026-12-19T16:00:00.000Z", "2026-12-18T10:00:00.000Z"
SITE, REPO = "https://lefttosolve.com", "https://github.com/example/open-math-agents"
FAILS = []


def fail(msg):
    FAILS.append(msg)
    print(f"FAIL: {msg}", file=sys.stderr)


def d1(path, rows):
    """rows: (seq, path, would_credit, accepted_at, credit_at or None, state, credit); state None: no sub_queue row"""
    con = sqlite3.connect(path)
    for mig in ("0002_sub_accept.sql", "0011_pr_ledger_c9.sql"):
        con.executescript(open(os.path.join(ROOT, "migrations", "submissions", mig)).read())
    con.executescript("""CREATE TABLE IF NOT EXISTS sub_queue (seq INTEGER PRIMARY KEY, submission TEXT NOT NULL, state TEXT NOT NULL,
     claim TEXT, claim_until TEXT, attempts INTEGER NOT NULL DEFAULT 0, reason TEXT, landed_sha TEXT, landed_at TEXT,
     credit TEXT, credit_due TEXT, retry_at TEXT, updated_at TEXT NOT NULL);""")
    for seq, p, wc, at, cat, state, credit in rows:
        con.execute("""INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger)
          VALUES (?, ?, ?, ?, ?, ?, ?)""", (seq, p, "%064x" % seq, at, cat or at, wc, wc))
        if cat:
            con.execute("INSERT INTO sub_accept_double (seq, credit_at) VALUES (?, ?)", (seq, cat))
        if state is not None:
            con.execute("INSERT INTO sub_queue (seq, submission, state, credit, updated_at) VALUES (?, 'sub1', ?, ?, ?)", (seq, state, credit, at))
    con.commit()
    con.close()


def awards_csv(path, rows, log=True, log_rows=None, full="t", marker_last=True):
    """rows: (award_id, source, problem_id, link); log: the export carries the award log's marker row (awards-sql), as
    psql --csv writes it: the LAST row, with log_rows (default: the rows written) and log_full_view"""
    with open(path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["award_id", "source", "problem_id", "link", "created_at", "log_rows", "log_full_view"])
        mark = ["origin:log", "origin", "log", "", IN, str(len(rows) if log_rows is None else log_rows), full]
        if log and not marker_last:
            w.writerow(mark)
        for r in rows:
            w.writerow([*r, IN, "", ""])
        if log and marker_last:
            w.writerow(mark)


def check(db, aw, mode):
    out = subprocess.run([sys.executable, "-I", TOOL, "check", "--since", SINCE, "--mode", mode, "--d1-sqlite", db,
                          "--awards", aw, "--json"], capture_output=True, text=True, timeout=60)
    rows = [json.loads(x) for x in out.stdout.splitlines() if x.strip()]
    return out.returncode, rows, out.stderr


def bad(rows):
    return sorted((r["scope"], r["path"], r["seq"]) for r in rows if r["bad"])


def rcpt(seq, path):
    return f"{SITE}/r/{seq}#{path}"


tmp = tempfile.mkdtemp()
db, aw = os.path.join(tmp, "d1.sqlite"), os.path.join(tmp, "awards.csv")

# --- live: Codex's four planted cases, each beside a clean receipt -------------------------------------------------
d1(db, [
    (1, "proofs/clean.lean", 1, IN, IN, "accepted", "ok"),        # clean: one award, its receipt's
    (2, "proofs/twice.lean", 1, IN, IN, "accepted", "ok"),        # (a) one receipt credited twice
    (3, "proofs/both.lean", 1, IN, IN, "accepted", "ok"),         # (b) a pull request AND the receipt credited
    (4, "proofs/nocredit.lean", 1, IN, IN, "landed", "ok"),       # (c) landed, credit 'ok', no award written
    (5, "proofs/pair.lean", 1, IN, IN, "accepted", "ok"),         # (d) two credited receipts for one path
    (6, "proofs/pair.lean", 1, IN, IN, "accepted", "ok"),
    (7, "proofs/refused.lean", 0, IN, None, "landed", "ok"),      # refused at acceptance: not expected, not checked
])
awards_csv(aw, [
    ("solution:1", "solution", "clean", rcpt(1, "proofs/clean.lean")),
    ("solution:2a", "solution", "twice", rcpt(2, "proofs/twice.lean")),
    ("solution:2b", "solution", "twice", rcpt(2, "proofs/twice.lean")),
    ("solution:3", "solution", "both", rcpt(3, "proofs/both.lean")),
    ("solution:3pr", "solution", "both", f"{REPO}/pull/77"),
    ("solution:5", "solution", "pair", rcpt(5, "proofs/pair.lean")),
    ("solution:6", "solution", "pair", rcpt(6, "proofs/pair.lean")),
    ("solution:7", "solution", "refused", rcpt(7, "proofs/refused.lean")),
    ("event:1", "shorter", "clean", f"{REPO}/pull/90"),            # a shorter proof: excluded on purpose
])
rc, rows, err = check(db, aw, "live")
want = [("path", "proofs/both.lean", None), ("path", "proofs/nocredit.lean", None), ("path", "proofs/pair.lean", None),
        ("path", "proofs/twice.lean", None), ("receipt", "proofs/nocredit.lean", 4), ("receipt", "proofs/twice.lean", 2)]
if rc != 1 or bad(rows) != want:
    fail(f"live, the four cases: rc {rc}, bad {bad(rows)}; {err}")
caught = {"(a) a receipt credited twice": ("receipt", "proofs/twice.lean", 2),
          "(b) a pull request and a receipt both credited for one path": ("path", "proofs/both.lean", None),
          "(c) a landed receipt with no credit": ("receipt", "proofs/nocredit.lean", 4),
          "(d) two credited receipts for one path": ("path", "proofs/pair.lean", None)}
for name, key in caught.items():
    print(("ok: caught " if key in bad(rows) else "MISSED ") + name)
    if key not in bad(rows):
        fail(f"missed {name}")
if any(r["path"] in ("proofs/clean.lean", "proofs/refused.lean") and r["bad"] for r in rows):
    fail(f"live: a clean row bad: {rows}")
if any(r["path"] == "proofs/refused.lean" for r in rows):
    fail("live: a receipt refused at acceptance was checked")

# --- a clean window: exit 0 --------------------------------------------------------------------------------------------
db2, aw2 = os.path.join(tmp, "d1b.sqlite"), os.path.join(tmp, "awb.csv")
d1(db2, [(1, "proofs/clean.lean", 1, IN, IN, "accepted", "ok"), (2, "statements/S.lean", 1, IN, IN, "accepted", "ok"),
         (3, "reductions/P.R1.lean", 1, IN, IN, "accepted", "ok")])
awards_csv(aw2, [("solution:1", "solution", "clean", rcpt(1, "proofs/clean.lean")),
                 ("event:9", "formalized", "S", rcpt(2, "statements/S.lean")),
                 ("reduction:P.R1", "reduction", "P.R1", rcpt(3, "reductions/P.R1.lean"))])
rc, rows, err = check(db2, aw2, "live")
if rc != 0 or bad(rows) or len(rows) != 6 or any(r.get("status") != "ok" for r in rows):
    fail(f"clean window: rc {rc}, {rows}; {err}")
else:
    print("ok: a clean window (a proof, a statement, a reduction) passes, 3 receipt rows and 3 path rows")
awards_csv(aw2, [("solution:1", "solution", "clean", rcpt(1, "proofs/clean.lean")),
                 ("event:9", "formalized", "S", rcpt(2, "statements/S.lean")),
                 ("reduction:P.R1", "reduction", "P.R1", rcpt(3, "reductions/P.R1.lean"))], log=False)
rc, rows, err = check(db2, aw2, "live")
if rc != 3 or bad(rows):
    fail(f"clean window from the award tables (no log): rc {rc}; {err}")
else:
    print("ok: the same window read from the award tables (no award log) is not proven: exit 3")

# --- pending: a missing award while the credit is owed is reported, not bad; once 'ok', bad ------------------------
db3, aw3 = os.path.join(tmp, "d1c.sqlite"), os.path.join(tmp, "awc.csv")
d1(db3, [(1, "proofs/owed.lean", 1, IN, IN, "accepted", "owed"), (2, "proofs/q.lean", 1, IN, IN, "claimed", None)])
awards_csv(aw3, [])
rc, rows, err = check(db3, aw3, "live")
if rc != 3 or not all(r.get("status") == "pending" for r in rows) or any(r["bad"] for r in rows):
    fail(f"pending: rc {rc}, {rows}")
else:
    print("ok: a missing award with the credit still owed (or the receipt still claimed) is pending: reported, exit 3, never clean")
con = sqlite3.connect(db3); con.execute("UPDATE sub_queue SET credit = 'ok' WHERE seq = 1"); con.commit(); con.close()
rc, rows, err = check(db3, aw3, "live")
if rc != 1 or ("receipt", "proofs/owed.lean", 1) not in bad(rows):
    fail(f"pending then ok: rc {rc}, {bad(rows)}")

# --- first evaluated before the window, credited inside it: checked (the scorecard dropped it) -----------------------
db4, aw4 = os.path.join(tmp, "d1d.sqlite"), os.path.join(tmp, "awd.csv")
d1(db4, [(1, "proofs/early.lean", 1, BEFORE, IN, "landed", "ok"), (2, "proofs/old.lean", 1, BEFORE, BEFORE, "landed", "ok")])
awards_csv(aw4, [])
rc, rows, err = check(db4, aw4, "live")
if [(r["scope"], r["seq"]) for r in rows] != [("path", None), ("receipt", 1)] or rc != 1:
    fail(f"early: rc {rc}, {rows}")
else:
    print("ok: a receipt first evaluated before the window and credited inside it is checked; one credited before is not")

# --- shadow: the would-credit side against the REAL awards only (no made-up award fills a gap) -------------------------
db5, aw5 = os.path.join(tmp, "d1e.sqlite"), os.path.join(tmp, "awe.csv")
d1(db5, [(1, "proofs/alone.lean", 1, IN, IN, "queued", None), (2, "proofs/prtoo.lean", 1, IN, IN, "landed", "ok"),
         (3, "proofs/landed.lean", 1, IN, IN, "landed", "ok"), (4, "proofs/two.lean", 1, IN, IN, "queued", None),
         (5, "proofs/two.lean", 1, IN, IN, "queued", None)])
awards_csv(aw5, [("solution:2", "solution", "prtoo", f"{REPO}/pull/12#proofs/prtoo.lean"),   # a [batch] pull request's file
                 ("solution:3", "solution", "landed", rcpt(3, "proofs/landed.lean"))])      # landed the normal way: its one award
rc, rows, err = check(db5, aw5, "shadow")
st = {(r["scope"], r["path"], r["seq"]): r.get("status") for r in rows}
if rc != 1 or bad(rows) != [("path", "proofs/prtoo.lean", None), ("path", "proofs/two.lean", None), ("receipt", "proofs/prtoo.lean", 2)] \
        or st.get(("receipt", "proofs/alone.lean", 1)) != "pending" or st.get(("receipt", "proofs/landed.lean", 3)) != "ok":
    fail(f"shadow: rc {rc}, {bad(rows)}, {st}; {err}")
else:
    print("ok: shadow: a would-credit receipt whose path a pull request got, and two would-credit receipts of one path, are bad; a queued one is pending; a landed one with its award is ok")

# --- the a4ebb677 review (Codex + Neon): each of these passed before (a made-up award, or real keys misread) ---------
# (1) shadow, missing: a would-credit receipt landed, credit 'ok', and no award anywhere
# (2) shadow, eligible then refused: first evaluation would credit (credit_at), a later one refused it, then rejected
# (3) shadow, first eligible inside the window (first evaluated before it): still queued, so pending, not clean
db6, aw6 = os.path.join(tmp, "d1f.sqlite"), os.path.join(tmp, "awf.csv")
d1(db6, [(1, "proofs/missing.lean", 1, IN, IN, "landed", "ok"),
         (2, "proofs/reversed.lean", 0, IN, IN, "rejected", None),
         (3, "proofs/firstin.lean", 0, BEFORE, IN, "queued", None)])
awards_csv(aw6, [])
rc, rows, err = check(db6, aw6, "shadow")
st = {(r["scope"], r["seq"] or r["path"]): r.get("status") for r in rows}
if rc != 1 or st.get(("receipt", 1)) != "bad" or st.get(("receipt", 2)) != "bad" or st.get(("receipt", 3)) != "pending":
    fail(f"review, shadow missing / reversed / first-in-window: rc {rc}, {st}; {err}")
else:
    print("ok: shadow: a missing award and an eligible-then-refused receipt are bad, one first eligible in the window is pending")
d1(os.path.join(tmp, "d1g.sqlite"), [(3, "proofs/firstin.lean", 0, BEFORE, IN, "queued", None)])
rc, rows, err = check(os.path.join(tmp, "d1g.sqlite"), aw6, "shadow")
if rc == 0:
    fail(f"review, shadow: a window with only a pending would-credit receipt passed: {rows}")
else:
    print("ok: shadow: a window whose would-credit receipt has no award yet cannot pass (exit 3)")

# (4) a reduction credited by its receipt AND by a pull request: the store's oma_reductions keeps ONE row (keyed by id,
#     on conflict do nothing), so from the tables the double is invisible; the award log has both events
db7, aw7 = os.path.join(tmp, "d1h.sqlite"), os.path.join(tmp, "awh.csv")
d1(db7, [(1, "reductions/Q.R1.lean", 1, IN, IN, "accepted", "ok")])
awards_csv(aw7, [("log:1", "reduction", "Q.R1", rcpt(1, "reductions/Q.R1.lean")),
                 ("log:2", "reduction", "Q.R1", f"{REPO}/pull/31#reductions/Q.R1.lean")])
rc, rows, err = check(db7, aw7, "live")
if rc != 1 or ("path", "reductions/Q.R1.lean", None) not in bad(rows):
    fail(f"review, reduction PR + receipt from the log: rc {rc}, {bad(rows)}; {err}")
else:
    print("ok: a reduction credited by a receipt and a pull request (two award log events) is bad")
awards_csv(aw7, [("reduction:Q.R1", "reduction", "Q.R1", rcpt(1, "reductions/Q.R1.lean"))], log=False)
rc, rows, err = check(db7, aw7, "live")
if rc == 0:
    fail("review, reduction from the tables only (one row, the double hidden) passed")
else:
    print("ok: the same from the award tables (one row) is not proven (no award log): exit %d" % rc)

# (5) a reduction's '#closed' parent credit (oma_verdict2: <the reduction's pr_url>#closed) is the parent's first solve,
#     proofs/<parent>.lean, from no receipt: with a receipt credited for that file too, the path is credited twice
db8, aw8 = os.path.join(tmp, "d1i.sqlite"), os.path.join(tmp, "awi.csv")
d1(db8, [(1, "proofs/parent.lean", 1, IN, IN, "accepted", "ok"), (2, "proofs/other.lean", 1, IN, IN, "accepted", "ok")])
awards_csv(aw8, [("log:1", "solution", "parent", rcpt(1, "proofs/parent.lean")),
                 ("log:2", "closed", "parent", f"{REPO}/pull/40#closed"),
                 ("log:3", "solution", "other", rcpt(2, "proofs/other.lean")),
                 ("log:4", "solution", "other", rcpt(7, "reductions/other.R1.lean") + "#closed")])
rc, rows, err = check(db8, aw8, "live")
if rc != 1 or bad(rows) != [("path", "proofs/other.lean", None), ("path", "proofs/parent.lean", None)]:
    fail(f"review, '#closed' parent credits: rc {rc}, {bad(rows)}; {err}")
else:
    print("ok: a '#closed' parent credit (a pull request's or a receipt's) counts for proofs/<parent>.lean: twice is bad")

# (6) an expected receipt with NO sub_queue row and no award: unknown, bad (it read as bad = NULL, i.e. clean)
db9, aw9 = os.path.join(tmp, "d1j.sqlite"), os.path.join(tmp, "awj.csv")
d1(db9, [(1, "proofs/noqueue.lean", 1, IN, IN, None, None)])
awards_csv(aw9, [])
rc, rows, err = check(db9, aw9, "live")
if rc != 1 or ("receipt", "proofs/noqueue.lean", 1) not in bad(rows) or any(r.get("status") != "unknown" for r in rows):
    fail(f"review, no sub_queue row: rc {rc}, {rows}; {err}")
else:
    print("ok: an expected receipt with no sub_queue row is unknown, counted bad")

# --- awards-sql: one read-only SELECT, limited to the expected paths' problems ----------------------------------------
out = subprocess.run([sys.executable, "-I", TOOL, "awards-sql", "--since", SINCE, "--d1-sqlite", db], capture_output=True, text=True)
sql = out.stdout
if out.returncode != 0 or not sql.startswith("SET TRANSACTION READ ONLY;") or "'twice'" not in sql or "'refused'" in sql \
        or "public.oma_credit_awards" not in sql or "'origin'" not in sql \
        or any(w in sql.upper() for w in ("INSERT", "UPDATE ", "DELETE", "DROP", "ALTER")):
    fail(f"awards-sql: {out.returncode} {sql} {out.stderr}")
else:
    print("ok: awards-sql is one read-only SELECT over the award log, for the expected paths' problems")
out = subprocess.run([sys.executable, "-I", TOOL, "awards-sql", "--from", "tables", "--since", SINCE, "--d1-sqlite", db],
                     capture_output=True, text=True)
if out.returncode != 0 or "public.oma_reductions" not in out.stdout or "'origin'" in out.stdout:
    fail(f"awards-sql --from tables: {out.returncode} {out.stdout} {out.stderr}")

# --- --since as milliseconds on both sides (Julian, 20 Dec): a --since without seconds never drops same-minute rows ---
def check_since(db, aw, since, extra=()):
    out = subprocess.run([sys.executable, "-I", TOOL, "check", "--since", since, "--mode", "live", *extra, "--awards", aw,
                          "--json"], capture_output=True, text=True, timeout=60)
    return out.returncode, [json.loads(x) for x in out.stdout.splitlines() if x.strip()], out.stderr


def seqs(rows):
    return sorted(r["seq"] for r in rows if r["scope"] == "receipt")


dbm, awm = os.path.join(tmp, "d1m.sqlite"), os.path.join(tmp, "awm.csv")
d1(dbm, [(1, "proofs/m1.lean", 1, "2026-12-19T14:42:59.999Z", None, "accepted", "ok"),
         (2, "proofs/m2.lean", 1, "2026-12-19T14:43:00.000Z", None, "accepted", "ok"),
         (3, "proofs/m3.lean", 1, "2026-12-19T14:43:05.000Z", None, "accepted", "ok"),
         (4, "proofs/m4.lean", 1, "2026-12-19T14:43:59.999Z", None, "accepted", "ok")])
awards_csv(awm, [(f"log:{i}", "solution", f"m{i}", rcpt(i, f"proofs/m{i}.lean")) for i in (1, 2, 3, 4)])
djson = os.path.join(tmp, "d1m.json")   # (the same rows as a wrangler --json export, unfiltered: the in-memory check's own filter)
con = sqlite3.connect(dbm); con.row_factory = sqlite3.Row
with open(djson, "w") as f:
    json.dump([{"success": True, "results": [dict(r) for r in con.execute(
        "SELECT a.seq, a.path, a.would_credit, a.accepted_at, NULL AS credit_at, q.state, q.credit, COUNT(*) OVER () AS n_total, 3 AS base_tables FROM sub_accept a "
        "JOIN sub_queue q ON q.seq = a.seq ORDER BY a.seq")]}], f)
con.close()
for since, want in (("2026-12-19T14:43Z", [2, 3, 4]), ("2026-12-19T14:43:05Z", [3, 4]),
                    ("2026-12-19T14:43:05.000Z", [3, 4]), ("2026-12-19T14:43:05.001Z", [4]), ("2026-12-19T14:43:5.1Z", None)):
    for src, extra in (("D1 SELECT", ["--d1-sqlite", dbm]), ("in-memory check", ["--d1-json", djson])):
        rc, rows, err = check_since(dbm, awm, since, extra)
        if want is None:
            if rc != 2 or rows:
                fail(f"since {since} ({src}): a malformed --since must stop the check (exit 2): rc {rc}; {err}")
        elif rc != 0 or seqs(rows) != want:
            fail(f"since {since} ({src}): rc {rc}, receipts {seqs(rows)} (want {want}); {err}")
print("ok: --since compared as milliseconds (minutes, seconds, ms forms), in D1's SELECT and in the in-memory check:"
      " same-minute rows are in, earlier ones out")
for since in ("2026-12-19 14:43", "2026-12-19T14:43", "2026-13-19T14:43Z", "2026-12-19T24:43Z", "yesterday", ""):
    rc, rows, err = check_since(dbm, awm, since, ["--d1-sqlite", dbm])
    if rc != 2 or rows:
        fail(f"bad --since {since!r}: rc {rc} (want 2, red); {err}")
print("ok: a bad --since is an error (exit 2), never a window")
# a D1 row whose credit time does not parse: returned by the SELECT anyway, and the check stops naming its seq
dbu = os.path.join(tmp, "d1u.sqlite")
d1(dbu, [(1, "proofs/m1.lean", 1, "2026-12-19T15:00:00.000Z", None, "accepted", "ok"),
         (8, "proofs/m2.lean", 1, "not a time", None, "accepted", "ok")])
rc, rows, err = check_since(dbu, awm, "2026-12-19T14:43Z", ["--d1-sqlite", dbu])
if rc != 2 or rows or "seq 8" not in err:
    fail(f"a D1 row with an unparsable credit time: rc {rc}, {rows}; {err}")
else:
    print("ok: a D1 row whose credit time does not parse stops the check (exit 2), its seq named")

# --- one award row credit_check cannot read: still red (exit 2), its award_id and the reason printed, nothing else ----
dbr, awr = os.path.join(tmp, "d1r.sqlite"), os.path.join(tmp, "awr.csv")
d1(dbr, [(1, "proofs/clean.lean", 1, IN, IN, "accepted", "ok")])
for bad_row, why in ((("log:77", "bogus", "clean", "https://example.invalid/PRIVATE-LINK-1"), "unknown award source"),
                     (("log:78", "solution", "clean", "https://example.invalid/r/9#notes/PRIVATE-LINK-2.txt"), "names no file")):
    awards_csv(awr, [("log:1", "solution", "clean", rcpt(1, "proofs/clean.lean")), bad_row])
    rc, rows, err = check(dbr, awr, "live")
    if rc != 2 or rows or bad_row[0] not in err or why not in err or "PRIVATE-LINK" in err or "example.invalid" in err:
        fail(f"an unreadable award row ({bad_row[0]}): rc {rc}, {rows}; {err!r}")
awards_csv(awr, [("log:1", "solution", "clean", rcpt(1, "proofs/clean.lean")), ("", "solution", "clean", "PRIVATE-LINK-3")])
rc, rows, err = check(dbr, awr, "live")
if rc != 2 or "no award_id" not in err or "PRIVATE-LINK" in err:
    fail(f"an award row without an id: rc {rc}; {err!r}")
print("ok: an award row credit_check cannot read stops the check (exit 2), printing its award_id and the reason only")

# --- review round 2, P1 1: partial D1 rows are never a false green (exit 2, d1_rows_partial) ---------------------------
dbp, awp = os.path.join(tmp, "d1p.sqlite"), os.path.join(tmp, "awp.csv")
d1(dbp, [(1, "proofs/p1.lean", 1, IN, IN, "accepted", "ok"), (2, "proofs/p2.lean", 1, IN, IN, "accepted", "ok")])
awards_csv(awp, [("log:1", "solution", "p1", rcpt(1, "proofs/p1.lean")), ("log:2", "solution", "p2", rcpt(2, "proofs/p2.lean"))])
rc, rows, err = check(dbp, awp, "live")
if rc != 0:
    fail(f"partial-rows baseline: the whole window must pass: rc {rc}; {err}")
def D1_SQL_OF(since):   # (the tool's own D1 SELECT, as `d1-sql` prints it)
    return subprocess.run([sys.executable, "-I", TOOL, "d1-sql", "--since", since], capture_output=True, text=True,
                          check=True).stdout.strip().rstrip(";")


con = sqlite3.connect(dbp); con.row_factory = sqlite3.Row
full = [dict(r) for r in con.execute(D1_SQL_OF(SINCE))]
con.close()
PARTIAL = {
    "a row without its credit_at / would_credit columns": [full[0], {k: v for k, v in full[1].items() if k not in ("credit_at", "would_credit")}],
    "a row cut from the export (n_total says 2)": [full[0]],
    "a row whose seq is text": [full[0], {**full[1], "seq": "2"}],
    "a row twice": [full[0], full[0]],
    "no n_total (an older D1_SQL)": [{k: v for k, v in r.items() if k != "n_total"} for r in full],
    "a row with a path of the wrong type": [full[0], {**full[1], "path": None}],
}
for name, data in PARTIAL.items():
    pj = os.path.join(tmp, "d1p.json")
    with open(pj, "w") as f:
        json.dump([{"success": True, "results": data}], f)
    rc, rows, err = check_since(dbp, awp, SINCE, ["--d1-json", pj])
    if rc != 2 or rows or "d1_rows_partial" not in err:
        fail(f"partial D1 rows ({name}): rc {rc} (want 2), {rows}; {err}")
print("ok: partial D1 rows (a column missing, a row cut, a seq off type, a row twice, no n_total) stop the check: exit 2")
pj = os.path.join(tmp, "d1empty.json")
with open(pj, "w") as f:
    json.dump([{"success": True, "results": []}], f)
rc, rows, err = check_since(dbp, awp, SINCE, ["--d1-json", pj])
if rc != 3 or "no expected receipt" not in err:
    fail(f"an empty D1 window must not pass: rc {rc}; {err}")
else:
    print("ok: an empty window is not proven (exit 3), never clean")

# --- review round 3, P1 1: a D1 error beside success:true, at either level, or no envelope, is never clean (exit 2) ------
# p2 credited twice: the whole window is bad; the partial result (row p1 alone, n_total 1) must never read as clean
awd = os.path.join(tmp, "awd.csv")
awards_csv(awd, [("log:1", "solution", "p1", rcpt(1, "proofs/p1.lean")), ("log:2", "solution", "p2", rcpt(2, "proofs/p2.lean")),
                 ("log:3", "solution", "p2", rcpt(2, "proofs/p2.lean"))])
pj = os.path.join(tmp, "d1w.json")
with open(pj, "w") as f:
    json.dump({"success": True, "errors": [], "messages": [], "result": [{"success": True, "results": full, "meta": {}}]}, f)
rc, rows, err = check_since(dbp, awd, SINCE, ["--d1-json", pj])
if rc != 1 or not any(r.get("status") != "ok" for r in rows):
    fail(f"envelope baseline: the whole window (the API's answer shape) must show the double credit: rc {rc}; {rows} {err}")
cut = [{**full[0], "n_total": 1}]
E = [{"code": 7500, "message": "SECRET-MSG"}]
ENVELOPES = {
    "errors beside success:true, per statement (wrangler)": [{"success": True, "errors": E, "results": cut}],
    "errors beside success:true, top level (API)": {"success": True, "errors": E, "result": [{"success": True, "results": cut}]},
    "errors beside success:true, per statement (API)": {"success": True, "errors": [], "result": [{"success": True, "errors": E, "results": cut}]},
    "errors null (API)": {"success": True, "errors": None, "result": [{"success": True, "results": cut}]},
    "no success flag (wrangler)": [{"results": cut}],
    "success false (wrangler)": [{"success": False, "results": cut}],
    "no statement success flag (API)": {"success": True, "errors": [], "result": [{"results": cut}]},
    "no top-level success flag (API)": {"errors": [], "result": [{"success": True, "results": cut}]},
    "a bare row list": cut,
    "two statements": [{"success": True, "results": cut}, {"success": True, "results": cut}],
}
for name, data in ENVELOPES.items():
    with open(pj, "w") as f:
        json.dump(data, f)
    rc, rows, err = check_since(dbp, awd, SINCE, ["--d1-json", pj])
    if rc != 2 or rows or "d1_unreadable" not in err or "SECRET-MSG" in err:
        fail(f"D1 envelope ({name}): rc {rc} (want 2, d1_unreadable, codes only), {rows}; {err}")
print("ok: a D1 error beside success:true (top level or per statement), no or a false success flag, a bare row list or two "
      "statements stop the check (exit 2, d1_unreadable), never a clean partial window")

# --- review round 3 follow-up: a view swapped in for a D1 source never reads green (exit 2, d1_rows_partial) ----------------
dbv = os.path.join(tmp, "d1v.sqlite")
d1(dbv, [(1, "proofs/p1.lean", 1, IN, IN, "accepted", "ok"), (2, "proofs/p2.lean", 1, IN, IN, "accepted", "ok")])
con = sqlite3.connect(dbv)
con.executescript("ALTER TABLE sub_accept_double RENAME TO sad_base; "
                  "CREATE VIEW sub_accept_double AS SELECT * FROM sad_base WHERE seq <> 2;")
con.commit(); con.close()
rc, rows, err = check_since(dbv, awd if os.path.exists(awd) else awp, SINCE, ["--d1-sqlite", dbv])
if rc != 2 or rows or "d1_rows_partial" not in err or "base tables" not in err:
    fail(f"a view in place of sub_accept_double must stop the check: rc {rc}; {rows} {err}")
else:
    print("ok: a view swapped in for a D1 source stops the check (exit 2, d1_rows_partial: not all base tables)")
cut_bt = [{**r, "base_tables": 2} for r in full]
pj = os.path.join(tmp, "d1bt.json")
with open(pj, "w") as f:
    json.dump([{"success": True, "results": cut_bt}], f)
rc, rows, err = check_since(dbp, awp, SINCE, ["--d1-json", pj])
if rc != 2 or "d1_rows_partial" not in err:
    fail(f"an export whose base_tables is not 3 must stop the check: rc {rc}; {err}")

# --- review round 2, P1 2: a partly visible award log never counts as complete (exit 2, award_log_incomplete) -----------
two = [("log:1", "solution", "p1", rcpt(1, "proofs/p1.lean")), ("log:2", "solution", "p2", rcpt(2, "proofs/p2.lean"))]
for name, kw, rows_in in (("a truncated export (the statement selected 3 rows, 2 arrived)", {"log_rows": 3}, two),
                          ("a cut export: the second award and nothing after it", {"log_rows": 2}, two[:1]),
                          ("a login that does not see every row (RLS)", {"full": "f"}, two),
                          ("a marker that is not the last row", {"marker_last": False}, two),
                          ("a marker without log_rows (an older awards-sql)", {"log_rows": ""}, two)):
    awards_csv(awp, rows_in, **kw)
    rc, rows, err = check(dbp, awp, "live")
    if rc != 2 or rows or "award_log_incomplete" not in err:
        fail(f"partial award log ({name}): rc {rc} (want 2), {rows}; {err}")
print("ok: a truncated, cut, partly visible or out-of-order award log export stops the check: exit 2, never complete")
awards_csv(awp, two)
with open(awp, "a", newline="") as f:
    csv.writer(f).writerow(["origin:log", "origin", "log", "", IN, "2", "t"])
rc, rows, err = check(dbp, awp, "live")
if rc != 2 or "award_log_incomplete" not in err:
    fail(f"two marker rows: rc {rc}; {err}")
aj = os.path.join(tmp, "awp.json")
with open(aj, "w") as f:
    json.dump([{"award_id": a, "source": b, "problem_id": c, "link": d} for a, b, c, d in two]
              + [{"award_id": "origin:log", "source": "origin", "problem_id": "log", "log_rows": 2, "log_full_view": True}], f)
rc, rows, err = check(dbp, aj, "live")
if rc != 0:
    fail(f"a whole award log as JSON must pass: rc {rc}; {err}")
with open(aj, "w") as f:
    json.dump([{"award_id": a, "source": b, "problem_id": c, "link": d} for a, b, c, d in two]
              + [{"award_id": "origin:log", "source": "origin", "problem_id": "log", "log_rows": 2, "log_full_view": False}], f)
rc, rows, err = check(dbp, aj, "live")
if rc != 2 or "award_log_incomplete" not in err:
    fail(f"a partly visible award log as JSON: rc {rc}; {err}")
print("ok: the award log's marker is checked in CSV and JSON exports alike (two markers, a partial view: exit 2)")
out = subprocess.run([sys.executable, "-I", TOOL, "awards-sql", "--since", SINCE, "--d1-sqlite", dbp], capture_output=True, text=True)
if out.returncode != 0 or "log_rows" not in out.stdout or "log_full_view" not in out.stdout or "relrowsecurity" not in out.stdout \
        or "ORDER BY u.log_rows IS NOT NULL, u.award_id" not in out.stdout:
    fail(f"awards-sql: the marker must carry log_rows and log_full_view, and come last: {out.stdout} {out.stderr}")
# review round 3, P1 2: a view never counts as the full log; catalog names are pg_catalog-qualified
if "c.relkind IN ('r', 'p') AND (" not in out.stdout or "FROM pg_catalog.pg_class c JOIN pg_catalog.pg_roles r" not in out.stdout \
        or " pg_policies" in out.stdout.replace("pg_catalog.pg_policies", "") or "::pg_catalog.regclass" not in out.stdout \
        or " pg_has_role(" in out.stdout or " unnest(" in out.stdout:
    fail(f"awards-sql: log_full_view must require a real table (relkind r/p) and name pg_catalog objects qualified: {out.stdout}")
else:
    print("ok: log_full_view requires a real table (relkind r or p) before any RLS branch, pg_catalog names qualified")

if FAILS:
    print(f"{len(FAILS)} failure(s)", file=sys.stderr)
    sys.exit(1)
print("credit check: all cases passed")
