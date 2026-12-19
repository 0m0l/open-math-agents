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
    """rows: (seq, path, would_credit, accepted_at, credit_at or None, state, credit)"""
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
        con.execute("INSERT INTO sub_queue (seq, submission, state, credit, updated_at) VALUES (?, 'sub1', ?, ?, ?)", (seq, state, credit, at))
    con.commit()
    con.close()


def awards_csv(path, rows):
    """rows: (award_id, source, problem_id, link)"""
    with open(path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["award_id", "source", "problem_id", "link", "created_at"])
        for r in rows:
            w.writerow([*r, IN])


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
if rc != 0 or bad(rows) or len(rows) != 6:
    fail(f"clean window: rc {rc}, {rows}; {err}")
else:
    print("ok: a clean window (a proof, a statement, a reduction) passes, 3 receipt rows and 3 path rows")

# --- pending: a missing award while the credit is owed is reported, not bad; once 'ok', bad ------------------------
db3, aw3 = os.path.join(tmp, "d1c.sqlite"), os.path.join(tmp, "awc.csv")
d1(db3, [(1, "proofs/owed.lean", 1, IN, IN, "accepted", "owed"), (2, "proofs/q.lean", 1, IN, IN, "claimed", None)])
awards_csv(aw3, [])
rc, rows, err = check(db3, aw3, "live")
if rc != 0 or not all(r["pending"] for r in rows):
    fail(f"pending: rc {rc}, {rows}")
else:
    print("ok: a missing award with the credit still owed (or the receipt still claimed) is pending, not bad")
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

# --- shadow: the would-credit side against the pull requests' awards -------------------------------------------------
db5, aw5 = os.path.join(tmp, "d1e.sqlite"), os.path.join(tmp, "awe.csv")
d1(db5, [(1, "proofs/alone.lean", 1, IN, IN, "queued", None), (2, "proofs/prtoo.lean", 1, IN, IN, "landed", "ok"),
         (3, "proofs/landed.lean", 1, IN, IN, "landed", "ok"), (4, "proofs/two.lean", 1, IN, IN, "queued", None),
         (5, "proofs/two.lean", 1, IN, IN, "queued", None)])
awards_csv(aw5, [("solution:2", "solution", "prtoo", f"{REPO}/pull/12#proofs/prtoo.lean"),   # a [batch] pull request's file
                 ("solution:3", "solution", "landed", rcpt(3, "proofs/landed.lean"))])      # landed the normal way: its one award
rc, rows, err = check(db5, aw5, "shadow")
if rc != 1 or bad(rows) != [("path", "proofs/prtoo.lean", None), ("path", "proofs/two.lean", None)]:
    fail(f"shadow: rc {rc}, {bad(rows)}; {err}")
else:
    print("ok: shadow: a would-credit receipt whose path a pull request was credited for, and two would-credit receipts of one path, are bad; the rest pass")

# --- awards-sql: one read-only SELECT, limited to the expected paths' problems ----------------------------------------
out = subprocess.run([sys.executable, "-I", TOOL, "awards-sql", "--since", SINCE, "--d1-sqlite", db], capture_output=True, text=True)
sql = out.stdout
if out.returncode != 0 or not sql.startswith("SET TRANSACTION READ ONLY;") or "'twice'" not in sql or "'refused'" in sql \
        or any(w in sql.upper() for w in ("INSERT", "UPDATE ", "DELETE", "DROP", "ALTER")):
    fail(f"awards-sql: {out.returncode} {sql} {out.stderr}")
else:
    print("ok: awards-sql is one read-only SELECT over the expected paths' problems")

if FAILS:
    print(f"{len(FAILS)} failure(s)", file=sys.stderr)
    sys.exit(1)
print("credit check: all cases passed")
