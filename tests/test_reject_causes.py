#!/usr/bin/env python3
"""tools/reject_causes.py: the daily count by cause and the repeated-failure candidates, on a local sqlite copy of the
tables it reads (sub_queue, sub_receipts, main_files, main_sync; no network). Real reason texts (the lanes', the purge's,
the accept lane's "checking server: " ones, the site's LINT_PREREQUISITE ones) land in their cause; an accepted receipt
(which has landed_at) is counted once; candidates need distinct accounts, never a path that ever landed or was accepted
(any age) or that main's CURRENT index generation holds; a stale index says "unknown"; a problem whose steps each fail
for few accounts shows at problem level; a read failure exits 2, never "0".
Run: python3 -I -B tests/test_reject_causes.py
"""
import contextlib, io, json, os, re, sqlite3, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TOOL = os.path.join(os.path.dirname(HERE), "tools", "reject_causes.py")
sys.path.insert(0, os.path.dirname(TOOL))
sys.dont_write_bytecode = True
import reject_causes as rc   # noqa: E402

FAILS = []


def ok(cond, msg):
    if not cond:
        FAILS.append(msg)
        print(f"FAIL: {msg}", file=sys.stderr)


SCHEMA = [
    "CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, received_at TEXT NOT NULL, handle TEXT NOT NULL, path TEXT NOT NULL)",
    "CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, state TEXT NOT NULL, reason TEXT, landed_at TEXT, updated_at TEXT NOT NULL)",
    "CREATE INDEX sub_queue_state ON sub_queue (state, seq)",   # the site's: the planner must not prefer it
    "CREATE INDEX sub_receipts_path ON sub_receipts (path, seq)",
    "CREATE TABLE main_files (path TEXT PRIMARY KEY, blob TEXT NOT NULL, norm_len INTEGER, added_at TEXT, load_gen INTEGER) WITHOUT ROWID",
    "CREATE TABLE main_sync (k INTEGER PRIMARY KEY, commit_sha TEXT NOT NULL, synced_at TEXT NOT NULL, observed_at TEXT, obs_commit TEXT,"
    " gen INTEGER NOT NULL DEFAULT 0, load_gen INTEGER NOT NULL DEFAULT 0, pending TEXT, pending_at TEXT, sync_id TEXT, seq INTEGER NOT NULL DEFAULT 0)",
]
D1 = "2026-12-19T10:00:00.000Z"
D2 = "2026-12-20T10:00:00.000Z"
OLD = "2026-12-01T10:00:00.000Z"
NOW = "2026-12-20T12:00:00Z"
CS = "checking server: "

# (seq, handle, path, state, reason, landed_at, updated_at)
ROWS = [
    (1, "a", "proofs/ex-1.lean", "rejected", "already proved: proofs/ex-1.lean is on main. A new proof ...", None, D1),
    (2, "b", "proofs/ex-2.lean", "rejected", "already on main", None, D1),
    (3, "c", "proofs/ex-3.lean", "rejected", "not_shorter", None, D2),
    (4, "d", "proofs/ex-4.lean", "rejected", "already_on_main", None, D2),
    (5, "e", "proofs/ex-5.lean", "rejected", "an earlier receipt (12) has this file", None, D2),
    (6, "e2", "proofs/ex-6.lean", "rejected", CS + "already proved: proofs/ex-6.lean is on main.", None, D2),
    (7, "g", "proofs/ex-7.R1.H1.lean", "rejected", "filed early: received before its prerequisite reductions/ex-7.R1.lean", None, D2),
    (8, "h", "proofs/ex-8.lean", "rejected", "lint: a step needs its reduction merged first: wait for reductions/ex-8.R1.lean", None, D2),
    (9, "h2", "proofs/ex-9.lean", "rejected", CS + "lint: unknown reduction target ex-9.R4", None, D2),
    (10, "h3", "proofs/ex-10.lean", "rejected", "lint: statements/ex-10.lean has no Lean statement yet: send statements/ first", None, D2),
    (11, "i", "proofs/ex-11.lean", "landed", None, D2, D2),
    # an accepted receipt has landed_at (the accept sets it); a later credit update moved updated_at to another day
    (12, "j", "proofs/ex-12.lean", "accepted", None, D2, "2026-12-21T01:00:00.000Z"),
    (13, "k", "proofs/ex-13.lean", "rejected", "something new", None, D2),
    (14, "l", "proofs/ex-14.lean", "rejected", "replacement proof for proofs/ex-14.lean must preserve -- Credit:", None, D2),
    (15, "m", "proofs/ex-15.lean", "rejected", "its statement is flagged in review", None, D2),
    (16, "n", "proofs/ex-16.lean", "rejected", "timeout (repeat: 2 earlier timeouts on this input within 6 h)", None, D2),
    (17, "o", "proofs/ex-17.lean", "rejected", "parity: main's tools/check.sh changed", None, D2),
    (18, "p", "proofs/ex-18.lean", "rejected", "does not compile (exit 137: killed)", None, D2),
    (19, "r", "proofs/ex-19.lean", "rejected", "timeout: Lean over 1778 s", None, D2),
    (90, "s", "proofs/ex-90.lean", "rejected", CS + "compiler reported errors", None, D2),
    (91, "t", "proofs/ex-91.lean", "rejected", "unknown identifier 'flagged'", None, D2),
    # a path candidate: three accounts fail the same path, nobody passes, not on main
    (20, "x1", "proofs/bad.R1.H1.lean", "rejected", "does not compile", None, D2),
    (21, "x2", "proofs/bad.R1.H1.lean", "rejected", CS + "does not compile", None, D2),
    (22, "X3", "proofs/bad.R1.H1.lean", "rejected", "lint: free proposition field", None, D2),
    # timeouts and ordering do not make a candidate
    (23, "y1", "proofs/hard.lean", "rejected", "timeout: Lean over 1778 s", None, D2),
    (24, "y2", "proofs/hard.lean", "rejected", "timeout: Lean over 1778 s", None, D2),
    (25, "y3", "proofs/hard.lean", "rejected", "timeout: Lean over 1778 s", None, D2),
    # one account failing four times: not a candidate (and "solo" vs "SOLO" is one account)
    (30, "solo", "proofs/solo.lean", "rejected", "does not compile", None, D2),
    (31, "solo", "proofs/solo.lean", "rejected", "does not compile", None, D2),
    (32, "SOLO", "proofs/solo.lean", "rejected", "does not compile", None, D2),
    # three accounts fail, but a receipt landed long ago (outside every window): not a candidate
    (40, "p1", "proofs/fine.lean", "rejected", "does not compile", None, D2),
    (41, "p2", "proofs/fine.lean", "rejected", "does not compile", None, D2),
    (42, "p3", "proofs/fine.lean", "rejected", "does not compile", None, D2),
    (43, "p4", "proofs/fine.lean", "landed", None, OLD, OLD),
    # three accounts fail, path on main in the current generation: not a candidate
    (50, "q1", "proofs/onmain.lean", "rejected", "does not compile", None, D2),
    (51, "q2", "proofs/onmain.lean", "rejected", "does not compile", None, D2),
    (52, "q3", "proofs/onmain.lean", "rejected", "does not compile", None, D2),
    # three accounts fail, path in an OLD index generation only: still a candidate
    (53, "w1", "proofs/oldgen.lean", "rejected", "does not compile", None, D2),
    (54, "w2", "proofs/oldgen.lean", "rejected", "does not compile", None, D2),
    (55, "w3", "proofs/oldgen.lean", "rejected", "does not compile", None, D2),
    # outside the window: not counted
    (60, "old", "proofs/old.lean", "rejected", "already on main", None, OLD),
    # still queued: not a decision; a flag hold and a quarantine count as snapshots
    (70, "z", "proofs/queued.lean", "queued", None, None, D2),
    (71, "z2", "proofs/held.lean", "queued", "its statement is flagged in review", None, D2),
    (72, "z3", "proofs/q.lean", "quarantined", "quarantined", None, D2),
    # deferrals rejected after a week (tools/site_batch.sh block/plan_block), and the queue's own backstops
    (200, "u1", "proofs/w1.R1.H1.lean", "rejected", "its reductions/w1.R1.lean waits (waited a week)", None, D2),
    (201, "u2", "proofs/w2.lean", "rejected",
     "a prerequisite of it on main is not the one the checking server checked it against: checked again (waited a week)", None, D2),
    (202, "u3", "proofs/w3.R1.H1.lean", "rejected",
     "its reductions/w3.R1.lean was credited at the checking server's accept and is not on main yet (waited a week)", None, D2),
    (203, "u4", "proofs/w4.lean", "rejected",
     "kept since 2026-12-15T10:00:00Z, not landed within 96 hours: rejected, so it holds no place; send it again", None, D2),
    (204, "u5", "proofs/w5.lean", "rejected", "the push to main failed with this file alone, nothing else landing, since "
     "2026-12-19T10:00:00Z, over 24 hours: rejected, so it holds no place; send it again", None, D2),
    (205, "u6", "proofs/w6.lean", "rejected", "the content does not match its receipt", None, D2),
    # a prerequisite lint text wrapped by the trusted re-check (verdict_one.sh): ordering, and so never a candidate
    (206, "v1", "proofs/zz.lean", "rejected", "lint (trusted re-check): statements/zz.lean has no Lean statement yet", None, D2),
    (207, "v2", "proofs/zz.lean", "rejected", "lint (trusted re-check): statements/zz.lean has no Lean statement yet", None, D2),
    (208, "v3", "proofs/zz.lean", "rejected", CS + "lint (trusted re-check): statements/zz.lean has no Lean statement yet", None, D2),
]
# an Erdos1052-style cluster: 6 steps of one problem, two accounts each, 12 accounts in all
for k in range(6):
    for j in range(2):
        ROWS.append((100 + 2 * k + j, f"c{k}{j}", f"proofs/Cluster.R1.H{k + 1}.lean", "rejected", "does not compile", None, D2))


# the report's partial indexes, as the owner applies them (migrations/submissions/0021_sub_queue_report_at.sql)
MIG = open(os.path.join(os.path.dirname(HERE), "migrations", "submissions", "0021_sub_queue_report_at.sql")).read()
INDEXES = re.findall(r"^(CREATE INDEX IF NOT EXISTS sub_queue_(?:rejected|landed)_at [^;]*);", MIG, re.M)


def build(path, observed="2026-12-20T11:50:00.000Z", rows=None, files=()):
    db = sqlite3.connect(path)
    for s in SCHEMA + INDEXES:
        db.execute(s)
    for f in files:
        db.execute("INSERT INTO main_files VALUES (?, 'bx', 10, NULL, 7)", (f,))
    for seq, h, p, st, reason, landed, upd in (ROWS if rows is None else rows):
        db.execute("INSERT INTO sub_receipts VALUES (?, ?, ?, ?)", (seq, upd, h, p))
        db.execute("INSERT INTO sub_queue VALUES (?, ?, ?, ?, ?)", (seq, st, reason, landed, upd))
    db.execute("INSERT INTO main_files VALUES ('proofs/onmain.lean', 'b0', 10, NULL, 7)")
    db.execute("INSERT INTO main_files VALUES ('proofs/oldgen.lean', 'b1', 10, NULL, 6)")
    db.execute("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, load_gen) VALUES (1, 'c0', ?, ?, 7)", (observed, observed))
    db.commit()
    db.close()


def run(path, *extra):
    out = path + ".json"
    with contextlib.redirect_stdout(io.StringIO()) as buf:
        code = rc.main(["--sqlite", path, "--json", out, "--now", NOW, *extra])
    return code, json.load(open(out)), buf.getvalue()


with tempfile.TemporaryDirectory() as td:
    path = os.path.join(td, "d1.sqlite")
    build(path)
    code, rep, md = run(path)
    ok(code == 0, f"exit {code}")
    days = rep["days"]
    ok(set(days) == {"2026-12-19", "2026-12-20"}, f"days {sorted(days)} (Dec 1 is outside 14 days; the accept stays on its landed_at day)")
    d1, d2 = days.get("2026-12-19", {}), days.get("2026-12-20", {})
    ok(d1.get("duplicate") == 2, f"Dec 19 duplicate {d1.get('duplicate')}")
    ok(d2.get("duplicate") == 4, f"Dec 20 duplicate {d2.get('duplicate')} (not_shorter, already_on_main, earlier receipt, checking-server already proved)")
    ok(d2.get("bad_statement") == 1, f"bad_statement {d2.get('bad_statement')} (and not the 'flagged' identifier)")
    ok(d2.get("ordering") == 4 + 3 + 3, f"ordering {d2.get('ordering')} (lint texts, three week-waits, three trusted re-checks)")
    ok(d2.get("infra") == 3 + 3, f"infra {d2.get('infra')} (+ backstop, lone push, content mismatch)")
    ok(d2.get("timeout") == 4, f"timeout {d2.get('timeout')}")
    ok(d2.get("other") == 2, f"other {d2.get('other')} (the new text, and a Lean message naming 'flagged')")
    # real failures: 14 (replacement), 90, bad x3, solo x3, fine x3, onmain x3, oldgen x3, cluster x12
    ok(d2.get("real_failure") == 2 + 3 + 3 + 3 + 3 + 3 + 12, f"real_failure {d2.get('real_failure')}")
    ok(d2.get("landed") == 1 and d2.get("accepted") == 1, f"landed {d2.get('landed')} accepted {d2.get('accepted')} (each once)")
    decided = d2["rejected"] + d2["landed"] + d2["accepted"]
    ok(abs(d2.get("duplicate_share", 0) - round(4 / decided, 3)) < 1e-9, f"share {d2.get('duplicate_share')} of {decided}")
    ok(sorted(o["prefix"] for o in rep["other_prefixes"]) == ["something new", "unknown identifier 'flagged'"], f"other prefixes {rep['other_prefixes']}")
    ok(rep["snapshot"] == {"flag_holds_now": 1, "quarantined_now": 1}, f"snapshot {rep['snapshot']}")
    paths = sorted(c["path"] for c in rep["candidates"])
    ok(paths == ["proofs/bad.R1.H1.lean", "proofs/oldgen.lean"], f"path candidates {paths}")
    ok(all(c["on_main"] is False for c in rep["candidates"]), f"on_main {rep['candidates']}")
    probs = {p["problem"]: p for p in rep["candidate_problems"]}
    ok(set(probs) == {"Cluster"} and probs["Cluster"]["failing_paths"] == 6 and probs["Cluster"]["accounts"] == 12,
       f"problem candidates {rep['candidate_problems']}")
    ok("| Cluster | 6 | 12 | 12 |" in md and "| proofs/bad.R1.H1.lean | 3 | 3 |" in md, "markdown:\n" + md)

    # a stale index: candidates kept, on_main unknown (the on-main path cannot be excluded either)
    stale = os.path.join(td, "stale.sqlite")
    build(stale, observed="2026-12-20T08:00:00.000Z")
    code, rep, md = run(stale)
    ok(rep["main_index"] == "stale_or_absent" and all(c["on_main"] == "unknown" for c in rep["candidates"]), f"stale {rep['candidates']}")
    ok("proofs/onmain.lean" in [c["path"] for c in rep["candidates"]] and "unknown" in md, "stale index lists onmain as unknown")

    # the window is read by the partial indexes, not by a scan of sub_queue
    ok(len(INDEXES) == 2, f"site indexes {INDEXES}")
    db = sqlite3.connect(path)
    for name, sql, args in (("daily", rc.DAILY_SQL, ["2026-12-07"]), ("paths", rc.PATHS_SQL, ["2026-12-18T12:00:00", 3]),
                            ("rows", rc.FAIL_ROWS_SQL, ["2026-12-18T12:00:00"])):
        plan = " | ".join(r[3] for r in db.execute("EXPLAIN QUERY PLAN " + sql, args))
        ok("sub_queue_rejected_at" in plan and "SCAN q" not in plan, f"{name} plan: {plan}")
        if name == "daily":
            ok("sub_queue_landed_at" in plan, f"daily plan (landings): {plan}")
    plan = " | ".join(r[3] for r in db.execute("EXPLAIN QUERY PLAN " + rc.EVER_OK_SQL, ["[]"]))
    ok(plan.startswith("SCAN p") and "sub_receipts_path (path=?)" in plan and "SCAN q" not in plan and "SCAN r" not in plan,
       f"ever-ok plan (path first): {plan}")
    db.close()

    # thresholds
    code, rep, _ = run(path, "--min-handles", "4", "--problem-handles", "13")
    ok(rep["candidates"] == [] and rep["candidate_problems"] == [], "higher thresholds leave none")

    # a read failure (a database without the tables) exits 2 and prints no table
    empty = os.path.join(td, "empty.sqlite")
    sqlite3.connect(empty).close()
    p = subprocess.run([sys.executable, "-I", "-B", TOOL, "--sqlite", empty, "--now", NOW], capture_output=True, text=True)
    ok(p.returncode == 2 and "|" not in p.stdout, f"read failure exit {p.returncode} stdout {p.stdout!r}")

    # only one SELECT goes through the query function
    q = rc.make_query(path)
    for bad in ("DELETE FROM sub_queue", "SELECT 1; DELETE FROM sub_queue"):
        try:
            q(bad, [])
            ok(False, f"went through: {bad}")
        except ValueError:
            pass

def fail(seq, h, p):
    return (seq, h, p, "rejected", "does not compile", None, D2)


with tempfile.TemporaryDirectory() as td:
    # main first, then the per-problem cap: H1-H5 on main, H6-H8 not -> H6-H8 listed; a problem whose failing steps are
    # all on main is no problem candidate; a problem keeps only its steps off main
    rows, seq = [], 1000
    for k in range(1, 9):
        for j in range(3):
            rows.append(fail(seq, f"cap{k}{j}", f"proofs/Capped.R1.H{k}.lean")); seq += 1
    for k in range(1, 4):
        for j in range(3):
            rows.append(fail(seq, f"sol{k}{j}", f"proofs/Solved.R1.H{k}.lean")); seq += 1
    path = os.path.join(td, "cap.sqlite")
    build(path, rows=rows, files=[f"proofs/Capped.R1.H{k}.lean" for k in range(1, 6)] + [f"proofs/Solved.R1.H{k}.lean" for k in range(1, 4)])
    code, rep, _ = run(path)
    got = sorted(c["path"] for c in rep["candidates"])
    ok(got == [f"proofs/Capped.R1.H{k}.lean" for k in (6, 7, 8)], f"cap after main: {got}")
    probs = {p["problem"]: p for p in rep["candidate_problems"]}
    ok(set(probs) == {"Capped"} and probs["Capped"]["failing_paths"] == 3 and probs["Capped"]["accounts"] == 9,
       f"problems after main: {rep['candidate_problems']}")

    # many one-account paths cannot starve the path list (the threshold is applied before the limit)
    rows = [fail(20000 + i, f"one{i}", f"proofs/Big.R1.H{i}.lean") for i in range(20000)]
    rows += [fail(1, "a1", "proofs/real.lean"), fail(2, "a2", "proofs/real.lean"), fail(3, "a3", "proofs/real.lean")]
    path = os.path.join(td, "big.sqlite")
    build(path, rows=rows)
    code, rep, _ = run(path)
    ok([c["path"] for c in rep["candidates"]] == ["proofs/real.lean"], f"big: {rep['candidates'][:3]}")

    # an index observed a little after our clock (skew) is fresh
    path = os.path.join(td, "skew.sqlite")
    build(path, observed="2026-12-20T12:00:30.000Z")
    code, rep, _ = run(path)
    ok(rep["main_index"] == "fresh", f"skew: {rep['main_index']}")

    # the index reloaded between two of our reads (more than one batch of paths): unknown, never "not on main"
    q = rc.make_query(path)
    w = sqlite3.connect(path)
    calls = []

    def q2(sql, params):
        r = q(sql, params)
        if sql is rc.MAIN_SQL and not calls:
            calls.append(1)
            w.execute("UPDATE main_sync SET load_gen = 8 WHERE k = 1")
            w.commit()
        return r
    many = [f"proofs/m{i}.lean" for i in range(rc.BATCH + 10)]
    ok(rc.on_main(q2, many, rc.parse_ts(NOW)) is None, "reload between reads -> unknown")
    w.close()

ok(rc.problem_of("proofs/Erdos1.erdos_1.R2.H1.R1.H3.lean") == "Erdos1.erdos_1", "problem_of step")
ok(rc.problem_of("proofs/mo-12.lean") == "mo-12", "problem_of plain")

if FAILS:
    print(f"{len(FAILS)} failed", file=sys.stderr)
    sys.exit(1)
print("reject_causes: all passed")
