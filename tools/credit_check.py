#!/usr/bin/env python3
"""Credited exactly once: the independent credits-vs-accepted check (Julian, 19 Dec 2026 21:09Z, from Codex's live-prep
review). READ ONLY everywhere: two SELECTs (one on D1, one on Supabase) and an in-memory SQLite.

Why: the shadow scorecard (tools/shadow_scorecard.sql) reads D1 only. D1 knows what the accept decided (sub_accept,
sub_accept_double) and a receipt's credit STATE (sub_queue.credit = 'ok'), but not the awards themselves: a receipt
credited twice, a pull request and a receipt both credited for one path, or a landed receipt whose award never got
written all read "agreement" there. The awards live in the credit store, the Supabase Postgres behind lib/db.ts
(app/api/verdict -> verdict2/verdict3/registerReduction/logEvent):
  - public.oma_solutions   one row per credited first solve (proofs/<problem>.lean), pr_url UNIQUE, verdict 'accepted'
  - public.oma_reductions  one row per credited reduction (reductions/<id>.lean), pr_url UNIQUE
  - public.oma_events      kind 'formalized' (statements/<problem>.lean) and kind 'shorter' (a shorter proof), detail =
                           the credited link
The credited link (pr_url / detail) is a pull request (https://github.com/<repo>/pull/<n>, or .../pull/<n>#<path> for a
[batch] file) or a site receipt (<site>/r/<seq>#<path>, lib/submitcore.ts receiptUrl, used both for a receipt landed by
the site's lanes and for one credited at the checking server's acceptance). So each award row gives:
  award_id (unique), receipt_seq (null for a pull request's award), path, kind ('new', or 'shorter': excluded).

The check (Julian's SQL, CHECK_SQL below; real_credits = those award rows):
  expected  the receipts the accept says are (live) or would be (shadow) credited at acceptance, by the time of that
            credit: COALESCE(sub_accept_double.credit_at, sub_accept.accepted_at when would_credit = 1) >= --since. A
            receipt first evaluated before the window and credited inside it is in (credit_at).
  receipt   per expected receipt: exactly 1 'new' award with that receipt_seq and path.
  path      per path of an expected receipt: exactly 1 expected receipt AND exactly 1 'new' award of ANY identity
            (receipt or pull request, at any time) for that path.
  Shorter-proof awards are left out on purpose. Receipt rows and path rows are separate checks (never added up).
  A missing award (actual 0) is a failure only once the receipt's landing and credit are no longer pending (sub_queue
  state queued/claimed, or landed/accepted with credit not yet 'ok' or 'refused': pending, reported, not bad).
  --mode shadow (OMA_ACCEPT_CREDIT "0": nothing is credited at acceptance, so the award table has none of these): each
  expected receipt stands for the award it would have had (one 'new' award, unless the receipt has real ones of its own,
  e.g. it later landed the normal way, which in live would have been the same award), checked against the real awards,
  pull requests included, the same way: a would-credit receipt whose path a pull request was also credited for is bad.

Every row must come back bad = 0 before OMA_ACCEPT_CREDIT "1" (docs/accept-live-runbook.md). Exit 0: no bad row; 1: a
bad row; 2: usage or input error.

How to run (docs/accept-live-runbook.md, "Credited exactly once"):
  1. D1 (read only):   python3 tools/credit_check.py d1-sql --since <ISO>                     (the SELECT, to look at)
                       python3 tools/credit_check.py check --since <ISO> --mode shadow|live --d1 remote --awards <file>
     --d1 remote runs that SELECT through `npx --no-install wrangler d1 execute oma-submissions --remote --json`
     (CLOUDFLARE_API_TOKEN with D1 read, CLOUDFLARE_ACCOUNT_ID). Or export it yourself (the same command with --json,
     saved to a file) and pass --d1-json <file>.
  2. Supabase (read only): python3 tools/credit_check.py awards-sql --since <ISO> --d1 remote > awards.sql
     prints ONE SELECT over the award tables, limited to the problems of the expected paths. Run it in the Supabase SQL
     editor (Run, then export the result as CSV) or with psql (`psql "$URL" --csv -v ON_ERROR_STOP=1 -f awards.sql >
     awards.csv`; the file starts with SET TRANSACTION READ ONLY). Pass the CSV (or a JSON array of the same rows) as
     --awards.
"""
import argparse, csv, json, os, re, sqlite3, subprocess, sys

ISO = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}(:\d{2}(\.\d{1,3})?)?Z$")
RECEIPT_URL = re.compile(r"/r/(\d{1,18})#(.+)$")
PR_URL = re.compile(r"^https://github\.com/[^/]+/[^/]+/pull/(\d+)(?:#(.+))?$")
PROBLEM_ID = re.compile(r"^[A-Za-z0-9_.'-]{1,200}$")   # (lib/submitcore.ts PATH_RE's name)
PATH_RE = {
    "proofs": re.compile(r"^proofs/(.+)\.lean$"),
    "statements": re.compile(r"^statements/(.+)\.lean$"),
    "reductions": re.compile(r"^reductions/(.+\.R\d{1,2})\.lean$"),
}

# D1 (oma-submissions): the accept's decisions, read only. sub_accept and sub_accept_double are ACCEPT_SCHEMA's
# (lib/acceptshadow.ts; both created together); sub_queue is the store's.
D1_SQL = """SELECT a.seq, a.path, a.would_credit, a.accepted_at, d.credit_at, q.state, q.credit
FROM sub_accept a LEFT JOIN sub_accept_double d ON d.seq = a.seq LEFT JOIN sub_queue q ON q.seq = a.seq
WHERE COALESCE(d.credit_at, CASE WHEN a.would_credit = 1 THEN a.accepted_at END) >= '{since}'
ORDER BY a.seq"""

# Julian's SQL (19 Dec 21:09Z) with real_credits bound to the award rows, the pending rule and --mode shadow's
# would-credit awards added. :since and :shadow are bound parameters.
CHECK_SQL = """
WITH expected AS (
  SELECT a.seq, a.path, x.state, x.credit,
         (x.state IN ('queued', 'claimed') OR (x.state IN ('landed', 'accepted') AND COALESCE(x.credit, '') NOT IN ('ok', 'refused'))) AS pending
  FROM exp_accept a LEFT JOIN exp_double d ON d.seq = a.seq LEFT JOIN exp_queue x ON x.seq = a.seq
  WHERE COALESCE(d.credit_at, CASE WHEN a.would_credit = 1 THEN a.accepted_at END) >= :since
), credits AS (
  SELECT award_id, receipt_seq, path FROM real_credits WHERE kind = 'new'
  UNION ALL
  SELECT 'would-credit:' || e.seq, e.seq, e.path FROM expected e
  WHERE :shadow = 1 AND NOT EXISTS (SELECT 1 FROM real_credits c WHERE c.kind = 'new' AND c.receipt_seq = e.seq AND c.path = e.path)
), per_receipt AS (
  SELECT receipt_seq, path, COUNT(*) AS n FROM credits WHERE receipt_seq IS NOT NULL GROUP BY receipt_seq, path
), per_path AS (
  SELECT path, COUNT(*) AS n FROM credits GROUP BY path
), expected_paths AS (
  SELECT path, COUNT(*) AS n, MIN(pending) AS all_pending FROM expected GROUP BY path
)
SELECT 'receipt' AS scope, e.path, e.seq, 1 AS expected, COALESCE(c.n, 0) AS actual, e.pending AS pending,
       COALESCE(c.n, 0) <> 1 AND NOT (COALESCE(c.n, 0) = 0 AND e.pending) AS bad
FROM expected e LEFT JOIN per_receipt c ON c.receipt_seq = e.seq AND c.path = e.path
UNION ALL
SELECT 'path', e.path, NULL, e.n, COALESCE(c.n, 0), e.all_pending,
       e.n <> 1 OR (COALESCE(c.n, 0) <> 1 AND NOT (COALESCE(c.n, 0) = 0 AND e.all_pending))
FROM expected_paths e LEFT JOIN per_path c ON c.path = e.path
ORDER BY 1, 2, 3
"""


def die(msg):
    print(f"credit_check: {msg}", file=sys.stderr)
    sys.exit(2)


def since_arg(s):
    if not ISO.match(s or ""):
        die(f"--since: not an ISO UTC time: {s!r}")
    return s


def d1_rows(args):
    """The D1 export: rows of D1_SQL, from wrangler (--d1 remote), a saved wrangler --json file, or a SQLite file."""
    sql = D1_SQL.format(since=args.since)
    if args.d1_sqlite:
        con = sqlite3.connect(f"file:{args.d1_sqlite}?mode=ro", uri=True)
        con.row_factory = sqlite3.Row
        try:
            return [dict(r) for r in con.execute(sql)]
        finally:
            con.close()
    if args.d1_json:
        with open(args.d1_json) as f:
            data = json.load(f)
    elif args.d1 == "remote":
        db = os.environ.get("OMA_SCORECARD_DB", "oma-submissions")
        if db in ("oma-catalog", "lts-bio-desk", "lts-proposals"):
            die(f"refused database {db}")
        out = subprocess.run(["npx", "--no-install", "wrangler", "d1", "execute", db, "--remote", "--json", "--command", sql],
                             capture_output=True, text=True, timeout=300)
        if out.returncode != 0:
            die(f"wrangler failed: {out.stderr[-400:] or out.stdout[-400:]}")
        data = json.loads(out.stdout)
    else:
        die("one of --d1 remote, --d1-json <file>, --d1-sqlite <file> is needed")
    if isinstance(data, list) and data and isinstance(data[0], dict) and "results" in data[0]:
        data = data[0]["results"]
    if not isinstance(data, list):
        die("the D1 export is not a list of rows")
    return data


def problem_of(path):
    """(table, id) the credit store keys an award of this path by, or None."""
    for kind, rx in PATH_RE.items():
        m = rx.match(path or "")
        if m and PROBLEM_ID.match(m.group(1)):
            return kind, m.group(1)
    return None


def awards_sql(paths):
    """One read-only SELECT over the credit store's award rows, for the problems of these paths (Supabase Postgres)."""
    probs, reds = set(), set()
    for p in paths:
        k = problem_of(p)
        if not k:
            die(f"a path the credit store cannot key (no award could be looked up for it): {p!r}")
        (reds if k[0] == "reductions" else probs).add(k[1])
    lit = lambda xs: ", ".join("'" + x.replace("'", "''") + "'" for x in sorted(xs)) or "NULL"
    return f"""SET TRANSACTION READ ONLY;
-- tools/credit_check.py awards-sql: the award rows of {len(probs)} problem(s) and {len(reds)} reduction(s); READ ONLY.
SELECT 'solution:' || s.id::text AS award_id, 'solution' AS source, s.problem_id, s.pr_url AS link, s.created_at
  FROM public.oma_solutions s WHERE s.verdict = 'accepted' AND s.problem_id IN ({lit(probs)})
UNION ALL
SELECT 'reduction:' || r.id, 'reduction', r.id, r.pr_url, r.created_at
  FROM public.oma_reductions r WHERE r.id IN ({lit(reds)})
UNION ALL
SELECT 'event:' || e.id::text, e.kind, e.problem_id, e.detail, e.created_at
  FROM public.oma_events e WHERE e.kind IN ('formalized', 'shorter') AND e.problem_id IN ({lit(probs)})
ORDER BY 1;
"""


def award_row(r):
    """A credit-store row -> (award_id, receipt_seq, path, kind, link). The link decides receipt_seq and, when it names
    one, the path; else the path is the award's own (its problem's file)."""
    src, pid, link = str(r.get("source") or ""), str(r.get("problem_id") or ""), str(r.get("link") or "")
    derived = {"solution": f"proofs/{pid}.lean", "shorter": f"proofs/{pid}.lean",
               "formalized": f"statements/{pid}.lean", "reduction": f"reductions/{pid}.lean"}.get(src)
    if derived is None:
        raise ValueError(f"unknown award source {src!r}")
    seq, path = None, derived
    m = RECEIPT_URL.search(link)
    if m:
        seq, path = int(m.group(1)), m.group(2)
    else:
        m = PR_URL.match(link)
        if m and m.group(2):
            path = m.group(2)
    return (str(r["award_id"]), seq, path, "shorter" if src == "shorter" else "new", link)


def load_awards(path):
    if path.endswith(".json"):
        with open(path) as f:
            rows = json.load(f)
    else:
        with open(path, newline="") as f:
            rows = list(csv.DictReader(f))
    return [award_row(r) for r in rows]


def run_check(d1, awards, since, shadow):
    con = sqlite3.connect(":memory:")
    con.executescript("""
      CREATE TABLE exp_accept (seq INTEGER PRIMARY KEY, path TEXT NOT NULL, would_credit INTEGER, accepted_at TEXT);
      CREATE TABLE exp_double (seq INTEGER PRIMARY KEY, credit_at TEXT);
      CREATE TABLE exp_queue (seq INTEGER PRIMARY KEY, state TEXT, credit TEXT);
      CREATE TABLE real_credits (award_id TEXT PRIMARY KEY, receipt_seq INTEGER, path TEXT NOT NULL, kind TEXT NOT NULL, link TEXT);
    """)
    for r in d1:
        con.execute("INSERT INTO exp_accept VALUES (?, ?, ?, ?)", (int(r["seq"]), r["path"], r.get("would_credit"), r.get("accepted_at")))
        if r.get("credit_at") is not None:
            con.execute("INSERT INTO exp_double VALUES (?, ?)", (int(r["seq"]), r["credit_at"]))
        if r.get("state") is not None:
            con.execute("INSERT INTO exp_queue VALUES (?, ?, ?)", (int(r["seq"]), r["state"], r.get("credit")))
    # (award_id is unique: a duplicate id in the export is an input error, never silently one award)
    try:
        con.executemany("INSERT INTO real_credits VALUES (?, ?, ?, ?, ?)", awards)
    except sqlite3.IntegrityError as e:
        die(f"the awards export repeats an award_id: {e}")
    con.row_factory = sqlite3.Row
    return [dict(x) for x in con.execute(CHECK_SQL, {"since": since, "shadow": 1 if shadow else 0})]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("d1-sql", "awards-sql", "check"):
        p = sub.add_parser(name)
        p.add_argument("--since", required=True, type=since_arg)
        if name != "d1-sql":
            p.add_argument("--d1", choices=["remote"])
            p.add_argument("--d1-json")
            p.add_argument("--d1-sqlite")
        if name == "check":
            p.add_argument("--mode", choices=["live", "shadow"], required=True)
            p.add_argument("--awards", required=True, help="the awards-sql result: CSV with a header, or a JSON array")
            p.add_argument("--json", action="store_true", help="print the rows as JSON lines")
    a = ap.parse_args(argv)
    if a.cmd == "d1-sql":
        print(D1_SQL.format(since=a.since) + ";")
        return 0
    d1 = d1_rows(a)
    if a.cmd == "awards-sql":
        print(awards_sql({r["path"] for r in d1}), end="")
        return 0
    try:
        awards = load_awards(a.awards)
    except (OSError, ValueError, KeyError, json.JSONDecodeError) as e:
        die(f"--awards: {e}")
    rows = run_check(d1, awards, a.since, a.mode == "shadow")
    bad = [r for r in rows if r["bad"]]
    if a.json:
        for r in rows:
            print(json.dumps(r, sort_keys=True))
    else:
        print("scope\tpath\tseq\texpected\tactual\tpending\tbad")
        for r in rows:
            print("\t".join("" if r[k] is None else str(r[k]) for k in ("scope", "path", "seq", "expected", "actual", "pending", "bad")))
    n_r = sum(1 for r in rows if r["scope"] == "receipt")
    n_p = len(rows) - n_r
    pend = sum(1 for r in rows if r["pending"] and not r["bad"])
    print(f"credit_check ({a.mode}, since {a.since}): {n_r} receipt rows, {n_p} path rows, {len(bad)} bad, {pend} pending"
          f"{'' if not bad else ': NOT credited exactly once'}", file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
