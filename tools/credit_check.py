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

The check (Julian's SQL, CHECK_SQL below; real_credits = those award rows, NOTHING else: no award is ever made up):
  expected  the receipts the accept says are (live) or would be (shadow) credited at acceptance, by the time of that
            credit: COALESCE(sub_accept_double.credit_at, sub_accept.accepted_at when would_credit = 1) >= --since. A
            receipt first evaluated before the window and credited inside it is in (credit_at); so is one eligible and
            later refused (credit_at is its FIRST eligible evaluation, never cleared).
  receipt   per expected receipt: exactly 1 'new' award with that receipt_seq and path.
  path      per path of an expected receipt: exactly 1 expected receipt, exactly 1 'new' award of ANY identity (receipt,
            pull request, a reduction's '#closed' parent credit, at any time) for that path, and that award its receipt's.
  Shorter-proof awards are left out on purpose. Receipt rows and path rows are separate checks (never added up).
  Each row gets a status: ok; bad (credited 0 times once nothing is pending, or more than once); pending (no award yet
  while the receipt's landing or credit is still owed: sub_queue state queued/claimed, or landed/accepted with credit
  not 'ok' or 'refused'); unknown (the receipt has no sub_queue row: nothing can be said, counted as bad).
  --mode shadow (OMA_ACCEPT_CREDIT "0": nothing is credited at acceptance) checks the same rows against the REAL awards
  only (the receipt landing the normal way gives the award it would have had at acceptance): a would-credit receipt
  that never got its award (rejected, refused later, still owed) can never pass; before the a4ebb677 review a made-up
  "would-credit" award filled the gap, which hid exactly the cases the window must show.
  The awards come from the award log (supabase/pending-review/041_credit_awards.sql: public.oma_credit_awards,
  append-only, one row per award event, a skipped double included). Without it (awards-sql --from tables: the current
  rows of oma_solutions, oma_reductions, oma_events) a double reduction and a withdrawn award cannot be seen, so the
  result never passes (exit 3).

Every row must come back ok before OMA_ACCEPT_CREDIT "1" (docs/accept-live-runbook.md). Exit 0: every row ok and the
award log in use; 1: a bad or unknown row; 2: usage or input error; 3: no bad row, but a row still pending or no award
log (the window is not settled: run it again later, never read it as clean).

How to run (docs/accept-live-runbook.md, "Credited exactly once"):
  1. D1 (read only):   python3 tools/credit_check.py d1-sql --since <ISO>                     (the SELECT, to look at)
                       python3 tools/credit_check.py check --since <ISO> --mode shadow|live --d1 remote --awards <file>
     --d1 remote runs that SELECT through `npx --no-install wrangler d1 execute oma-submissions --remote --json`
     (CLOUDFLARE_API_TOKEN with D1 read, CLOUDFLARE_ACCOUNT_ID). Or export it yourself (the same command with --json,
     saved to a file) and pass --d1-json <file>.
  2. Supabase (read only): python3 tools/credit_check.py awards-sql --since <ISO> --d1 remote > awards.sql
     prints ONE SELECT over the award log (--from tables: the award tables, which never pass), limited to the problems
     of the expected paths. Run it in the Supabase SQL
     editor (Run, then export the result as CSV) or with psql (`psql "$URL" -X -q -1 --csv -v ON_ERROR_STOP=1 -f
     awards.sql > awards.csv`; the file starts with SET TRANSACTION READ ONLY, which applies only inside the one
     transaction -1 opens). Pass the CSV (or a JSON array of the same rows) as --awards.

--since: compared as milliseconds since 1970 on both sides (D1's timestamps through julianday, the same expression in
the in-memory check), never as text: '...T14:43Z' sorts after '...T14:43:05.000Z' as text, which dropped same-minute
rows. A D1 row whose credit time does not parse is returned anyway and stops the check (exit 2, its seq printed); so
does an award row credit_check cannot read (its award_id and the reason printed, nothing else of the row).

Fail closed (Julian, review round 2, P1 1 and 2). Every stop carries a fixed code (CheckInputError.code, one of
docs/ledger-status.md's CREDIT_CHECK_ERROR_CODES), so tools/status_snapshot.py publishes the code, never text.
  - D1: every row of D1_SQL carries every column of D1_COLUMNS, of its type, and n_total (COUNT(*) OVER (), the same
    statement): a row missing a column or of the wrong type, a repeated seq, or fewer rows than n_total stops the check
    (d1_rows_partial). A window with no expected receipt is never "clean" (exit 3; status_snapshot: d1_window_empty).
  - The award log: its marker row (exactly one, the LAST row) carries log_rows, the number of award rows the SAME
    statement selected, and log_full_view, whether this login sees every row of oma_credit_awards (RLS off for it, or a
    permissive SELECT policy USING (true) for it and no restrictive one; AWARD_LOG_FULL_VIEW). Fewer rows than log_rows
    (a cut export), a marker that is not last, a second marker, a marker without the two, or a partial view stops the
    check (award_log_incomplete): a partly visible log would hide a double award.
"""
import argparse, csv, datetime as dt, json, os, re, sqlite3, subprocess, sys

ISO = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}(:\d{2}(\.\d{1,3})?)?Z$")
RECEIPT_URL = re.compile(r"/r/(\d{1,18})#(.+)$")
PR_URL = re.compile(r"^https://github\.com/[^/]+/[^/]+/pull/(\d+)(?:#(.+))?$")
EPOCH = dt.datetime(1970, 1, 1, tzinfo=dt.timezone.utc)
# the columns of every D1_SQL row (n_total: how many rows the statement returned, COUNT(*) OVER ())
# (base_tables: how many of the three sources are base tables in sqlite_master, review round 3 follow-up: a view swapped
# in for one of them could hide rows; anything but 3 stops the check)
D1_COLUMNS = ("seq", "path", "would_credit", "accepted_at", "credit_at", "state", "credit", "n_total", "base_tables")
D1_SOURCES = ("sub_accept", "sub_accept_double", "sub_queue")


class CheckInputError(ValueError):
    """An input the check cannot vouch for: it stops (exit 2), with one of docs/ledger-status.md's
    CREDIT_CHECK_ERROR_CODES as .code (published by tools/status_snapshot.py) and a message for this tool's own stderr."""

    def __init__(self, code, msg):
        super().__init__(msg)
        self.code = code

PROBLEM_ID = re.compile(r"^[A-Za-z0-9_.'-]{1,200}$")   # (lib/submitcore.ts PATH_RE's name)
PATH_RE = {
    "proofs": re.compile(r"^proofs/(.+)\.lean$"),
    "statements": re.compile(r"^statements/(.+)\.lean$"),
    "reductions": re.compile(r"^reductions/(.+\.R\d{1,2})\.lean$"),
}

# A row's credit time (first eligible evaluation, else its acceptance when it would credit) and that time in ms since
# 1970 (SQLite's julianday: D1 and the in-memory check alike; NULL when the text does not parse).
CREDIT_AT = "COALESCE({d}.credit_at, CASE WHEN {a}.would_credit = 1 THEN {a}.accepted_at END)"
MS = "CAST(ROUND((julianday({x}) - 2440587.5) * 86400000) AS INTEGER)"

# D1 (oma-submissions): the accept's decisions, read only. sub_accept and sub_accept_double are ACCEPT_SCHEMA's
# (lib/acceptshadow.ts; both created together); sub_queue is the store's. {since_ms}: an integer (since_ms()). A row
# whose credit time is set but does not parse is returned too (fail closed: run_check stops on it, naming its seq).
# n_total (the same statement's row count) lets the reader prove it got every row (check_d1_rows).
D1_SQL = """SELECT a.seq, a.path, a.would_credit, a.accepted_at, d.credit_at, q.state, q.credit, COUNT(*) OVER () AS n_total,
       (SELECT COUNT(*) FROM sqlite_master WHERE type = 'table' AND name IN ('sub_accept', 'sub_accept_double', 'sub_queue')) AS base_tables
FROM sub_accept a LEFT JOIN sub_accept_double d ON d.seq = a.seq LEFT JOIN sub_queue q ON q.seq = a.seq
WHERE """ + MS.format(x=CREDIT_AT.format(d="d", a="a")) + """ >= {since_ms}
   OR (""" + CREDIT_AT.format(d="d", a="a") + """ IS NOT NULL AND julianday(""" + CREDIT_AT.format(d="d", a="a") + """) IS NULL)
ORDER BY a.seq"""

# Julian's SQL (19 Dec 21:09Z) with real_credits bound to the award rows and each row's status (ok, bad, pending,
# unknown). :since is a bound parameter. No award is synthesized: a receipt without its own award is never ok.
CHECK_SQL = """
WITH expected AS (
  SELECT a.seq, a.path, x.state, x.credit, x.seq IS NULL AS unknown,
         COALESCE(x.state IN ('queued', 'claimed') OR (x.state IN ('landed', 'accepted') AND COALESCE(x.credit, '') NOT IN ('ok', 'refused')), 0) AS pending
  FROM exp_accept a LEFT JOIN exp_double d ON d.seq = a.seq LEFT JOIN exp_queue x ON x.seq = a.seq
  WHERE """ + MS.format(x=CREDIT_AT.format(d="d", a="a")) + """ >= :since_ms
), credits AS (
  SELECT award_id, receipt_seq, path FROM real_credits WHERE kind = 'new'
), per_receipt AS (
  SELECT receipt_seq, path, COUNT(*) AS n FROM credits WHERE receipt_seq IS NOT NULL GROUP BY receipt_seq, path
), per_path AS (
  SELECT path, COUNT(*) AS n FROM credits GROUP BY path
), receipts AS (
  SELECT e.seq, e.path, e.pending, e.unknown, COALESCE(c.n, 0) AS n,
         CASE WHEN e.unknown THEN 'unknown' WHEN COALESCE(c.n, 0) = 1 THEN 'ok' WHEN COALESCE(c.n, 0) > 1 THEN 'bad'
              WHEN e.pending THEN 'pending' ELSE 'bad' END AS status
  FROM expected e LEFT JOIN per_receipt c ON c.receipt_seq = e.seq AND c.path = e.path
), paths AS (
  SELECT r.path, COUNT(*) AS n, MIN(r.pending) AS all_pending, MAX(r.unknown) AS any_unknown,
         SUM(r.status = 'ok') AS n_ok, SUM(r.status = 'pending') AS n_pending, COALESCE(MAX(c.n), 0) AS awards
  FROM receipts r LEFT JOIN per_path c ON c.path = r.path GROUP BY r.path
)
SELECT 'receipt' AS scope, r.path, r.seq, 1 AS expected, r.n AS actual, r.pending AS pending, r.status,
       r.status IN ('bad', 'unknown') AS bad
FROM receipts r
UNION ALL
SELECT 'path', path, NULL, n, awards, all_pending, status, status IN ('bad', 'unknown')
FROM (SELECT p.*, CASE WHEN p.n <> 1 OR p.awards > 1 THEN 'bad'
                       WHEN p.any_unknown THEN 'unknown'
                       WHEN p.awards = 1 AND p.n_ok = p.n THEN 'ok'
                       WHEN p.awards = 0 AND p.n_pending > 0 THEN 'pending'
                       ELSE 'bad' END AS status FROM paths p)
ORDER BY 1, 2, 3
"""


def die(msg):
    print(f"credit_check: {msg}", file=sys.stderr)
    sys.exit(2)


def ms_of(s):
    """An ISO UTC time (ISO: minutes, seconds or milliseconds, then Z) -> milliseconds since 1970; None if it is not one."""
    s = s if isinstance(s, str) else ""
    if not ISO.match(s):
        return None
    try:
        t = dt.datetime.fromisoformat(s[:-1] + "+00:00")
    except ValueError:   # (a month 13, a 25th hour: the pattern alone lets them through)
        return None
    return (t - EPOCH) // dt.timedelta(milliseconds=1)


def since_ms(s):
    """--since as milliseconds since 1970 (an int passes through); not an ISO UTC time: CheckInputError since_invalid
    (exit 2, red)."""
    if isinstance(s, int) and not isinstance(s, bool):
        return s
    ms = ms_of(s)
    if ms is None:
        raise CheckInputError("since_invalid", f"--since: not an ISO UTC time: {str(s)[:40]!r}")
    return ms


def d1_sql(since):
    """D1_SQL for this --since (ISO text or ms)."""
    return D1_SQL.format(since_ms=since_ms(since))


def since_arg(s):
    try:
        since_ms(s)
    except CheckInputError as e:
        raise argparse.ArgumentTypeError(str(e)) from None
    return s


def _opt_str(v):
    return v is None or isinstance(v, str)


def check_d1_rows(rows):
    """Fail closed on a partial D1 export (CheckInputError d1_rows_partial): every row an object with every column of
    D1_COLUMNS, each of its type (seq a non-negative integer, path a non-empty text, would_credit 0/1/null, the times,
    state and credit text or null), no seq twice, and exactly n_total rows (the statement's own COUNT(*) OVER ()). A row
    that is missing, cut or of the wrong shape is never read as "not expected"."""
    if not isinstance(rows, list):
        raise CheckInputError("d1_rows_partial", "the D1 export is not a list of rows")
    seen = set()
    for i, r in enumerate(rows):
        if not isinstance(r, dict):
            raise CheckInputError("d1_rows_partial", f"D1 row {i}: not an object")
        missing = [k for k in D1_COLUMNS if k not in r]
        if missing:
            raise CheckInputError("d1_rows_partial", f"D1 row {i}: no column {', '.join(missing)}")
        seq, n = r["seq"], r["n_total"]
        if not (isinstance(seq, int) and not isinstance(seq, bool) and seq >= 0):
            raise CheckInputError("d1_rows_partial", f"D1 row {i}: seq is not an integer")
        if not (isinstance(r["path"], str) and r["path"]):
            raise CheckInputError("d1_rows_partial", f"D1 row seq {seq}: no path")
        if r["would_credit"] not in (None, 0, 1) or isinstance(r["would_credit"], bool):
            raise CheckInputError("d1_rows_partial", f"D1 row seq {seq}: would_credit off shape")
        if not all(_opt_str(r[k]) for k in ("accepted_at", "credit_at", "state", "credit")):
            raise CheckInputError("d1_rows_partial", f"D1 row seq {seq}: a column of the wrong type")
        if not (isinstance(n, int) and not isinstance(n, bool) and n == len(rows)):
            raise CheckInputError("d1_rows_partial", f"D1 export: {len(rows)} rows, the statement counted {str(n)[:20]}")
        if r["base_tables"] != len(D1_SOURCES) or isinstance(r["base_tables"], bool):
            raise CheckInputError("d1_rows_partial", f"D1 export: {', '.join(D1_SOURCES)} are not all base tables (a view could hide rows)")
        if seq in seen:
            raise CheckInputError("d1_rows_partial", f"D1 row seq {seq}: twice")
        seen.add(seq)
    return rows


def d1_rows(args):
    """The D1 export: rows of D1_SQL, from wrangler (--d1 remote), a saved wrangler --json file, or a SQLite file;
    checked whole (check_d1_rows) before anything reads it."""
    sql = d1_sql(args.since)
    if args.d1_sqlite:
        con = sqlite3.connect(f"file:{args.d1_sqlite}?mode=ro", uri=True)
        con.row_factory = sqlite3.Row
        try:
            return check_d1_rows([dict(r) for r in con.execute(sql)])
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
    return check_d1_rows(d1_statement_rows(data))


def _d1_codes(o):
    errs = o.get("errors") if isinstance(o, dict) else None
    out = [str(x.get("code")) for x in errs if isinstance(x, dict) and isinstance(x.get("code"), int)][:3] if isinstance(errs, list) else []
    return f" (codes {', '.join(out)})" if out else ""


def _d1_clean(o):
    """success exactly true and no error reported (no "errors" key, or an empty list): anything else is a failure."""
    return isinstance(o, dict) and o.get("success") is True and ("errors" not in o or o["errors"] == [])


def d1_statement_rows(data, api_only=False):
    """The rows of ONE D1 statement, fail closed (review round 3, P1 1): the API's answer {"success": true, "errors": [],
    "result": [statement]} or (unless api_only) wrangler --json's [statement], the statement {"success": true,
    "results": [...]}. A missing or non-true success, or a non-empty errors array, at either level is
    CheckInputError d1_unreadable, even beside rows (a partial result next to an error is never read as whole); so are
    a bare row list and more than one statement. Messages carry Cloudflare's numeric codes only, never its text."""
    if isinstance(data, dict):
        if not _d1_clean(data):
            raise CheckInputError("d1_unreadable", f"D1 answer: success not true, or an error reported{_d1_codes(data)}")
        data = data.get("result")
    elif api_only:
        raise CheckInputError("d1_unreadable", "D1 answer off the API's shape")
    if not isinstance(data, list) or len(data) != 1 or not isinstance(data[0], dict) or "results" not in data[0]:
        raise CheckInputError("d1_unreadable", "D1 answer: not exactly one statement's result (a bare row list has no success flag)")
    st = data[0]
    if not _d1_clean(st):
        raise CheckInputError("d1_unreadable", f"D1 statement: success not true, or an error reported{_d1_codes(st)}")
    if not isinstance(st["results"], list):
        raise CheckInputError("d1_unreadable", "D1 statement has no result rows")
    return st["results"]


def problem_of(path):
    """(table, id) the credit store keys an award of this path by, or None."""
    for kind, rx in PATH_RE.items():
        m = rx.match(path or "")
        if m and PROBLEM_ID.match(m.group(1)):
            return kind, m.group(1)
    return None


# Whether the login running the SELECT sees EVERY row of the award log (Postgres' own RLS rule, check_enable_rls): RLS
# off on the table, a superuser or BYPASSRLS login, the table's owner (without FORCE), or a PERMISSIVE policy for
# SELECT (or ALL) USING (true) that applies to it (PUBLIC or a role it has the privileges of) and no RESTRICTIVE policy
# for SELECT that applies to it. Anything else (a narrower USING, no policy) may show part of the log: false.
_APPLIES = ("EXISTS (SELECT 1 FROM pg_catalog.unnest(p.roles) AS x(rn) WHERE CASE WHEN x.rn = 'public' THEN true "
            "ELSE pg_catalog.pg_has_role(current_user, x.rn, 'USAGE') END)")
# (review round 3, P1 2: only a real table counts, relkind 'r' or partitioned 'p', checked before every RLS branch: a view
# has relrowsecurity false and could hide rows; every catalog name is pg_catalog-qualified, so no object on the
# search_path can stand in for one)
AWARD_LOG_FULL_VIEW = f"""(SELECT c.relkind IN ('r', 'p') AND (
          (NOT c.relrowsecurity) OR r.rolsuper OR r.rolbypassrls
          OR (NOT c.relforcerowsecurity AND pg_catalog.pg_has_role(current_user, c.relowner, 'USAGE'))
          OR (EXISTS (SELECT 1 FROM pg_catalog.pg_policies p WHERE p.schemaname = 'public' AND p.tablename = 'oma_credit_awards'
                       AND p.permissive = 'PERMISSIVE' AND p.cmd IN ('SELECT', 'ALL') AND p.qual = 'true' AND {_APPLIES})
              AND NOT EXISTS (SELECT 1 FROM pg_catalog.pg_policies p WHERE p.schemaname = 'public' AND p.tablename = 'oma_credit_awards'
                       AND p.permissive = 'RESTRICTIVE' AND p.cmd IN ('SELECT', 'ALL') AND {_APPLIES})))
     FROM pg_catalog.pg_class c JOIN pg_catalog.pg_roles r ON r.rolname = current_user
     WHERE c.oid = 'public.oma_credit_awards'::pg_catalog.regclass)"""


def awards_sql(paths, source="log"):
    """One read-only SELECT over the credit store's award rows, for the problems of these paths (Supabase Postgres).
    source 'log': the award log (041_credit_awards.sql), every award event, a skipped double and a withdrawn award
    included, plus one marker row (source 'origin', problem_id 'log') saying the export came from the log. 'tables': the
    award tables' current rows (no marker: such a result never passes).
    The log's marker row is the LAST row (ordered last, whatever the collation) and carries log_rows (the award rows this
    very statement selected: one snapshot) and log_full_view (AWARD_LOG_FULL_VIEW), so load_awards can tell a cut or
    partly visible export from a complete one."""
    probs, reds = set(), set()
    for p in paths:
        k = problem_of(p)
        if not k:
            raise CheckInputError("input_off_shape", f"a path the credit store cannot key (no award could be looked up for it): {p!r}")
        (reds if k[0] == "reductions" else probs).add(k[1])
    lit = lambda xs: ", ".join("'" + x.replace("'", "''") + "'" for x in sorted(xs)) or "NULL"
    if source == "log":
        return f"""SET TRANSACTION READ ONLY;
-- tools/credit_check.py awards-sql: the award log's events of {len(probs)} problem(s) and {len(reds)} reduction(s); READ ONLY.
WITH aw AS (
  SELECT a.id, a.source, a.problem_id, a.link, a.created_at
    FROM public.oma_credit_awards a
   WHERE (a.source IN ('solution', 'closed', 'formalized', 'shorter') AND a.problem_id IN ({lit(probs)}))
      OR (a.source = 'reduction' AND a.problem_id IN ({lit(reds)}))
)
SELECT u.* FROM (
  SELECT 'log:' || aw.id::text AS award_id, aw.source::text AS source, aw.problem_id::text AS problem_id, aw.link::text AS link,
         aw.created_at, NULL::bigint AS log_rows, NULL::boolean AS log_full_view
    FROM aw
  UNION ALL
  SELECT 'origin:log', 'origin', 'log', NULL::text, now(), (SELECT count(*) FROM aw), {AWARD_LOG_FULL_VIEW}
) u
ORDER BY u.log_rows IS NOT NULL, u.award_id;
"""
    return f"""SET TRANSACTION READ ONLY;
-- tools/credit_check.py awards-sql --from tables: the award tables' CURRENT rows of {len(probs)} problem(s) and {len(reds)} reduction(s); READ ONLY.
SELECT 'solution:' || s.id::text AS award_id, CASE WHEN s.pr_url LIKE '%#closed' THEN 'closed' ELSE 'solution' END AS source,
       s.problem_id, s.pr_url AS link, s.created_at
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
    """A credit-store row -> (award_id, receipt_seq, path, kind, link). A reduction's closing credit of its parent
    (source 'closed', or a link ending '#closed': oma_verdict2 writes <reduction's pr_url>#closed) is the parent's
    first solve, proofs/<problem>.lean, from no receipt. Else the link decides receipt_seq and, when it names one, the
    path; else the path is the award's own (its problem's file)."""
    src, pid, link = str(r.get("source") or ""), str(r.get("problem_id") or ""), str(r.get("link") or "")
    if src == "solution" and link.endswith("#closed"):
        src = "closed"
    derived = {"solution": f"proofs/{pid}.lean", "shorter": f"proofs/{pid}.lean", "closed": f"proofs/{pid}.lean",
               "formalized": f"statements/{pid}.lean", "reduction": f"reductions/{pid}.lean"}.get(src)
    if derived is None:
        raise ValueError("unknown award source")
    seq, path = None, derived
    if src != "closed":
        m = RECEIPT_URL.search(link)
        if m:
            seq, path = int(m.group(1)), m.group(2)
        else:
            m = PR_URL.match(link)
            if m and m.group(2):
                path = m.group(2)
    if not problem_of(path):
        raise ValueError("its link names no file the store credits")
    return (str(r["award_id"]), seq, path, "shorter" if src == "shorter" else "new", link)


def _count(v):
    """log_rows as an integer (CSV text or a JSON number), else None."""
    if isinstance(v, bool):
        return None
    if isinstance(v, int):
        return v
    return int(v) if isinstance(v, str) and re.fullmatch(r"\d{1,18}", v) else None


def award_log_marked(rows):
    """Whether the export is the award log, WHOLE: False with no marker row (an award tables export: never passes,
    exit 3); True when its one marker row is the last row, carries log_rows equal to the award rows received, and
    log_full_view true. Anything between (a second marker, a marker not last, no or a wrong count, a partial view):
    CheckInputError award_log_incomplete (fail closed, never read as complete)."""
    marks = [i for i, r in enumerate(rows) if isinstance(r, dict) and str(r.get("source")) == "origin"]
    if not marks:
        return False
    m = rows[marks[0]]
    if len(marks) != 1 or str(m.get("problem_id")) != "log":
        raise CheckInputError("award_log_incomplete", "the award log export has a marker row other than its one 'origin:log'")
    if marks[0] != len(rows) - 1:
        raise CheckInputError("award_log_incomplete", "the award log's marker row is not its last row (the export is out of order or cut)")
    n = _count(m.get("log_rows"))
    if n is None:
        raise CheckInputError("award_log_incomplete", "the award log's marker row has no log_rows (an older awards-sql)")
    if n != len(rows) - 1:
        raise CheckInputError("award_log_incomplete", f"the award log export has {len(rows) - 1} award rows, its statement selected {n}")
    if m.get("log_full_view") not in (True, "t", "true"):
        raise CheckInputError("award_log_incomplete", "this login does not see every row of the award log (RLS: no full SELECT policy)")
    return True


def load_awards(path):
    """(award rows, from_log): from_log only when the export carries the award log's marker row and is whole
    (award_log_marked; a partial log export raises CheckInputError award_log_incomplete)."""
    if path.endswith(".json"):
        with open(path) as f:
            rows = json.load(f)
    else:
        with open(path, newline="") as f:
            rows = list(csv.DictReader(f))
    if not isinstance(rows, list):
        raise CheckInputError("award_log_unreadable", "the awards export is not a list of rows")
    from_log = award_log_marked(rows)
    out = []
    for r in rows:
        if str(r.get("source")) == "origin":
            continue
        # (one row credit_check cannot read stops the check, fail closed: the error names the row's award_id and the
        # reason, never its link or any other field)
        rid = str(r.get("award_id"))[:80] if r.get("award_id") not in (None, "") else "(no award_id)"
        try:
            if r.get("award_id") in (None, ""):
                raise ValueError("no award_id")
            out.append(award_row(r))
        except (ValueError, KeyError, TypeError, AttributeError) as e:
            raise CheckInputError("award_log_unreadable", f"award row {rid!r}: {e}") from None
    return out, from_log


def run_check(d1, awards, since):
    """since: ISO text or ms. The D1 rows must be whole (check_d1_rows) and every row's credit time must parse (a row
    that does not stops the check: CheckInputError d1_rows_partial, exit 2, its seq named)."""
    since = since_ms(since)
    check_d1_rows(d1)
    for r in d1:
        at = r.get("credit_at") if r.get("credit_at") is not None else (r.get("accepted_at") if r.get("would_credit") == 1 else None)
        if at is not None and ms_of(at) is None:
            raise CheckInputError("d1_rows_partial", f"D1 row seq {str(r.get('seq'))[:20]}: its credit time is not an ISO UTC time")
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
        # (a receipt with no sub_queue row has no exp_queue row: its status is 'unknown', never pending or clean)
        if r.get("state") is not None:
            con.execute("INSERT INTO exp_queue VALUES (?, ?, ?)", (int(r["seq"]), r["state"], r.get("credit")))
    # (award_id is unique: a duplicate id in the export is an input error, never silently one award)
    try:
        con.executemany("INSERT INTO real_credits VALUES (?, ?, ?, ?, ?)", awards)
    except sqlite3.IntegrityError:
        raise CheckInputError("input_off_shape", "the awards export repeats an award_id") from None
    con.row_factory = sqlite3.Row
    return [dict(x) for x in con.execute(CHECK_SQL, {"since_ms": since})]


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
        if name == "awards-sql":
            p.add_argument("--from", dest="source", choices=["log", "tables"], default="log",
                           help="log: the award log (041_credit_awards.sql); tables: the award tables (never passes)")
        if name == "check":
            p.add_argument("--mode", choices=["live", "shadow"], required=True)
            p.add_argument("--awards", required=True, help="the awards-sql result: CSV with a header, or a JSON array")
            p.add_argument("--json", action="store_true", help="print the rows as JSON lines")
    a = ap.parse_args(argv)
    if a.cmd == "d1-sql":
        print(d1_sql(a.since) + ";")
        return 0
    try:
        return _run(a)
    except CheckInputError as e:
        die(f"{e.code}: {e}")


def _run(a):
    d1 = d1_rows(a)
    if a.cmd == "awards-sql":
        print(awards_sql({r["path"] for r in d1}, a.source), end="")
        return 0
    try:
        awards, from_log = load_awards(a.awards)
    except CheckInputError:
        raise
    except (OSError, ValueError, KeyError, json.JSONDecodeError) as e:
        die(f"--awards: {type(e).__name__}")
    rows = run_check(d1, awards, a.since)
    bad = [r for r in rows if r["bad"]]
    pend = [r for r in rows if r["status"] == "pending"]
    if a.json:
        for r in rows:
            print(json.dumps(r, sort_keys=True))
    else:
        print("scope\tpath\tseq\texpected\tactual\tstatus")
        for r in rows:
            print("\t".join("" if r[k] is None else str(r[k]) for k in ("scope", "path", "seq", "expected", "actual", "status")))
    n_r = sum(1 for r in rows if r["scope"] == "receipt")
    n_p = len(rows) - n_r
    empty = n_r == 0
    verdict = ("NOT credited exactly once" if bad else "NOT settled: pending rows (run again later)" if pend
               else "NOT proven: the awards are not from the award log (041_credit_awards.sql)" if not from_log
               else "NOT proven: no expected receipt in the window" if empty else "clean")
    print(f"credit_check ({a.mode}, since {a.since}): {n_r} receipt rows, {n_p} path rows, {len(bad)} bad, {len(pend)} pending,"
          f" award log {'yes' if from_log else 'NO'}: {verdict}", file=sys.stderr)
    if bad:
        return 1
    return 3 if pend or not from_log or empty else 0


if __name__ == "__main__":
    sys.exit(main())
