#!/usr/bin/env python3
"""The two status snapshots GET /api/ledger-status passes through (docs/ledger-status.md), written by
.github/workflows/credit-check.yml every 15 minutes (docs/credit-check-cron.md).

  credit   tools/credit_check.py's check (its own D1_SQL, awards_sql, load_awards and run_check, imported, never
           changed) over [--since, now): D1 read through the Cloudflare D1 HTTP API, the award log read from the credit
           store (public.oma_credit_awards) with psql in a READ ONLY transaction. Writes sub_meta 'credit_check_last'.
  sender   the PR ledger sender's state (merger_handoff.pr_ingest_ledger in the writer database, READ ONLY) and the last
           pr-ingest.yml run (its job logs: the exit code the `next` job prints, the owed invalidates tools/pr_ledger.py
           prints at the end of a run). Writes sub_meta 'sender_status'.

"Bad" is the reviewers' (Julian, binding): per receipt exactly one kind 'new' award (receipt_seq), per path exactly one.
A missing award counts only once the receipt's landing and credit are no longer pending (credit_check.py's 'pending':
a landed row whose credit is still 'owed' is expected, not bad). A store read failure is RED, never "0 bad": the
counts are then null and `error` says which read failed. A field that cannot be read is null with an error code,
never a guess.

What is stored (review round 2, P1 1-4): `error` (the first) and `errors` (all, at most 20) are CODES only, the sets
GET /api/ledger-status accepts (docs/ledger-status.md: CREDIT_CHECK_ERROR_CODES, SENDER_ERROR_CODES; nothing else, so
nothing reads "other"); never an upstream message (a psql or HTTP error text can quote a host, a user, a DSN or a
token). Every time stored is strict ISO 8601 UTC (YYYY-MM-DDTHH:MM:SS.fffZ) or null. Fail closed: partial D1 rows
(d1_rows_partial), an empty window (d1_window_empty), a cut or partly visible award log (award_log_incomplete), and
ANY sender note (exit_code_unknown, owed_doubts_unreadable, ...) are red. The job's own log (stdout, the step
summary) gets the codes and short fixed texts, never upstream error text either.

Writes: exactly one statement, ever: UPSERT_SQL into D1 sub_meta, for a key in KEYS. The snapshot is written even
when the check is red (that is the point), then the exit code says red. Nothing else is written anywhere: no
sub_accept, no credit, no award, no point.

Exit: 0 green and written; 1 red (written); 3 the snapshot write failed (red or not).

Environment: CLOUDFLARE_API_TOKEN, CLOUDFLARE_ACCOUNT_ID, D1_SUBMISSIONS_ID (D1, read + the one upsert);
credit: OMA_CREDIT_PG_URL (+ OMA_CREDIT_PG_CA_FILE); sender: OMA_WRITER_PG_URL (+ OMA_WRITER_PG_CA_FILE), GH_TOKEN,
GITHUB_REPOSITORY. GITHUB_STEP_SUMMARY, when set, gets the few lines printed (pasteable to Discord).
"""
import argparse, contextlib, csv, datetime as dt, io, json, os, re, sqlite3, subprocess, sys, tempfile, urllib.error, urllib.request
from urllib.parse import parse_qsl, unquote, urlsplit

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)   # (python3 -I does not add the script's directory)
import credit_check as cc   # noqa: E402

KEYS = ("credit_check_last", "sender_status")
UPSERT_SQL = "INSERT INTO sub_meta (k, v) VALUES (?, ?) ON CONFLICT (k) DO UPDATE SET v = excluded.v"
MAX_CHARS = 64000            # /api/ledger-status reads a longer value as {"error": "too_large"}
CAP_CHARS = 60000            # what this writes at most (margin)
DEFAULT_WINDOW_HOURS = 24
D1_SUBMISSIONS_ID = "6492f234-f041-4a5a-8e0b-9182b8819410"   # oma-submissions (cloudflare.config.ts SUBMISSIONS)
API = "https://api.cloudflare.com/client/v4"
GH_API = "https://api.github.com"
PR_INGEST = "pr-ingest.yml"
LOG_MAX = 64 * 1024 * 1024
# the award log's counts (credit store, READ ONLY): new awards of the last hour, and whether this role sees ANY row
# (041 backfills every award: an empty read is RLS without a SELECT policy for this role, or 041 not applied)
# (full_view: this login sees every row of the log, credit_check's AWARD_LOG_FULL_VIEW; false: red, award_log_incomplete)
AWARD_STATS_SQL = """SET TRANSACTION READ ONLY;
SELECT json_build_object(
  'last_hour', (SELECT count(*) FROM public.oma_credit_awards WHERE source <> 'shorter' AND created_at >= now() - interval '1 hour'),
  'any_row', EXISTS (SELECT 1 FROM public.oma_credit_awards),
  'full_view', """ + cc.AWARD_LOG_FULL_VIEW + """);
"""
# the sender's ledger row (writer database, READ ONLY); the whole row, so a missing column reads as null + a note
LEDGER_SQL = """SET TRANSACTION READ ONLY;
SELECT to_jsonb(l) FROM merger_handoff.pr_ingest_ledger l WHERE l.singleton;
"""
SENDER_FIELDS = ("rewind_hold", "caught_up_through", "from_sweep", "caught_up_sweep")
# pr-ingest.yml's `next` job: echo "PR ledger: next run in ${wait}s (exit '${RC}')", or rc 6's own line
NEXT_EXIT = re.compile(r"PR ledger: next run in \d+s \(exit '(\d*)'\)")
NEXT_NO_040 = "PR ledger: migration 040 missing: no dispatch"
# tools/pr_ledger.py unacked(): the invalidate a run ends owing the site
OWED = re.compile(r"ALERT PR ledger: the invalidate \(([a-z0-9-]{1,60})\) was not acknowledged")


# the only codes this writes (docs/ledger-status.md; lib/ledgerstatus.ts CREDIT_CHECK_ERROR_CODES / SENDER_ERROR_CODES)
CREDIT_CHECK_ERROR_CODES = ("since_invalid", "award_stats_unreadable", "award_log_empty", "award_log_unreadable",
                            "award_log_unmarked", "award_log_incomplete", "d1_unreadable", "d1_rows_partial",
                            "d1_window_empty", "input_off_shape")
SENDER_ERROR_CODES = ("github_unreadable", "no_finished_run", "job_log_unreadable", "exit_code_unknown",
                      "owed_doubts_unreadable", "last_run_unreadable", "writer_store_unreadable",
                      "writer_store_columns_missing")
CODES_MAX = 20
# the last snapshot's log lines (code: fixed detail), for the job's own output only; never stored
LAST_LOG = {"credit": [], "sender": []}


class ReadError(Exception):
    """A read that failed: the snapshot says so (red, .code), never a zero. The message (str) is for the job's log only
    and is built from fixed text and numbers, never from an upstream error's text."""

    def __init__(self, code, detail=""):
        super().__init__(detail or code)
        self.code = code


def codes_of(codes, allowed, fallback):
    """The codes to store: each one of the allowed set (any other is a bug here, stored as `fallback`, still red), the
    first occurrence kept, at most CODES_MAX."""
    out = []
    for c in codes:
        c = c if c in allowed else fallback
        if c not in out:
            out.append(c)
    return out[:CODES_MAX]


def iso(t):
    return t.astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.") + f"{t.microsecond // 1000:03d}Z"


def utc_now():
    return dt.datetime.now(dt.timezone.utc)


def parse_since(s, now):
    """--since (ISO UTC, credit_check's own pattern), normalized to milliseconds for the snapshot (credit_check itself
    compares as milliseconds since 1970 on both sides); default: DEFAULT_WINDOW_HOURS before now."""
    if not s:
        return iso(now - dt.timedelta(hours=DEFAULT_WINDOW_HOURS))
    if cc.ms_of(s) is None:
        raise ValueError(f"since: not an ISO UTC time: {s[:40]!r}")
    return iso(dt.datetime.fromisoformat(s.replace("Z", "+00:00")))


ISO_IN = re.compile(r"^\d{4}-\d{2}-\d{2}[T ]\d{2}:\d{2}(:\d{2}(\.\d{1,9})?)?(Z|[+-]\d{2}(:?\d{2})?)$")


def iso_or_none(v):
    """A time read from a store or an API, as strict ISO UTC with milliseconds (iso()); None when it is not a time
    with a zone (never the text itself: a stored string is never passed on)."""
    if not isinstance(v, str) or not ISO_IN.match(v):
        return None
    t = v.replace("Z", "+00:00").replace(" ", "T", 1)
    if re.search(r"[+-]\d{2}$", t):
        t += ":00"
    frac = re.search(r"\.(\d+)", t)
    if frac and len(frac.group(1)) > 6:
        t = t.replace(frac.group(0), "." + frac.group(1)[:6], 1)
    try:
        d = dt.datetime.fromisoformat(t)
    except ValueError:
        return None
    return iso(d) if d.tzinfo is not None else None


# --- D1 (Cloudflare D1 HTTP API) ------------------------------------------------------------------------------------
def _http(req, timeout=60):
    return urllib.request.urlopen(req, timeout=timeout)


def d1_query(sql, params=None, code="d1_unreadable"):
    """One statement through POST /accounts/{acct}/d1/database/{db}/query: its result rows. ReadError(code) otherwise
    (the message carries the HTTP status and Cloudflare's numeric error codes only: never a message, never the token)."""
    token, acct = os.environ.get("CLOUDFLARE_API_TOKEN", ""), os.environ.get("CLOUDFLARE_ACCOUNT_ID", "")
    db = os.environ.get("D1_SUBMISSIONS_ID") or D1_SUBMISSIONS_ID
    if not token or not re.fullmatch(r"[0-9a-f]{32}", acct) or not re.fullmatch(r"[0-9a-f-]{36}", db):
        raise ReadError(code, "D1 not configured (CLOUDFLARE_API_TOKEN, CLOUDFLARE_ACCOUNT_ID)")
    body = json.dumps({"sql": sql, "params": list(params or [])}).encode()
    req = urllib.request.Request(f"{API}/accounts/{acct}/d1/database/{db}/query", data=body, method="POST",
                                 headers={"Authorization": f"Bearer {token}", "Content-Type": "application/json",
                                          "User-Agent": "oma-status-snapshot"})
    try:
        with _http(req) as r:
            data = json.loads(r.read().decode())
    except urllib.error.HTTPError as e:
        try:
            errs = json.loads(e.read().decode()).get("errors") or []
        except Exception:
            errs = []
        raise ReadError(code, f"D1 HTTP {e.code}{_cf_errors(errs)}") from None
    except (urllib.error.URLError, OSError, ValueError) as e:
        raise ReadError(code, f"D1 unreachable ({type(e).__name__})") from None
    return d1_results(data, code)


def _cf_errors(errs):
    """Cloudflare's numeric error codes only (its messages can quote the statement or a value: never passed on)."""
    out = [str(x.get("code")) for x in errs if isinstance(x, dict) and isinstance(x.get("code"), int)][:3]
    return f" (codes {', '.join(out)})" if out else ""


def d1_results(data, code="d1_unreadable"):
    """The rows of a D1 /query answer ({"success", "errors", "result": [{"success", "results": [...]}]}); every flag
    must say success (a missing one is not success)."""
    if not isinstance(data, dict) or data.get("success") is not True:
        raise ReadError(code, f"D1 query failed{_cf_errors((data or {}).get('errors') or []) if isinstance(data, dict) else ''}")
    res = data.get("result")
    if not isinstance(res, list) or len(res) != 1 or not isinstance(res[0], dict) or res[0].get("success") is not True:
        raise ReadError(code, "D1 answer off the API's shape")
    rows = res[0].get("results")
    if not isinstance(rows, list):
        raise ReadError(code, "D1 answer has no result rows")
    return rows


def write_snapshot(key, snap):
    """The ONE write: an upsert of sub_meta (k, v) for a key in KEYS. Returns None, or the failure (text)."""
    if key not in KEYS:
        raise ValueError(f"refused sub_meta key {key!r}")
    v = json.dumps(snap, separators=(",", ":"), sort_keys=True)
    if len(v) > MAX_CHARS:
        return f"snapshot over {MAX_CHARS} chars ({len(v)})"
    try:
        d1_query(UPSERT_SQL, [key, v], code="d1_unreadable")
    except ReadError as e:
        return str(e)
    return None


# --- Postgres (psql, READ ONLY) -------------------------------------------------------------------------------------
def pg_env(url, ca_file, what, code):
    """libpq's environment for one store (as tools/writer_admission.py: verified TLS, credentials never in argv). A
    missing or off URL is ReadError(code), its text fixed (never the URL)."""
    if not url:
        raise ReadError(code, f"{what} not configured")
    try:
        parts = urlsplit(url)
        options = dict(parse_qsl(parts.query, strict_parsing=bool(parts.query), keep_blank_values=True))
        port = parts.port
    except ValueError:
        raise ReadError(code, f"{what}: invalid URL") from None
    if (parts.scheme not in ("postgresql", "postgres") or not parts.hostname or not parts.username
            or not parts.password or not parts.path[1:] or set(options) - {"sslmode"}
            or options.get("sslmode", "verify-full") not in ("require", "verify-full")):
        raise ReadError(code, f"{what}: invalid URL")
    if ca_file and not os.path.isfile(ca_file):
        raise ReadError(code, f"{what}: CA file missing")
    env = {k: v for k, v in os.environ.items() if not k.startswith("PG") and not k.startswith("OMA_")}
    env.update(PGHOST=parts.hostname, PGPORT=str(port or 5432), PGDATABASE=unquote(parts.path[1:]),
               PGUSER=unquote(parts.username), PGPASSWORD=unquote(parts.password), PGSSLMODE="verify-full",
               PGSSLROOTCERT=ca_file or "/etc/ssl/certs/ca-certificates.crt", PGCONNECT_TIMEOUT="10",
               PGCLIENTENCODING="UTF8", PGAPPNAME="oma-status-snapshot")
    return env


def pg_error(stderr, what):
    """A psql failure as a FIXED category (review round 2, P1 4): never any of psql's text, which can quote a DSN, a
    host, a user, an address, a value or a token. Only for the job's log; the snapshot gets the read's code."""
    low = (stderr or "").lower()
    if "password authentication failed" in low:
        return f"{what}: authentication failed"
    if "permission denied" in low or "insufficient privilege" in low:
        return f"{what}: permission denied"
    if "does not exist" in low:
        return f"{what}: a relation or column does not exist"
    if "statement timeout" in low or "canceling statement" in low:
        return f"{what}: statement timeout"
    if "certificate" in low or "ssl" in low:
        return f"{what}: TLS verification failed"
    if "timeout" in low or "could not connect" in low or "connection" in low or "could not translate" in low:
        return f"{what}: connection failed"
    if re.search(r"\berror:", low):
        return f"{what}: SQL error"
    return f"{what}: psql failed"


def psql(sql, env, what, code, csv_out=False):
    """One READ ONLY transaction (-1: BEGIN, the file's SET TRANSACTION READ ONLY, its SELECT, COMMIT); stdout. A
    failure is ReadError(code) with pg_error's fixed category: psql's own text never leaves this function."""
    with tempfile.NamedTemporaryFile("w", suffix=".sql", delete=False) as f:
        f.write(sql)
        path = f.name
    try:
        args = ["psql", "-X", "-q", "-1", "-v", "ON_ERROR_STOP=1", "-f", path] + (["--csv"] if csv_out else ["-A", "-t"])
        try:
            out = subprocess.run(args, env=env, capture_output=True, text=True, timeout=120)
        except (OSError, subprocess.TimeoutExpired) as e:
            raise ReadError(code, f"{what}: psql did not run ({type(e).__name__})") from None
        if out.returncode != 0:
            raise ReadError(code, pg_error(out.stderr, what))
        return out.stdout
    finally:
        os.unlink(path)


# --- credit_check_last ----------------------------------------------------------------------------------------------
def read_d1_expected(since):
    # (credit_check compares the times as milliseconds, never as text; credit_snapshot checks the rows whole)
    return d1_query(cc.d1_sql(since), code="d1_unreadable")


def credit_env(code):
    return pg_env(os.environ.get("OMA_CREDIT_PG_URL", ""), os.environ.get("OMA_CREDIT_PG_CA_FILE", ""), "credit store", code)


def read_awards(paths):
    """credit_check's own awards export (the award log, its marker row included) -> (award rows, from_log). A failed
    read is ReadError award_log_unreadable; an export that is cut or partly visible raises credit_check's
    CheckInputError award_log_incomplete (load_awards)."""
    sql = guarded(cc.awards_sql, paths, "log")
    text = psql(sql, credit_env("award_log_unreadable"), "credit store", "award_log_unreadable", csv_out=True)
    with tempfile.NamedTemporaryFile("w", suffix=".csv", delete=False, newline="") as f:
        f.write(text)
        path = f.name
    try:
        return guarded(cc.load_awards, path)
    except (OSError, csv.Error, UnicodeError):
        raise ReadError("award_log_unreadable", "credit store: the award log export does not parse") from None
    finally:
        os.unlink(path)


def read_award_stats():
    """(new awards of the last hour, the log reads any row, this login sees all of it): AWARD_STATS_SQL."""
    text = psql(AWARD_STATS_SQL, credit_env("award_stats_unreadable"), "credit store", "award_stats_unreadable").strip()
    try:
        d = json.loads(text.splitlines()[-1])
        n, any_row, full = d["last_hour"], d["any_row"], d["full_view"]
        if not (isinstance(n, int) and not isinstance(n, bool) and n >= 0) or not isinstance(any_row, bool) or not isinstance(full, bool):
            raise ValueError
        return n, any_row, full
    except (ValueError, KeyError, IndexError, TypeError):
        raise ReadError("award_stats_unreadable", "credit store: award counts off shape") from None


def guarded(fn, *args):
    """credit_check's own functions raise CheckInputError (with its code: passed through); anything that still stops
    with die() (SystemExit) is input_off_shape. Their stderr is never passed on."""
    err = io.StringIO()
    try:
        with contextlib.redirect_stderr(err):
            return fn(*args)
    except SystemExit:
        raise ReadError("input_off_shape", "credit_check stopped on its input") from None


def cap_bad(snap):
    """bad[] cut so the stored value stays under CAP_CHARS (bad_count keeps the full count)."""
    def size():
        return len(json.dumps(snap, separators=(",", ":"), sort_keys=True))
    while size() > CAP_CHARS and snap["bad"]:
        snap["bad"] = snap["bad"][: len(snap["bad"]) // 2]
    return snap


def credit_snapshot(now, since_arg, read_expected=None, read_aw=None, read_stats=None):
    """(snapshot, rows, pending): the credit_check_last value. Pure but for the three reads it is given.
    Fail closed: any code (a failed or partial read, an empty window) is red; counts are null unless the check itself
    ran, and bad_count is never 0 beside a failure. `error` / `errors` hold CODES only (CREDIT_CHECK_ERROR_CODES)."""
    read_expected = read_expected or read_d1_expected
    read_aw = read_aw or read_awards
    read_stats = read_stats or read_award_stats
    snap = {"updated_at": iso(now), "since": None, "rows_checked": None, "bad_count": None, "bad": [],
            "awards_last_hour": None, "red": True, "error": None, "errors": []}
    codes, details, rows, pending = [], [], None, None

    def note(code, detail=""):
        codes.append(code)
        details.append(f"{code}: {detail}" if detail and detail != code else code)

    try:
        since = snap["since"] = parse_since(since_arg, now)
    except ValueError:
        note("since_invalid", "not an ISO UTC time")
        snap["error"], snap["errors"] = "since_invalid", ["since_invalid"]
        LAST_LOG["credit"] = details
        return snap, None, None
    log_empty = False
    try:
        st = read_stats()
        last_hour, any_row = st[0], st[1]
        full = st[2] if len(st) > 2 else False   # (a reader that cannot say: never a full view)
        snap["awards_last_hour"] = last_hour
        if not any_row:   # (every receipt would read "no award": no count is given, only the error)
            log_empty = True
            note("award_log_empty", "the award log reads empty (no SELECT policy for this role, or 041 not applied)")
        elif not full:
            snap["awards_last_hour"] = None   # (a partial view undercounts)
            note("award_log_incomplete", "this login does not see every row of the award log")
    except ReadError as e:
        note(e.code, str(e))
    except (TypeError, IndexError, ValueError):
        snap["awards_last_hour"] = None
        note("award_stats_unreadable", "award counts off shape")
    d1 = None
    try:
        d1 = cc.check_d1_rows(read_expected(since))
        if not d1:
            note("d1_window_empty", "no expected receipt in the window: nothing is proven")
            d1 = None
    except ReadError as e:
        note(e.code, str(e))
    except cc.CheckInputError as e:
        note(e.code, str(e))
    if d1 is not None and not log_empty:
        try:
            awards, from_log = read_aw({r["path"] for r in d1})
            if not from_log:
                raise ReadError("award_log_unmarked", "the export is not the award log (no marker row)")
            rows = guarded(cc.run_check, d1, awards, since)
            if not any(r["scope"] == "receipt" for r in rows):
                note("d1_window_empty", "no expected receipt in the window: nothing is proven")
        except ReadError as e:
            note(e.code, str(e))
            rows = None
        except cc.CheckInputError as e:
            note(e.code, str(e))
            rows = None
        except (KeyError, TypeError, ValueError, sqlite3.Error) as e:
            note("input_off_shape", f"credit check: input off shape ({type(e).__name__})")
            rows = None
    if rows is not None:
        bad = [r for r in rows if r["bad"]]
        pending = sum(1 for r in rows if r["status"] == "pending")
        snap.update(rows_checked=len(rows), bad_count=len(bad),
                    bad=[{"scope": r["scope"], "path": r["path"], "seq": r["seq"], "expected": r["expected"],
                          "actual": r["actual"]} for r in bad])
    stored = codes_of(codes, CREDIT_CHECK_ERROR_CODES, "input_off_shape")
    snap["errors"] = stored
    snap["error"] = stored[0] if stored else None
    if stored and snap["bad_count"] == 0:
        snap["bad_count"] = None   # (never "0 bad" beside a failed or partial read)
    snap["red"] = bool(stored) or snap["bad_count"] is None or snap["bad_count"] > 0
    LAST_LOG["credit"] = details
    return cap_bad(snap), rows, pending


def credit_summary(snap, pending, log=None):
    log = LAST_LOG["credit"] if log is None else log
    state = "RED" if snap["red"] else "GREEN"
    lines = [f"Credit check {state} (since {snap['since']}): {fmt(snap['bad_count'])} bad, {fmt(snap['rows_checked'])} rows "
             f"checked, {fmt(pending)} pending, {fmt(snap['awards_last_hour'])} awards in the last hour"]
    if snap["errors"]:
        lines.append(f"error: {', '.join(snap['errors'])}")
    for d in (log or [])[:CODES_MAX]:
        lines.append(f"  {d[:300]}")
    for b in snap["bad"][:5]:
        lines.append(f"bad {b['scope']} {b['path']} seq {fmt(b['seq'])}: expected {b['expected']}, actual {b['actual']}")
    if snap["bad_count"] and snap["bad_count"] > 5:
        lines.append(f"... and {snap['bad_count'] - 5} more")
    return lines


def fmt(v):
    return "?" if v is None else str(v)


# --- sender_status --------------------------------------------------------------------------------------------------
def read_ledger():
    code = "writer_store_unreadable"
    env = pg_env(os.environ.get("OMA_WRITER_PG_URL", ""), os.environ.get("OMA_WRITER_PG_CA_FILE", ""), "writer store", code)
    text = psql(LEDGER_SQL, env, "writer store", code).strip()
    if not text:
        raise ReadError(code, "writer store: no pr_ingest_ledger row")
    try:
        row = json.loads(text.splitlines()[-1])
    except ValueError:
        raise ReadError(code, "writer store: ledger row off shape") from None
    if not isinstance(row, dict):
        raise ReadError(code, "writer store: ledger row off shape")
    return row


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k):
        return None   # the log's storage URL is fetched without the token


def gh_get(path, raw=False):
    """A GitHub API answer (raw: a job log). ReadError github_unreadable (an API read) or job_log_unreadable (a log)."""
    code = "job_log_unreadable" if raw else "github_unreadable"
    token, url = os.environ.get("GH_TOKEN", ""), path if path.startswith("https://") else GH_API + path
    if not token:
        raise ReadError("github_unreadable", "GitHub token not configured")
    req = urllib.request.Request(url, headers={"Authorization": f"Bearer {token}", "Accept": "application/vnd.github+json",
                                               "User-Agent": "oma-status-snapshot", "X-GitHub-Api-Version": "2022-11-28"})
    opener = urllib.request.build_opener(_NoRedirect)
    try:
        with opener.open(req, timeout=60) as r:
            body = r.read(LOG_MAX)
    except urllib.error.HTTPError as e:
        loc = e.headers.get("Location") if e.code in (301, 302, 303, 307, 308) else None
        if not (raw and loc and loc.startswith("https://")):
            raise ReadError(code, f"GitHub HTTP {e.code} on {path.split('?')[0]}") from None
        try:
            with urllib.request.urlopen(urllib.request.Request(loc, headers={"User-Agent": "oma-status-snapshot"}),
                                        timeout=60) as r:
                body = r.read(LOG_MAX)
        except (urllib.error.URLError, OSError):
            raise ReadError(code, "GitHub job log unreachable") from None
    except (urllib.error.URLError, OSError):
        raise ReadError(code, "GitHub unreachable") from None
    if raw:
        return body.decode("utf-8", "replace")
    try:
        return json.loads(body.decode())
    except ValueError:
        raise ReadError("github_unreadable", "GitHub answer off shape") from None


def log_output(text):
    """A job log's output lines: the step scripts GitHub echoes (##[group] ... ##[endgroup]) left out."""
    out, inside = [], False
    for line in text.splitlines():
        body = re.sub(r"^\ufeff?\d{4}-\d{2}-\d{2}T[\d:.]+Z ", "", line)
        if body.startswith("##[group]"):
            inside = True
        elif body.startswith("##[endgroup]"):
            inside = False
        elif not inside:
            out.append(body)
    return out


def next_exit(text):
    """(exit code or None, note or None) from the `next` job's log."""
    for line in log_output(text):
        m = NEXT_EXIT.search(line)
        if m:
            return (int(m.group(1)), None) if m.group(1) else (None, "the ledger step ended without an exit code (timeout or cancelled)")
        if NEXT_NO_040 in line:
            return 6, None
    return None, "the next job printed no exit code"


def owed_doubts(text):
    seen = []
    for line in log_output(text):
        m = OWED.search(line)
        if m and m.group(1) not in seen:
            seen.append(m.group(1))
    return seen


def read_last_run(get=None):
    """last_run {at, exit_code, owed_doubts} from the newest pr-ingest.yml run on main whose `next` job finished.
    Returns (last_run, notes): notes are ReadErrors (each with its SENDER_ERROR_CODES code). EVERY note makes the
    sender status red (review round 2, P1 3): a field that could not be read is never a quiet null."""
    get = get or gh_get
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo):
        raise ReadError("github_unreadable", "GITHUB_REPOSITORY not set")
    try:
        runs = get(f"/repos/{repo}/actions/workflows/{PR_INGEST}/runs?branch=main&per_page=10&exclude_pull_requests=true")
        for run in (runs or {}).get("workflow_runs") or []:
            jobs = {j.get("name"): j for j in (get(f"/repos/{repo}/actions/runs/{int(run['id'])}/jobs?filter=latest") or {}).get("jobs") or []}
            ledger, nxt = jobs.get("ledger"), jobs.get("next")
            if not ledger or ledger.get("status") != "completed":
                continue
            if nxt and nxt.get("status") != "completed":
                continue   # (its wait is still running: the previous run's exit code is the last one known)
            last = {"at": iso_or_none(ledger.get("completed_at")), "exit_code": None, "owed_doubts": None}
            notes = []
            if last["at"] is None:
                notes.append(ReadError("last_run_unreadable", "last_run.at: not a time"))
            if not nxt or nxt.get("conclusion") == "skipped":
                notes.append(ReadError("exit_code_unknown", "pr-ingest is not in shadow mode or the ledger job was cancelled: no exit code"))
            else:
                try:
                    code, why = next_exit(get(f"/repos/{repo}/actions/jobs/{int(nxt['id'])}/logs", raw=True))
                    last["exit_code"] = code
                    if why:
                        notes.append(ReadError("exit_code_unknown", f"last_run.exit_code: {why}"))
                except ReadError as e:
                    notes.append(e)
                    notes.append(ReadError("exit_code_unknown", "last_run.exit_code: the next job's log could not be read"))
            try:
                last["owed_doubts"] = owed_doubts(get(f"/repos/{repo}/actions/jobs/{int(ledger['id'])}/logs", raw=True))
            except ReadError as e:
                notes.append(ReadError("owed_doubts_unreadable", f"last_run.owed_doubts: {e}"))
            return last, notes
    except (KeyError, TypeError, ValueError, AttributeError) as e:
        raise ReadError("last_run_unreadable", f"pr-ingest runs off shape ({type(e).__name__})") from None
    raise ReadError("no_finished_run", "no finished pr-ingest run on main in the last 10")


def _sweep(v):
    """from_sweep / caught_up_sweep: sweep numbers in 040 (bigint), stored as integers; a time is stored as strict ISO;
    anything else is unreadable (None)."""
    if isinstance(v, int) and not isinstance(v, bool):
        return v
    return iso_or_none(v)


def sender_snapshot(now, read_row=None, read_run=None):
    """(snapshot, red). RED on ANY error or note (review round 2, P1 3), each stored as a SENDER_ERROR_CODES code in
    error / errors (last_run.error: the last run's first code); a value of the wrong kind is null and a code too."""
    read_row, read_run = read_row or read_ledger, read_run or read_last_run
    snap = {"updated_at": iso(now), "rewind_hold": None, "caught_up_through": None, "from_sweep": None,
            "caught_up_sweep": None, "last_run": {"at": None, "exit_code": None, "owed_doubts": None, "error": None},
            "red": True, "error": None, "errors": []}
    codes, details, run_codes = [], [], []

    def note(e, run=False):
        codes.append(e.code)
        details.append(f"{e.code}: {e}" if str(e) != e.code else e.code)
        if run:
            run_codes.append(e.code)

    try:
        row = read_row()
        missing = [k for k in SENDER_FIELDS if k not in row]
        for k in SENDER_FIELDS:
            if k not in row:
                continue
            v = row[k]
            if k == "rewind_hold":
                snap[k] = v if isinstance(v, bool) else None
            elif k == "caught_up_through":
                snap[k] = iso_or_none(v)
            else:
                snap[k] = _sweep(v)
            if v is not None and snap[k] is None:
                note(ReadError("writer_store_unreadable", f"writer store: {k} of the wrong kind"))
        if missing:
            note(ReadError("writer_store_columns_missing", f"writer store: no column {', '.join(missing)} (040 revision 10 not applied)"))
    except ReadError as e:
        note(e)
    try:
        last, notes = read_run()
        snap["last_run"] = {"at": iso_or_none(last.get("at")), "exit_code": last.get("exit_code"),
                            "owed_doubts": last.get("owed_doubts"), "error": None}
        ec = snap["last_run"]["exit_code"]
        if ec is not None and not (isinstance(ec, int) and not isinstance(ec, bool)):
            snap["last_run"]["exit_code"] = None
            notes = list(notes) + [ReadError("exit_code_unknown", "last_run.exit_code: not an integer")]
        od = snap["last_run"]["owed_doubts"]
        if od is not None and not (isinstance(od, list) and all(isinstance(x, str) for x in od)):
            snap["last_run"]["owed_doubts"] = None
            notes = list(notes) + [ReadError("owed_doubts_unreadable", "last_run.owed_doubts: off shape")]
        for n in notes:
            note(n if isinstance(n, ReadError) else ReadError("last_run_unreadable", "a note off shape"), run=True)
    except ReadError as e:
        note(e, run=True)
    stored = codes_of(codes, SENDER_ERROR_CODES, "last_run_unreadable")
    snap["errors"] = stored
    snap["error"] = stored[0] if stored else None
    run_stored = codes_of(run_codes, SENDER_ERROR_CODES, "last_run_unreadable")
    snap["last_run"]["error"] = run_stored[0] if run_stored else None
    snap["red"] = bool(stored)
    LAST_LOG["sender"] = details
    return snap, snap["red"]


def sender_summary(snap, red):
    lr = snap["last_run"]
    lines = [f"Sender {'RED' if red else 'ok'}: rewind_hold {fmt(snap['rewind_hold'])}, caught up through "
             f"{fmt(snap['caught_up_through'])}, caught_up_sweep {fmt(snap['caught_up_sweep'])}, from_sweep {fmt(snap['from_sweep'])}; "
             f"last run {fmt(lr['at'])} exit {fmt(lr['exit_code'])}, owed {fmt(lr['owed_doubts'])}"]
    if snap["errors"]:
        lines.append(f"error: {', '.join(snap['errors'])}")
    for d in LAST_LOG["sender"][:CODES_MAX]:
        lines.append(f"  {d[:300]}")
    return lines


# --- main -----------------------------------------------------------------------------------------------------------
def emit(lines):
    for line in lines:
        print(line)
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if path:
        try:
            with open(path, "a") as f:
                f.write("\n".join(lines) + "\n\n")
        except OSError:
            pass


def main(argv=None, now=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("credit")
    c.add_argument("--since", default="", help=f"window start, ISO UTC (default: {DEFAULT_WINDOW_HOURS} h before now)")
    sub.add_parser("sender")
    a = ap.parse_args(argv)
    now = now or utc_now()
    if a.cmd == "credit":
        snap, _rows, pending = credit_snapshot(now, a.since)
        key, red, lines = "credit_check_last", snap["red"], credit_summary(snap, pending)
    else:
        snap, red = sender_snapshot(now)
        key, lines = "sender_status", sender_summary(snap, red)
    failed = write_snapshot(key, snap)
    lines.append(f"sub_meta '{key}': {'NOT written (' + failed + ')' if failed else 'written'}")
    emit(lines)
    return 3 if failed else 1 if red else 0


if __name__ == "__main__":
    sys.exit(main())
