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
counts are then null and `error` says which read failed. A field that cannot be read is null with an error note,
never a guess.

Writes: exactly one statement, ever: UPSERT_SQL into D1 sub_meta, for a key in KEYS. The snapshot is written even
when the check is red (that is the point), then the exit code says red. Nothing else is written anywhere: no
sub_accept, no credit, no award, no point.

Exit: 0 green and written; 1 red (written); 3 the snapshot write failed (red or not).

Environment: CLOUDFLARE_API_TOKEN, CLOUDFLARE_ACCOUNT_ID, D1_SUBMISSIONS_ID (D1, read + the one upsert);
credit: OMA_CREDIT_PG_URL (+ OMA_CREDIT_PG_CA_FILE); sender: OMA_WRITER_PG_URL (+ OMA_WRITER_PG_CA_FILE), GH_TOKEN,
GITHUB_REPOSITORY. GITHUB_STEP_SUMMARY, when set, gets the few lines printed (pasteable to Discord).
"""
import argparse, contextlib, datetime as dt, io, json, os, re, subprocess, sys, tempfile, urllib.error, urllib.request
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
AWARD_STATS_SQL = """SET TRANSACTION READ ONLY;
SELECT json_build_object(
  'last_hour', (SELECT count(*) FROM public.oma_credit_awards WHERE source <> 'shorter' AND created_at >= now() - interval '1 hour'),
  'any_row', EXISTS (SELECT 1 FROM public.oma_credit_awards));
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


class ReadError(Exception):
    """A read that failed: the snapshot says so (red), never a zero."""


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


def iso_or_none(v):
    if v is None:
        return None
    try:
        return iso(dt.datetime.fromisoformat(str(v).replace("Z", "+00:00")))
    except ValueError:
        return str(v)


# --- D1 (Cloudflare D1 HTTP API) ------------------------------------------------------------------------------------
def _http(req, timeout=60):
    return urllib.request.urlopen(req, timeout=timeout)


def d1_query(sql, params=None):
    """One statement through POST /accounts/{acct}/d1/database/{db}/query: its result rows. ReadError otherwise (the
    message carries Cloudflare's error codes, never the token)."""
    token, acct = os.environ.get("CLOUDFLARE_API_TOKEN", ""), os.environ.get("CLOUDFLARE_ACCOUNT_ID", "")
    db = os.environ.get("D1_SUBMISSIONS_ID") or D1_SUBMISSIONS_ID
    if not token or not re.fullmatch(r"[0-9a-f]{32}", acct) or not re.fullmatch(r"[0-9a-f-]{36}", db):
        raise ReadError("D1 not configured (CLOUDFLARE_API_TOKEN, CLOUDFLARE_ACCOUNT_ID)")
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
        raise ReadError(f"D1 HTTP {e.code}{_cf_errors(errs)}") from None
    except (urllib.error.URLError, OSError, ValueError) as e:
        raise ReadError(f"D1 unreachable ({type(e).__name__})") from None
    return d1_results(data)


def _cf_errors(errs):
    out = [f"{x.get('code')}: {str(x.get('message'))[:120]}" for x in errs if isinstance(x, dict)][:3]
    return f" ({'; '.join(out)})" if out else ""


def d1_results(data):
    """The rows of a D1 /query answer ({"success", "errors", "result": [{"success", "results": [...]}]})."""
    if not isinstance(data, dict) or not data.get("success"):
        raise ReadError(f"D1 query failed{_cf_errors((data or {}).get('errors') or []) if isinstance(data, dict) else ''}")
    res = data.get("result")
    if not isinstance(res, list) or len(res) != 1 or not isinstance(res[0], dict) or not res[0].get("success", True):
        raise ReadError("D1 answer off the API's shape")
    rows = res[0].get("results")
    if not isinstance(rows, list):
        raise ReadError("D1 answer has no result rows")
    return rows


def write_snapshot(key, snap):
    """The ONE write: an upsert of sub_meta (k, v) for a key in KEYS. Returns None, or the failure (text)."""
    if key not in KEYS:
        raise ValueError(f"refused sub_meta key {key!r}")
    v = json.dumps(snap, separators=(",", ":"), sort_keys=True)
    if len(v) > MAX_CHARS:
        return f"snapshot over {MAX_CHARS} chars ({len(v)})"
    try:
        d1_query(UPSERT_SQL, [key, v])
    except ReadError as e:
        return str(e)
    return None


# --- Postgres (psql, READ ONLY) -------------------------------------------------------------------------------------
def pg_env(url, ca_file, what):
    """libpq's environment for one store (as tools/writer_admission.py: verified TLS, credentials never in argv)."""
    if not url:
        raise ReadError(f"{what} not configured")
    try:
        parts = urlsplit(url)
        options = dict(parse_qsl(parts.query, strict_parsing=bool(parts.query), keep_blank_values=True))
        port = parts.port
    except ValueError:
        raise ReadError(f"{what}: invalid URL") from None
    if (parts.scheme not in ("postgresql", "postgres") or not parts.hostname or not parts.username
            or not parts.password or not parts.path[1:] or set(options) - {"sslmode"}
            or options.get("sslmode", "verify-full") not in ("require", "verify-full")):
        raise ReadError(f"{what}: invalid URL")
    if ca_file and not os.path.isfile(ca_file):
        raise ReadError(f"{what}: CA file missing")
    env = {k: v for k, v in os.environ.items() if not k.startswith("PG") and not k.startswith("OMA_")}
    env.update(PGHOST=parts.hostname, PGPORT=str(port or 5432), PGDATABASE=unquote(parts.path[1:]),
               PGUSER=unquote(parts.username), PGPASSWORD=unquote(parts.password), PGSSLMODE="verify-full",
               PGSSLROOTCERT=ca_file or "/etc/ssl/certs/ca-certificates.crt", PGCONNECT_TIMEOUT="10",
               PGCLIENTENCODING="UTF8", PGAPPNAME="oma-status-snapshot")
    return env


def pg_error(stderr, what):
    """A psql failure as one line that names no host, user or address (the snapshot is public)."""
    for line in (stderr or "").splitlines():
        m = re.search(r"\bERROR:\s+(.*)", line)
        if m:
            return f"{what}: ERROR: {m.group(1)[:160]}"
    low = (stderr or "").lower()
    if "password authentication failed" in low:
        return f"{what}: authentication failed"
    if "certificate" in low or "ssl" in low:
        return f"{what}: TLS verification failed"
    if "timeout" in low or "could not connect" in low or "connection" in low or "could not translate" in low:
        return f"{what}: connection failed"
    return f"{what}: psql failed"


def psql(sql, env, what, csv_out=False):
    """One READ ONLY transaction (-1: BEGIN, the file's SET TRANSACTION READ ONLY, its SELECT, COMMIT); stdout."""
    with tempfile.NamedTemporaryFile("w", suffix=".sql", delete=False) as f:
        f.write(sql)
        path = f.name
    try:
        args = ["psql", "-X", "-q", "-1", "-v", "ON_ERROR_STOP=1", "-f", path] + (["--csv"] if csv_out else ["-A", "-t"])
        try:
            out = subprocess.run(args, env=env, capture_output=True, text=True, timeout=120)
        except (OSError, subprocess.TimeoutExpired) as e:
            raise ReadError(f"{what}: psql did not run ({type(e).__name__})") from None
        if out.returncode != 0:
            raise ReadError(pg_error(out.stderr, what))
        return out.stdout
    finally:
        os.unlink(path)


# --- credit_check_last ----------------------------------------------------------------------------------------------
def read_d1_expected(since):
    return d1_query(cc.d1_sql(since))   # (credit_check compares the times as milliseconds, never as text)


def credit_env():
    return pg_env(os.environ.get("OMA_CREDIT_PG_URL", ""), os.environ.get("OMA_CREDIT_PG_CA_FILE", ""), "credit store")


def read_awards(paths):
    """credit_check's own awards export (the award log, its marker row included) -> (award rows, from_log)."""
    sql = guarded(cc.awards_sql, paths, "log")
    text = psql(sql, credit_env(), "credit store", csv_out=True)
    with tempfile.NamedTemporaryFile("w", suffix=".csv", delete=False, newline="") as f:
        f.write(text)
        path = f.name
    try:
        return guarded(cc.load_awards, path)
    except (OSError, ValueError, KeyError) as e:
        raise ReadError(f"credit store: an award row credit_check cannot read ({str(e)[:160]})") from None
    finally:
        os.unlink(path)


def read_award_stats():
    text = psql(AWARD_STATS_SQL, credit_env(), "credit store").strip()
    try:
        d = json.loads(text.splitlines()[-1])
        return int(d["last_hour"]), bool(d["any_row"])
    except (ValueError, KeyError, IndexError, TypeError):
        raise ReadError("credit store: award counts off shape") from None


def guarded(fn, *args):
    """credit_check's functions stop with die() (SystemExit 2) on input errors: a ReadError here."""
    err = io.StringIO()
    try:
        with contextlib.redirect_stderr(err):
            return fn(*args)
    except SystemExit:
        msg = err.getvalue().strip().splitlines()
        raise ReadError((msg[-1] if msg else "credit_check: input error")[:200]) from None


def cap_bad(snap):
    """bad[] cut so the stored value stays under CAP_CHARS (bad_count keeps the full count)."""
    def size():
        return len(json.dumps(snap, separators=(",", ":"), sort_keys=True))
    while size() > CAP_CHARS and snap["bad"]:
        snap["bad"] = snap["bad"][: len(snap["bad"]) // 2]
    return snap


def credit_snapshot(now, since_arg, read_expected=None, read_aw=None, read_stats=None):
    """(snapshot, rows, pending): the credit_check_last value. Pure but for the three reads it is given."""
    read_expected = read_expected or read_d1_expected
    read_aw = read_aw or read_awards
    read_stats = read_stats or read_award_stats
    snap = {"updated_at": iso(now), "since": None, "rows_checked": None, "bad_count": None, "bad": [],
            "awards_last_hour": None, "red": True, "error": None}
    errors, rows, pending = [], None, None
    try:
        since = snap["since"] = parse_since(since_arg, now)
    except ValueError as e:
        snap["error"] = str(e)
        return snap, None, None
    log_empty = False
    try:
        last_hour, any_row = read_stats()
        snap["awards_last_hour"] = last_hour
        if not any_row:   # (every receipt would read "no award": no count is given, only the error)
            log_empty = True
            errors.append("credit store: the award log reads empty (no SELECT policy for this role, or 041 not applied)")
    except ReadError as e:
        errors.append(str(e))
    try:
        d1 = read_expected(since)
    except ReadError as e:
        errors.append(str(e))
        d1 = None
    if d1 is not None and not log_empty:
        try:
            awards, from_log = read_aw({r["path"] for r in d1})
            if not from_log:
                raise ReadError("credit store: the export is not the award log (no marker row)")
            rows = guarded(cc.run_check, d1, awards, since)
        except (ReadError, KeyError, TypeError, ValueError) as e:
            errors.append(str(e) if isinstance(e, ReadError) else f"credit check: input off shape ({type(e).__name__})")
            rows = None
    if rows is not None:
        bad = [r for r in rows if r["bad"]]
        pending = sum(1 for r in rows if r["status"] == "pending")
        snap.update(rows_checked=len(rows), bad_count=len(bad),
                    bad=[{"scope": r["scope"], "path": r["path"], "seq": r["seq"], "expected": r["expected"],
                          "actual": r["actual"]} for r in bad])
    snap["error"] = "; ".join(errors) or None
    snap["red"] = bool(errors) or snap["bad_count"] is None or snap["bad_count"] > 0
    return cap_bad(snap), rows, pending


def credit_summary(snap, pending):
    state = "RED" if snap["red"] else "GREEN"
    lines = [f"Credit check {state} (since {snap['since']}): {fmt(snap['bad_count'])} bad, {fmt(snap['rows_checked'])} rows "
             f"checked, {fmt(pending)} pending, {fmt(snap['awards_last_hour'])} awards in the last hour"]
    if snap["error"]:
        lines.append(f"error: {snap['error']}")
    for b in snap["bad"][:5]:
        lines.append(f"bad {b['scope']} {b['path']} seq {fmt(b['seq'])}: expected {b['expected']}, actual {b['actual']}")
    if snap["bad_count"] and snap["bad_count"] > 5:
        lines.append(f"... and {snap['bad_count'] - 5} more")
    return lines


def fmt(v):
    return "?" if v is None else str(v)


# --- sender_status --------------------------------------------------------------------------------------------------
def read_ledger():
    env = pg_env(os.environ.get("OMA_WRITER_PG_URL", ""), os.environ.get("OMA_WRITER_PG_CA_FILE", ""), "writer store")
    text = psql(LEDGER_SQL, env, "writer store").strip()
    if not text:
        raise ReadError("writer store: no pr_ingest_ledger row")
    try:
        row = json.loads(text.splitlines()[-1])
    except ValueError:
        raise ReadError("writer store: ledger row off shape") from None
    if not isinstance(row, dict):
        raise ReadError("writer store: ledger row off shape")
    return row


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k):
        return None   # the log's storage URL is fetched without the token


def gh_get(path, raw=False):
    token, url = os.environ.get("GH_TOKEN", ""), path if path.startswith("https://") else GH_API + path
    if not token:
        raise ReadError("GitHub token not configured")
    req = urllib.request.Request(url, headers={"Authorization": f"Bearer {token}", "Accept": "application/vnd.github+json",
                                               "User-Agent": "oma-status-snapshot", "X-GitHub-Api-Version": "2022-11-28"})
    opener = urllib.request.build_opener(_NoRedirect)
    try:
        with opener.open(req, timeout=60) as r:
            body = r.read(LOG_MAX)
    except urllib.error.HTTPError as e:
        loc = e.headers.get("Location") if e.code in (301, 302, 303, 307, 308) else None
        if not (raw and loc and loc.startswith("https://")):
            raise ReadError(f"GitHub HTTP {e.code} on {path.split('?')[0]}") from None
        try:
            with urllib.request.urlopen(urllib.request.Request(loc, headers={"User-Agent": "oma-status-snapshot"}),
                                        timeout=60) as r:
                body = r.read(LOG_MAX)
        except (urllib.error.URLError, OSError):
            raise ReadError("GitHub job log unreachable") from None
    except (urllib.error.URLError, OSError):
        raise ReadError("GitHub unreachable") from None
    if raw:
        return body.decode("utf-8", "replace")
    try:
        return json.loads(body.decode())
    except ValueError:
        raise ReadError("GitHub answer off shape") from None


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
    Returns (last_run, notes)."""
    get = get or gh_get
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo):
        raise ReadError("GITHUB_REPOSITORY not set")
    runs = get(f"/repos/{repo}/actions/workflows/{PR_INGEST}/runs?branch=main&per_page=10&exclude_pull_requests=true")
    for run in (runs or {}).get("workflow_runs") or []:
        jobs = {j.get("name"): j for j in (get(f"/repos/{repo}/actions/runs/{int(run['id'])}/jobs?filter=latest") or {}).get("jobs") or []}
        ledger, nxt = jobs.get("ledger"), jobs.get("next")
        if not ledger or ledger.get("status") != "completed":
            continue
        last = {"at": iso_or_none(ledger.get("completed_at")), "exit_code": None, "owed_doubts": None}
        notes = []
        if nxt and nxt.get("status") != "completed":
            continue   # (its wait is still running: the previous run's exit code is the last one known)
        if not nxt or nxt.get("conclusion") == "skipped":
            notes.append("pr-ingest is not in shadow mode or the ledger job was cancelled: no exit code")
        else:
            code, note = next_exit(get(f"/repos/{repo}/actions/jobs/{int(nxt['id'])}/logs", raw=True))
            last["exit_code"] = code
            if note:
                notes.append(f"last_run.exit_code: {note}")
        try:
            last["owed_doubts"] = owed_doubts(get(f"/repos/{repo}/actions/jobs/{int(ledger['id'])}/logs", raw=True))
        except ReadError as e:
            notes.append(f"last_run.owed_doubts: {e}")
        return last, notes
    raise ReadError("no finished pr-ingest run on main in the last 10")


def sender_snapshot(now, read_row=None, read_run=None):
    read_row, read_run = read_row or read_ledger, read_run or read_last_run
    snap = {"updated_at": iso(now), "rewind_hold": None, "caught_up_through": None, "from_sweep": None,
            "caught_up_sweep": None, "last_run": {"at": None, "exit_code": None, "owed_doubts": None}, "error": None}
    errors, notes = [], []
    try:
        row = read_row()
        missing = [k for k in SENDER_FIELDS if k not in row]
        for k in SENDER_FIELDS:
            if k in row:
                snap[k] = iso_or_none(row[k]) if k == "caught_up_through" else row[k]
        if missing:
            errors.append(f"writer store: no column {', '.join(missing)} (040 revision 10 not applied)")
    except ReadError as e:
        errors.append(str(e))
    try:
        snap["last_run"], notes = read_run()
    except ReadError as e:
        errors.append(f"last_run: {e}")
    snap["error"] = "; ".join(errors + notes) or None
    return snap, bool(errors)


def sender_summary(snap, red):
    lr = snap["last_run"]
    lines = [f"Sender {'RED' if red else 'ok'}: rewind_hold {fmt(snap['rewind_hold'])}, caught up through "
             f"{fmt(snap['caught_up_through'])}, caught_up_sweep {fmt(snap['caught_up_sweep'])}, from_sweep {fmt(snap['from_sweep'])}; "
             f"last run {fmt(lr['at'])} exit {fmt(lr['exit_code'])}, owed {fmt(lr['owed_doubts'])}"]
    if snap["error"]:
        lines.append(f"note: {snap['error']}")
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
