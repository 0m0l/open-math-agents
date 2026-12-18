#!/usr/bin/env python3
"""The PR ledger bridge's sender (credit at hz1 acceptance, docs/accept-at-hz1.md, docs/accept-live-runbook.md).

The Worker cannot reach the writer Postgres, so this job reads the open pull requests' filings there
(merger_handoff.pr_ingest_pending, complete through merger_handoff.pr_ingest_state.through_at) and pushes the EARLIEST
open filing per path (min filing_at, its pr) into the site's D1 copy with the queue's 'pr_ledger_put' action
(app/api/queue/route.ts, lib/acceptshadow.ts parsePrLedgerPut / prLedgerPut). The accept never credits a file whose
path has an open pull request filed at or before the file's receipt (earlier_pr), and credits nothing while this copy is
unset or more than 60 minutes old (pr_ledger_unknown). So this job must run at least every hour while the accept is on.

Every run sends the COMPLETE set: one row per path with an open pull request, plus a row with filing_at and pr null for
each path that had one at the last complete put and has none now (its PR merged or closed; the site reads a path with
no row as "no open pull request", and keeps an old row until a later put replaces it). The paths of the last complete
put are kept in a state file (--state; the workflow keeps it in its cache). Without it (first run, cache lost) no path
is nulled: an old row then refuses its path (earlier_pr), never credits it wrongly.

Chunks of at most 2000 rows (the site's PR_LEDGER_MAX_ROWS) and ~450 KB (its 512 KB body cap). The site sets
sub_meta 'pr_ledger_through' on EVERY put and replaces a row only with a strictly later through_at, so a plain chunked
send would mark the ledger fresh after the first chunk while the others are not there yet. Hence:
  1. probe: a put with no rows and a through_at of 2000-01-01 changes nothing and answers the site's current
     through_at P (an unset one answers 2000-01-01, still stale: unknown);
  2. every chunk but the last is sent with through_at P + 1 ms: its rows replace the older ones (all at most P), and
     the site's freshness does not move (still P's age: unknown if P was stale or unset);
  3. the last chunk carries the ledger's own through_at T: the site's ledger becomes fresh only once it is complete.
When T is not later than P + 1 ms nothing is sent (the ingest has not moved since the last complete put).
A failure part way leaves the site at P + 1 ms (it ages out to unknown: no credit), and the state file keeps every path
sent or known, so the next run nulls what it must. Never two senders at once (the workflow's concurrency group).

Secrets: the Postgres URL is read ONLY from OMA_WRITER_PG_URL (and the optional OMA_WRITER_PG_CA_FILE), passed to psql
through libpq's environment by tools/writer_admission.py database_environment (never argv), and never printed or logged.
Auth to the site: the job's GitHub OIDC token (batch-pr.yml on main, audience lefttosolve.com), as tools/site_batch.sh
and tools/credit_batch.py token().

Exit: 0 sent (or nothing new), 1 an error (nothing logged that holds the URL), 2 usage.
"""
import argparse
from datetime import datetime, timedelta, timezone
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))

MAX_ROWS = 2000            # lib/acceptshadow.ts PR_LEDGER_MAX_ROWS
MAX_BODY = 450_000         # below lib/submitcore.ts QUEUE_BODY_MAX (512 000), with room for the token
PATH_RE = re.compile(r"^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$")   # lib/acceptshadow.ts PATH_RE
PROBE_AT = "2000-01-01T00:00:00.000Z"

# The writer store's view: the earliest open filing per path, and how far the ingest is complete. One statement, one
# JSON text. (merger_handoff.pr_ingest_pending: one row per open pull request's file, path, pr, filing_at timestamptz;
# merger_handoff.pr_ingest_state: through_at timestamptz. The reduction to one row per path is done again below.)
LEDGER_SQL = """select json_build_object(
  'through_at', (select to_char(max(through_at) at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS.MS"Z"') from merger_handoff.pr_ingest_state),
  'rows', coalesce((select json_agg(json_build_object('path', path, 'pr', pr,
                     'filing_at', to_char(filing_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS.MS"Z"')) order by path)
                    from (select distinct on (path) path, pr, filing_at from merger_handoff.pr_ingest_pending
                          where filing_at is not null order by path, filing_at, pr) x), '[]'::json))::text;"""


class Failure(Exception):
    """A refusal or error whose message is fixed text or the site's short error code, never the store's URL."""


def log(msg):
    print(f"{datetime.now(timezone.utc).strftime('%H:%M:%S')} pr-ledger: {msg}", file=sys.stderr, flush=True)


def iso_ms(t):
    return t.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.") + f"{t.microsecond // 1000:03d}Z"


def parse_iso(s):
    if not isinstance(s, str) or not re.match(r"^\d{4}-\d\d-\d\dT", s) or len(s) > 40:
        raise ValueError("not an ISO time")
    t = datetime.fromisoformat(s.replace("Z", "+00:00"))
    return t if t.tzinfo else t.replace(tzinfo=timezone.utc)


# --- the writer store -------------------------------------------------------------------------------------------------
def psql_reader(sql, timeout=60):
    """Runs one statement against the writer store (OMA_WRITER_PG_URL only, through libpq's environment); its text."""
    if not os.environ.get("OMA_WRITER_PG_URL"):
        raise Failure("OMA_WRITER_PG_URL is not set: nothing read, nothing sent")
    from writer_admission import Refusal, database_environment
    try:
        env = database_environment()
    except Refusal:
        raise Failure("the writer store's URL or CA file is not usable") from None
    try:
        r = subprocess.run(["psql", "-XAtq", "-v", "ON_ERROR_STOP=1"], input=sql + "\n", env=env,
                           capture_output=True, text=True, timeout=timeout)
    except (OSError, subprocess.TimeoutExpired):
        raise Failure("the writer store did not answer") from None
    if r.returncode:
        # (psql's stderr is not shown: it can name the host or the user)
        raise Failure(f"the writer store refused the read (psql exit {r.returncode})")
    return r.stdout.strip()


def read_ledger(reader):
    """(through_at as datetime, {path: (filing_at iso, pr)}): the earliest open filing per path."""
    try:
        doc = json.loads(reader(LEDGER_SQL))
    except (ValueError, TypeError):
        raise Failure("the writer store's answer is not JSON") from None
    if not isinstance(doc, dict) or not isinstance(doc.get("rows"), list):
        raise Failure("the writer store's answer has no rows")
    if doc.get("through_at") is None:
        raise Failure("pr_ingest_state has no through_at: the ingest has not completed a pass; nothing sent")
    try:
        through = parse_iso(doc["through_at"])
    except ValueError:
        raise Failure("pr_ingest_state.through_at is not a time") from None
    best, bad = {}, 0
    for r in doc["rows"]:
        try:
            path, pr, at = r["path"], r["pr"], parse_iso(r["filing_at"])
            if not (isinstance(path, str) and PATH_RE.match(path) and type(pr) is int and pr > 0):
                raise ValueError
        except (KeyError, TypeError, ValueError):
            bad += 1
            continue
        old = best.get(path)
        if old is None or (at, pr) < (old[0], old[1]):
            best[path] = (at, pr)
    if bad:
        log(f"{bad} row(s) of pr_ingest_pending not usable (path, pr or filing_at): left out")
    return through, {p: (iso_ms(at), pr) for p, (at, pr) in best.items()}


# --- the site ---------------------------------------------------------------------------------------------------------
def site_post(body, timeout=60):
    """POST {action..., oidc} to the site's queue; (HTTP status, JSON answer). The token is never logged."""
    import credit_batch
    try:
        oidc = credit_batch.token()
    except Exception:
        raise Failure("no GitHub OIDC token (this runs in batch-pr.yml on main, id-token: write)") from None
    if not oidc:
        raise Failure("no GitHub OIDC token (this runs in batch-pr.yml on main, id-token: write)")
    site = os.environ.get("OMA_SITE", "https://lefttosolve.com").rstrip("/")
    payload = json.dumps({**body, "oidc": oidc}, separators=(",", ":")).encode()
    try:
        r = subprocess.run(["curl", "-sS", "-m", str(timeout), "-X", "POST", site + "/api/queue", "-H",
                            "Content-Type: application/json", "--data-binary", "@-", "--write-out", "\n%{http_code}"],
                           input=payload, capture_output=True, timeout=timeout + 5)
    except (OSError, subprocess.TimeoutExpired):
        return 0, {}
    raw, _, code = r.stdout.rpartition(b"\n")
    try:
        status = int(code)
    except ValueError:
        status = 0
    try:
        answer = json.loads(raw) if raw else {}
    except ValueError:
        answer = {}
    return status, answer if isinstance(answer, dict) else {}


def short_error(answer):
    e = answer.get("error")
    return e if isinstance(e, str) and re.fullmatch(r"[A-Za-z0-9_]{1,40}", e) else ""


def put(post, through_at, rows, tries=3, sleep=time.sleep):
    """One pr_ledger_put; its answer ({ok, applied, throughAt}). Fails (Failure) after `tries` (a 4xx: at once)."""
    body = {"action": "pr_ledger_put", "through_at": through_at, "rows": rows}
    for t in range(1, tries + 1):
        status, answer = post(body)
        if status == 200 and answer.get("ok") is True:
            return answer
        e = short_error(answer)
        if status in (400, 401, 403, 404, 409, 413):
            hint = {404: " (OMA_ACCEPT_SHADOW and OMA_ACCEPT_CREDIT are off: the site takes no ledger)",
                    401: " (the token is not batch-pr.yml's on main)"}.get(status, "")
            raise Failure(f"the site refused pr_ledger_put: HTTP {status}{' ' + e if e else ''}{hint}")
        log(f"pr_ledger_put ({len(rows)} rows): try {t} of {tries} failed, HTTP {status}{' ' + e if e else ''}")
        if t < tries:
            sleep(5 * t)
    raise Failure(f"pr_ledger_put failed {tries} times")


def chunks(rows, max_rows=MAX_ROWS, max_body=MAX_BODY):
    out, cur, size = [], [], 0
    for r in rows:
        n = len(json.dumps(r, separators=(",", ":"))) + 1
        if cur and (len(cur) >= max_rows or size + n > max_body):
            out.append(cur)
            cur, size = [], 0
        cur.append(r)
        size += n
    if cur:
        out.append(cur)
    return out


# --- the state of the last complete put ---------------------------------------------------------------------------------
def load_state(path):
    if not path:
        return set()
    try:
        doc = json.loads(Path(path).read_text())
        return {p for p in doc.get("open", []) if isinstance(p, str) and PATH_RE.match(p)}
    except (OSError, ValueError, AttributeError):
        return set()


def save_state(path, open_paths, through_at):
    if not path:
        return
    p = Path(path)
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_name(p.name + ".tmp")
    tmp.write_text(json.dumps({"through_at": through_at, "open": sorted(open_paths)}, separators=(",", ":")))
    os.replace(tmp, p)


# --- one run ----------------------------------------------------------------------------------------------------------
def run(reader, post, state_path=None, now=None, sleep=time.sleep, dry_run=False, max_rows=MAX_ROWS):
    """Reads the ledger, sends the complete set. Returns a summary dict."""
    now = now or datetime.now(timezone.utc)
    through, best = read_ledger(reader)
    if through > now:
        log("pr_ingest_state.through_at is ahead of this clock: sent as now")
        through = now
    lag_min = (now - through).total_seconds() / 60
    if lag_min > 50:
        log(f"the ingest's through_at is {lag_min:.0f} min old: the site reads the ledger as unknown past 60 min (no credit)")
    prev = load_state(state_path)
    dropped = sorted(prev - set(best))
    rows = [{"path": p, "filing_at": best[p][0], "pr": best[p][1]} for p in sorted(best)]
    rows += [{"path": p, "filing_at": None, "pr": None} for p in dropped]
    T = iso_ms(through)
    parts = chunks(rows, max_rows=max_rows)
    summary = {"open": len(best), "nulled": len(dropped), "chunks": len(parts), "through_at": T, "sent": False}
    if dry_run:
        log(f"dry run: {len(best)} open paths, {len(dropped)} to null, {len(parts)} chunk(s), through {T}: nothing sent")
        return summary
    if len(parts) <= 1:
        # (one put: rows and freshness move together; no probe needed)
        try:
            a = put(post, T, parts[0] if parts else [], sleep=sleep)
        except Failure:
            save_state(state_path, prev | set(best), "")
            raise
        applied = int(a.get("applied") or 0)
        save_state(state_path, set(best), T)
        log(f"sent {len(rows)} rows ({len(best)} open, {len(dropped)} nulled) through {T}: applied {applied}, site through {a.get('throughAt')}")
        summary.update(sent=True, applied=applied, site_through=a.get("throughAt"))
        return summary
    probe = put(post, PROBE_AT, [], sleep=sleep)
    try:
        P = parse_iso(probe.get("throughAt"))
    except ValueError:
        raise Failure("the site's probe answered no throughAt") from None
    inner = iso_ms(P + timedelta(milliseconds=1))
    if through <= P + timedelta(milliseconds=1):
        log(f"nothing newer than the site's ledger (site through {iso_ms(P)}, ingest through {T}): nothing sent")
        summary.update(site_through=iso_ms(P))
        return summary
    applied = 0
    try:
        for i, part in enumerate(parts):
            last = i == len(parts) - 1
            a = put(post, T if last else inner, part, sleep=sleep)
            applied += int(a.get("applied") or 0)
    except Failure:
        # (the site stays at P + 1 ms: it ages out to unknown; every path sent or known is nulled next time if it must)
        save_state(state_path, prev | set(best), iso_ms(P))
        raise
    save_state(state_path, set(best), T)
    log(f"sent {len(rows)} rows ({len(best)} open, {len(dropped)} nulled) in {len(parts)} chunks through {T}"
        f" (chunks before the last at {inner}): applied {applied}, site through {a.get('throughAt')}")
    summary.update(sent=True, applied=applied, site_through=a.get("throughAt"))
    return summary


def main(argv=None):
    ap = argparse.ArgumentParser(description="Push the earliest open PR filing per path to the site's PR ledger.")
    ap.add_argument("--state", default=os.environ.get("PR_LEDGER_STATE", ""),
                    help="file of the paths of the last complete put (nulled when they drop out)")
    ap.add_argument("--dry-run", action="store_true", help="read and count; send nothing")
    args = ap.parse_args(argv)
    try:
        run(psql_reader, site_post, state_path=args.state or None, dry_run=args.dry_run)
    except Failure as e:
        log(str(e))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
