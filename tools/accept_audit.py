#!/usr/bin/env python3
"""The after-the-fact audit of "credit at hz1 acceptance": credits awarded against accepted rows, per path. READ ONLY.

Julian (19 Dec 2026 13:36Z): the RED ALERT (lib/acceptshadow.ts ACCEPT_ALERT_*) is not a sufficient go-live gate (a
same-byte external landing and a different-byte landing after the outcome fill raised none); the exit criteria need an
independent check of what was really credited. This is it. It reads the submissions D1's tables (or a copy of them) and
reports, per path, four violation classes (the SELECTs: tools/accept_audit.sql, one block each):

  multi_credit          a path with more than one credit identity (receipts credited at acceptance or landed with a
                        credit, shadow rows that would have credited, a pull request the PR ledger records as merged)
  accepted_no_landing   an accepted row with no matching landing (live: mirror not done; shadow: its receipt did not
                        land) while main does not hold the accepted bytes; younger than --grace-hours: pending only
  landing_other_bytes   main, a merged pull request or another receipt landed the path with bytes other than the
                        accepted blob
  external_same_bytes   a merged pull request or another receipt landed the same bytes (after the acceptance, or
                        before it)

The accepted rows are sub_accept's rows credited at acceptance (basis "live") and the shadow rows that would have been
(sub_accept_double, basis "shadow"): run it on the shadow's data now, and on the live trial's for the exit criteria.

It never writes: only the SELECTs of tools/accept_audit.sql (each checked to be one WITH ... SELECT statement), on a
read-only connection (mode=ro, query_only, and an authorizer that allows reads and functions only). It makes no network
call; to audit the real D1 an operator runs the printed SELECTs with read-only D1 access and hands the JSON here.

Run:
  python3 -I tools/accept_audit.py --sqlite <file>      a SQLite copy of the D1 (wrangler d1 export, then sqlite3 <file>
                                                        < export.sql), or a test fixture
  python3 -I tools/accept_audit.py --sql [<check>]      print the SELECTs (one a line) for D1: e.g. for each check,
        npx wrangler d1 execute <submissions db> --remote --json --command "$(python3 -I tools/accept_audit.py --sql <check>)" \\
          > /tmp/accept-audit.<check>.json
  python3 -I tools/accept_audit.py --d1-json /tmp/accept-audit.*.json      audit that output (wrangler's --json, or
                                                        the D1 HTTP API's /query answer); every check must be present
  python3 -I tools/accept_audit.py --list-checks
Options: --grace-hours N (default 24: accepted_no_landing younger than that is pending), --now ISO (default: now).

Output: one JSON object on stdout: ok, counts (violations per class), violations (each: kind, path, seq, basis, at,
detail), pending, paths (the violations per path), stats (rows audited per basis). Exit 0: no violation; 1: at least
one violation; 2: the audit could not run (a table missing, a check absent from the D1 output, bad arguments).
Tests: tests/acceptaudit.test.mjs (fixtures on the store's real schema).
"""
import argparse
import datetime
import json
import os
import re
import sqlite3
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SQL_FILE = os.path.join(HERE, "accept_audit.sql")
VIOLATIONS = ("multi_credit", "accepted_no_landing", "landing_other_bytes", "external_same_bytes")
COLS = ("kind", "path", "seq", "basis", "at", "detail")
RAN = "_ran"


def load_checks(path=SQL_FILE):
    """{name: SQL} for each '-- @check <name>' block, each prefixed with the '-- @common' block; comments dropped."""
    common, checks, cur, order = [], {}, None, []
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            s = line.rstrip("\n")
            m = re.match(r"^-- @(common|check)\b\s*(\S*)", s)
            if m:
                cur = common if m.group(1) == "common" else checks.setdefault(m.group(2), [])
                if m.group(1) == "check":
                    order.append(m.group(2))
                continue
            if cur is None or not s.strip() or s.lstrip().startswith("--"):
                continue
            cur.append(s)
    out = {}
    for name in order:
        body = "\n".join(checks[name])
        sql = "\n".join(common) + "\n" + body + f"\nUNION ALL SELECT '{RAN}', NULL, NULL, NULL, NULL, '{name}'"
        read_only_sql(sql)
        out[name] = sql
    return out


def read_only_sql(sql):
    """Refuse anything but one WITH ... SELECT statement (no ';', no statement that writes)."""
    if ";" in sql or not re.match(r"^\s*WITH\b", sql, re.I):
        raise ValueError("not a single WITH ... SELECT statement")
    if re.search(r"\b(INSERT|UPDATE|DELETE|REPLACE|CREATE|DROP|ALTER|ATTACH|DETACH|PRAGMA|VACUUM|REINDEX|ANALYZE)\b", sql, re.I):
        raise ValueError("a statement that may write")
    return sql


def _authorizer(action, *_):
    ok = {sqlite3.SQLITE_SELECT, sqlite3.SQLITE_READ, sqlite3.SQLITE_FUNCTION}
    if hasattr(sqlite3, "SQLITE_RECURSIVE"):
        ok.add(sqlite3.SQLITE_RECURSIVE)
    return sqlite3.SQLITE_OK if action in ok else sqlite3.SQLITE_DENY


def rows_from_sqlite(path, checks):
    if not os.path.isfile(path):
        raise FileNotFoundError(path)
    con = sqlite3.connect(f"file:{path}?mode=ro", uri=True)
    try:
        con.execute("PRAGMA query_only = ON")
        con.set_authorizer(_authorizer)
        rows = []
        for sql in checks.values():
            cur = con.execute(sql)
            names = [d[0] for d in cur.description]
            rows += [dict(zip(names, r)) for r in cur.fetchall()]
        return rows
    finally:
        con.close()


def rows_from_json(paths):
    rows = []

    def walk(x):
        if isinstance(x, list):
            for y in x:
                walk(y)
        elif isinstance(x, dict):
            if isinstance(x.get("results"), list):
                rows.extend(r for r in x["results"] if isinstance(r, dict))
            elif "result" in x:
                walk(x["result"])
    for p in paths:
        with open(p, encoding="utf-8") as fh:
            walk(json.load(fh))
    return rows


def parse_time(s):
    if not isinstance(s, str) or not s:
        return None
    try:
        t = datetime.datetime.fromisoformat(s.replace("Z", "+00:00"))
    except ValueError:
        return None
    return t if t.tzinfo else t.replace(tzinfo=datetime.timezone.utc)


def audit(rows, names, now, grace_hours):
    ran = {r.get("detail") for r in rows if r.get("kind") == RAN}
    missing = [n for n in names if n not in ran]
    if missing:
        raise RuntimeError("checks absent from the output: " + ", ".join(missing))
    viol, pending, stats = [], [], {}
    for r in rows:
        k = r.get("kind")
        if k == RAN:
            continue
        x = {c: r.get(c) for c in COLS}
        if k == "stats":
            stats[x["basis"] or "?"] = x["detail"]
        elif k == "accepted_no_landing":
            t = parse_time(x["at"])
            young = t is not None and now - t < datetime.timedelta(hours=grace_hours)
            (pending if young else viol).append(x)
        elif k in VIOLATIONS:
            viol.append(x)
        else:
            raise RuntimeError(f"unknown row kind {k!r}")
    key = lambda x: (str(x["kind"]), str(x["path"]), x["seq"] if isinstance(x["seq"], int) else -1, str(x["detail"]))
    viol.sort(key=key)
    pending.sort(key=key)
    paths = {}
    for x in viol:
        paths.setdefault(x["path"], []).append({c: x[c] for c in COLS if c != "path"})
    counts = {k: sum(1 for x in viol if x["kind"] == k) for k in VIOLATIONS}
    return {"ok": not viol, "now": now.isoformat().replace("+00:00", "Z"), "grace_hours": grace_hours, "counts": counts,
            "violations": viol, "pending": pending, "paths": paths, "stats": stats}


def main(argv):
    ap = argparse.ArgumentParser(description="credit at hz1 acceptance: the read-only after-the-fact audit")
    src = ap.add_mutually_exclusive_group(required=True)
    src.add_argument("--sqlite", metavar="FILE")
    src.add_argument("--d1-json", metavar="FILE", nargs="+")
    src.add_argument("--sql", metavar="CHECK", nargs="?", const="")
    src.add_argument("--list-checks", action="store_true")
    ap.add_argument("--grace-hours", type=float, default=24.0)
    ap.add_argument("--now")
    a = ap.parse_args(argv)
    try:
        checks = load_checks()
    except (OSError, ValueError) as e:
        print(f"accept audit: {e}", file=sys.stderr)
        return 2
    if a.list_checks:
        print("\n".join(checks))
        return 0
    if a.sql is not None:
        if a.sql and a.sql not in checks:
            print(f"accept audit: no check {a.sql} (checks: {' '.join(checks)})", file=sys.stderr)
            return 2
        for n, q in checks.items():
            if not a.sql or n == a.sql:
                print(" ".join(q.split()))
        return 0
    now = parse_time(a.now) if a.now else datetime.datetime.now(datetime.timezone.utc)
    if now is None or not (a.grace_hours >= 0):
        print("accept audit: bad --now or --grace-hours", file=sys.stderr)
        return 2
    try:
        rows = rows_from_sqlite(a.sqlite, checks) if a.sqlite else rows_from_json(a.d1_json)
        out = audit(rows, list(checks), now, a.grace_hours)
    except (OSError, ValueError, RuntimeError, sqlite3.Error) as e:
        print(f"accept audit: could not run: {e}", file=sys.stderr)
        return 2
    print(json.dumps(out, indent=1, sort_keys=True))
    if not out["ok"]:
        print(f"accept audit: {len(out['violations'])} violation(s): "
              + ", ".join(f"{k} {n}" for k, n in out["counts"].items() if n), file=sys.stderr)
    return 0 if out["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
