#!/usr/bin/env python3
"""Daily count of the site queue's decisions by cause, and repeated-failure candidates for review (READ ONLY).

Why (20 Dec 2026, owner's ask in #dev Phase B): too many submissions are rejected as duplicates ("already proved") or
because a statement is wrong. This shows, per UTC day, what the site's queue decided and why, so the team can see the
duplicate share fall, and lists proofs that keep failing for many different accounts, for a human to look at the
statement (flag only: nothing here quarantines, rejects or changes anything).

Decisions, each receipt counted once by its state (sub_queue):
  landed     state 'landed', on its landed_at day
  accepted   state 'accepted' (credited at the checking server's accept, not landed yet), on its landed_at day (the accept
             sets landed_at; a later credit update moves updated_at, never landed_at)
  rejected   state 'rejected', on its updated_at day, by cause (CAUSE_CASE on the reason, with a leading
             "checking server: " (tools/accept_lane.py) taken off first):
    duplicate      already on main / already proved / not shorter (purge already_on_main, not_shorter), an earlier
                   receipt, submission, open batch or pull request has the file, identical to another receipt
    bad_statement  refused because its statement is flagged in review (rare: a flag usually HOLDS the receipt in the
                   queue, counted apart as flag_holds_now)
    ordering       filed early, a prerequisite not on main yet (lib/submitstore.ts LINT_PREREQUISITE's lint texts, also
                   as "lint (trusted re-check): ..."), any deferral rejected after waiting a week ("... (waited a week)")
    real_failure   the file's own error: does not compile, compiler reported errors, forbidden axioms, a statement guard
                   failure, any other lint error, a replacement that drops its Credit:/Source: lines
    timeout        the check ran over Lean's time limit ("timeout: ..."; hard proofs land here, not in real_failure)
    infra          not the file's verdict: repeat timeouts answered without Lean, parity or runner faults, an exit by a
                   signal or out of memory ("does not compile (exit N)"), "the checks failed N times", kept past the
                   queue's backstop ("kept since ..."), a push to main that failed with the file alone, content that
                   does not match its receipt
    other          anything else (the top prefixes are listed, so CAUSE_CASE can be extended)
Snapshots beside them: queued receipts held now because their statement is flagged, and quarantined receipts.

Repeated-failure candidates (for human review; a hard but valid problem shows here too, so this is NOT evidence of a
bad statement): a proof path failed with real_failure, in the last --candidate-hours, by >= --min-handles distinct
accounts ("handle": the GitHub account that signed the submission; bots or one owner's several accounts count
separately), that NO receipt ever landed or was accepted for (all history), and that main does not hold (main_files in
the index's current load_gen, only while the index is fresh: otherwise "unknown"). Problems (the id before the first
".R<n>.H<n>") are listed too when >= --problem-handles distinct accounts failed >= 3 of their paths: a mis-stated
top statement shows as many failing steps, each failed by few accounts.

Cost on D1 (once a day, SELECT statements only): the window's rejections and landings by the partial indexes
sub_queue_rejected_at / sub_queue_landed_at (migrations/submissions/0021; a read fails until they are applied), the
window's real failures joined to sub_receipts by primary key, then for the few paths either list could show only: their
receipts (sub_receipts_path) and main_files rows. Nothing reads all history except per candidate path.
Reads D1 (oma-submissions) through tools/status_snapshot.py d1_query (CLOUDFLARE_API_TOKEN, CLOUDFLARE_ACCOUNT_ID,
D1_SUBMISSIONS_ID), or a local sqlite file with --sqlite (tests).
Output: Markdown (stdout, and $GITHUB_STEP_SUMMARY when set) and, with --json, the same numbers as JSON.
Exit: 0 written, 2 a read failed (nothing is ever reported as 0 on a failed read).
"""
import argparse, datetime as dt, json, os, re, sqlite3, sys

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)   # (python3 -I does not add the script's directory)

CAUSES = ("duplicate", "bad_statement", "ordering", "real_failure", "timeout", "infra", "other")
MAIN_INDEX_MAX_AGE = dt.timedelta(minutes=30)   # lib/mainindex.ts MAIN_INDEX_MAX_AGE_MS
CLOCK_SKEW = dt.timedelta(seconds=60)          # an index observed_at this far past our clock still counts as fresh
FAIL_ROWS_MAX = 50000       # (path, account) rows of the window's real failures read for the problem list
PATH_ROWS_MAX = 5000        # paths read for the path list (already at the account threshold, most accounts first)
PATHS_PER_PROBLEM = 5
BATCH = 500                 # paths per json_each parameter (lib/submitstore.ts mainSnapshot reads 500 a statement)

# rr: the reason without the accept lane's "checking server: " prefix (17 characters)
RR = "(CASE WHEN q.reason LIKE 'checking server: %' THEN substr(q.reason, 18) ELSE q.reason END)"
# the cause of a rejection from its rr (SQLite LIKE is case-insensitive for ASCII; the first match wins). Prerequisite
# lint texts are matched anywhere in a 'lint...' reason: verdict_one.sh wraps them as "lint (trusted re-check): ...".
CAUSE_CASE = """CASE
  WHEN rr IS NULL OR rr = '' THEN 'other'
  WHEN rr LIKE 'its statement is flagged%' OR rr LIKE 'a proof of a flagged statement%' OR rr LIKE 'flagged_in_review%'
    OR rr LIKE 'statement_under_review%' THEN 'bad_statement'
  WHEN rr LIKE 'already proved%' OR rr LIKE 'already on main%' OR rr LIKE 'already_on_main%' OR rr LIKE 'not_shorter%'
    OR rr LIKE 'an earlier receipt%' OR rr LIKE 'an earlier submission%' OR rr LIKE 'an earlier open%'
    OR rr LIKE 'an open batch from another author%' OR rr LIKE 'identical_to_%' THEN 'duplicate'
  WHEN rr LIKE 'filed early%' OR rr LIKE 'its prerequisite%' OR rr LIKE 'a prerequisite of it%' OR rr LIKE 'its % waits%'
    OR rr LIKE 'its % was credited at the checking server%' OR rr LIKE 'a step needs its reduction merged first%'
    OR rr LIKE '% (waited a week)'
    OR (rr LIKE 'lint%' AND (rr LIKE '% is not a problem waiting for a statement%' OR rr LIKE '% has no Lean statement yet%'
      OR rr LIKE '%reductions/% does not declare H%' OR rr LIKE '%a step needs its reduction merged first%'
      OR rr LIKE '%unknown problem or step id %' OR rr LIKE '%unknown reduction target %')) THEN 'ordering'
  WHEN rr LIKE 'timeout (repeat%' OR rr LIKE 'parity:%' OR rr LIKE 'the checks failed %' OR rr LIKE 'fault%'
    OR rr LIKE 'no verdict%' OR rr LIKE 'leanfast:%' OR rr LIKE 'does not compile (exit %' OR rr LIKE 'kept since %'
    OR rr LIKE 'the push to main failed%' OR rr LIKE 'the content does not match its receipt%' THEN 'infra'
  WHEN rr LIKE 'timeout%' THEN 'timeout'
  WHEN rr = 'does not compile' OR rr LIKE 'does not compile:%' OR rr LIKE 'compiler reported errors%'
    OR rr LIKE 'uses forbidden axioms%' OR rr LIKE 'the statement guard%' OR rr LIKE 'Lean error%'
    OR rr LIKE 'lint (trusted re-check):%' OR rr LIKE 'lint:%' OR rr LIKE 'replacement proof for %' THEN 'real_failure'
  ELSE 'other' END"""

# The window's rows only, by the partial indexes sub_queue_rejected_at / sub_queue_landed_at (migrations/submissions/0021_sub_queue_report_at.sql,
# applied by the owner), named with INDEXED BY: without statistics SQLite prefers sub_queue_state (state=?), which reads every rejection ever.
# The conditions are written exactly as the indexes state them. Until they are applied, the read fails (exit 2).
REJECTED_SINCE = (f"SELECT q.seq AS seq, q.updated_at AS at, {RR} AS rr FROM sub_queue q INDEXED BY sub_queue_rejected_at"
                  " WHERE q.state = 'rejected' AND q.updated_at >= ?1")
DAILY_SQL = f"""SELECT day, cause, CASE WHEN cause = 'other' THEN substr(COALESCE(rr, ''), 1, 40) ELSE '' END AS prefix, count(*) AS n
FROM (SELECT substr(at, 1, 10) AS day, ({CAUSE_CASE}) AS cause, rr FROM ({REJECTED_SINCE})
  UNION ALL SELECT substr(q.landed_at, 1, 10), q.state, NULL FROM sub_queue q INDEXED BY sub_queue_landed_at
    WHERE q.state IN ('landed', 'accepted') AND q.landed_at >= ?1)
GROUP BY day, cause, prefix"""
SNAPSHOT_SQL = """SELECT
  (SELECT count(*) FROM sub_queue q WHERE q.state = 'queued' AND q.reason LIKE 'its statement is flagged in review%') AS flag_holds_now,
  (SELECT count(*) FROM sub_queue q WHERE q.state = 'quarantined') AS quarantined_now"""
# the window's real failures of proofs, joined to their receipts by primary key
FAILS = f"""SELECT r.path AS path, lower(r.handle) AS h, x.at AS at FROM ({REJECTED_SINCE}) x JOIN sub_receipts r ON r.seq = x.seq
  WHERE r.path >= 'proofs/' AND r.path < 'proofs0' AND ({CAUSE_CASE}) = 'real_failure'"""
# path list: the account threshold applied before the limit, most accounts first
PATHS_SQL = f"""SELECT path, group_concat(DISTINCT h) AS handles, count(*) AS rejects, min(at) AS first_at, max(at) AS last_at
FROM ({FAILS}) GROUP BY path HAVING count(DISTINCT h) >= ?2 ORDER BY count(DISTINCT h) DESC, count(*) DESC LIMIT {PATH_ROWS_MAX}"""
# problem list: every (path, account) of the window
FAIL_ROWS_SQL = f"""SELECT path, h, count(*) AS rejects FROM ({FAILS}) GROUP BY path, h ORDER BY path LIMIT {FAIL_ROWS_MAX}"""
# of these paths, those any receipt ever landed or was accepted for (all history): path first from json_each, each path's
# receipts by sub_receipts_path until the first success (EXISTS), never a scan of past successes
EVER_OK_SQL = """SELECT p.value AS path FROM json_each(?1) p WHERE EXISTS (SELECT 1 FROM sub_receipts r INDEXED BY sub_receipts_path
  CROSS JOIN sub_queue q ON q.seq = r.seq WHERE r.path = p.value AND q.state IN ('landed', 'accepted'))"""
# the index's record and the files of these paths it holds, in ONE statement (one snapshot: a reload between two reads
# cannot make a file look absent)
MAIN_SQL = """SELECT s.commit_sha AS commit_sha, s.observed_at AS observed_at, s.load_gen AS load_gen, s.pending AS pending,
  (SELECT json_group_array(f.path) FROM main_files f WHERE f.load_gen = s.load_gen AND f.path IN (SELECT value FROM json_each(?1))) AS paths
FROM main_sync s WHERE s.k = 1"""

STEP = re.compile(r"\.R\d+\.H\d+")


class ReadError(Exception):
    pass


def problem_of(path):
    """proofs/<id>.lean -> the problem id before its first .R<n>.H<n> step."""
    stem = re.sub(r"\.lean$", "", re.sub(r"^proofs/", "", path))
    m = STEP.search(stem)
    return stem[:m.start()] if m else stem


def _select_only(sql):
    s = sql.strip()
    if not s.upper().startswith("SELECT") or ";" in s:
        raise ValueError("one SELECT statement only")


def make_query(sqlite_path):
    if sqlite_path:
        db = sqlite3.connect(f"file:{sqlite_path}?mode=ro", uri=True)
        db.row_factory = sqlite3.Row

        def q(sql, params):
            _select_only(sql)
            try:
                return [dict(r) for r in db.execute(sql, params)]
            except sqlite3.Error as e:
                raise ReadError(f"sqlite: {type(e).__name__}") from None
        return q
    import status_snapshot as ss   # noqa: E402 (D1 HTTP API; read only here)

    def q(sql, params):
        _select_only(sql)
        try:
            rows = ss.d1_query(sql, params)
        except ss.ReadError as e:
            raise ReadError(str(e)) from None
        if not isinstance(rows, list) or not all(isinstance(r, dict) for r in rows):
            raise ReadError("D1 rows malformed")
        return rows
    return q


def parse_ts(s):
    try:
        return dt.datetime.strptime(str(s)[:19], "%Y-%m-%dT%H:%M:%S")
    except ValueError:
        return None


def _fresh(s, now):
    obs = parse_ts(s.get("observed_at"))
    return bool(s.get("commit_sha")) and not s.get("pending") and obs is not None and \
        -CLOCK_SKEW <= now - obs <= MAIN_INDEX_MAX_AGE


def on_main(q, paths, now):
    """{path: True/False} from the index's current generation, or None when the index is absent, half-written, stale, or
    changed between two of our reads (each read takes the record and the files together)."""
    paths = sorted(set(paths))
    out, seen = {p: False for p in paths}, None
    for i in range(0, max(len(paths), 1), BATCH):
        rows = q(MAIN_SQL, [json.dumps(paths[i:i + BATCH])])
        if len(rows) != 1 or not _fresh(rows[0], now):
            return None
        s = rows[0]
        key = (s.get("commit_sha"), s.get("load_gen"))
        if seen is not None and key != seen:
            return None
        seen = key
        try:
            got = json.loads(s.get("paths") or "[]")
        except ValueError:
            raise ReadError("main files malformed") from None
        for p in got:
            if p in out:
                out[p] = True
    return out


def ever_ok(q, paths):
    paths, ok = sorted(set(paths)), set()
    for i in range(0, len(paths), BATCH):
        ok.update(r["path"] for r in q(EVER_OK_SQL, [json.dumps(paths[i:i + BATCH])]))
    return ok


def report(q, now, days, cand_hours, min_handles, problem_handles):
    since = (now - dt.timedelta(days=days - 1)).strftime("%Y-%m-%d")   # (days whole UTC days, today included)
    cand_since = (now - dt.timedelta(hours=cand_hours)).strftime("%Y-%m-%dT%H:%M:%S")
    by_day, other = {}, {}
    for r in q(DAILY_SQL, [since]):
        day, cause, n = r.get("day"), r.get("cause"), int(r.get("n") or 0)
        if not day:
            continue
        d = by_day.setdefault(day, {"landed": 0, "accepted": 0, **{c: 0 for c in CAUSES}})
        if cause in d:
            d[cause] += n
        if cause == "other":
            other[r.get("prefix") or "(empty)"] = other.get(r.get("prefix") or "(empty)", 0) + n
    for d in by_day.values():
        d["rejected"] = sum(d[c] for c in CAUSES)
        decided = d["rejected"] + d["landed"] + d["accepted"]
        d["duplicate_share"] = round(d["duplicate"] / decided, 3) if decided else None
    snap = q(SNAPSHOT_SQL, [])
    snap = {k: int(v) for k, v in (snap[0] if snap else {}).items()}

    # path list: already at the account threshold (SQL)
    prow = q(PATHS_SQL, [cand_since, min_handles])
    paths = [{"path": r["path"], "handles": sorted(set(filter(None, str(r.get("handles") or "").split(",")))),
              "rejects": int(r["rejects"]), "first_at": r["first_at"], "last_at": r["last_at"]} for r in prow]
    # problem list: every (path, account) of the window, grouped by problem
    frow = q(FAIL_ROWS_SQL, [cand_since])
    per_path = {}
    for r in frow:
        f = per_path.setdefault(r["path"], {"handles": set(), "rejects": 0})
        f["handles"].add(r["h"])
        f["rejects"] += int(r["rejects"])
    by_problem = {}
    for p, f in per_path.items():
        by_problem.setdefault(problem_of(p), {})[p] = f

    def prob_ok(fs):
        accounts = set().union(*(f["handles"] for f in fs.values())) if fs else set()
        return len(fs) >= 3 and len(accounts) >= problem_handles, accounts
    pre = {k: fs for k, fs in by_problem.items() if prob_ok(fs)[0]}
    # never landed or accepted, and not on main: checked for every path either list could show, BEFORE any cap
    look = {f["path"] for f in paths} | {p for fs in pre.values() for p in fs}
    ok = ever_ok(q, look)
    main = on_main(q, look, now)

    def keep(p):
        return p not in ok and not (main is not None and main.get(p, False))
    om = "unknown" if main is None else False
    prob_c = []
    for prob, fs in pre.items():
        fs = {p: f for p, f in fs.items() if keep(p)}
        good, accounts = prob_ok(fs)
        if good:
            prob_c.append({"problem": prob, "failing_paths": len(fs), "accounts": len(accounts),
                           "rejects": sum(f["rejects"] for f in fs.values()), "on_main": om})
    prob_c.sort(key=lambda x: (-x["accounts"], -x["rejects"], x["problem"]))
    cands, per = [], {}
    for f in sorted(paths, key=lambda f: (-len(f["handles"]), -f["rejects"], f["path"])):
        if not keep(f["path"]):
            continue
        k = problem_of(f["path"])   # at most PATHS_PER_PROBLEM paths of one problem (after the filters above)
        if per.get(k, 0) >= PATHS_PER_PROBLEM:
            continue
        per[k] = per.get(k, 0) + 1
        cands.append({"path": f["path"], "accounts": len(f["handles"]), "rejects": f["rejects"],
                      "first_at": f["first_at"], "last_at": f["last_at"], "on_main": om})
    return {"generated_at": now.strftime("%Y-%m-%dT%H:%M:%SZ"), "since_day": since, "days": dict(sorted(by_day.items())),
            "snapshot": snap, "other_prefixes": [{"prefix": k, "n": v} for k, v in sorted(other.items(), key=lambda x: -x[1])[:10]],
            "candidate_window_hours": cand_hours, "min_handles": min_handles, "problem_handles": problem_handles,
            "main_index": "fresh" if main is not None else "stale_or_absent",
            "candidates": cands, "candidate_problems": prob_c[:50],
            "candidate_paths_truncated": len(prow) >= PATH_ROWS_MAX,
            "candidate_problems_truncated": len(frow) >= FAIL_ROWS_MAX}


def markdown(rep):
    out = ["## Site queue decisions by cause (UTC days)", "",
           "| day | landed | accepted | duplicate | bad statement | ordering | real failure | timeout | infra | other | duplicate share |",
           "|---|---|---|---|---|---|---|---|---|---|---|"]
    for day, d in rep["days"].items():
        share = "" if d["duplicate_share"] is None else f"{100 * d['duplicate_share']:.0f}%"
        out.append(f"| {day} | {d['landed']} | {d['accepted']} | {d['duplicate']} | {d['bad_statement']} | {d['ordering']} | "
                   f"{d['real_failure']} | {d['timeout']} | {d['infra']} | {d['other']} | {share} |")
    s = rep["snapshot"]
    out += ["", f"Now: {s.get('flag_holds_now', '?')} receipts held because their statement is flagged; "
            f"{s.get('quarantined_now', '?')} quarantined."]
    if rep["other_prefixes"]:
        out += ["", "Top 'other' reasons (to classify): " + "; ".join(f"`{o['prefix'].replace('`', "'")}` {o['n']}" for o in rep["other_prefixes"])]
    out += ["", f"## Repeated-failure candidates (review the statement; last {rep['candidate_window_hours']} h)", "",
            "Proofs failed (real failure: not timeouts, ordering or infra) by several accounts, never landed or accepted. "
            "A hard but valid problem shows here too: this is a list to look at, not evidence of a bad statement."
            + ("" if rep["main_index"] == "fresh" else " The main index was stale: 'on main' is unknown."), ""]
    if rep["candidate_problems"]:
        out += [f"Problems (>= 3 failing paths, >= {rep['problem_handles']} accounts):", "",
                "| problem | failing paths | accounts | rejects |", "|---|---|---|---|"]
        out += [f"| {p['problem']} | {p['failing_paths']} | {p['accounts']} | {p['rejects']} |" for p in rep["candidate_problems"][:30]]
        out.append("")
    if rep["candidates"]:
        out += [f"Paths (>= {rep['min_handles']} accounts):", "", "| path | accounts | rejects |", "|---|---|---|"]
        out += [f"| {c['path']} | {c['accounts']} | {c['rejects']} |" for c in rep["candidates"][:50]]
    if rep.get("candidate_paths_truncated") or rep.get("candidate_problems_truncated"):
        out += ["", f"Truncated: the path list read its first {PATH_ROWS_MAX} paths, the problem list its first {FAIL_ROWS_MAX} "
                "(path, account) rows; lists may be incomplete."]
    if not rep["candidates"] and not rep["candidate_problems"]:
        out.append("None.")
    return "\n".join(out) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--days", type=int, default=14)
    ap.add_argument("--candidate-hours", type=int, default=48)
    ap.add_argument("--min-handles", type=int, default=3)
    ap.add_argument("--problem-handles", type=int, default=5)
    ap.add_argument("--sqlite", help="read this sqlite file instead of D1 (tests)")
    ap.add_argument("--json", help="also write the report as JSON here")
    ap.add_argument("--now", help="(tests) ISO UTC time taken as now")
    a = ap.parse_args(argv)
    if not (1 <= a.days <= 30 and 1 <= a.candidate_hours <= 24 * 14 and 2 <= a.min_handles <= 50 and 2 <= a.problem_handles <= 100):
        ap.error("--days 1..30, --candidate-hours 1..336, --min-handles 2..50, --problem-handles 2..100")
    now = dt.datetime.strptime(a.now, "%Y-%m-%dT%H:%M:%SZ") if a.now else dt.datetime.now(dt.timezone.utc).replace(tzinfo=None)
    try:
        rep = report(make_query(a.sqlite), now, a.days, a.candidate_hours, a.min_handles, a.problem_handles)
    except ReadError as e:
        print(f"reject causes: read failed: {e}", file=sys.stderr)
        return 2
    md = markdown(rep)
    sys.stdout.write(md)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            f.write(md)
    if a.json:
        with open(a.json, "w") as f:
            json.dump(rep, f, indent=1, sort_keys=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
