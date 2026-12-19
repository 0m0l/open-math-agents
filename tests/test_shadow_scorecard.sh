#!/usr/bin/env bash
# tools/shadow_scorecard.sh against a synthetic local D1 copy (OMA_SCORECARD_SQLITE): a statement whose [needs:] table is
# missing is skipped without running (sub_path_reserve, sub_accept_alert here), a receipt first evaluated before the window
# and credited inside it is counted (@carried_in, @volume), @exactly_once_d1 lists a path with two expected credits, and
# the header says the scorecard does not measure exactly-once (tools/credit_check.py does).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf "$fx"' EXIT
fail() { echo "FAIL: $*" >&2; exit 1; }
since=2026-12-19T14:43:00.000Z
python3 -I - "$here" "$fx/d1.sqlite" <<'PY'
import os, sqlite3, sys
root, path = sys.argv[1], sys.argv[2]
con = sqlite3.connect(path)
for mig in ("0002_sub_accept.sql", "0010_main_sync_hist.sql", "0011_pr_ledger_c9.sql"):
    con.executescript(open(os.path.join(root, "migrations", "submissions", mig)).read())
con.executescript("""
CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, submission TEXT NOT NULL, state TEXT NOT NULL, claim TEXT, claim_until TEXT,
  attempts INTEGER NOT NULL DEFAULT 0, reason TEXT, landed_sha TEXT, landed_at TEXT, credit TEXT, credit_due TEXT, retry_at TEXT,
  updated_at TEXT NOT NULL);
CREATE TABLE sub_meta (k TEXT PRIMARY KEY, v TEXT);
CREATE TABLE main_sync (k INTEGER PRIMARY KEY, commit_sha TEXT, pending INTEGER, load_gen INTEGER);""")
rows = [  # seq, path, would_credit, accepted_at, updated_at, credit_at
    (1, "proofs/a.lean", 1, "2026-12-19T12:00:00.000Z", "2026-12-19T15:00:00.000Z", "2026-12-19T15:00:00.000Z"),
    (2, "proofs/a.lean", 1, "2026-12-19T15:10:00.000Z", "2026-12-19T15:10:00.000Z", "2026-12-19T15:10:00.000Z"),
    (3, "proofs/b.lean", 1, "2026-12-19T15:20:00.000Z", "2026-12-19T15:20:00.000Z", "2026-12-19T15:20:00.000Z"),
    (4, "proofs/c.lean", 0, "2026-12-19T11:00:00.000Z", "2026-12-19T11:00:00.000Z", None),
]
for seq, p, wc, at, up, cat in rows:
    con.execute("""INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger)
      VALUES (?, ?, ?, ?, ?, ?, ?)""", (seq, p, "%064x" % seq, at, up, wc, wc))
    if cat: con.execute("INSERT INTO sub_accept_double (seq, credit_at) VALUES (?, ?)", (seq, cat))
    con.execute("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, 's', 'landed', ?)", (seq, up))
con.commit()
PY
out=$(OMA_SCORECARD_SQLITE="$fx/d1.sqlite" bash "$here/tools/shadow_scorecard.sh" "$since" 2>"$fx/err")
[[ ! -s $fx/err ]] || fail "stderr: $(cat "$fx/err")"
[[ $(grep -c '^== @' <<< "$out") == $(grep -c '^-- @' "$here/tools/shadow_scorecard.sql") ]] || fail "not every statement ran"
sect() { awk -v n="== @$1" '$0 == n { on = 1; next } /^== @/ { on = 0 } on' <<< "$out"; }
[[ $(sect path_reserve) == "   skipped: no table sub_path_reserve (not created yet; not run)" ]] || fail "@path_reserve: $(sect path_reserve)"
[[ $(sect alerts) == *"skipped: no table sub_accept_alert"* ]] || fail "@alerts: $(sect alerts)"
[[ $(sect queue_accepted | sed -n 2p) == 0 ]] || fail "@queue_accepted: $(sect queue_accepted)"
! grep -q '   failed:' <<< "$out" || fail "a statement failed: $(grep -B1 '   failed:' <<< "$out")"
[[ $(sect carried_in | sed -n 2p | cut -f1,2) == $'1\t1' ]] || fail "@carried_in: $(sect carried_in)"
[[ $(sect volume | sed -n 2p | cut -f1) == 3 ]] || fail "@volume did not count the carried-in row: $(sect volume)"
[[ $(sect exactly_once_d1) == *$'proofs/a.lean\t2\t'* ]] || fail "@exactly_once_d1: $(sect exactly_once_d1)"
[[ $(sect exactly_once_d1 | wc -l) == 2 ]] || fail "@exactly_once_d1 listed more than proofs/a.lean: $(sect exactly_once_d1)"
grep -q 'NOT measured here: "credited exactly once"' "$here/tools/shadow_scorecard.sql" || fail "the exactly-once note is gone"
# (the runner refuses the other databases)
! OMA_SCORECARD_DB=oma-catalog bash "$here/tools/shadow_scorecard.sh" "$since" 2>/dev/null || fail "oma-catalog accepted"
echo "shadow scorecard: all checks passed"
