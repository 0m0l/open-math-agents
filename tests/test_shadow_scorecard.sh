#!/usr/bin/env bash
# tools/shadow_scorecard.sh against a synthetic local D1 copy (OMA_SCORECARD_SQLITE): a statement whose [needs:] table is
# missing is skipped without running (sub_path_reserve, sub_accept_alert here), a receipt first evaluated before the window
# and credited inside it is counted (@carried_in, @volume), @exactly_once_d1 lists a path with two expected credits, and
# the header says the scorecard does not measure exactly-once (tools/credit_check.py does).
# The a4ebb677 review (P1 5, P2): a row eligible at first and refused later is a false credit (its FIRST decision, 0020);
# a re-check mismatch and a double found inside the window count by their own time (recheck_at, double_at) though the
# row was accepted and last evaluated before it; @signatures is one row per key (not per key and sig_ok); @main_now
# shows its age; the runner exits 3 when a statement was skipped, 1 when one failed, 0 only when every one ran;
# @accepted_unpaid lists accepted receipts not paid ('ok') at any age.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf "$fx"' EXIT
fail() { echo "FAIL: $*" >&2; exit 1; }
since=2026-12-19T14:43:00.000Z
python3 -I - "$here" "$fx/d1.sqlite" <<'PY'
import os, sqlite3, sys
root, path = sys.argv[1], sys.argv[2]
con = sqlite3.connect(path)
for mig in ("0002_sub_accept.sql", "0010_main_sync_hist.sql", "0011_pr_ledger_c9.sql", "0020_sub_accept_first_decision.sql"):
    con.executescript(open(os.path.join(root, "migrations", "submissions", mig)).read())
# (since contract 12, 0012 and 0015 are no-ops, and 0020 since the r2 review of 7d8c50f: the epoch, from_at, c12_gen, hz
# receipt and first-decision columns, the view on the first decision and its index are the Worker's runtime schema,
# lib/acceptshadow.ts PR_LEDGER_EPOCH_ALTER, PR_LEDGER_FROM_ALTER, PR_LEDGER_C12_ALTER, ACCEPT_HZ_ALTERS,
# ACCEPT_FIRST_ALTERS, ACCEPT_VIEW_FIRST, ACCEPT_DOUBLE_INDEXES, applied here as its first use applies them)
con.executescript("""
ALTER TABLE pr_ledger_c9_head ADD COLUMN epoch INTEGER NOT NULL DEFAULT 0;
ALTER TABLE pr_ledger_c9_head ADD COLUMN from_at TEXT;
ALTER TABLE pr_ledger_c9_head ADD COLUMN c12_gen INTEGER;
ALTER TABLE sub_accept ADD COLUMN hz_key_id TEXT;
ALTER TABLE sub_accept ADD COLUMN hz_seq INTEGER;
ALTER TABLE sub_accept ADD COLUMN first_would_credit INTEGER;
ALTER TABLE sub_accept ADD COLUMN first_would_credit_sans_ledger INTEGER;
ALTER TABLE sub_accept ADD COLUMN first_decided_at TEXT;
DROP VIEW IF EXISTS sub_accept_vs_outcome;
CREATE VIEW sub_accept_vs_outcome AS
     SELECT a.seq, a.path, COALESCE(a.first_would_credit, a.would_credit) AS would_credit,
       COALESCE(a.first_would_credit_sans_ledger, a.would_credit_sans_ledger) AS would_credit_sans_ledger, a.refuse_reason, a.accepted_at,
       COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END) AS outcome,
       COALESCE(a.outcome_sha, CASE WHEN q.state = 'landed' THEN q.landed_sha END) AS outcome_sha,
       CASE COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END)
         WHEN 'landed' THEN COALESCE(a.first_would_credit, a.would_credit) = 1 WHEN 'rejected' THEN COALESCE(a.first_would_credit, a.would_credit) = 0 END AS agree,
       CASE COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END)
         WHEN 'landed' THEN COALESCE(a.first_would_credit_sans_ledger, a.would_credit_sans_ledger) = 1
         WHEN 'rejected' THEN COALESCE(a.first_would_credit_sans_ledger, a.would_credit_sans_ledger) = 0 END AS agree_sans_ledger,
       a.would_credit AS last_would_credit, COALESCE(a.first_decided_at, a.accepted_at) AS first_decided_at
     FROM sub_accept a LEFT JOIN sub_queue q ON q.seq = a.seq;
CREATE INDEX IF NOT EXISTS sub_accept_double_at ON sub_accept_double (double_at) WHERE double_at IS NOT NULL;""")
con.executescript("""
CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, submission TEXT NOT NULL, state TEXT NOT NULL, claim TEXT, claim_until TEXT,
  attempts INTEGER NOT NULL DEFAULT 0, reason TEXT, landed_sha TEXT, landed_at TEXT, credit TEXT, credit_due TEXT, retry_at TEXT,
  updated_at TEXT NOT NULL);
CREATE TABLE sub_meta (k TEXT PRIMARY KEY, v TEXT);
CREATE TABLE main_sync (k INTEGER PRIMARY KEY, commit_sha TEXT, synced_at TEXT, observed_at TEXT, pending INTEGER, load_gen INTEGER);
INSERT INTO main_sync (k, commit_sha, synced_at, observed_at) VALUES (1, 'abc', '2026-12-19T15:00:00.000Z', '2026-12-19T15:00:00.000Z');""")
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
# 5: eligible at its first evaluation (live: credited at once), refused at a later one, then rejected by the checker
con.execute("""INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger,
  first_would_credit, first_would_credit_sans_ledger, first_decided_at, key_id, sig_ok, outcome, outcome_reason)
  VALUES (5, 'proofs/e.lean', 'e', '2026-12-19T15:30:00.000Z', '2026-12-19T16:00:00.000Z', 0, 0, 1, 1,
  '2026-12-19T15:30:00.000Z', 'k1', 1, 'rejected', 'does not compile: x')""")
con.execute("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (5, 's', 'rejected', '2026-12-19T16:00:00.000Z')")
# 6: accepted and last evaluated before the window; its re-check mismatch is inside it
con.execute("""INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger,
  key_id, sig_ok, recheck, recheck_at) VALUES (6, 'proofs/f.lean', 'f', '2026-12-19T10:00:00.000Z', '2026-12-19T10:00:00.000Z',
  1, 1, 'k1', 0, 'mismatch', '2026-12-19T16:30:00.000Z')""")
# 7: accepted and credited before the window; the later landing with other bytes recorded the double inside it
con.execute("""INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger)
  VALUES (7, 'proofs/g.lean', 'g', '2026-12-19T09:00:00.000Z', '2026-12-19T09:00:00.000Z', 1, 1)""")
con.execute("""INSERT INTO sub_accept_double (seq, credit_at, double_at, double_why)
  VALUES (7, '2026-12-19T09:00:00.000Z', '2026-12-19T17:00:00.000Z', 'main_other_bytes_late')""")
# 8: a receipt whose signature did not verify (the same key as 5: @signatures shows 50 % for it, not 0 and 100)
con.execute("""INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger,
  key_id, sig_ok) VALUES (8, 'proofs/h.lean', 'h', '2026-12-19T15:40:00.000Z', '2026-12-19T15:40:00.000Z', 0, 0, 'k1', 0)""")
# accepted receipts: paid ('ok'), owed long ago, held, withheld, unset
for seq, credit in ((20, 'ok'), (21, 'owed'), (22, 'held'), (23, 'withheld'), (24, None)):
    con.execute("INSERT INTO sub_queue (seq, submission, state, credit, landed_at, updated_at) VALUES (?, 's', 'accepted', ?, ?, ?)",
                (seq, credit, '2026-12-01T00:00:00.000Z', '2026-12-01T00:00:00.000Z'))
con.commit()
PY
rc=0; out=$(OMA_SCORECARD_SQLITE="$fx/d1.sqlite" bash "$here/tools/shadow_scorecard.sh" "$since" 2>"$fx/err") || rc=$?
[[ ! -s $fx/err ]] || fail "stderr: $(cat "$fx/err")"
[[ $rc == 3 ]] || fail "statements skipped (no sub_path_reserve, sub_accept_alert): exit $rc, not 3"
[[ $(tail -1 <<< "$out") == "== scorecard: "*" skipped, 0 failed" ]] || fail "no summary line: $(tail -1 <<< "$out")"
[[ $(grep -c '^== @' <<< "$out") == $(grep -c '^-- @' "$here/tools/shadow_scorecard.sql") ]] || fail "not every statement ran"
sect() { awk -v n="== @$1" '$0 == n { on = 1; next } /^== @/ { on = 0 } on' <<< "$out"; }
[[ $(sect path_reserve) == "   skipped: no table sub_path_reserve (not created yet; not run)" ]] || fail "@path_reserve: $(sect path_reserve)"
[[ $(sect alerts) == *"skipped: no table sub_accept_alert"* ]] || fail "@alerts: $(sect alerts)"
[[ $(sect queue_accepted | sed -n 2p) == 5 ]] || fail "@queue_accepted (5 accepted receipts in the fixture): $(sect queue_accepted)"
! grep -q '   failed:' <<< "$out" || fail "a statement failed: $(grep -B1 '   failed:' <<< "$out")"
[[ $(sect carried_in | sed -n 2p | cut -f1,2) == $'1\t1' ]] || fail "@carried_in: $(sect carried_in)"
[[ $(sect volume | sed -n 2p | cut -f1) == 5 ]] || fail "@volume did not count the carried-in row: $(sect volume)"
col() { awk -F'\t' -v c="$2" 'NR == 1 { for (i = 1; i <= NF; i++) if ($i == c) k = i; next } { print $k }' <<< "$(sect "$1")"; }
[[ $(sect false_credits) == *$'checker\t1'* ]] || fail "@false_credits: eligible then refused not counted: $(sect false_credits)"
[[ $(col false_credit_rows seq) == 5 ]] || fail "@false_credit_rows: $(sect false_credit_rows)"
[[ $(col volume agree) == 3 ]] || fail "@volume: eligible then refused read as agreement: $(sect volume)"
[[ $(col recheck_mismatches seq) == 6 ]] || fail "@recheck_mismatches: the mismatch inside the window missed: $(sect recheck_mismatches)"
[[ $(sect recheck) == *$'mismatch\t1'* ]] || fail "@recheck: $(sect recheck)"
[[ $(col double_credit_rows seq) == 7 ]] || fail "@double_credit_rows: the double inside the window missed: $(sect double_credit_rows)"
[[ $(sect double_credit) == *$'main_other_bytes_late\t1'* ]] || fail "@double_credit: $(sect double_credit)"
[[ $(col signatures key_id | grep -c '^k1$') == 1 && $(sect signatures) == *$'k1\t2\t1\t1\t'*$'\t50.0'* ]] || fail "@signatures: not one row per key with its share: $(sect signatures)"
[[ $(col main_now observed_age_min) =~ ^[0-9]+$ ]] || fail "@main_now: no age: $(sect main_now)"
[[ $(col accepted_unpaid credit | sort | tr '\n' ' ') == "(unset) held owed withheld " ]] || fail "@accepted_unpaid: $(sect accepted_unpaid)"
[[ $(sect exactly_once_d1) == *$'proofs/a.lean\t2\t'* ]] || fail "@exactly_once_d1: $(sect exactly_once_d1)"
[[ $(sect exactly_once_d1 | wc -l) == 2 ]] || fail "@exactly_once_d1 listed more than proofs/a.lean: $(sect exactly_once_d1)"
grep -q 'NOT measured here: "credited exactly once"' "$here/tools/shadow_scorecard.sql" || fail "the exactly-once note is gone"
# (every table there: every statement ran, exit 0; none selected, or one fails: exit 1)
python3 -I -c '
import os, sqlite3, sys
con = sqlite3.connect(sys.argv[2])
for mig in ("0005_sub_accept_fill.sql", "0012_pr_ledger_epoch.sql", "0013_sub_accept_alert.sql", "0014_sub_path_reserve.sql", "0015_sub_accept_hz_receipt.sql"):
    con.executescript(open(os.path.join(sys.argv[1], "migrations", "submissions", mig)).read())
con.commit()' "$here" "$fx/d1.sqlite"
rc=0; out=$(OMA_SCORECARD_SQLITE="$fx/d1.sqlite" bash "$here/tools/shadow_scorecard.sh" "$since") || rc=$?
[[ $rc == 0 ]] || fail "every table there: exit $rc: $(grep -B1 'skipped\|failed' <<< "$out")"
rc=0; OMA_SCORECARD_SQLITE="$fx/d1.sqlite" bash "$here/tools/shadow_scorecard.sh" "$since" no_such_statement > /dev/null 2>&1 || rc=$?
[[ $rc == 2 ]] || fail "an unknown statement: exit $rc, not 2"
# (the live-reserve review P2: a known statement next to an unknown one exited 0)
rc=0; out=$(OMA_SCORECARD_SQLITE="$fx/d1.sqlite" bash "$here/tools/shadow_scorecard.sh" "$since" volume no_such_statement 2>&1) || rc=$?
[[ $rc == 2 && $out == *"no such statement: @no_such_statement"* ]] || fail "known and unknown statements: exit $rc, not 2: $out"
# (the fill lag by queue state: rows still open in the queue apart from decided ones not filled yet)
rc=0; out=$(OMA_SCORECARD_SQLITE="$fx/d1.sqlite" bash "$here/tools/shadow_scorecard.sh" "$since" fill_lag) || rc=$?
[[ $rc == 0 && $(sect fill_lag | head -1) == queue_state$'\t'open_rows* ]] || fail "@fill_lag by queue state: exit $rc: $(sect fill_lag)"
cp "$here/tools/shadow_scorecard.sh" "$fx/"
sed 's/^SELECT COUNT(\*) AS accepted FROM sub_queue WHERE/SELECT COUNT(*) AS accepted FROM sub_queue WHERE nope(1) AND/' \
  "$here/tools/shadow_scorecard.sql" > "$fx/shadow_scorecard.sql"
rc=0; out=$(OMA_SCORECARD_SQLITE="$fx/d1.sqlite" bash "$fx/shadow_scorecard.sh" "$since") || rc=$?
[[ $rc == 1 && $(sect queue_accepted) == *"failed:"* ]] || fail "a failed statement: exit $rc, not 1: $(sect queue_accepted)"
# (the runner refuses the other databases)
! OMA_SCORECARD_DB=oma-catalog bash "$here/tools/shadow_scorecard.sh" "$since" 2>/dev/null || fail "oma-catalog accepted"
echo "shadow scorecard: all checks passed"
