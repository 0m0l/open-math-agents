-- Shadow scorecard: Julian's exit criteria for credit at hz1 acceptance (docs/accept-live-runbook.md, "Shadow
-- scorecard"), computed from D1 oma-submissions. READ ONLY: every statement below is a SELECT; nothing is written.
--
-- Window: every row first evaluated (accepted_at) OR re-evaluated (updated_at, which every later evaluation sets, the one
-- that first made it would-credit included) at or after __SINCE__ (an ISO time, e.g. 2026-12-19T14:43:00.000Z: the
-- moment the PR ledger was seeded and fresh). A receipt first evaluated before the window and credited (or would-credit)
-- inside it is in the window; @carried_in counts them. __AFTER__ (default: __SINCE__): the receipt statements' own start, the deploy of the
-- receipt seq fix (hz1's own seq bound by the claim's client_batch_id) and of receipt_reused, so that rows refused
-- receipt_mismatch by the code before it do not count. Replace both before running (tools/shadow_scorecard.sh does):
--   sed 's/__SINCE__/2026-12-19T14:43:00.000Z/g; s/__AFTER__/2026-12-19T18:00:00.000Z/g' tools/shadow_scorecard.sql
-- hz_key_id / hz_seq (migration 0015, or the accept's own ALTERs on first use by the new code): a statement reading
-- them fails alone ("no such column") until then; tools/shadow_scorecard.sh skips it and says so.
-- Each statement starts with a line "-- @<name> [needs: <tables>]". sub_accept (and its view) exist only once a lane
-- made its first shadow call, sub_path_reserve only once migration 0014 ran (or the path_reserve action was called):
-- tools/shadow_scorecard.sh reads sqlite_master once first and skips (without running it) every statement whose [needs:]
-- table is missing, and says so; a statement that still fails on a missing table is reported skipped, not run again.
-- Cost: the window statements read all of sub_accept (updated_at has no index; 218 rows on 19 Dec 2026), the others
-- through an index (sub_queue_state, the primary keys); @queue_states is one pass over the sub_queue_state index. The column names are lib/acceptshadow.ts's (ACCEPT_SCHEMA).
--
-- Exit criteria (Julian, 19 Dec 2026 00:26Z and 05:37Z), and the statement that measures each:
--   1. 1 h after the first seed: 1 clean shadow hour after the ledger's first full scan and seed (Julian, 20 Dec 2026
--      07:54Z; not the earlier 5 h / 24 h / 1,000 rows), with the breakdown
--      by refuse_reason                                                          @volume, @by_refuse_reason, @by_reason
--   2. 0 would-credit rows later rejected for a checker reason; every other one
--      explained (non-checker: on main, not shorter, timeout). "would credit" is the
--      row's FIRST POSITIVE decision (first_would_credit, migration 0020): in live
--      the first evaluation that would credit credits; a later
--      refusal of the same row does not undo it                              @false_credits, @false_credit_rows
--   3. sig_ok = 100 % (on rows accepted at or after __AFTER__: the seq fix's deploy, b42d56d6f; rows before it read
--      receipt_mismatch, hz1 signing its own seq)                                 @signatures, @receipt_binding
--   4. RECHECK_ONE_IN=100 for the whole window, 0 checker mismatches (by recheck_at:
--      a re-check inside the window of a row accepted before it counts)         @recheck, @recheck_mismatches
--   5. no pr_ledger_unknown while the ledger is seeded and fresh                  @ledger_unknown, @ledger_now
--   6. would-have-double-credited (sub_accept_double) 0, or each explained (by
--      double_at / credit_at, the event's own time)                              @double_credit
--   7. D1 row counts and outcome-fill time flat                                   @fill_lag, @row_counts
--   plus: no RED ALERT (@alerts), no kill row (@kill), and in shadow NO sub_queue row 'accepted' (@queue_accepted).
--   Rollback (live): @accepted_unpaid MUST be 0 before OMA_ACCEPT_CREDIT goes back to "0".
-- tools/shadow_scorecard.sh exits 1 if a statement failed and 3 if one was skipped (missing table or column): a
-- scorecard with a hole in it is not a pass.
--
-- NOT measured here: "credited exactly once". agree / @volume compare each row's decision with its outcome, one row at a
-- time: a receipt credited twice, a PR and a receipt both credited for one path, a landed receipt with no award, two
-- credited receipts of one path all read as agreement. sub_queue.credit = 'ok' cannot show a double award either. The
-- exactly-once check reads the real award rows in the credit store: tools/credit_check.py (docs/accept-live-runbook.md,
-- "Credited exactly once"); every row it prints must be bad = 0 before OMA_ACCEPT_CREDIT "1". @exactly_once_d1 below
-- is only its D1 half (more than one expected credit for a path), a quick early warning, not the check.

-- @tables (what exists now; a missing sub_accept means no lane made a shadow call yet)
SELECT name, type FROM sqlite_master
WHERE name IN ('sub_accept', 'sub_accept_vs_outcome', 'sub_accept_fill', 'sub_accept_double', 'sub_accept_alert',
               'pr_ledger_c9_head', 'pr_ledger_c9_rows', 'sub_path_reserve', 'main_sync_hist', 'sub_lane_skip2')
ORDER BY name;

-- @kill (must be empty; accept_credit_on appears once a call ran with OMA_ACCEPT_CREDIT "1": never in shadow)
SELECT k, substr(v, 1, 300) AS v FROM sub_meta WHERE k IN ('accept_kill', 'accept_credit_on');

-- @queue_accepted (shadow: MUST be 0. Live: the receipts credited at acceptance)
SELECT COUNT(*) AS accepted FROM sub_queue WHERE state = 'accepted';

-- @queue_states (one pass over the index sub_queue_state; shadow: no 'accepted' row)
SELECT state, COUNT(*) AS n FROM sub_queue GROUP BY state ORDER BY n DESC;

-- @ledger_now [needs: pr_ledger_c9_head] (the PR ledger as the accept reads it now: usable only when seeded = 1,
-- gen = done_gen, through_at within 60 min; no row: never seeded, every accept reads pr_ledger_unknown)
SELECT seeded, gen, done_gen, gen = done_gen AS no_gen_in_flight, through_at,
       CAST((julianday('now') - julianday(through_at)) * 1440 AS INTEGER) AS through_age_min, epoch, invalid_reason,
       invalid_at, updated_at, (SELECT COUNT(*) FROM pr_ledger_c9_rows) AS ledger_rows
FROM pr_ledger_c9_head WHERE k = 1;

-- @main_now (the site's index of main: the accept needs it usable, confirmed within 30 min: observed_age_min <= 30)
SELECT commit_sha, pending, load_gen, synced_at, observed_at,
       CAST((julianday('now') - julianday(observed_at)) * 1440 AS INTEGER) AS observed_age_min,
       CAST((julianday('now') - julianday(synced_at)) * 1440 AS INTEGER) AS synced_age_min
FROM main_sync WHERE k = 1;

-- @volume [needs: sub_accept] (criterion 1: decided = outcome landed or rejected; hours = the window's span so far)
SELECT COUNT(*) AS rows_, SUM(o.outcome IN ('landed', 'rejected')) AS decided, SUM(o.outcome = 'landed') AS landed,
       SUM(o.outcome = 'rejected') AS rejected, SUM(o.outcome IS NULL) AS undecided,
       SUM(o.outcome = 'credited') AS credited_at_accept, SUM(o.would_credit) AS would_credit,
       SUM(o.would_credit_sans_ledger) AS would_credit_sans_ledger,
       SUM(o.agree) AS agree, SUM(o.agree_sans_ledger) AS agree_sans_ledger,
       MIN(o.accepted_at) AS first_at, MAX(o.accepted_at) AS last_at,
       ROUND((julianday('now') - julianday('__SINCE__')) * 24, 1) AS window_hours
FROM sub_accept_vs_outcome o JOIN sub_accept a ON a.seq = o.seq
WHERE (a.accepted_at >= '__SINCE__' OR a.updated_at >= '__SINCE__');

-- @by_refuse_reason [needs: sub_accept] (criterion 1: the breakdown, the whole comma-joined reason as stored)
SELECT COALESCE(a.refuse_reason, '(none: would credit)') AS refuse_reason, COUNT(*) AS n,
       SUM(o.outcome = 'landed') AS landed, SUM(o.outcome = 'rejected') AS rejected, SUM(o.outcome IS NULL) AS undecided
FROM sub_accept a JOIN sub_accept_vs_outcome o ON o.seq = a.seq
WHERE (a.accepted_at >= '__SINCE__' OR a.updated_at >= '__SINCE__') GROUP BY 1 ORDER BY n DESC LIMIT 60;

-- @by_reason [needs: sub_accept] (each single reason counted once per row it appears in; admit:<code> kept apart)
SELECT r.value AS reason, COUNT(*) AS n, SUM(o.outcome = 'landed') AS landed, SUM(o.outcome = 'rejected') AS rejected
FROM sub_accept a JOIN sub_accept_vs_outcome o ON o.seq = a.seq,
     json_each('["' || replace(a.refuse_reason, ',', '","') || '"]') r
WHERE (a.accepted_at >= '__SINCE__' OR a.updated_at >= '__SINCE__') AND a.refuse_reason IS NOT NULL AND a.refuse_reason != ''
GROUP BY 1 ORDER BY n DESC LIMIT 60;

-- @false_credits [needs: sub_accept with first_would_credit] (criterion 2: would credit, then rejected by stock CI or the merger. 'checker' MUST
-- be 0; excluded_* are Julian's non-checker exclusions; admission / ordering / other: each explained in writing.
-- The reason is the real outcome's (sub_accept.outcome_reason once filled, else sub_queue.reason))
SELECT CASE
         WHEN r LIKE 'does not compile%' OR r LIKE 'lint:%' OR r LIKE '%checker%' OR r LIKE '%sorry%' OR r LIKE '%axiom%'
           THEN 'checker'
         WHEN r LIKE 'already on main%' THEN 'excluded_on_main'
         WHEN r LIKE 'already proved:%' THEN 'excluded_not_shorter'
         WHEN r LIKE 'kept since %not landed within%' OR r LIKE '%timed out%' OR r LIKE '%timeout%'
           THEN 'excluded_timeout'
         WHEN r LIKE 'replacement proof %' THEN 'admission (header rule)'
         WHEN r LIKE 'filed early%' OR r LIKE 'its prerequisite %' THEN 'ordering (prerequisite)'
         ELSE 'other' END AS class,
       COUNT(*) AS n
FROM (SELECT COALESCE(a.outcome_reason, q.reason, '') AS r
      FROM sub_accept a LEFT JOIN sub_queue q ON q.seq = a.seq
      WHERE (a.accepted_at >= '__SINCE__' OR a.updated_at >= '__SINCE__') AND COALESCE(a.first_would_credit, a.would_credit) = 1
        AND COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END) = 'rejected')
GROUP BY 1 ORDER BY 1;

-- @false_credit_rows [needs: sub_accept with first_would_credit] (the rows behind @false_credits, for the written explanations)
SELECT a.seq, a.path, a.accepted_at, a.key_id, a.recheck, a.first_would_credit, a.would_credit AS last_would_credit,
       substr(COALESCE(a.outcome_reason, q.reason), 1, 200) AS reason
FROM sub_accept a LEFT JOIN sub_queue q ON q.seq = a.seq
WHERE (a.accepted_at >= '__SINCE__' OR a.updated_at >= '__SINCE__') AND COALESCE(a.first_would_credit, a.would_credit) = 1
  AND COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END) = 'rejected'
ORDER BY a.seq LIMIT 100;

-- @missed_credits [needs: sub_accept with first_would_credit] (safe disagreements: refused at first, then landed the
-- normal way; each reason expected)
SELECT a.refuse_reason, COUNT(*) AS n FROM sub_accept a JOIN sub_accept_vs_outcome o ON o.seq = a.seq
WHERE (a.accepted_at >= '__SINCE__' OR a.updated_at >= '__SINCE__') AND COALESCE(a.first_would_credit, a.would_credit) = 0
  AND o.outcome = 'landed' GROUP BY 1 ORDER BY n DESC LIMIT 40;

-- @signatures [needs: sub_accept] (criterion 3: every row with a receipt has sig_ok = 1. key_id NULL with 'unsigned':
-- no receipt sent (counted apart); any other key_id, or sig_ok = 0 with a key: explain. would_credit needs sig_ok)
-- (one row per key, NOT per (key, sig_ok): grouped by sig_ok too, sig_ok_pct was 0 or 100 by construction)
SELECT COALESCE(key_id, '(none)') AS key_id, COUNT(*) AS n, SUM(sig_ok) AS sig_ok, SUM(sig_ok = 0) AS sig_bad,
       SUM(would_credit) AS would_credit, ROUND(100.0 * SUM(sig_ok) / COUNT(*), 2) AS sig_ok_pct
FROM sub_accept WHERE (accepted_at >= '__SINCE__' OR updated_at >= '__SINCE__') GROUP BY 1 ORDER BY n DESC;

-- @receipt_binding [needs: sub_accept with hz_seq] (criterion 3 after the seq fix, per hour from __AFTER__: rows with a
-- receipt, sig_ok (MUST be 100 % of them), receipt_mismatch (MUST be 0: a binding the fix does not take), receipt_reused
-- (one hz1 receipt offered for a second site row: each explained; the row is refused, nothing credited), rows bound to
-- an hz1 receipt id, and how many of those by hz1's own seq (not the site's))
SELECT substr(accepted_at, 1, 13) AS hour, COUNT(*) AS rows_, SUM(key_id IS NOT NULL) AS with_receipt, SUM(sig_ok) AS sig_ok,
       ROUND(100.0 * SUM(sig_ok) / NULLIF(SUM(key_id IS NOT NULL), 0), 2) AS sig_ok_pct,
       SUM(instr(',' || COALESCE(refuse_reason, '') || ',', ',receipt_mismatch,') > 0) AS receipt_mismatch,
       SUM(instr(',' || COALESCE(refuse_reason, '') || ',', ',receipt_reused,') > 0) AS receipt_reused,
       SUM(hz_seq IS NOT NULL) AS hz_bound, SUM(hz_seq IS NOT NULL AND hz_seq != seq) AS hz_own_seq,
       SUM(would_credit) AS would_credit
FROM sub_accept WHERE accepted_at >= '__AFTER__' GROUP BY 1 ORDER BY 1;

-- @signatures_after [needs: sub_accept] (@signatures from __AFTER__ only: sig_ok 0 with a key is a refusal of the
-- receipt itself; its reasons below)
SELECT COALESCE(key_id, '(none)') AS key_id, sig_ok, COUNT(*) AS n, SUM(would_credit) AS would_credit,
       SUM(instr(',' || COALESCE(refuse_reason, '') || ',', ',receipt_mismatch,') > 0) AS receipt_mismatch,
       SUM(instr(',' || COALESCE(refuse_reason, '') || ',', ',receipt_reused,') > 0) AS receipt_reused,
       SUM(instr(',' || COALESCE(refuse_reason, '') || ',', ',expired,') > 0) AS expired,
       SUM(instr(',' || COALESCE(refuse_reason, '') || ',', ',bad_sig,') > 0) AS bad_sig
FROM sub_accept WHERE accepted_at >= '__AFTER__' GROUP BY 1, 2 ORDER BY n DESC;

-- @receipt_mismatch_rows [needs: sub_accept] (from __AFTER__: what the record says against the row; after the fix a
-- row here is a record made for another claim, or another path / sha256 / blob)
SELECT seq, claim, path, key_id, json_extract(record, '$.seq') AS record_seq,
       json_extract(record, '$.client_batch_id') AS client_batch_id, json_extract(record, '$.path') = path AS same_path,
       json_extract(record, '$.sha256') = sha256 AS same_sha256, accepted_at
FROM sub_accept WHERE accepted_at >= '__AFTER__' AND instr(',' || COALESCE(refuse_reason, '') || ',', ',receipt_mismatch,') > 0
ORDER BY seq LIMIT 50;

-- @receipt_reused_rows [needs: sub_accept with hz_seq] (from __AFTER__: the refused row, the hz1 receipt id it carried
-- and the site row holding it (the unique index sub_accept_hz_receipt))
SELECT a.seq, a.claim, a.path, a.key_id, json_extract(a.record, '$.seq') AS hz_seq, a.accepted_at,
       (SELECT o.seq FROM sub_accept o WHERE o.hz_key_id = a.key_id AND o.hz_seq = json_extract(a.record, '$.seq')) AS held_by_seq
FROM sub_accept a WHERE a.accepted_at >= '__AFTER__' AND instr(',' || COALESCE(a.refuse_reason, '') || ',', ',receipt_reused,') > 0
ORDER BY a.seq LIMIT 50;

-- @recheck [needs: sub_accept] (criterion 4: the runner's re-checks; 'mismatch' MUST be 0. With RECHECK_ONE_IN=100
-- expect about 1 % of the rows the lanes accepted)
SELECT COALESCE(recheck, '(not sampled)') AS recheck, COUNT(*) AS n, SUM(would_credit) AS would_credit
FROM sub_accept WHERE (accepted_at >= '__SINCE__' OR updated_at >= '__SINCE__' OR recheck_at >= '__SINCE__')
GROUP BY 1 ORDER BY n DESC;

-- @recheck_mismatches [needs: sub_accept] (each one also set the kill row: @kill. By the re-check's own time,
-- recheck_at: a mismatch found inside the window on a row accepted (and last evaluated) before it counts)
SELECT seq, path, accepted_at, recheck_at, would_credit, refuse_reason FROM sub_accept
WHERE recheck = 'mismatch' AND (recheck_at >= '__SINCE__' OR accepted_at >= '__SINCE__') ORDER BY seq LIMIT 50;

-- @ledger_unknown [needs: sub_accept] (criterion 5: rows refused pr_ledger_unknown, per hour. Must be 0 in every hour
-- in which @ledger_now / the sender's log show the ledger seeded and fresh; earlier_pr is the ledger working)
SELECT substr(accepted_at, 1, 13) AS hour, COUNT(*) AS rows_,
       SUM(instr(',' || COALESCE(refuse_reason, '') || ',', ',pr_ledger_unknown,') > 0) AS pr_ledger_unknown,
       SUM(instr(',' || COALESCE(refuse_reason, '') || ',', ',earlier_pr,') > 0) AS earlier_pr,
       SUM(would_credit) AS would_credit
FROM sub_accept WHERE (accepted_at >= '__SINCE__' OR updated_at >= '__SINCE__') GROUP BY 1 ORDER BY 1;

-- @double_credit [needs: sub_accept_double, sub_accept] (criterion 6: double_at set = a would-have-double-credited
-- case; each one blocks go-live until explained)
-- (by the event's own time: double_at (when the double was recorded) or credit_at, not the row's accepted_at /
-- updated_at: a double found inside the window on a row evaluated before it counts)
SELECT COALESCE(d.double_why, '(not doubled)') AS double_why, COUNT(*) AS n, MIN(d.double_at) AS first_at
FROM sub_accept_double d JOIN sub_accept a ON a.seq = d.seq
WHERE (d.double_at >= '__SINCE__' OR d.credit_at >= '__SINCE__') GROUP BY 1 ORDER BY n DESC;

-- @double_credit_rows [needs: sub_accept_double, sub_accept]
SELECT d.seq, a.path, d.credit_at, d.double_at, d.double_why FROM sub_accept_double d JOIN sub_accept a ON a.seq = d.seq
WHERE d.double_at IS NOT NULL AND (d.double_at >= '__SINCE__' OR d.credit_at >= '__SINCE__') ORDER BY d.seq LIMIT 50;

-- @alerts [needs: sub_accept_alert] (RED ALERTs: forced = 1 is a drill (accept_red_alert_drill, one expected);
-- any forced = 0 row is real and is explained by a person; nothing is revoked)
SELECT kind, forced, COUNT(*) AS n, MIN(at) AS first_at, MAX(at) AS last_at FROM sub_accept_alert
WHERE at >= '__SINCE__' GROUP BY 1, 2 ORDER BY 1, 2;

-- @alert_rows [needs: sub_accept_alert]
SELECT seq, kind, path, at, substr(detail, 1, 120) AS detail, forced FROM sub_accept_alert
WHERE at >= '__SINCE__' ORDER BY at LIMIT 50;

-- @fill_lag [needs: sub_accept, sub_queue] (criterion 7: rows whose real outcome is not recorded yet, through the partial
-- index sub_accept_open, by their queue state (the live-reserve review P2: one lump hid a stuck fill behind rows that
-- are only still open in the queue): 'landed' / 'rejected' rows here are the fill's lag, and open_minutes_oldest there
-- should stay flat, not grow with the window; 'queued' / 'claimed' rows are only not decided yet)
SELECT COALESCE(q.state, '(no queue row)') AS queue_state, COUNT(*) AS open_rows, MIN(a.accepted_at) AS oldest_open,
       CAST((julianday('now') - julianday(MIN(a.accepted_at))) * 1440 AS INTEGER) AS open_minutes_oldest,
       (SELECT after FROM sub_accept_fill WHERE k = 1) AS fill_cursor
FROM sub_accept a INDEXED BY sub_accept_open LEFT JOIN sub_queue q ON q.seq = a.seq WHERE a.outcome IS NULL
GROUP BY 1 ORDER BY 1;

-- @row_counts [needs: sub_accept, sub_accept_double, sub_accept_alert, main_sync_hist, pr_ledger_c9_rows] (criterion 7: compare with the pre-flight
-- baseline; the queue's own size is @queue_states)
SELECT (SELECT COUNT(*) FROM sub_accept) AS sub_accept, (SELECT COUNT(*) FROM sub_accept_double) AS sub_accept_double,
       (SELECT COUNT(*) FROM sub_accept_alert) AS sub_accept_alert, (SELECT COUNT(*) FROM main_sync_hist) AS main_sync_hist,
       (SELECT COUNT(*) FROM pr_ledger_c9_rows) AS pr_ledger_c9_rows;

-- @carried_in [needs: sub_accept] (rows first evaluated before __SINCE__ that are in the window because a later
-- evaluation is inside it; would_credit ones are expected credits for tools/credit_check.py too)
SELECT COUNT(*) AS rows_, SUM(would_credit) AS would_credit, MIN(accepted_at) AS first_accepted, MAX(updated_at) AS last_updated
FROM sub_accept WHERE accepted_at < '__SINCE__' AND updated_at >= '__SINCE__';

-- @exactly_once_d1 [needs: sub_accept, sub_accept_double] (the D1 half of the exactly-once check: the paths with more than
-- one expected credit in the window, expected = Julian's rule: sub_accept_double.credit_at, else accepted_at when
-- would_credit = 1, at or after __SINCE__. MUST be empty. An empty result proves nothing about the award rows:
-- tools/credit_check.py)
SELECT a.path, COUNT(*) AS expected, group_concat(a.seq) AS seqs
FROM sub_accept a LEFT JOIN sub_accept_double d ON d.seq = a.seq
WHERE COALESCE(d.credit_at, CASE WHEN a.would_credit = 1 THEN a.accepted_at END) >= '__SINCE__'
GROUP BY a.path HAVING COUNT(*) > 1 ORDER BY a.path LIMIT 50;

-- @per_hour [needs: sub_accept] (throughput: what live would credit per hour)
SELECT substr(accepted_at, 1, 13) AS hour, COUNT(*) AS rows_, SUM(would_credit) AS would_credit,
       SUM(would_credit_sans_ledger) AS would_credit_sans_ledger
FROM sub_accept WHERE (accepted_at >= '__SINCE__' OR updated_at >= '__SINCE__') GROUP BY 1 ORDER BY 1;

-- @accepted_credit (live: the receipts credited at acceptance by credit state; 'owed' should turn 'ok' (paid) as a landing's
-- credit does; through the index sub_queue_state_credit. Shadow: no rows)
SELECT credit, COUNT(*) AS n, MIN(landed_at) AS oldest_accepted_at FROM sub_queue WHERE state = 'accepted' GROUP BY credit;

-- @accepted_unpaid (rollback gate, docs/accept-live-runbook.md "Rollback": receipts credited at acceptance whose award is
-- not paid yet: credit anything but 'ok' (owed / held / withheld at ANY age, or unset). MUST be 0 before
-- OMA_ACCEPT_CREDIT goes back to "0": with it off the credit sweep reads state 'landed' only (SubmitStore.owed), so an
-- unpaid 'accepted' row would never be paid)
SELECT COALESCE(credit, '(unset)') AS credit, COUNT(*) AS n, MIN(landed_at) AS oldest_accepted_at
FROM sub_queue WHERE state = 'accepted' AND (credit IS NULL OR credit != 'ok') GROUP BY 1;

-- @path_reserve [needs: sub_path_reserve] (migration 0014: kind 'accept' rows exist only in live; 'publish' leases
-- appear once .github/path-reserve is on)
SELECT kind, COUNT(*) AS n, SUM(expires_at > strftime('%Y-%m-%dT%H:%M:%fZ', 'now')) AS live_leases, MAX(at) AS last_at
FROM sub_path_reserve GROUP BY 1;

-- @mirror [needs: sub_accept] (live only: credited rows and their mirror; pending should drain within about an hour.
-- One pass over sub_accept: run it in live, not on every shadow check)
SELECT mirror_state, COUNT(*) AS n, MIN(accepted_at) AS oldest_accepted, MAX(mirror_at) AS last_mirrored
FROM sub_accept WHERE mirror_state IS NOT NULL GROUP BY 1;
