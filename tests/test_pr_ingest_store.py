"""039 PR intake ledger regressions; requires OMA_TEST_HANDOFF_DB=1 and an applied 039.

Every case runs in one transaction and rolls it back. With 035 applied as well, the
ledger is also checked to leave the publisher's tables and answers unchanged.
"""
import json
import os
import shutil
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from writer_admission import database_environment, literal

PSQL = ['psql', '-XAtq', '-v', 'ON_ERROR_STOP=1']
FILED = '2000-01-01T00:00:00Z'


def oid(number):
    return f'{number:040x}'


def wire(value):
    return literal(json.dumps(value)) + '::jsonb'


def file(path='proofs/a.lean', blob=10, mode='new', **extra):
    return dict(path=path, blob=oid(blob), mode=mode, **extra)


def pr(number=7, head=10, files=None, created=FILED, **extra):
    return dict(pr=number, head=oid(head), created_at=created, draft=False,
                files=[file()] if files is None else files, **extra)


FIXTURE = f"""
BEGIN;
SET LOCAL lock_timeout = '2s';
SET LOCAL statement_timeout = '20s';
SET LOCAL search_path = merger_handoff, pg_catalog;
TRUNCATE merger_handoff.pr_ingest_pr CASCADE;
UPDATE pr_ingest_state SET generation = 0, sweep = 0, complete_sweep = 0, cursor = NULL, scan_started = NULL,
    last_created = NULL, through_at = NULL, progress_at = NULL, failures = 0;
DO $r$ BEGIN   -- 040 (r9): no publishable watermark unless a case makes one
    IF EXISTS (SELECT FROM pg_attribute WHERE attrelid = to_regclass('merger_handoff.pr_ingest_ledger')
               AND attname = 'caught_up_sweep') THEN
        EXECUTE 'UPDATE merger_handoff.pr_ingest_ledger SET from_sweep = 1, caught_up_sweep = 0';
    END IF;
    IF EXISTS (SELECT FROM pg_attribute WHERE attrelid = to_regclass('merger_handoff.pr_ingest_ledger')
               AND attname = 'sweep_of') THEN   -- 040 r10
        EXECUTE 'UPDATE merger_handoff.pr_ingest_ledger SET sweep_of = NULL, sweep_listed_at = NULL';
    END IF;
    IF EXISTS (SELECT FROM pg_attribute WHERE attrelid = to_regclass('merger_handoff.pr_ingest_ledger')
               AND attname = 'caught_up_through') THEN   -- 040 r11
        EXECUTE 'UPDATE merger_handoff.pr_ingest_ledger SET caught_up_through = NULL';
    END IF;
    IF EXISTS (SELECT FROM pg_attribute WHERE attrelid = to_regclass('merger_handoff.pr_ingest_ledger')
               AND attname = 'coverage_from') THEN   -- 040 r12
        EXECUTE 'UPDATE merger_handoff.pr_ingest_ledger SET coverage_from = NULL';
    END IF;
END $r$;

CREATE FUNCTION pg_temp.require(ok boolean, message text) RETURNS void
LANGUAGE plpgsql AS $$ BEGIN
    IF ok IS DISTINCT FROM true THEN RAISE EXCEPTION '%', message; END IF;
END $$;

-- The real begin/page API; only request construction is shared here.
CREATE FUNCTION pg_temp.ingest(prs jsonb, complete boolean DEFAULT true,
                              next_cursor text DEFAULT NULL, main text DEFAULT '{oid(1)}')
RETURNS text LANGUAGE plpgsql AS $$
DECLARE s merger_handoff.pr_ingest_state;
BEGIN
    SELECT * INTO s FROM merger_handoff.pr_ingest_state;
    IF s.scan_started IS NULL THEN
        PERFORM merger_handoff.pr_ingest_begin(s.generation);
        SELECT * INTO s FROM merger_handoff.pr_ingest_state;
    END IF;
    RETURN merger_handoff.pr_ingest_page(jsonb_build_object(
        'generation', s.generation, 'cursor', s.cursor, 'main', main,
        'prs', prs, 'complete', complete, 'next_cursor', next_cursor));
END $$;
"""


@unittest.skipUnless(os.environ.get('OMA_TEST_HANDOFF_DB') == '1', 'set OMA_TEST_HANDOFF_DB=1 for PostgreSQL tests')
class IngestStoreTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if shutil.which('psql') is None:
            raise unittest.SkipTest('psql unavailable')
        try:
            result = subprocess.run(PSQL, input="SELECT to_regprocedure('merger_handoff.pr_ingest_page(jsonb)') "
                                    "IS NOT NULL, to_regclass('merger_handoff.review_file') IS NOT NULL;",
                                    text=True, capture_output=True, env=database_environment(), timeout=8)
        except (OSError, ValueError, subprocess.SubprocessError):
            raise unittest.SkipTest('PostgreSQL fixture unavailable')
        if result.returncode or not result.stdout.startswith('t|'):
            raise unittest.SkipTest('PostgreSQL fixture with migration 039 unavailable')
        cls.with_035 = result.stdout.strip() == 't|t'
        cls.with_040 = subprocess.run(PSQL, input="SELECT to_regclass('merger_handoff.pr_ingest_ledger') IS NOT NULL;",
                                      text=True, capture_output=True, env=database_environment(),
                                      timeout=8).stdout.strip() == 't'

    def check(self, body):
        result = subprocess.run(PSQL, input=FIXTURE + body + '\nROLLBACK;\n',
                                text=True, capture_output=True, env=database_environment(), timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_complete_sweep_records_files_and_watermark(self):
        listed = [pr(), pr(8, 11, [file('proofs/b.lean', 11), dict(path='README.md', reason='unsupported-path')])]
        self.check(f"""
        SELECT pg_temp.require(pg_temp.ingest({wire(listed)}) = 'complete', 'one complete page');
        SELECT pg_temp.require((SELECT count(*) FROM pr_ingest_file) = 3, 'every listed file recorded');
        SELECT pg_temp.require((SELECT array_agg(path ORDER BY path) FROM pr_ingest_pending)
                               = ARRAY['proofs/a.lean', 'proofs/b.lean'], 'admissible files pending');
        SELECT pg_temp.require(scan_started IS NULL AND cursor IS NULL AND complete_sweep = 1 AND failures = 0
                               AND progress_at IS NOT NULL, 'sweep closed') FROM pr_ingest_state;
        """)

    def test_watermark_never_covers_the_scan_second(self):
        # Blocker 8: createdAt is truncated to the second. A PR created at 12:00:00.7, after a scan that
        # started at 12:00:00.5, is listed later with 12:00:00: coverage must stay below that second (and
        # the listing's lag), not reach scan_started - 1 us.
        self.check(f"""
        UPDATE pr_ingest_state SET scan_started = '2026-12-17T12:00:00.5Z', sweep = 1;
        SELECT pr_ingest_page(jsonb_build_object('generation', 0, 'cursor', NULL, 'main', '{oid(1)}',
            'prs', '[]'::jsonb, 'complete', true, 'next_cursor', NULL));
        SELECT pg_temp.require(through_at = CASE WHEN to_regclass('merger_handoff.pr_ingest_gone') IS NULL
                                    THEN '2026-12-17T11:59:55Z' ELSE '2026-12-17T11:58:00Z' END::timestamptz,
                               'trunc(scan second) - 5 s (039) or - 120 s (040): ' || through_at)
            FROM pr_ingest_state;
        """)

    def test_partial_page_holds_its_boundary_second(self):
        self.check(f"""
        SELECT pg_temp.require(pg_temp.ingest({wire([pr(created='2026-12-01T00:00:05Z')])}, false, 'c1')
                               = 'page', 'partial page');
        SELECT pg_temp.require(through_at = '2026-12-01T00:00:04.999999Z' AND cursor = 'c1'
                               AND last_created = '2026-12-01T00:00:05Z', 'boundary second held') FROM pr_ingest_state;
        SELECT pg_temp.require(pg_temp.ingest({wire([pr(9, 12, [file('proofs/c.lean', 12)],
                                                       created='2026-12-01T00:00:05Z')])}) = 'complete',
                               'the next page may continue the same second');
        """)

    def test_excluded_prs_and_files_are_recorded_and_coverage_advances(self):
        # Blocker 1: a PR whose files cannot be recorded is recorded with its reason; the page is acknowledged.
        excluded = [dict(pr=20, head=oid(20), created_at=FILED, draft=False, files=[], reason='too-many-files'),
                    dict(pr=21, head=None, created_at=FILED, draft=False, files=[], reason='invalid-pr'),
                    pr(22, 22, [file('proofs/x.lean', reason='not-regular-file'),
                                dict(path='proofs/y.lean', reason='head-unfetchable')])]
        self.check(f"""
        SELECT pg_temp.require(pg_temp.ingest({wire(excluded)}) = 'complete', 'acknowledged');
        SELECT pg_temp.require((SELECT array_agg(reason ORDER BY pr) FROM pr_ingest_pr)
                               = ARRAY['too-many-files', 'invalid-pr', NULL], 'PR reasons');
        SELECT pg_temp.require((SELECT count(*) FROM pr_ingest_file WHERE reason IS NOT NULL) = 2, 'file reasons');
        SELECT pg_temp.require(NOT EXISTS (SELECT FROM pr_ingest_pending), 'nothing pending');
        SELECT pg_temp.require(through_at IS NOT NULL, 'coverage moved') FROM pr_ingest_state;
        """)

    def test_same_head_mode_change_refreshes_without_error(self):
        # Blocker 5: a stacked PR's file goes ADDED -> MODIFIED on an unchanged head.
        self.check(f"""
        SELECT pg_temp.ingest({wire([pr()])});
        SELECT pg_temp.require(pg_temp.ingest({wire([pr(files=[file(mode='replace')])])}) = 'complete', 'refresh');
        SELECT pg_temp.require(mode = 'replace' AND blob = '{oid(10)}', 'mode refreshed, blob kept')
            FROM pr_ingest_file;
        SELECT pg_temp.ingest({wire([pr(files=[file(blob=99, mode='replace')])])});
        SELECT pg_temp.require(blob = '{oid(10)}', 'blob of (pr, head, path) is immutable') FROM pr_ingest_file;
        """)

    def test_stale_cas_raises_and_changes_nothing(self):
        self.check(f"""
        SELECT pg_temp.ingest({wire([pr()])}, false, 'c1');
        DO $$ BEGIN
            PERFORM merger_handoff.pr_ingest_page(jsonb_build_object('generation', 0, 'cursor', NULL,
                'main', '{oid(1)}', 'prs', '[]'::jsonb, 'complete', true, 'next_cursor', NULL));
            RAISE EXCEPTION 'stale page accepted';
        EXCEPTION WHEN raise_exception THEN
            IF SQLERRM <> 'stale intake page' THEN RAISE; END IF;
        END $$;
        SELECT pg_temp.require(cursor = 'c1' AND complete_sweep = 0, 'nothing moved') FROM pr_ingest_state;
        """)

    def test_failures_count_then_restart_the_sweep(self):
        # Blocker 1 (stale cursor): 6 failed attempts at one cursor start a new sweep; success resets.
        self.check(f"""
        SELECT pg_temp.ingest({wire([pr()])}, false, 'stale');
        SELECT pr_ingest_fail(generation) FROM pr_ingest_state;
        SELECT pg_temp.require(failures = 1 AND cursor = 'stale', 'counted') FROM pr_ingest_state;
        SELECT pr_ingest_fail(0);
        SELECT pg_temp.require(failures = 1, 'a stale failure is ignored') FROM pr_ingest_state;
        DO $$ BEGIN FOR i IN 1..4 LOOP
            PERFORM merger_handoff.pr_ingest_fail(generation) FROM merger_handoff.pr_ingest_state;
        END LOOP; END $$;
        SELECT pg_temp.require(failures = 5 AND cursor = 'stale', 'five') FROM pr_ingest_state;
        SELECT pr_ingest_fail(generation) FROM pr_ingest_state;
        SELECT pg_temp.require(failures = 0 AND cursor IS NULL AND scan_started IS NULL
                               AND through_at IS NOT NULL, 'restarted, coverage kept') FROM pr_ingest_state;
        SELECT pg_temp.require(pg_temp.ingest({wire([pr()])}) = 'complete', 'new sweep');
        SELECT pg_temp.require(sweep = 2 AND complete_sweep = 2, 'sweep 2') FROM pr_ingest_state;
        """)

    def test_stale_watermark_holds_nothing(self):
        # Blocker 1 (staleness): pr_ingest_through() is NULL once coverage lags more than 60 minutes.
        self.check("""
        UPDATE pr_ingest_state SET through_at = clock_timestamp() - interval '59 minutes';
        SELECT pg_temp.require(pr_ingest_through() IS NOT NULL, 'fresh');
        UPDATE pr_ingest_state SET through_at = clock_timestamp() - interval '61 minutes';
        SELECT pg_temp.require(pr_ingest_through() IS NULL, 'stale holds nothing');
        SELECT pg_temp.require(pr_ingest_through(interval '2 hours') IS NOT NULL, 'explicit bound');
        UPDATE pr_ingest_state SET through_at = NULL;
        SELECT pg_temp.require(pr_ingest_through() IS NULL, 'unknown holds nothing');
        """)

    def test_draft_closed_and_superseded_hold_nothing(self):
        # Blocker 2: drafts, PRs the last complete sweep did not list, and old heads are not pending.
        draft = dict(pr(30, 30, [file('proofs/d.lean', 30)]), draft=True)
        self.check(f"""
        SELECT pg_temp.ingest({wire([pr(), draft, pr(31, 31, [file('proofs/e.lean', 31)])])});
        SELECT pg_temp.require((SELECT array_agg(pr ORDER BY pr) FROM pr_ingest_pending) = ARRAY[7, 31], 'sweep 1');
        -- sweep 2: PR 7 is gone (closed, merged, retargeted or deleted); PR 31 has a new head
        SELECT pg_temp.ingest({wire([draft, pr(31, 32, [file('proofs/e.lean', 32)])])});
        SELECT pg_temp.require((SELECT array_agg(pr || ':' || right(head, 2)) FROM pr_ingest_pending)
                               = ARRAY['31:20'], 'only the open, ready PR''s current head');
        """)

    def test_files_dropped_from_a_head_hold_nothing(self):
        # r3 blocker 3: a re-listing of the same head without a file (shrinking list) leaves it not pending.
        two = [file(), file('proofs/b.lean', 12)]
        self.check(f"""
        SELECT pg_temp.ingest({wire([pr(files=two)])});
        SELECT pg_temp.require((SELECT count(*) FROM pr_ingest_pending) = 2, 'both files pending');
        SELECT pg_temp.ingest({wire([pr(files=[file()])])});
        SELECT pg_temp.require((SELECT array_agg(path) FROM pr_ingest_pending) = ARRAY['proofs/a.lean'],
                               'the dropped file is not pending');
        SELECT pg_temp.ingest({wire([pr(files=[])])});
        SELECT pg_temp.require(NOT EXISTS (SELECT FROM pr_ingest_pending), 'an emptied list holds nothing');
        """)

    def test_watermark_function_is_volatile(self):
        self.check("""
        SELECT pg_temp.require(provolatile = 'v', 'pr_ingest_through reads clock_timestamp(): volatile')
            FROM pg_proc WHERE oid = 'merger_handoff.pr_ingest_through(interval)'::regprocedure;
        """)

    def test_late_paths_and_late_prs_are_filed_when_seen(self):
        if self.with_040:
            self.skipTest('040 (r8): test_040_files_late_paths_no_later_than_their_push')
        self.check(f"""
        SELECT pg_temp.ingest({wire([pr()])});
        SELECT pg_temp.ingest({wire([pr(41, 41, [file('proofs/old.lean', 41)]),
                                     pr(head=11, files=[file(), file('proofs/late.lean', 11)])])});
        SELECT pg_temp.require(filing_at = '{FILED}', 'the original path keeps createdAt')
            FROM pr_ingest_path WHERE pr = 7 AND path = 'proofs/a.lean';
        SELECT pg_temp.require(filing_at > '{FILED}', 'a late path is filed when first seen')
            FROM pr_ingest_path WHERE pr = 7 AND path = 'proofs/late.lean';
        SELECT pg_temp.require(filing_at > '{FILED}', 'a PR first listed behind the watermark is filed when seen')
            FROM pr_ingest_path WHERE pr = 41;
        """)

    def test_040_files_late_paths_no_later_than_their_push(self):
        # 040 (r8, review P1-9): a path new to a known PR whose previous file list was complete AND carried
        # listed_at (the ledger's own reads) is filed at greatest(createdAt, that listed_at - 120 s); otherwise
        # (a new PR, the blob mode's pages without listed_at, a PR first listed behind the watermark) at createdAt.
        # r10 (P1-4): the store's watermark is the filing floor (+ 1 ms) once a sweep completed; here it is set
        # before every listing of the case, so the listing rule shows. 039 filed such paths when first seen (later
        # than the push: not conservative).
        if not self.with_040:
            self.skipTest('040 not applied')
        listed = '2026-12-18T12:00:00Z'
        self.check(f"""
        SELECT pg_temp.ingest({wire([pr(), pr(8, 12, [file('proofs/b.lean', 12)], listed_at=listed)])});
        UPDATE pr_ingest_state SET through_at = '1999-12-31T23:00:00Z';   -- (older than every createdAt here)
        SELECT pg_temp.ingest({wire([pr(41, 41, [file('proofs/old.lean', 41)]),
                                     pr(head=11, files=[file(), file('proofs/late.lean', 11)]),
                                     pr(8, 13, [file('proofs/b.lean', 12), file('proofs/b2.lean', 13)],
                                        listed_at='2026-12-18T12:10:00Z')])});
        SELECT pg_temp.require(filing_at = '{FILED}', 'the original path keeps createdAt')
            FROM pr_ingest_path WHERE pr = 7 AND path = 'proofs/a.lean';
        SELECT pg_temp.require(filing_at = '{FILED}', 'blob mode (no listed_at): a late path files at createdAt')
            FROM pr_ingest_path WHERE pr = 7 AND path = 'proofs/late.lean';
        SELECT pg_temp.require(filing_at = '{FILED}', 'a PR first listed behind the watermark: createdAt')
            FROM pr_ingest_path WHERE pr = 41;
        SELECT pg_temp.require(filing_at = '{listed}'::timestamptz - interval '120 seconds',
                               'after a complete listing: that listing - 120 s, not createdAt: ' || filing_at)
            FROM pr_ingest_path WHERE pr = 8 AND path = 'proofs/b2.lean';
        SELECT pg_temp.require(listed_at = '2026-12-18T12:10:00Z', 'listed_at kept') FROM pr_ingest_pr WHERE pr = 8;
        """)

    def test_040_r10_p1_4_the_filing_floor_never_vanishes_and_a_tie_is_later(self):
        # 040 (r9, review P1-7; r10, review P1-4): a PR never listed before and a path new to a listed PR are filed
        # AFTER the store's watermark (+ 1 ms: a receipt received exactly at a claim is not outranked), and so even
        # while no catch-up has certified the latest complete sweep (r9 dropped the floor then: caught_up_sweep <
        # complete_sweep after every sweep, and 11:18 filings went behind an 11:20 claim); a path a complete list
        # stopped showing is filed anew when it comes back (r8 kept its first filing: ON CONFLICT DO NOTHING).
        # r11 (review P1-A): the floor is caught_up_through, the last claim a committed catch-up certified (it only
        # rises; a later sweep does not move it)
        if not self.with_040:
            self.skipTest('040 not applied')
        listed = '2026-12-18T12:00:00Z'
        self.check(f"""
        SELECT pg_temp.ingest({wire([pr(8, 12, [file('proofs/b.lean', 12), file('proofs/r.lean', 12)],
                                        listed_at=listed)])});
        UPDATE pr_ingest_ledger SET caught_up_sweep = 0;   -- the sweep is complete, no catch-up after it yet
        UPDATE pr_ingest_ledger SET caught_up_through = '2026-12-18T12:30:00Z';   -- (an earlier catch-up's claim)
        UPDATE pr_ingest_state SET through_at = '2026-12-18T12:35:00Z';
        SELECT pg_temp.ingest({wire([pr(41, 41, [file('proofs/old.lean', 41)]),
                                     pr(8, 13, [file('proofs/b.lean', 12), file('proofs/n.lean', 13)],
                                        listed_at='2026-12-18T12:40:00Z')])});
        SELECT pg_temp.require(filing_at = '2026-12-18T12:30:00.001Z', 'a PR never listed: after the watermark: '
                               || filing_at) FROM pr_ingest_path WHERE pr = 41;
        SELECT pg_temp.require(filing_at = '2026-12-18T12:30:00.001Z', 'a late path: after the watermark: '
                               || filing_at) FROM pr_ingest_path WHERE pr = 8 AND path = 'proofs/n.lean';
        SELECT pg_temp.require(filing_at = '{FILED}' AND absent_at IS NULL, 'a kept path keeps its filing')
            FROM pr_ingest_path WHERE pr = 8 AND path = 'proofs/b.lean';
        SELECT pg_temp.require(absent_at IS NOT NULL, 'a path the complete list no longer shows is absent')
            FROM pr_ingest_path WHERE pr = 8 AND path = 'proofs/r.lean';
        UPDATE pr_ingest_ledger SET caught_up_through = '2026-12-18T12:50:00Z';
        SELECT pg_temp.ingest({wire([pr(8, 14, [file('proofs/b.lean', 12), file('proofs/n.lean', 13),
                                                file('proofs/r.lean', 14)], listed_at='2026-12-18T13:00:00Z')])});
        SELECT pg_temp.require(filing_at = '2026-12-18T12:50:00.001Z' AND absent_at IS NULL,
                               're-added: filed anew, not its first filing: ' || filing_at)
            FROM pr_ingest_path WHERE pr = 8 AND path = 'proofs/r.lean';
        SELECT pg_temp.ingest({wire([pr(8, 15, [file('proofs/b.lean', 12)])])});   -- blob mode: no listed_at
        SELECT pg_temp.require(absent_at IS NULL, 'blob mode marks nothing absent')
            FROM pr_ingest_path WHERE pr = 8 AND path = 'proofs/r.lean';
        """)

    def test_040_r10_p1_3_a_ledger_sweeps_tail_is_bounded_by_its_certified_first_page(self):
        # r10 (review P1-3): the database's clock may run fast (scan_started is clock_timestamp()); a ledger page
        # carries listed_at = min(runner, database) and the sweep's tail is least(scan_started, its first page's
        # listed_at) - 120 s. A ledger page of a sweep whose first page carried none raises no watermark; a listed_at
        # ahead of the database's clock is refused
        if not self.with_040:
            self.skipTest('040 not applied')
        page = ("pr_ingest_page(jsonb_build_object('generation', (SELECT generation FROM pr_ingest_state), "
                "'cursor', (SELECT cursor FROM pr_ingest_state), 'main', '" + oid(1) + "', 'prs', {prs}::jsonb, "
                "'complete', {complete}, 'next_cursor', {next}{extra}))")
        first = page.format(prs="'[]'", complete='true', next='NULL',
                            extra=", 'listed_at', '2026-12-18T12:00:00.500Z'")
        self.check(f"""
        SELECT merger_handoff.pr_ingest_begin((SELECT generation FROM pr_ingest_state));
        UPDATE pr_ingest_state SET scan_started = '2026-12-18T12:10:00Z';   -- the database's clock, 10 min fast
        SELECT {first};
        SELECT pg_temp.require(through_at = '2026-12-18T11:58:00Z',
                               'least(scan_started, first listed_at) - 120 s: ' || through_at) FROM pr_ingest_state;
        """)
        blob_first = page.format(prs=wire([pr()]).replace('::jsonb', ''), complete='false', next="'c1'", extra='')
        ledger_next = page.format(prs="'[]'", complete='true', next='NULL',
                                  extra=", 'listed_at', '2026-12-18T13:00:00Z'")
        self.check(f"""
        SELECT merger_handoff.pr_ingest_begin((SELECT generation FROM pr_ingest_state));
        UPDATE pr_ingest_state SET scan_started = '2026-12-18T12:10:00Z';
        SELECT {blob_first};
        UPDATE pr_ingest_state SET through_at = '2026-12-18T09:00:00Z';
        SELECT {ledger_next};
        SELECT pg_temp.require(through_at = '2026-12-18T09:00:00Z' AND complete_sweep = sweep,
                               'a ledger page of a sweep begun without listed_at: no watermark: ' || through_at)
            FROM pr_ingest_state;
        """)
        future = page.format(prs="'[]'", complete='true', next='NULL',
                             extra=", 'listed_at', (clock_timestamp() + interval '1 minute')::text")
        result = subprocess.run(PSQL, input=FIXTURE + f"""
        SELECT merger_handoff.pr_ingest_begin((SELECT generation FROM pr_ingest_state));
        SELECT {future};
        ROLLBACK;""", text=True, capture_output=True, env=database_environment(), timeout=30)
        self.assertIn('invalid intake page listed_at', result.stderr)

    def test_040_r10_p1_7_a_released_pr_listed_again_is_filed_anew(self):
        # r10 (review P1-7): an operator released closed PR 8; it is listed open again (reopened): every path is
        # filed anew, not at its old filing (r10-r12 and r14: at the floor; r13: when seen, listed_at - 120 s)
        if not self.with_040:
            self.skipTest('040 not applied')
        self.check(f"""
        SELECT pg_temp.ingest({wire([pr(8, 12, [file('proofs/b.lean', 12)], listed_at='2026-12-18T12:00:00Z')])});
        INSERT INTO pr_ingest_gone (pr, observed_at, state, checked_at, released_at)
            SELECT pr, observed_at, 'CLOSED', now(), now() FROM pr_ingest_pr WHERE pr = 8;
        UPDATE pr_ingest_ledger SET caught_up_through = '2026-12-18T12:30:00Z';   -- (r11: the certified floor)
        SELECT pg_temp.ingest({wire([pr(8, 12, [file('proofs/b.lean', 12)], listed_at='2026-12-18T12:40:00Z')])});
        SELECT pg_temp.require(filing_at = '2026-12-18T12:30:00.001Z', 'reopened after a release: filed anew: '
                               || filing_at) FROM pr_ingest_path WHERE pr = 8 AND path = 'proofs/b.lean';
        """)

    def test_040_r13_a_pr_recorded_closed_and_listed_again_is_filed_when_seen(self):
        # r13 policy: a closed PR holds nothing, so a reopen is a new hold: PR 8, recorded CLOSED (not released), is
        # listed open again: never at its old filing (r12 kept createdAt: the reopened PR regained its place ahead of
        # receipts it never held). r14 (review P1-1): filed from the floor (the previous certified claim + 1 ms), as
        # a PR never seen; r13 filed it at listed_at - 120 s (12:38), after receipts made while it was open
        if not self.with_040:
            self.skipTest('040 not applied')
        self.check(f"""
        SELECT pg_temp.ingest({wire([pr(8, 12, [file('proofs/b.lean', 12)], listed_at='2026-12-18T12:00:00Z')])});
        INSERT INTO pr_ingest_gone (pr, observed_at, state, checked_at)
            SELECT pr, observed_at, 'CLOSED', now() FROM pr_ingest_pr WHERE pr = 8;
        UPDATE pr_ingest_ledger SET caught_up_through = '2026-12-18T12:30:00Z';
        SELECT pg_temp.ingest({wire([pr(8, 12, [file('proofs/b.lean', 12)], listed_at='2026-12-18T12:40:00Z')])});
        SELECT pg_temp.require(filing_at = '2026-12-18T12:30:00.001Z', 'reopened: filed from the floor: ' || filing_at)
            FROM pr_ingest_path WHERE pr = 8 AND path = 'proofs/b.lean';
        UPDATE pr_ingest_ledger SET caught_up_through = '2026-12-18T12:50:00Z';
        INSERT INTO pr_ingest_gone (pr, observed_at, state, checked_at)
            SELECT pr, observed_at, 'CLOSED', now() FROM pr_ingest_pr WHERE pr = 8
            ON CONFLICT (pr) DO UPDATE SET observed_at = excluded.observed_at, state = 'CLOSED';
        SELECT pg_temp.ingest({wire([pr(8, 12, [file('proofs/b.lean', 12)], listed_at='2026-12-18T12:51:00Z')])});
        SELECT pg_temp.require(filing_at = '2026-12-18T12:50:00.001Z', 'reopened again: never before the floor: '
                               || filing_at) FROM pr_ingest_path WHERE pr = 8 AND path = 'proofs/b.lean';
        """)

    def test_040_r14_every_write_moves_the_store_generation(self):
        # r14 (review P1-2): a sender's delta builds only on the store generation its own last write left; every write
        # moves it: a page (blob mode too, and one that lists no PR), and any direct write (an operator's release, a
        # manual fix) through the statement triggers. r13 had no generation (only the claim). r15: one bump per
        # transaction (this case runs in one): moved() clears the transaction's marker, as a new transaction would
        if not self.with_040:
            self.skipTest('040 not applied')
        self.check(f"""
        CREATE TEMP TABLE g AS SELECT store_gen FROM pr_ingest_ledger;
        CREATE FUNCTION pg_temp.moved() RETURNS boolean LANGUAGE plpgsql AS $m$
        DECLARE moved boolean;
        BEGIN
            SELECT l.store_gen > g.store_gen INTO moved FROM pr_ingest_ledger l, g;
            UPDATE g SET store_gen = (SELECT store_gen FROM pr_ingest_ledger);
            PERFORM set_config('oma.store_gen_xact', '', true);
            RETURN moved;
        END $m$;
        SELECT pg_temp.moved();
        SELECT pg_temp.ingest({wire([pr(8, 12, [file('proofs/b.lean', 12)])])});
        SELECT pg_temp.require(pg_temp.moved(), 'a blob-mode page');
        SELECT pg_temp.ingest('[]'::jsonb);
        SELECT pg_temp.require(pg_temp.moved(), 'a page without a PR');
        INSERT INTO pr_ingest_gone (pr, observed_at, state, checked_at)
            SELECT pr, observed_at, 'CLOSED', now() FROM pr_ingest_pr WHERE pr = 8;
        SELECT pg_temp.require(pg_temp.moved(), 'a gone row');
        UPDATE pr_ingest_gone SET released_at = now() WHERE pr = 8;
        SELECT pg_temp.require(pg_temp.moved(), 'an operator release');
        UPDATE pr_ingest_path SET filing_at = filing_at WHERE pr = 8;
        SELECT pg_temp.require(pg_temp.moved(), 'a manual fix of a filing');
        DELETE FROM pr_ingest_file WHERE pr = 8;
        SELECT pg_temp.require(pg_temp.moved(), 'a deleted file row');
        """)

    def test_040_r15_one_bump_per_transaction_and_for_the_ledgers_own_columns(self):
        # r14 review (Neon P2): one bump per statement (a page of 3 PRs moved it a dozen times, a catch-up chunk
        # thousands); (Codex P1-2): none for the ledger's own columns (coverage_from moved by hand). r15: one per
        # transaction, any column but the pace reservations. (This case is one transaction: the marker is cleared
        # where a new transaction would begin.)
        if not self.with_040:
            self.skipTest('040 not applied')
        self.check(f"""
        CREATE TEMP TABLE g AS SELECT store_gen FROM pr_ingest_ledger;
        CREATE FUNCTION pg_temp.moved() RETURNS bigint LANGUAGE plpgsql AS $m$
        DECLARE d bigint;
        BEGIN
            SELECT l.store_gen - g.store_gen INTO d FROM pr_ingest_ledger l, g;
            UPDATE g SET store_gen = (SELECT store_gen FROM pr_ingest_ledger);
            RETURN d;
        END $m$;
        SELECT set_config('oma.store_gen_xact', '', true), pg_temp.moved();
        SELECT pg_temp.ingest({wire([pr(8, 12, [file('proofs/b.lean', 12), file('proofs/c.lean', 13)]),
                                     pr(9, 14, [file('proofs/d.lean', 14)])])});
        UPDATE pr_ingest_path SET filing_at = filing_at WHERE pr = 8;
        UPDATE pr_ingest_ledger SET store_gen = store_gen + 1;
        SELECT pg_temp.require(pg_temp.moved() = 1, 'pages and writes of one transaction: one bump');
        UPDATE pr_ingest_ledger SET pace_github = pace_github + 1, pace_hour = now();
        SELECT pg_temp.require(pg_temp.moved() = 0, 'a pace reservation');
        SELECT set_config('oma.store_gen_xact', '', true);
        UPDATE pr_ingest_ledger SET pace_site = pace_site + 1;
        SELECT pg_temp.require(pg_temp.moved() = 0, 'a pace reservation, in a new transaction');
        UPDATE pr_ingest_ledger SET coverage_from = now();
        SELECT pg_temp.require(pg_temp.moved() = 1, 'coverage_from by hand');
        SELECT set_config('oma.store_gen_xact', '', true);
        UPDATE pr_ingest_ledger SET caught_up_through = now();
        SELECT pg_temp.require(pg_temp.moved() = 1, 'caught_up_through by hand');
        SELECT set_config('oma.store_gen_xact', '', true);
        UPDATE pr_ingest_state SET through_at = now();
        SELECT pg_temp.require(pg_temp.moved() = 1, 'the state row by hand');
        """)

    def test_040_r10_p2_merged_needs_a_merge_commit(self):
        if not self.with_040:
            self.skipTest('040 not applied')
        result = subprocess.run(PSQL, input=FIXTURE + f"""
        SELECT pg_temp.ingest({wire([pr(8, 12, [file('proofs/b.lean', 12)])])});
        INSERT INTO pr_ingest_gone (pr, observed_at, state, merged_at, checked_at)
            SELECT pr, observed_at, 'MERGED', now(), now() FROM pr_ingest_pr WHERE pr = 8;
        ROLLBACK;""", text=True, capture_output=True, env=database_environment(), timeout=30)
        self.assertIn('pr_ingest_gone_merge_oid', result.stderr)

    def test_040_r11_p1_a_the_floor_is_only_a_claim_a_catch_up_certified(self):
        # r10 (review P1-A): the floor was through_at + 1 ms as soon as a sweep completed, and a complete sweep raises
        # through_at to its own tail before any catch-up certified it: on the first seed every PR first seen then
        # (a sweep's or the catch-up's) was filed at that bound instead of its createdAt. r11: caught_up_through only
        if not self.with_040:
            self.skipTest('040 not applied')
        self.check(f"""
        SELECT pg_temp.ingest({wire([pr(8, 12, [file('proofs/b.lean', 12)], listed_at='2026-12-18T12:00:00Z')])});
        SELECT pg_temp.require(complete_sweep = 1 AND through_at IS NOT NULL, 'a complete sweep') FROM pr_ingest_state;
        UPDATE pr_ingest_state SET through_at = '2026-12-18T12:30:00Z';   -- the sweep's own bound, not certified
        SELECT pg_temp.ingest({wire([pr(41, 41, [file('proofs/old.lean', 41)], listed_at='2026-12-18T12:40:00Z')])});
        SELECT pg_temp.require(filing_at = '{FILED}', 'never seen, no certified claim yet: createdAt: ' || filing_at)
            FROM pr_ingest_path WHERE pr = 41;
        UPDATE pr_ingest_ledger SET caught_up_through = '2026-12-18T12:20:00Z';   -- a catch-up certified 12:20
        SELECT pg_temp.ingest({wire([pr(42, 42, [file('proofs/new.lean', 42)], listed_at='2026-12-18T12:41:00Z')])});
        SELECT pg_temp.require(filing_at = '2026-12-18T12:20:00.001Z', 'after the certified claim: ' || filing_at)
            FROM pr_ingest_path WHERE pr = 42;
        """)

    def test_ledger_leaves_the_publisher_untouched(self):
        # Blockers 3, 4, 6, 10, 11: nothing of 035 (review, review_file, offer, eligible, the publisher
        # lock) is read, changed or locked; with 035 applied, its tables and eligible() are identical.
        if not self.with_035:
            self.skipTest('035 not applied')
        self.check(f"""
        TRUNCATE merger_handoff.review, merger_handoff.attempt RESTART IDENTITY CASCADE;
        UPDATE publisher SET attempted_at = NULL, settled_at = NULL,
                             admit_until = clock_timestamp() + interval '10 minutes';
        UPDATE publisher_limits SET pending = 20000, stage_members = 500, credit_stop = 5000, in_use = true;
        SELECT pg_temp.require(offer(jsonb_build_object('lane', 'site', 'ref_key', 'c1:1', 'head', '{oid(90)}',
            'checked_base', '{oid(1)}', 'filing_at', '{FILED}', 'parents', '[]'::jsonb,
            'files', jsonb_build_array(jsonb_build_object('path', 'proofs/a.lean', 'blob', '{oid(90)}',
                                                          'mode', 'new')),
            'landing', jsonb_build_object('claim', 'c1'))) = 'acknowledged', 'site offer');
        CREATE TEMP TABLE before_review AS SELECT * FROM review;
        CREATE TEMP TABLE before_file AS SELECT * FROM review_file;
        CREATE TEMP TABLE before_eligible AS SELECT * FROM eligible() e;
        SELECT pg_temp.ingest({wire([pr(), pr(8, 11, [file('proofs/b.lean', 11, reason='head-unfetchable')])])});
        SELECT pg_temp.require(NOT EXISTS ((SELECT * FROM review EXCEPT SELECT * FROM before_review)
                                           UNION ALL (SELECT * FROM before_review EXCEPT SELECT * FROM review)),
                               'review unchanged');
        SELECT pg_temp.require(NOT EXISTS ((SELECT * FROM review_file EXCEPT SELECT * FROM before_file)
                                           UNION ALL (SELECT * FROM before_file EXCEPT SELECT * FROM review_file)),
                               'review_file unchanged');
        SELECT pg_temp.require((SELECT count(*) FROM eligible()) = 1 AND
                               (SELECT count(*) FROM eligible()) = (SELECT count(*) FROM before_eligible),
                               'eligible() unchanged');
        SELECT pg_temp.require(NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace = 'merger_handoff'::regnamespace
                                           AND proname LIKE 'pr_ingest%'
                                           AND prosrc ~ '\\m(review|review_file|publisher|attempt|offer)\\M'),
                               'no ledger function names a publisher object');
        """)


if __name__ == '__main__':
    unittest.main()
