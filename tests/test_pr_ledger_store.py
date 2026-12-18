"""PR ledger (listing only) end to end on a real 039: mocked GitHub and site, a local PostgreSQL.

Requires OMA_TEST_HANDOFF_DB=1, 028 + 039 applied, and a LOCAL fixture database (OMA_WRITER_PG_URL unset): unlike
tests/test_pr_ingest_store.py, which rolls each case back, the tool commits through psql, so every case EMPTIES the
039 tables first. After every put the site's copy is checked against GitHub's open PRs: no path whose open PR was
filed at or before the site's through_at may read as "no open PR".
"""
from datetime import timedelta
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'tests'))
import pr_ingest as ingest   # noqa: E402
import pr_ledger as ledger   # noqa: E402
from test_pr_ledger import FakeGitHub, FakeSite   # noqa: E402
from writer_admission import database_environment, store   # noqa: E402

PSQL = ['psql', '-XAtq', '-v', 'ON_ERROR_STOP=1']
RESET = '''TRUNCATE merger_handoff.pr_ingest_pr CASCADE;
UPDATE merger_handoff.pr_ingest_state SET generation = 0, sweep = 0, complete_sweep = 0, cursor = NULL,
    scan_started = NULL, last_created = NULL, through_at = NULL, progress_at = NULL, failures = 0;'''
MAIN = 'f' * 40


@unittest.skipUnless(os.environ.get('OMA_TEST_HANDOFF_DB') == '1' and not os.environ.get('OMA_WRITER_PG_URL'),
                     'set OMA_TEST_HANDOFF_DB=1 (local fixture database only) for PostgreSQL tests')
class LedgerStoreTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if shutil.which('psql') is None:
            raise unittest.SkipTest('psql unavailable')
        got = subprocess.run(PSQL, input="SELECT to_regprocedure('merger_handoff.pr_ingest_page(jsonb)') IS NOT NULL;",
                             text=True, capture_output=True, env=database_environment(), timeout=8)
        if got.stdout.strip() != 't':
            raise unittest.SkipTest('039 not applied')

    def setUp(self):
        store(RESET)
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        margin = patch.object(ledger, 'MARGIN', 1)
        margin.start()
        self.addCleanup(margin.stop)
        self.gh = FakeGitHub()
        self.pager = ledger.Pager(2)
        self.site = FakeSite(ledger.utc_now)
        self.site.after_post = self.invariant
        self.sender = ledger.Sender(self.site)
        self.checked = 0
        self.added = {}   # (pr, path) -> when a path joined an existing PR (filed when first seen, 039)

    def now(self):
        return ledger.utc_now().replace(microsecond=0)

    def invariant(self, site):
        got = site.read([f for p in self.gh.prs.values() for f, _ in p['files'] if ingest.PATH.fullmatch(f)])
        if got is None:
            return
        for number, p in self.gh.prs.items():
            if not p['open']:
                continue
            for path, _ in p['files']:
                if not ingest.PATH.fullmatch(path):
                    continue
                joined = self.added.get((number, path))
                if max(p['created'], joined or p['created']) > site.through:
                    continue
                self.assertIsNotNone(got[path], f'{path} (PR {number}) read as no open PR at {site.through}')
                if joined is None:
                    self.assertLessEqual(ingest.timestamp(got[path]), p['created'], path)
        self.checked += 1

    def sweep(self):
        while True:
            answer, _ = ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN)
            if answer == 'complete':
                return
            self.assertEqual(self.sender.send(store), 'no-complete-sweep' if not self.site.posts else 'not-newer')

    def catch_up(self):
        return ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN)

    def test_ledger_end_to_end(self):
        now = self.now()
        h = timedelta(hours=1)
        self.gh.add(1, now - 3 * h, [('proofs/a.lean', 'ADDED'), ('proofs/b.lean', 'ADDED'), ('proofs/z.lean', 'ADDED')])
        self.gh.add(2, now - 2 * h, [('proofs/b.lean', 'MODIFIED'), ('statements/c.lean', 'ADDED')])
        self.gh.add(3, now - h, [('reductions/d.lean', 'ADDED')], draft=True)
        self.gh.add(4, now - 50 * timedelta(minutes=1), [(f'proofs/x{i}.lean', 'ADDED') for i in range(150)])
        self.gh.add(5, now - 40 * timedelta(minutes=1), [('README.md', 'MODIFIED'), ('proofs/e.lean', 'DELETED')])
        self.gh.add(7, now - 5 * h, [('proofs/h.lean', 'ADDED')])
        self.gh.prs[7]['open'] = False   # closed before the first sweep

        # nothing is put before a complete sweep: the site keeps reading unknown
        self.assertEqual(self.sender.send(store), 'no-complete-sweep')
        self.sweep()
        self.assertEqual(self.site.posts, [])
        self.assertEqual(self.sender.send(store, full=True), 'put')
        got = self.site.read(['proofs/a.lean', 'proofs/b.lean', 'statements/c.lean', 'reductions/d.lean',
                              'proofs/x149.lean', 'proofs/e.lean', 'proofs/h.lean'])
        self.assertEqual(got['proofs/a.lean'], ledger.iso_ms(now - 3 * h))
        self.assertEqual(got['proofs/b.lean'], ledger.iso_ms(now - 3 * h))     # the earliest of PRs 1 and 2
        self.assertEqual(self.site.rows['proofs/b.lean']['pr'], 1)
        self.assertEqual(got['statements/c.lean'], ledger.iso_ms(now - 2 * h))
        self.assertIsNotNone(got['reductions/d.lean'])                          # a draft counts
        self.assertIsNotNone(got['proofs/x149.lean'])                           # overflow files read
        self.assertIsNotNone(got['proofs/e.lean'])                              # every change type
        self.assertIsNone(got['proofs/h.lean'])
        self.assertNotIn('README.md', self.site.rows)
        self.assertEqual(store('SELECT count(*) FROM merger_handoff.pr_ingest_pending;'), '0')   # no blob claimed

        # changes after the sweep: a new PR, a reopened one, a push adding a path, a closed PR
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.add(6, t.replace(microsecond=0), [('proofs/a.lean', 'ADDED'), ('proofs/f.lean', 'ADDED')], updated=t)
        self.gh.prs[7].update(open=True, updated=t)
        self.gh.prs[2]['files'].append(('proofs/g.lean', 'ADDED'))
        self.gh.prs[2].update(updated=t, head='e' * 40)
        self.added[(2, 'proofs/g.lean')] = t
        self.added[(7, 'proofs/h.lean')] = t
        self.gh.prs[1].update(open=False, updated=t)
        time.sleep(2.2)

        # a second sweep is under way (one page) when the catch-up runs: 039's sweep goes on after it
        self.pager.n = 2
        ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN)
        before = ingest.timestamp(json.loads(store(ingest.STATE))['through_at'])
        claim, prs = self.catch_up()
        self.assertEqual(sorted(prs), [2, 6, 7])
        self.assertEqual(json.loads(store(ingest.STATE))['complete_sweep'], 1)   # the second sweep is not done
        state = json.loads(store(ingest.STATE))
        self.assertEqual(ingest.timestamp(state['through_at']), claim)
        self.assertGreater(claim, before)
        self.assertNotEqual(store('SELECT merger_handoff.pr_ingest_through();'), '')   # fresh for 039's readers
        self.sender.dirty.update(prs)
        self.assertEqual(self.sender.send(store), 'put')
        got = self.site.read(['proofs/a.lean', 'proofs/f.lean', 'proofs/g.lean', 'proofs/h.lean'])
        self.assertEqual(got['proofs/f.lean'], ledger.iso_ms(self.gh.prs[6]['created']))   # new: filed when created
        self.assertEqual(got['proofs/a.lean'], ledger.iso_ms(now - 3 * h))    # PR 1 closed, not proven yet: kept
        self.assertGreaterEqual(ingest.timestamp(got['proofs/g.lean']), t.replace(microsecond=0))   # seen late
        self.assertIsNotNone(got['proofs/h.lean'])                             # reopened
        self.assertLess((ledger.utc_now() - self.site.through).total_seconds(), 60)

        # the sweep completes: PR 1's closing is proven; its tail is older than the catch-up's watermark, so the
        # complete put waits for the next catch-up (never a through_at the site already holds), then null rows go out
        self.sweep()
        self.assertEqual(self.sender.send(store, full=True), 'not-newer')
        time.sleep(1.1)
        self.assertIsNotNone(self.catch_up())
        self.assertEqual(self.sender.send(store), 'put')
        got = self.site.read(['proofs/a.lean', 'proofs/b.lean', 'proofs/z.lean'])
        self.assertEqual(got['proofs/a.lean'], ledger.iso_ms(self.gh.prs[6]['created']))
        self.assertEqual(self.site.rows['proofs/a.lean']['pr'], 6)
        self.assertEqual(got['proofs/b.lean'], ledger.iso_ms(now - 2 * h))
        self.assertIsNone(got['proofs/z.lean'])
        self.assertEqual(self.site.rows['proofs/z.lean'], dict(filing_at=None, pr=None,
                                                               through_at=self.site.rows['proofs/z.lean']['through_at']))
        self.assertGreater(self.checked, 2)
        throughs = [ingest.timestamp(p['through_at']) for p in self.site.posts[1:]]
        self.assertEqual(throughs, sorted(throughs))

    def test_hidden_open_pr_blocks_every_put(self):
        now = self.now()
        self.gh.add(1, now - timedelta(hours=1), [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - timedelta(hours=1, minutes=-1), [(f'proofs/y{i}.lean', 'ADDED') for i in range(3001)])
        self.sweep()
        self.assertEqual(self.sender.send(store, full=True), 'hidden')
        self.assertEqual(self.site.posts, [])

    def test_catch_up_needs_a_complete_sweep(self):
        with self.assertRaises(RuntimeError):
            store(ledger.CATCHUP_SQL % ledger.literal(json.dumps(dict(main=MAIN, prs=[], through_at='2026-12-18T00:00:00Z'))))
        self.assertIsNone(self.catch_up())


if __name__ == '__main__':
    unittest.main()
