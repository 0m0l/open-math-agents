"""PR ledger (listing only) end to end on a real 039 + 040 (r8): mocked GitHub and site, a local PostgreSQL.

Requires OMA_TEST_HANDOFF_DB=1, 028 + 039 + 040 (r8) applied, and a LOCAL fixture database (OMA_WRITER_PG_URL unset):
unlike tests/test_pr_ingest_store.py, which rolls each case back, the tool commits through psql, so every case EMPTIES
the 039/040 tables first. After every request to the site its copy is checked against GitHub's truth: no path that
an open PR (any base: a retargeted PR counts) or a merged PR the site's main does not have yet had at or before the
site's through_at may read as "no open PR" (or as filed later than that path's push) for a receipt received at or
before that through_at.
"""
from datetime import timedelta
import inspect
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
    scan_started = NULL, last_created = NULL, through_at = NULL, progress_at = NULL, failures = 0;
DO $r$ BEGIN
    IF to_regclass('merger_handoff.pr_ingest_ledger') IS NOT NULL THEN
        UPDATE merger_handoff.pr_ingest_ledger SET from_sweep = 1, applied_at = now() - interval '1 day';
    END IF;
END $r$;'''
MAIN = 'f' * 40
H = timedelta(hours=1)
M = timedelta(minutes=1)


@unittest.skipUnless(os.environ.get('OMA_TEST_HANDOFF_DB') == '1' and not os.environ.get('OMA_WRITER_PG_URL'),
                     'set OMA_TEST_HANDOFF_DB=1 (local fixture database only) for PostgreSQL tests')
class LedgerStoreTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if shutil.which('psql') is None:
            raise unittest.SkipTest('psql unavailable')
        got = subprocess.run(PSQL, input="SELECT to_regprocedure('merger_handoff.pr_ingest_page(jsonb)') IS NOT NULL "
                             "AND to_regclass('merger_handoff.pr_ingest_gone') IS NOT NULL;",
                             text=True, capture_output=True, env=database_environment(), timeout=8)
        if got.stdout.strip() != 't':
            raise unittest.SkipTest('039 + 040 not applied')
        if not hasattr(ledger, 'answer_state'):
            return   # r7's sender (only to show these tests failing there): r7's 040 is enough
        got = subprocess.run(PSQL, input="SELECT to_regclass('merger_handoff.pr_ingest_ledger') IS NOT NULL;",
                             text=True, capture_output=True, env=database_environment(), timeout=8)
        if got.stdout.strip() != 't':
            raise unittest.SkipTest("r8's 040 (pr_ingest_ledger) not applied")

    def setUp(self):
        store(RESET)
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        margin = patch.object(ledger, 'MARGIN', 1)   # the tests' own clock skew is nil; 040's tail stays 120 s
        margin.start()
        self.addCleanup(margin.stop)
        self.gh = FakeGitHub()
        self.pager = ledger.Pager(2, sleep=lambda s: None)
        self.site = FakeSite(ledger.utc_now)
        self.site.legacy = not hasattr(ledger, 'answer_state')   # only to show the r8 tests failing on r7's sender
        self.site.after_post = self.invariant
        self.sender = ledger.Sender(self.site)
        self.checked = 0
        self.added = {}       # (pr, path) -> when a path joined an existing PR
        self.landed = set()   # merged PRs whose merge the site's main has
        self.ancestry = set()

    def now(self):
        return ledger.utc_now().replace(microsecond=0)

    def live(self, number):
        p = self.gh.prs[number]
        return p['open'] or p['merged'] and number not in self.landed

    def invariant(self, site):
        paths = sorted({f for p in self.gh.prs.values() for f, _ in p['files'] if ingest.PATH.fullmatch(f)})
        got = site.read(paths, received_at=site.through)
        if got is None:
            return
        for number, p in self.gh.prs.items():
            if not self.live(number):
                continue
            for path, _ in p['files']:
                if not ingest.PATH.fullmatch(path):
                    continue
                if self.added.get((number, path), p['created']) > site.through:
                    continue
                self.assertIsNotNone(got[path], f'{path} (PR {number}) read as no open PR at {site.through}')
                # r8 (P1-9): filed no later than the push (createdAt for the PR's first paths)
                self.assertLessEqual(ingest.timestamp(got[path]), self.added.get((number, path), p['created']), path)
        self.checked += 1

    def sweep(self):
        while True:
            answer, prs = ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN)
            self.sender.dirty.update(prs)
            if answer == 'complete':
                return
            self.assertIn(self.sender.send(store), ('no-complete-sweep', 'not-newer', 'put'))

    def catch_up(self, db=store):
        got = ledger.guarded(self.sender, 'catch-up', ledger.catch_up, self.root, 'o/r', ledger.LedgerBudget(),
                             self.gh, db, self.pager, MAIN)
        if got:
            self.sender.dirty.update(got[1])
        return got

    def confirm(self, clock=ledger.utc_now):
        extra = dict(sleep=lambda s: None) if 'sleep' in inspect.signature(ledger.confirm_gone).parameters else {}
        released = ledger.confirm_gone(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.sender.site_main,
                                       clock, contains=lambda repo, a, d, root, budget: (a, d) in self.ancestry,
                                       **extra)
        self.sender.dirty.update(released)
        return sorted(released)

    def settle(self):
        """r8 (P1-3): a CLOSED reading takes effect once a catch-up that started MARGIN after it has run."""
        time.sleep(1.1)
        self.assertIsNotNone(self.catch_up())
        return self.confirm()

    def holder(self, path):
        return {r['path']: r['pr'] for r in ledger.ledger_rows(store)}.get(path)

    def test_ledger_end_to_end(self):
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED'), ('proofs/b.lean', 'ADDED'),
                                     ('proofs/z.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [('proofs/b.lean', 'MODIFIED'), ('statements/c.lean', 'ADDED')])
        self.gh.add(3, now - H, [('reductions/d.lean', 'ADDED')], draft=True)
        self.gh.add(4, now - 50 * M, [(f'proofs/x{i}.lean', 'ADDED') for i in range(150)])
        self.gh.add(5, now - 40 * M, [('README.md', 'MODIFIED'), ('proofs/e.lean', 'DELETED')])
        self.gh.add(7, now - 5 * H, [('proofs/h.lean', 'ADDED')])
        self.gh.prs[7]['open'] = False   # closed before the first sweep

        # nothing is put before a complete sweep: the site keeps reading unknown
        self.assertEqual(self.sender.send(store), 'no-complete-sweep')
        self.sweep()
        self.assertEqual(self.site.posts, [])
        self.assertEqual(self.sender.send(store, full=True), 'put')
        self.assertTrue(self.site.posts[-1]['seed'] and self.site.seeded)
        got = self.site.read(['proofs/a.lean', 'proofs/b.lean', 'statements/c.lean', 'reductions/d.lean',
                              'proofs/x149.lean', 'proofs/e.lean', 'proofs/h.lean'])
        self.assertEqual(got['proofs/a.lean'], ledger.iso_ms(now - 3 * H))
        self.assertEqual(got['proofs/b.lean'], ledger.iso_ms(now - 3 * H))     # the earliest of PRs 1 and 2
        self.assertEqual(self.site.rows['proofs/b.lean']['pr'], 1)
        self.assertEqual(got['statements/c.lean'], ledger.iso_ms(now - 2 * H))
        self.assertIsNotNone(got['reductions/d.lean'])                          # a draft counts
        self.assertIsNotNone(got['proofs/x149.lean'])                           # overflow files read
        self.assertIsNotNone(got['proofs/e.lean'])                              # every change type
        self.assertIsNone(got['proofs/h.lean'])
        self.assertNotIn('README.md', self.site.rows)
        self.assertEqual(store('SELECT count(*) FROM merger_handoff.pr_ingest_pending;'), '0')   # no blob claimed

        # changes after the sweep: a new PR, a reopened one, a push adding a path to an old PR, a closed PR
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
        self.assertEqual(ingest.timestamp(json.loads(store(ingest.STATE))['through_at']), claim)
        self.assertGreater(claim, before)
        self.assertNotEqual(store('SELECT merger_handoff.pr_ingest_through();'), '')   # fresh for 039's readers
        self.assertEqual(self.sender.send(store), 'put')
        self.assertFalse(self.site.posts[-1]['seed'])
        got = self.site.read(['proofs/a.lean', 'proofs/f.lean', 'proofs/g.lean', 'proofs/h.lean'])
        self.assertEqual(got['proofs/f.lean'], ledger.iso_ms(self.gh.prs[6]['created']))
        self.assertEqual(got['proofs/a.lean'], ledger.iso_ms(now - 3 * H))    # PR 1 closed, not proven yet: kept
        # r8 (P1-9): a path pushed to PR 2 after it was seen without it is filed at the earliest the push can have
        # been (the previous listing - 120 s), not backdated to PR 2's createdAt; never later than the push
        self.assertGreater(ingest.timestamp(got['proofs/g.lean']), now - 2 * H)
        self.assertLessEqual(ingest.timestamp(got['proofs/g.lean']), t)
        self.assertEqual(got['proofs/h.lean'], ledger.iso_ms(now - 5 * H))    # reopened: its own createdAt
        self.assertLess((ledger.utc_now() - self.site.through).total_seconds(), 60)

        # the sweep completes: PR 1 is no longer listed, but it is HELD (finding 3) until its state is read
        self.sweep()
        self.sender.send(store, full=True)
        self.assertEqual(self.holder('proofs/a.lean'), 1)
        self.assertEqual(self.site.rows['proofs/a.lean']['pr'], 1)
        self.assertEqual(self.confirm(), [])                                    # GitHub: CLOSED, read now
        self.assertEqual(self.holder('proofs/a.lean'), 1)                      # r8: held until a later catch-up
        self.assertEqual(self.settle(), [1])
        time.sleep(1.1)
        self.assertIsNotNone(self.catch_up())
        self.assertEqual(self.sender.send(store), 'put')
        got = self.site.read(['proofs/a.lean', 'proofs/b.lean', 'proofs/z.lean'])
        self.assertEqual(got['proofs/a.lean'], ledger.iso_ms(self.gh.prs[6]['created']))
        self.assertEqual(self.site.rows['proofs/a.lean']['pr'], 6)
        self.assertEqual(got['proofs/b.lean'], ledger.iso_ms(now - 2 * H))
        self.assertIsNone(got['proofs/z.lean'])
        self.assertIsNone(self.site.rows['proofs/z.lean']['pr'])
        self.assertGreater(self.checked, 3)
        throughs = [ingest.timestamp(p['through_at']) for p in self.site.posts if p.get('final')]
        self.assertEqual(throughs, sorted(throughs))

    def test_merged_pr_is_held_until_the_sites_main_has_it_never_by_timeout(self):
        # finding 3: main_sync can lag; a merged PR stays a barrier until the site's main has its merge commit.
        # r8 (P1-4): never released by a timeout; 45 min after mergedAt without the proof the ledger reads unknown
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [('proofs/b.lean', 'ADDED')])
        self.gh.add(3, now - H, [('proofs/c.lean', 'ADDED')])
        self.sweep()
        self.sender.send(store, full=True)
        for n, oid in ((1, 'a' * 40), (2, 'b' * 40)):
            self.gh.prs[n].update(open=False, merged=True, merged_at=now, merge_oid=oid, updated=now)
        time.sleep(1.1)
        self.sweep()
        self.assertEqual(self.confirm(), [])
        self.assertEqual(self.sender.send(store, full=True), 'put')
        self.assertEqual((self.holder('proofs/a.lean'), self.holder('proofs/b.lean')), (1, 2))
        self.assertEqual(self.confirm(clock=lambda: now + 44 * M), [])              # 44 min: still held
        self.site.main_sha = 'd' * 40
        self.sender.send(store, full=True)
        self.assertEqual(self.sender.site_main, 'd' * 40)
        self.assertEqual(self.confirm(clock=lambda: now + 44 * M), [])              # the site's main lacks both
        self.ancestry.add(('a' * 40, 'd' * 40))
        self.landed.add(1)
        self.assertEqual(self.confirm(clock=lambda: now + 44 * M), [1])             # the site's main has PR 1
        self.assertEqual(self.sender.send(store), 'put')
        self.assertIsNone(self.site.rows['proofs/a.lean']['pr'])
        self.assertEqual(self.site.rows['proofs/b.lean']['pr'], 2)
        self.landed.add(2)
        # r8 (P1-4): 45 min without the proof does NOT release; the ledger reads unknown (no put) instead
        self.assertEqual(self.confirm(clock=lambda: now + 46 * M), [])
        self.assertEqual(self.holder('proofs/b.lean'), 2)
        self.assertEqual([h['reason'] for h in ledger.store_view(store, now + 46 * M)[2]], ['merged-unproven'])
        late = ledger.Sender(self.site, clock=lambda: ledger.utc_now() + 46 * M)
        self.assertEqual(late.send(store), 'hidden')
        self.ancestry.add(('b' * 40, 'd' * 40))
        self.landed.add(2)
        self.assertEqual(self.confirm(clock=lambda: now + 46 * M), [2])             # the proof, at last
        self.sender.send(store)
        self.assertIsNone(self.site.rows['proofs/b.lean']['pr'])
        self.assertEqual(self.site.rows['proofs/c.lean']['pr'], 3)
        rows = json.loads(store("SELECT json_agg(json_build_object('pr', pr, 'state', state, 'merge_oid', merge_oid) "
                                'ORDER BY pr) FROM merger_handoff.pr_ingest_gone;'))
        self.assertEqual(rows, [dict(pr=1, state='MERGED', merge_oid='a' * 40),
                                dict(pr=2, state='MERGED', merge_oid='b' * 40)])

    def test_retargeted_and_reopened_prs_never_drop(self):
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [('proofs/b.lean', 'ADDED')])
        self.sweep()
        self.sender.send(store, full=True)
        # PR 1 retargeted to another branch (open, no longer in the main listing); PR 2 closed
        self.gh.prs[1].update(base='dev', updated=now)
        self.gh.prs[2].update(open=False, updated=now)
        time.sleep(1.1)
        self.sweep()
        self.assertEqual(self.confirm(), [])
        self.assertEqual(self.settle(), [2])
        self.sender.send(store, full=True)
        self.assertEqual(self.site.rows['proofs/a.lean']['pr'], 1)                  # retargeted: held
        self.assertIsNone(self.site.rows['proofs/b.lean']['pr'])
        self.assertEqual(self.confirm(clock=lambda: now + 3 * H), [])               # read again later: still OPEN
        store("UPDATE merger_handoff.pr_ingest_gone SET checked_at = checked_at - interval '1 hour';")
        self.assertEqual(self.confirm(), [])
        self.assertEqual(self.holder('proofs/a.lean'), 1)
        # PR 2 reopened: the catch-up lists it again; its old release no longer applies
        time.sleep(1.1)
        self.gh.prs[2].update(open=True, updated=ledger.utc_now())
        time.sleep(1.1)
        self.assertIn(2, self.catch_up()[1])
        self.assertEqual(self.sender.send(store), 'put')
        self.assertEqual(self.site.rows['proofs/b.lean']['pr'], 2)
        self.assertEqual(self.site.rows['proofs/b.lean']['filing_at'], ledger.iso_ms(now - 2 * H))
        # closed again: held again until a NEW reading (the old CLOSED row was for another observed_at)
        self.gh.prs[2].update(open=False, updated=ledger.utc_now())
        time.sleep(1.1)
        self.sweep()
        self.assertEqual(self.holder('proofs/b.lean'), 2)
        self.assertEqual(self.confirm(), [])
        self.assertEqual(self.settle(), [2])
        self.assertIsNone(self.holder('proofs/b.lean'))
        self.assertEqual(self.holder('proofs/a.lean'), 1)

    def test_vanished_pr_github_cannot_read_stays_held(self):
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [('proofs/b.lean', 'ADDED')])
        self.sweep()
        self.sender.send(store, full=True)
        self.gh.prs[1]['open'] = False
        self.gh.prs[2]['open'] = False
        time.sleep(1.1)
        self.sweep()
        del self.gh.prs[1]   # the state query errors for PR 1 (NOT_FOUND): its batch is read one by one
        self.assertEqual(self.confirm(), [])
        self.assertEqual(self.settle(), [2])
        self.assertEqual(self.holder('proofs/a.lean'), 1)
        self.assertEqual(store("SELECT state FROM merger_handoff.pr_ingest_gone WHERE pr = 1;"), 'UNKNOWN')

    def test_a_lost_catch_up_answer_forces_a_seed(self):
        # finding 2: the last catch-up write commits rows and watermark, then the call raises. r6 then put the new
        # watermark with an empty dirty set: the site read the new PR's path as free under a through_at past it.
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.sender.send(store, full=True), 'put')
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.add(2, t.replace(microsecond=0), [('proofs/n.lean', 'ADDED')], updated=t)
        time.sleep(2.2)

        def lossy(query, **kw):
            out = store(query, **kw)
            if '$ledger$' in query:
                raise RuntimeError('connection lost after COMMIT')
            return out
        with self.assertRaises(RuntimeError):
            self.catch_up(db=lossy)
        self.assertEqual(self.sender.dirty, set())                        # the answer (PR 2) never came back
        self.assertGreater(ingest.timestamp(json.loads(store(ingest.STATE))['through_at']), t)   # but it committed
        self.assertEqual(self.sender.send(store), 'put')                  # the invariant is checked on every post
        self.assertTrue(self.site.posts[-1]['seed'])
        self.assertEqual(self.site.rows['proofs/n.lean']['pr'], 2)

    def test_too_many_files_recovery_files_every_path_at_pr_creation(self):
        # finding 4: a PR first unreadable (3,001 files: hidden, nothing put) that is later read in full files every
        # path at its createdAt, not when the paths were first seen
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [(f'proofs/y{i}.lean', 'ADDED') for i in range(3001)])
        self.sweep()
        self.assertEqual(self.sender.send(store, full=True), 'hidden')
        self.assertEqual(self.site.posts, [])
        time.sleep(1.1)
        self.gh.prs[2].update(files=[('proofs/y1.lean', 'ADDED'), ('proofs/late.lean', 'ADDED')],
                              updated=ledger.utc_now(), head='9' * 40)
        time.sleep(2.2)
        self.assertEqual(self.catch_up()[1], [2])
        self.assertEqual(self.sender.send(store), 'put')
        for path in ('proofs/y1.lean', 'proofs/late.lean'):
            self.assertEqual(self.site.rows[path]['filing_at'], ledger.iso_ms(now - 2 * H))
        self.assertNotIn('proofs/y7.lean', self.site.rows)   # never recorded: the PR was too large to list

    def test_held_pr_with_unknown_files_blocks_every_put(self):
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [(f'proofs/y{i}.lean', 'ADDED') for i in range(3001)])
        self.sweep()
        self.assertEqual(self.sender.send(store, full=True), 'hidden')
        self.gh.prs[2]['open'] = False
        time.sleep(1.1)
        self.sweep()
        self.assertEqual(self.sender.send(store, full=True), 'hidden')   # vanished but not read yet: still hidden
        self.assertEqual(self.confirm(), [])
        self.assertEqual(self.settle(), [2])
        self.assertEqual(self.sender.send(store, full=True), 'put')

    def test_sweep_ends_at_the_catch_up_margin(self):
        # finding 5: 040's complete sweep sets through_at = scan_started (whole second) - 120 s (039: 5 s)
        self.gh.add(1, self.now() - H, [('proofs/a.lean', 'ADDED')])
        state = json.loads(store(ingest.STATE))
        state = json.loads(store(f"SELECT merger_handoff.pr_ingest_begin({state['generation']});"))
        self.assertEqual(ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager,
                                           MAIN)[0], 'complete')
        started = ingest.timestamp(state['scan_started'])
        through = ingest.timestamp(json.loads(store(ingest.STATE))['through_at'])
        self.assertEqual(through, started.replace(microsecond=0) - timedelta(seconds=120))

    def test_hidden_open_pr_blocks_every_put(self):
        now = self.now()
        self.gh.add(1, now - H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - H + M, [(f'proofs/y{i}.lean', 'ADDED') for i in range(3001)])
        self.sweep()
        self.assertEqual(self.sender.send(store, full=True), 'hidden')
        self.assertEqual(self.site.posts, [])

    # --- pr-ingest r8: the reconciled review of r7 (these fail on r7's tools/pr_ledger.py and 040) -------------------
    def test_p1_1_a_pr_opened_and_merged_between_catch_ups_is_held(self):
        # r7's catch-up listed OPEN PRs only: a PR that opened and merged between two polls was never recorded,
        # and its path read as free while the site's main did not have the merge yet
        now = self.now()
        self.gh.add(1, now - H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.sender.send(store, full=True), 'put')
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.add(9, t.replace(microsecond=0), [('proofs/m.lean', 'ADDED')], updated=t)
        self.gh.merge(9, t, 'c' * 40)   # never listed open: merged before the next catch-up
        time.sleep(2.2)
        got = self.catch_up()           # the invariant (site main lacks the merge) is checked on every post
        self.assertIn(9, got[1])
        self.assertEqual(self.sender.send(store), 'put')
        self.assertEqual(self.site.rows['proofs/m.lean']['pr'], 9)
        self.assertEqual(store('SELECT state FROM merger_handoff.pr_ingest_gone WHERE pr = 9;'), 'MERGED')
        time.sleep(1.1)
        self.assertNotIn(9, self.catch_up()[1])   # recorded once: a later listing does not reset the hold
        self.site.main_sha = 'd' * 40
        self.sender.send(store, full=True)
        self.ancestry.add(('c' * 40, 'd' * 40))
        self.landed.add(9)
        self.assertEqual(self.confirm(), [9])
        self.sender.send(store)
        self.assertIsNone(self.site.rows['proofs/m.lean']['pr'])

    def test_p1_3_a_closed_reading_of_a_pr_that_already_reopened_never_releases_it(self):
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [('proofs/b.lean', 'ADDED')])
        self.sweep()
        self.sender.send(store, full=True)
        self.gh.prs[1].update(open=False, updated=now)
        time.sleep(1.1)
        self.sweep()                                   # the complete sweep does not list PR 1
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.prs[1].update(open=True, updated=t)    # reopened ...
        self.gh.stale_state[1] = 'CLOSED'              # ... but the state read still answers CLOSED (lag)
        self.confirm()
        self.assertEqual(self.holder('proofs/a.lean'), 1)   # r7: released here, though PR 1 is open again
        time.sleep(1.1)
        self.assertIn(1, self.catch_up()[1])           # listed again: the CLOSED reading no longer applies
        self.assertEqual(self.confirm(), [])
        self.assertEqual(self.sender.send(store), 'put')
        self.assertEqual(self.site.rows['proofs/a.lean']['pr'], 1)
        # closed for real: released once a catch-up after the reading did not list it
        del self.gh.stale_state[1]
        self.gh.prs[1].update(open=False, updated=ledger.utc_now())
        time.sleep(1.1)
        self.sweep()
        self.assertEqual(self.confirm(), [])
        self.assertEqual(self.holder('proofs/a.lean'), 1)
        self.assertEqual(self.settle(), [1])
        self.assertIsNone(self.holder('proofs/a.lean'))

    def test_p1_6_040_over_an_older_store_needs_a_fresh_sweep(self):
        # a store recorded before r8's 040 (039 alone, or r7's 040): nothing of it may be built on
        now = self.now()
        self.gh.add(1, now - H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        store('UPDATE merger_handoff.pr_ingest_path SET filing_at = clock_timestamp();')   # r6-era discovery time
        store('DROP TABLE IF EXISTS merger_handoff.pr_ingest_ledger;')   # as before r8's 040
        subprocess.run(PSQL + ['-f', str(ROOT / 'supabase/pending-review/040_pr_ledger_holds.sql')],
                       env=database_environment(), check=True, capture_output=True, timeout=60)
        sender = ledger.Sender(self.site)   # the next run
        self.assertEqual(sender.send(store, full=True), 'no-complete-sweep')
        self.assertEqual(self.site.posts, [])
        self.assertIsNone(json.loads(store(ingest.STATE))['through_at'])
        self.assertIsNone(ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN))
        self.assertEqual(store('SELECT count(*) FROM merger_handoff.pr_ingest_path a '
                               'JOIN merger_handoff.pr_ingest_pr r USING (pr) WHERE a.filing_at <> r.created_at;'), '0')
        self.sweep()                        # a sweep that began after 040
        self.assertEqual(sender.send(store, full=True), 'put')
        self.assertEqual(self.site.read(['proofs/a.lean'])['proofs/a.lean'], ledger.iso_ms(now - H))

    def test_p1_9_a_path_pushed_later_is_filed_at_its_push_not_the_prs_creation(self):
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.sender.send(store, full=True)
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.prs[1]['files'].append(('proofs/late.lean', 'ADDED'))
        self.gh.prs[1].update(updated=t, head='e' * 40)
        self.added[(1, 'proofs/late.lean')] = t
        time.sleep(2.2)
        self.assertEqual(self.catch_up()[1], [1])
        self.assertEqual(self.sender.send(store), 'put')
        filed = ingest.timestamp(self.site.rows['proofs/late.lean']['filing_at'])
        self.assertGreater(filed, now - 3 * H)              # r7: backdated to the PR's createdAt
        self.assertLessEqual(filed, t)                      # never later than the push
        self.assertEqual(self.site.rows['proofs/a.lean']['filing_at'], ledger.iso_ms(now - 3 * H))

    def test_held_merges_are_compared_in_turn(self):
        # smaller item: r7 compared the 10 lowest PR numbers every cycle; a later one was never compared
        now = self.now()
        for n in range(1, 6):
            self.gh.add(n, now - H, [(f'proofs/c{n}.lean', 'ADDED')])
        self.sweep()
        self.sender.send(store, full=True)
        for n in range(1, 6):
            self.gh.merge(n, now, f'{n:x}' * 40)
        time.sleep(1.1)
        self.sweep()
        self.assertEqual(self.confirm(), [])
        self.site.main_sha = 'd' * 40
        self.sender.send(store, full=True)
        self.ancestry.add(('5' * 40, 'd' * 40))
        self.landed.add(5)
        with patch.object(ledger, 'COMPARES', 2):
            got = [self.confirm(), self.confirm(), self.confirm()]
        self.assertEqual(got, [[], [], [5]])

    def test_catch_up_needs_a_complete_sweep(self):
        with self.assertRaises(RuntimeError):
            store(ledger.CATCHUP_SQL % ledger.literal(json.dumps(dict(main=MAIN, prs=[], through_at='2026-12-18T00:00:00Z'))))
        self.assertIsNone(self.catch_up())


if __name__ == '__main__':
    unittest.main()
