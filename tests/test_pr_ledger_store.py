"""PR ledger (listing only) end to end on a real 039 + 040 (r9): mocked GitHub and site, a local PostgreSQL.

Requires OMA_TEST_HANDOFF_DB=1, 028 + 039 + 040 (revision 3) applied, and a LOCAL fixture database (OMA_WRITER_PG_URL
unset): unlike tests/test_pr_ingest_store.py, which rolls each case back, the tool commits through psql, so every case
EMPTIES the 039/040 tables first. After every request to the site its copy is checked against GitHub's truth: no
path that an open PR (any base: a retargeted PR counts) or a merged PR whose final blob the site's usable main does
not have yet had at or before the site's through_at may read as "no open PR" (or as filed later than that path's push)
for a receipt received at or before that through_at. r13 policy: a closed PR holds nothing, and a reopened one is a
new hold (r14, review P1-1: filed no later than its reopen, which the oracle now checks; r13's did not).

The r9 tests (R8 review) also run against r8's tools and 040 (to show them failing there): the few helpers below that
differ between the two are the only compatibility code.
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
from test_pr_ledger import FakeGitHub, FakeSite, invalidated   # noqa: E402
from writer_admission import database_environment, store   # noqa: E402

PSQL = ['psql', '-XAtq', '-v', 'ON_ERROR_STOP=1']
R9 = hasattr(ledger, 'CONTRACT')   # False only when these tests are run against r8's tools (to show them failing)
R10 = getattr(ledger, 'CONTRACT', 0) >= 10   # False when run against r9's tools (to show r10's tests failing there)
R13 = hasattr(ledger, 'bootstrap_pending')   # False when run against r12's tools (to show r13's tests failing there)
R14 = hasattr(ledger, 'GEN_BEFORE')          # False when run against r13's tools (to show r14's tests failing there)
RESET = '''TRUNCATE merger_handoff.pr_ingest_pr CASCADE;
UPDATE merger_handoff.pr_ingest_state SET generation = 0, sweep = 0, complete_sweep = 0, cursor = NULL,
    scan_started = NULL, last_created = NULL, through_at = NULL, progress_at = NULL, failures = 0;
DO $r$ BEGIN
    IF to_regclass('merger_handoff.pr_ingest_ledger') IS NOT NULL THEN
        UPDATE merger_handoff.pr_ingest_ledger SET from_sweep = 1, applied_at = now() - interval '1 day';
        IF EXISTS (SELECT FROM pg_attribute WHERE attrelid = 'merger_handoff.pr_ingest_ledger'::regclass
                   AND attname = 'caught_up_sweep') THEN
            EXECUTE 'UPDATE merger_handoff.pr_ingest_ledger SET caught_up_sweep = 0';
        END IF;
        IF EXISTS (SELECT FROM pg_attribute WHERE attrelid = 'merger_handoff.pr_ingest_ledger'::regclass
                   AND attname = 'verified_main') THEN   -- r10
            EXECUTE 'UPDATE merger_handoff.pr_ingest_ledger SET verified_main = NULL, sweep_of = NULL, '
                    'sweep_listed_at = NULL';
        END IF;
        IF EXISTS (SELECT FROM pg_attribute WHERE attrelid = 'merger_handoff.pr_ingest_ledger'::regclass
                   AND attname = 'caught_up_through') THEN   -- r11
            EXECUTE 'UPDATE merger_handoff.pr_ingest_ledger SET caught_up_through = NULL';
        END IF;
        IF EXISTS (SELECT FROM pg_attribute WHERE attrelid = 'merger_handoff.pr_ingest_ledger'::regclass
                   AND attname = 'coverage_from') THEN   -- r12
            EXECUTE 'UPDATE merger_handoff.pr_ingest_ledger SET coverage_from = NULL';
        END IF;
        IF EXISTS (SELECT FROM pg_attribute WHERE attrelid = 'merger_handoff.pr_ingest_ledger'::regclass
                   AND attname = 'pace_site') THEN   -- sweep speed: the hourly pace
            EXECUTE 'UPDATE merger_handoff.pr_ingest_ledger SET pace_hour = NULL, pace_github = 0, pace_site = 0';
        END IF;
        IF EXISTS (SELECT FROM pg_attribute WHERE attrelid = 'merger_handoff.pr_ingest_ledger'::regclass
                   AND attname = 'pace_page_at') THEN   -- sweep speed r15: the next page's slot
            EXECUTE 'UPDATE merger_handoff.pr_ingest_ledger SET pace_page_at = NULL';
        END IF;
        IF EXISTS (SELECT FROM pg_attribute WHERE attrelid = 'merger_handoff.pr_ingest_ledger'::regclass
                   AND attname = 'main_tip') THEN   -- r15: the main-tip fence
            EXECUTE 'UPDATE merger_handoff.pr_ingest_ledger SET main_tip = NULL';
        END IF;
        IF EXISTS (SELECT FROM pg_attribute WHERE attrelid = 'merger_handoff.pr_ingest_ledger'::regclass
                   AND attname = 'rewind_hold') THEN   -- r16: the rewind hold
            EXECUTE 'UPDATE merger_handoff.pr_ingest_ledger SET rewind_hold = false';
        END IF;
    END IF;
    IF to_regclass('merger_handoff.pr_ingest_path_040_backup') IS NOT NULL THEN
        TRUNCATE merger_handoff.pr_ingest_path_040_backup;
    END IF;
END $r$;'''
MAIN = 'f' * 40
H = timedelta(hours=1)
M = timedelta(minutes=1)
S = timedelta(seconds=1)
MIGRATION = ROOT / 'supabase/pending-review/040_pr_ledger_holds.sql'
ROLLBACK = ROOT / 'supabase/pending-review/040_pr_ledger_holds_rollback.sql'


def apply(path):
    subprocess.run(PSQL + ['-f', str(path)], env=database_environment(), check=True, capture_output=True, timeout=60)


@unittest.skipUnless(os.environ.get('OMA_TEST_HANDOFF_DB') == '1' and not os.environ.get('OMA_WRITER_PG_URL'),
                     'set OMA_TEST_HANDOFF_DB=1 (local fixture database only) for PostgreSQL tests')
class LedgerStoreTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if shutil.which('psql') is None:
            raise unittest.SkipTest('psql unavailable')
        want = ("SELECT to_regclass('merger_handoff.pr_ingest_ledger') IS NOT NULL AND EXISTS (SELECT FROM pg_attribute "
                "WHERE attrelid = to_regclass('merger_handoff.pr_ingest_ledger') AND attname = 'caught_up_sweep');"
                if R9 else "SELECT to_regclass('merger_handoff.pr_ingest_ledger') IS NOT NULL;")
        got = subprocess.run(PSQL, input=want, text=True, capture_output=True, env=database_environment(), timeout=8)
        if got.stdout.strip() != 't':
            raise unittest.SkipTest('039 + 040 (r9, revision 3) not applied')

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
        self.site.legacy = not R9
        self.site.after_post = self.invariant
        self.sender = self.new_sender()
        self.checked = 0
        self.added = {}       # (pr, path) -> when a path joined an existing PR
        self.unseen = set()   # PRs closed before the ledger ever listed them (r13: no longer an exemption)
        self.released = set()   # PRs an operator released (r13: no longer an exemption)
        self.reopened = {}      # PR -> when it was reopened (r13: held from when the ledger sees it reopened)
        self.ancestry = set()   # r8 only (its compare): (merge oid, site main) pairs

    def now(self):
        return ledger.utc_now().replace(microsecond=0)

    def new_sender(self, **kw):
        """A sender whose ancestry reads (r10) are GitHub's truth (FakeGitHub.ancestors)."""
        sender = ledger.Sender(self.site, **kw)
        sender.contains = self.gh.contains
        return sender

    # --- the truth ---------------------------------------------------------------------------------------------------
    def must_hold(self, number, path, site):
        """GitHub's truth: may PR `number` still land `path` on a main the site does not show? r13 policy: an open PR
        (one the listing shows: a reopen GitHub shows late is a new hold once shown); a closed PR holds nothing, so the
        r12 exemptions (a released PR, a PR closed before the ledger ever listed it) are gone."""
        p = self.gh.prs[number]
        if p['merged']:   # not on the site's main yet: neither its blob, nor (r10) its merge commit
            return (site.main_blobs.get(path) != self.gh.blob(number, path)
                    and not self.gh.contains(p['merge_oid'], site.main_sha))
        return p['open'] and number not in self.gh.invisible

    def invariant(self, site):
        paths = sorted({f for p in self.gh.prs.values() for f, _ in p['files'] if ingest.PATH.fullmatch(f)})
        got = site.read(paths, received_at=site.through)
        if got is None:
            return
        for number, p in self.gh.prs.items():
            for path, _ in p['files']:
                if not ingest.PATH.fullmatch(path) or not self.must_hold(number, path, site):
                    continue
                pushed = self.added.get((number, path), self.reopened.get(number, p['created']))
                if pushed > site.through:
                    continue
                self.assertIsNotNone(got[path], f'{path} (PR {number}) read as no open PR at {site.through}')
                # filed no later than the push (createdAt for the PR's first paths; r14, review P1-1: the reopen for a
                # reopened PR, whose filing r13 did not check); r12: or than the coverage start (no receipt before
                # it is read)
                self.assertLessEqual(ingest.timestamp(got[path]), max(pushed, site.since or pushed), path)
        self.checked += 1

    # --- the ledger's steps ------------------------------------------------------------------------------------------
    def send(self, full=False):
        return self.sender.send(store, full)

    def sweep(self):
        while True:
            answer, prs = ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN,
                                            **self.owner(r14=True))
            self.sender.dirty.update(prs)
            if answer == 'complete':
                return
            self.assertIn(self.send(), ('no-complete-sweep', 'not-caught-up', 'not-newer', 'put', 'hidden'))

    def owner(self, r14=False, sender=None):
        """r13 (P1-2): the sender learns which store claim its own catch-up moved (run_cycles passes it too); r14: the
        store generation around each of its writes (sweep pages and vanished-PR records too)."""
        return dict(owner=sender or self.sender) if (R14 if r14 else R13) else {}

    def catch_up(self, db=store):
        got = ledger.guarded(self.sender, 'catch-up', ledger.catch_up, self.root, 'o/r', ledger.LedgerBudget(),
                             self.gh, db, self.pager, MAIN, **self.owner())
        if got:
            self.sender.dirty.update(got[1])
        return got

    def read(self, clock=ledger.utc_now):
        """The vanished PRs: r9 read_vanished (by number, with files); r8 confirm_gone (states, compares)."""
        if R9:
            got = ledger.read_vanished(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, MAIN, clock,
                                       sleep=lambda s: None, **self.owner(r14=True))
        else:
            got = ledger.confirm_gone(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store,
                                      self.sender.fresh_main(), clock,
                                      contains=lambda repo, a, d, root, budget: (a, d) in self.ancestry,
                                      sleep=lambda s: None)
        self.sender.dirty.update(got)
        return sorted(got)

    def cycle(self, full=False):
        """What run() does after a complete sweep: a catch-up, the vanished PRs, then the put."""
        time.sleep(1.1)
        self.assertIsNotNone(self.catch_up())
        self.read()
        return self.send(full)

    def holder(self, path):
        return {r['path']: r['pr'] for r in ledger.ledger_rows(store)}.get(path)

    def release(self, number):
        """An operator's release (docs/pr-ledger-put.md section 8): only a closed PR, at its current observation."""
        store('UPDATE merger_handoff.pr_ingest_gone g SET released_at = now() FROM merger_handoff.pr_ingest_pr r '
              f"WHERE g.pr = {number} AND r.pr = g.pr AND r.observed_at = g.observed_at AND g.state = 'CLOSED';")
        self.released.add(number)

    def chunks(self):
        return [p for p in self.site.posts if 'gen' in p]

    # --- end to end -------------------------------------------------------------------------------------------------
    def test_ledger_end_to_end(self):
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED'), ('proofs/b.lean', 'ADDED'),
                                     ('proofs/z.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [('proofs/b.lean', 'MODIFIED'), ('statements/c.lean', 'ADDED')])
        self.gh.add(3, now - H, [('reductions/d.lean', 'ADDED')], draft=True)
        self.gh.add(4, now - 50 * M, [(f'proofs/x{i}.lean', 'ADDED') for i in range(150)])
        self.gh.add(5, now - 40 * M, [('README.md', 'MODIFIED'), ('proofs/e.lean', 'DELETED')])
        self.gh.add(7, now - 5 * H, [('proofs/h.lean', 'ADDED')])
        self.gh.prs[7]['open'] = False   # closed before the first sweep: the ledger never saw it
        self.unseen.add(7)

        # nothing is put before a complete sweep and a catch-up after it: the site is invalidated, reads unknown
        self.assertEqual(self.send(), 'no-complete-sweep')
        self.sweep()
        self.assertEqual(self.send(full=True), 'not-caught-up')
        self.assertEqual(self.chunks(), [])
        self.assertEqual(self.cycle(full=True), 'put')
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
        published = self.site.through

        # changes after the sweep: a new PR, a reopened one, a push adding a path to an old PR, a closed PR
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.add(6, t.replace(microsecond=0), [('proofs/a.lean', 'ADDED'), ('proofs/f.lean', 'ADDED')], updated=t)
        self.gh.prs[7].update(open=True, updated=t)
        self.unseen.discard(7)
        self.gh.prs[2]['files'].append(('proofs/g.lean', 'ADDED'))
        self.gh.prs[2].update(updated=t, head='e' * 40)
        self.added[(2, 'proofs/g.lean')] = t
        self.added[(7, 'proofs/h.lean')] = t
        self.gh.prs[1].update(open=False, updated=t)
        time.sleep(2.2)

        # a second sweep is under way (one page) when the catch-up runs: 039's sweep goes on after it
        self.pager.n = 2
        ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN,
                          **self.owner(r14=True))
        before = ingest.timestamp(json.loads(store(ingest.STATE))['through_at'])
        claim, prs = self.catch_up()
        self.assertEqual(sorted(prs), [1, 2, 6, 7])                          # r9: the closed PR 1 is read too
        self.assertEqual(json.loads(store(ingest.STATE))['complete_sweep'], 1)   # the second sweep is not done
        self.assertEqual(ingest.timestamp(json.loads(store(ingest.STATE))['through_at']), claim)
        self.assertGreater(claim, before)
        self.assertNotEqual(store('SELECT merger_handoff.pr_ingest_through();'), '')   # fresh for 039's readers
        self.assertEqual(self.send(), 'put')
        self.assertFalse(self.site.posts[-1]['seed'])
        got = self.site.read(['proofs/a.lean', 'proofs/f.lean', 'proofs/g.lean', 'proofs/h.lean'])
        self.assertEqual(got['proofs/f.lean'], ledger.iso_ms(self.gh.prs[6]['created']))
        self.assertEqual(got['proofs/a.lean'], ledger.iso_ms(self.gh.prs[6]['created']))   # r13: PR 1 closed: PR 6's
        # a path pushed to PR 2 after it was seen without it is filed at the earliest the push can have been, and
        # (r9, P1-7) not before the claim already published; never later than the push
        self.assertGreaterEqual(ingest.timestamp(got['proofs/g.lean']), published)
        self.assertLessEqual(ingest.timestamp(got['proofs/g.lean']), t)
        # PR 7, never seen before (closed before the first sweep), reopened: filed from the published claim on
        self.assertGreaterEqual(ingest.timestamp(got['proofs/h.lean']), published)
        self.assertLessEqual(ingest.timestamp(got['proofs/h.lean']), t)
        self.assertLess((ledger.utc_now() - self.site.through).total_seconds(), 60)

        # the sweep completes: PR 1 is no longer listed; r13 policy: closed, it holds nothing (r9-r12 held it until an
        # operator's release); nothing is put until a catch-up after the sweep has run
        self.sweep()
        self.assertEqual(self.send(full=True), 'not-caught-up')
        self.assertIsNone(self.site.read(['proofs/a.lean']))
        self.assertEqual(self.cycle(full=True), 'put')
        self.assertEqual(self.holder('proofs/a.lean'), 6)
        self.assertNotIn('proofs/z.lean', self.site.rows)
        self.assertEqual(store('SELECT state FROM merger_handoff.pr_ingest_gone WHERE pr = 1;'), 'CLOSED')
        self.release(1)                                  # (r13: changes nothing for a closed PR)
        self.assertEqual(self.send(full=True), 'put')
        got = self.site.read(['proofs/a.lean', 'proofs/b.lean', 'proofs/z.lean'])
        self.assertEqual(got['proofs/a.lean'], ledger.iso_ms(self.gh.prs[6]['created']))
        self.assertEqual(self.site.rows['proofs/a.lean']['pr'], 6)
        self.assertEqual(got['proofs/b.lean'], ledger.iso_ms(now - 2 * H))
        self.assertIsNone(got['proofs/z.lean'])
        self.assertGreater(self.checked, 3)

    def test_merged_pr_is_held_until_the_sites_usable_main_has_its_final_blobs(self):
        # main_sync can lag; a merged PR stays a barrier until the site's main has its final blobs. r9: the site
        # decides, on its own usable main; the sender never releases, never times out, never compares
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [('proofs/b.lean', 'ADDED')])
        self.gh.add(3, now - H, [('proofs/c.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        for n, oid in ((1, 'a' * 40), (2, 'b' * 40)):
            self.gh.merge(n, now, oid)
        time.sleep(1.1)
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        self.assertEqual((self.holder('proofs/a.lean'), self.holder('proofs/b.lean')), (1, 2))
        self.assertEqual(self.site.rows['proofs/a.lean']['blob'], self.gh.blob(1, 'proofs/a.lean'))
        self.assertTrue(self.site.rows['proofs/a.lean']['merged'])
        paths = ['proofs/a.lean', 'proofs/b.lean', 'proofs/c.lean']
        self.assertTrue(all(self.site.read(paths).values()))                   # the site's main lacks both
        self.site.main_blobs['proofs/a.lean'] = self.gh.blob(1, 'proofs/a.lean')   # main_sync brings PR 1
        got = self.site.read(paths)
        self.assertIsNone(got['proofs/a.lean'])                                 # freed by the site itself
        self.assertIsNotNone(got['proofs/b.lean'])
        late = self.new_sender(clock=lambda: ledger.utc_now() + 46 * M)
        self.assertEqual(late.send(store, full=True), 'put')                   # no 45-min rule: put as usual
        self.site.main_blobs['proofs/b.lean'] = self.gh.blob(2, 'proofs/b.lean')
        self.assertIsNone(self.site.read(paths)['proofs/b.lean'])
        self.assertEqual(self.site.read(paths)['proofs/c.lean'], ledger.iso_ms(now - H))
        rows = json.loads(store("SELECT json_agg(json_build_object('pr', pr, 'state', state, 'merge_oid', merge_oid) "
                                'ORDER BY pr) FROM merger_handoff.pr_ingest_gone;'))
        self.assertEqual(rows, [dict(pr=1, state='MERGED', merge_oid='a' * 40),
                                dict(pr=2, state='MERGED', merge_oid='b' * 40)])

    def test_retargeted_prs_hold_and_a_reopened_pr_is_filed_anew(self):
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [('proofs/b.lean', 'ADDED')])
        self.sweep()
        self.cycle(full=True)
        # PR 1 retargeted to another branch (open, no longer in the main listing); PR 2 closed
        self.gh.prs[1].update(base='dev', updated=now)
        self.gh.prs[2].update(open=False, updated=now)
        time.sleep(1.1)
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        self.assertEqual(self.site.rows['proofs/a.lean']['pr'], 1)                  # retargeted: held
        self.assertNotIn('proofs/b.lean', self.site.rows)                           # r13: closed: nothing held
        for _ in range(2):
            self.assertIn(self.cycle(), ('not-newer', 'put'))
        self.assertEqual((self.holder('proofs/a.lean'), self.holder('proofs/b.lean')), (1, None))
        # PR 2 reopened (a new hold, filed when the ledger sees it, never at its createdAt), then closed again
        claimed = self.site.through
        time.sleep(1.1)
        self.reopened[2] = ledger.utc_now()
        self.gh.prs[2].update(open=True, updated=self.reopened[2])
        time.sleep(1.1)
        self.assertIn(2, self.catch_up()[1])
        self.assertEqual(self.send(), 'put')
        self.assertGreater(ingest.timestamp(self.site.rows['proofs/b.lean']['filing_at']), claimed)
        self.gh.prs[2].update(open=False, updated=ledger.utc_now())
        time.sleep(1.1)
        self.sweep()
        self.cycle(full=True)
        self.assertEqual((self.holder('proofs/a.lean'), self.holder('proofs/b.lean')), (1, None))
        self.assertEqual(store("SELECT string_agg(state, ',' ORDER BY pr) FROM merger_handoff.pr_ingest_gone;"),
                         'OPEN,CLOSED')

    def test_a_lost_catch_up_answer_forces_a_seed(self):
        # finding 2: the last catch-up write commits rows and watermark, then the call raises. r6 then put the new
        # watermark with an empty dirty set: the site read the new PR's path as free under a through_at past it.
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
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
        self.assertEqual(self.send(), 'put')                              # the invariant is checked on every post
        self.assertTrue(self.site.posts[-1]['seed'])
        self.assertEqual(self.site.rows['proofs/n.lean']['pr'], 2)

    def test_too_many_files_recovery_files_every_path_at_pr_creation(self):
        # a PR first unreadable (3,001 files: hidden, nothing put) that is later read in full files every path at
        # its createdAt, not when the paths were first seen
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [(f'proofs/y{i}.lean', 'ADDED') for i in range(3001)])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'hidden')
        self.assertEqual(self.chunks(), [])
        time.sleep(1.1)
        self.gh.prs[2].update(files=[('proofs/y1.lean', 'ADDED'), ('proofs/late.lean', 'ADDED')],
                              updated=ledger.utc_now(), head='9' * 40)
        time.sleep(2.2)
        self.assertEqual(self.catch_up()[1], [2])
        self.assertEqual(self.send(), 'put')
        for path in ('proofs/y1.lean', 'proofs/late.lean'):
            self.assertEqual(self.site.rows[path]['filing_at'], ledger.iso_ms(now - 2 * H))
        self.assertNotIn('proofs/y7.lean', self.site.rows)   # never recorded: the PR was too large to list

    def test_a_pr_with_unknown_files_blocks_every_put_until_it_closes(self):
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [(f'proofs/y{i}.lean', 'ADDED') for i in range(3001)])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'hidden')
        self.gh.prs[2].update(open=False, updated=ledger.utc_now())
        time.sleep(1.1)
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')      # r13: closed, it holds nothing (r12: hidden until released)

    def test_sweep_ends_at_the_catch_up_margin(self):
        # 040's complete sweep sets through_at = scan_started (whole second) - 120 s (039: 5 s)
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
        self.assertEqual(self.cycle(full=True), 'hidden')
        self.assertEqual(self.chunks(), [])
        self.assertEqual([p for p in self.site.posts if 'probe' not in p], [invalidated('hidden')])

    def test_catch_up_needs_a_complete_sweep(self):
        with self.assertRaises(RuntimeError):
            store(ledger.RECORD_SQL % ledger.literal(json.dumps(dict(main=MAIN, prs=[], sweep=None,
                                                                     through_at='2026-12-18T00:00:00Z'))))
        self.assertIsNone(self.catch_up())

    # --- r8 review tests, kept ---------------------------------------------------------------------------------------
    def test_r8_p1_1_a_pr_opened_and_merged_between_catch_ups_is_held(self):
        now = self.now()
        self.gh.add(1, now - H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.add(9, t.replace(microsecond=0), [('proofs/m.lean', 'ADDED')], updated=t)
        self.gh.merge(9, t, 'c' * 40)   # never listed open: merged before the next catch-up
        time.sleep(2.2)
        got = self.catch_up()           # the invariant (site main lacks the merge) is checked on every post
        self.assertIn(9, got[1])
        self.assertEqual(self.send(), 'put')
        self.assertEqual(self.site.rows['proofs/m.lean']['pr'], 9)
        self.assertEqual(store('SELECT state FROM merger_handoff.pr_ingest_gone WHERE pr = 9;'), 'MERGED')
        time.sleep(1.1)
        self.assertNotIn(9, self.catch_up()[1])   # recorded final once: a later listing does not read it again
        self.site.main_blobs['proofs/m.lean'] = self.gh.blob(9, 'proofs/m.lean')
        self.assertIsNone(self.site.read(['proofs/m.lean'])['proofs/m.lean'])

    def test_r8_p1_6_040_over_an_older_store_needs_a_fresh_sweep(self):
        # a store recorded before r9's 040 (039 alone, r7's or r8's 040): nothing of it may be built on
        now = self.now()
        self.gh.add(1, now - H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        store('UPDATE merger_handoff.pr_ingest_path SET filing_at = clock_timestamp();')   # r6-era discovery time
        store('DROP TABLE IF EXISTS merger_handoff.pr_ingest_ledger;')   # as before 040
        apply(MIGRATION)
        sender = self.new_sender()   # the next run
        self.assertEqual(sender.send(store, full=True), 'no-complete-sweep')
        self.assertEqual(self.chunks(), [])
        self.assertIsNone(json.loads(store(ingest.STATE))['through_at'])
        self.assertIsNone(ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN))
        self.assertEqual(store('SELECT count(*) FROM merger_handoff.pr_ingest_path a '
                               'JOIN merger_handoff.pr_ingest_pr r USING (pr) WHERE a.filing_at <> r.created_at;'), '0')
        self.sweep()                        # a sweep that began after 040
        self.sender = sender
        self.assertEqual(self.cycle(full=True), 'put')
        self.assertEqual(self.site.read(['proofs/a.lean'])['proofs/a.lean'], ledger.iso_ms(now - H))

    def test_r8_p1_9_a_path_pushed_later_is_filed_at_its_push_not_the_prs_creation(self):
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.cycle(full=True)
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.prs[1]['files'].append(('proofs/late.lean', 'ADDED'))
        self.gh.prs[1].update(updated=t, head='e' * 40)
        self.added[(1, 'proofs/late.lean')] = t
        time.sleep(2.2)
        self.assertEqual(self.catch_up()[1], [1])
        self.assertEqual(self.send(), 'put')
        filed = ingest.timestamp(self.site.rows['proofs/late.lean']['filing_at'])
        self.assertGreater(filed, now - 3 * H)              # r7: backdated to the PR's createdAt
        self.assertLessEqual(filed, t)                      # never later than the push
        self.assertEqual(self.site.rows['proofs/a.lean']['filing_at'], ledger.iso_ms(now - 3 * H))

    # --- pr-ingest r9: PR-INGEST-R8-REVIEW.md (these fail on r8's tools/pr_ledger.py and 040) --------------------------
    def test_r9_p1_2_no_put_after_a_complete_sweep_until_a_catch_up_after_it_commits(self):
        now = self.now()
        self.gh.add(1, now - H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        light = lambda v: RuntimeError('502') if 'cursor' in v and 'field' not in v and 'number' not in v else None  # noqa
        self.gh.fail = light
        with self.assertRaises(RuntimeError):   # the catch-up after the sweep fails (r8 also took None / throttle)
            self.catch_up()
        self.assertNotEqual(self.send(full=True), 'put')       # r8: the seed went out anyway
        self.assertEqual(self.chunks(), [])
        self.assertIsNone(self.site.read(['proofs/a.lean']))
        self.assertNotEqual(self.new_sender().send(store, full=True), 'put')   # persisted: the next run too
        self.gh.fail = lambda v: None
        self.assertEqual(self.cycle(full=True), 'put')

    def test_r9_p1_3_a_push_just_before_the_merge_is_held(self):
        # r8: the vanished-PR reading recorded MERGED from the state alone; the catch-up then skipped the PR as
        # known merged, so a path pushed just before the merge was never recorded and read free while the site's
        # main lacked the merge
        now = self.now()
        self.gh.add(1, now - 2 * H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.prs[1]['files'].append(('proofs/b.lean', 'ADDED'))
        self.gh.prs[1].update(head='e' * 40)
        self.added[(1, 'proofs/b.lean')] = t
        self.gh.merge(1, t, 'c' * 40)
        time.sleep(1.1)
        self.sweep()                     # PR 1 is not listed: vanished
        self.read()                      # its state is read first ...
        time.sleep(1.1)
        self.assertIsNotNone(self.catch_up())   # ... then the catch-up (which lists it merged)
        self.send(full=True)             # the invariant: b.lean must be held (the site's main lacks the merge)
        self.assertEqual(self.holder('proofs/b.lean'), 1)
        self.assertEqual(self.site.rows['proofs/b.lean']['pr'], 1)

    def test_r9_p1_4_a_store_that_cannot_be_published_invalidates_the_site(self):
        # r8: a hidden PR (here: a push takes it over GitHub's file cap) put nothing, and the site went on reading
        # the old seed as known
        now = self.now()
        self.gh.add(1, now - H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        self.assertIsNotNone(self.site.read(['proofs/a.lean']))
        time.sleep(1.1)
        self.gh.prs[1].update(files=[(f'proofs/y{i}.lean', 'ADDED') for i in range(3001)], head='9' * 40,
                              updated=ledger.utc_now())
        time.sleep(2.2)
        self.assertIsNotNone(self.catch_up())
        self.send()
        self.assertIsNone(self.site.read(['proofs/a.lean']))   # unknown, not the old seed

    def test_r9_p1_4_a_merged_pr_is_freed_without_any_sender_step(self):
        # r8: only the sender released a merged PR (a compare against the mainSha of the last answer), and the
        # answer that carries mainSha came after confirm_gone: a merged PR could stay held for good
        now = self.now()
        self.gh.add(1, now - H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.cycle(full=True)
        self.gh.merge(1, now, 'a' * 40)
        time.sleep(1.1)
        self.sweep()
        self.cycle(full=True)
        self.site.main_sha, self.site.main_blobs = 'd' * 40, {'proofs/a.lean': self.gh.blob(1, 'proofs/a.lean')}
        self.ancestry.add(('a' * 40, 'd' * 40))
        self.assertIsNone(self.site.read(['proofs/a.lean'])['proofs/a.lean'])

    def test_r9_p1_5_a_reopen_is_held_from_when_the_listing_shows_it(self):
        # r8 released a CLOSED reading once a later catch-up did not list the PR; a reopen that GitHub shows late
        # (more than MARGIN), or a store clock ahead of the runner's, released a PR that was open again. r9-r12 held
        # every closed PR; r13 policy: a closed PR holds nothing, and a reopen is a new hold from when it is seen
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.cycle(full=True)
        self.gh.prs[1].update(open=False, updated=now)
        time.sleep(1.1)
        self.sweep()
        self.cycle(full=True)
        self.assertIsNone(self.holder('proofs/a.lean'))
        self.gh.prs[1].update(open=True, updated=ledger.utc_now())   # reopened ...
        self.gh.invisible.add(1)                                     # ... but the listing shows it late
        for _ in range(3):
            self.cycle()
            self.send(full=True)
        self.assertIsNone(self.holder('proofs/a.lean'))              # not seen yet: nothing held
        claimed = self.site.through
        self.gh.invisible.discard(1)
        self.reopened[1] = ledger.utc_now()
        self.gh.prs[1]['updated'] = self.reopened[1]
        time.sleep(1.1)
        self.assertEqual(self.cycle(), 'put')
        self.assertEqual(self.site.rows['proofs/a.lean']['pr'], 1)
        self.assertGreater(ingest.timestamp(self.site.rows['proofs/a.lean']['filing_at']), claimed)

    def test_r9_p1_6_a_merged_pr_is_released_only_on_the_sites_current_usable_main(self):
        # r8 released in the sender on a compare against a mainSha up to 10 min old (MAIN_FRESH); the site's main
        # could have moved (or gone unusable) since. r9: the site checks its own usable main at every read
        now = self.now()
        self.gh.add(1, now - H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.cycle(full=True)
        self.gh.push_main('d' * 40, 'e' * 40)          # main moves e -> d
        self.site.main_sha = 'd' * 40
        self.assertEqual(self.send(full=True), 'put')   # an answer with mainSha d (r8 keeps it 10 min)
        self.ancestry.add(('a' * 40, 'd' * 40))         # (r8's compare: d contains the merge)
        self.gh.merge(1, now, 'a' * 40)
        self.site.main_sha, self.site.main_blobs = 'e' * 40, {}   # the site's main is now e: without the merge
        time.sleep(1.1)
        self.sweep()
        got = self.cycle(full=True)                     # the invariant: a.lean must be held on main e
        read = self.site.read(['proofs/a.lean'])
        if R10:   # r10 (P1-8): e does not contain the verified main d (a rewind): the site reads unknown
            # (r15: and the run stops, exit 6: 'main-rewound' after the 'main-not-descendant' invalidate)
            self.assertIn(got, ('main-not-descendant', 'main-rewound'))
            self.assertEqual(self.site.posts[-1], invalidated('main-not-descendant'))
            self.assertIsNone(read)
        else:
            self.assertEqual(read['proofs/a.lean'], ledger.iso_ms(now - H))

    def test_r9_p1_7_no_retroactive_priority_and_a_re_added_path_is_filed_anew(self):
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED'), ('proofs/r.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        for _ in range(2):                              # the claim moves on past the listing that saw PR 1
            self.cycle()
        published = self.site.through
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.prs[1]['files'] = [('proofs/a.lean', 'ADDED'), ('proofs/n.lean', 'ADDED')]   # r.lean removed
        self.gh.prs[1].update(head='e' * 40, updated=t)
        self.added[(1, 'proofs/n.lean')] = t
        self.assertEqual(self.cycle(), 'put')
        # r8: filed at the PR's listing - 120 s, before a claim it had already published (retroactive priority)
        self.assertGreaterEqual(ingest.timestamp(self.site.rows['proofs/n.lean']['filing_at']), published)
        self.assertIsNone(self.site.rows['proofs/r.lean']['pr'])
        published = self.site.through
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.prs[1]['files'].append(('proofs/r.lean', 'ADDED'))   # re-added
        self.gh.prs[1].update(head='9' * 40, updated=t)
        self.added[(1, 'proofs/r.lean')] = t
        self.assertEqual(self.cycle(), 'put')
        filed = ingest.timestamp(self.site.rows['proofs/r.lean']['filing_at'])
        self.assertGreaterEqual(filed, published)        # r8: the first filing (createdAt) came back
        self.assertLessEqual(filed, t)

    def test_r9_p1_8_a_pr_the_by_number_read_cannot_return_is_never_an_absence(self):
        now = self.now()
        self.gh.add(1, now - H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - H, [('proofs/b.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.prs[2]['files'].append(('proofs/n.lean', 'ADDED'))
        self.gh.prs[2].update(head='e' * 40, updated=t)
        self.added[(2, 'proofs/n.lean')] = t
        self.gh.unreadable.add(2)                       # the by-number read answers null for PR 2
        time.sleep(2.2)
        try:
            self.catch_up()
        except RuntimeError:
            pass
        self.send()   # the invariant: n.lean cannot read free under a claim past its push
        self.assertLess(ingest.timestamp(json.loads(store(ingest.STATE))['through_at']), t)

    # --- P2 ----------------------------------------------------------------------------------------------------------
    def test_r9_p2_needs_040_refuses_a_role_without_the_grants(self):
        store("DO $$ BEGIN IF NOT EXISTS (SELECT FROM pg_roles WHERE rolname = 'pr_ledger_nogrant') THEN "
              'CREATE ROLE pr_ledger_nogrant; END IF; END $$;')
        store('GRANT USAGE ON SCHEMA merger_handoff TO pr_ledger_nogrant;')
        self.assertEqual(store(ledger.NEEDS_040), 't')
        self.assertEqual(store('SET ROLE pr_ledger_nogrant;\n' + ledger.NEEDS_040), 'f')   # r8: 't', then exit 5s
        if R9:
            self.assertEqual(store(ledger.REVISION_040), 't')
            store('UPDATE merger_handoff.pr_ingest_ledger SET revision = 2;')   # r8's 040: not usable by r9
            self.assertEqual(store(ledger.REVISION_040), 'f')
            store('UPDATE merger_handoff.pr_ingest_ledger SET revision = 3;')

    def test_r9_p2_040_abandons_a_sweep_in_flight_and_rollback_restores_filings(self):
        now = self.now()
        self.gh.add(1, now - H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - H + M, [('proofs/b.lean', 'ADDED')])
        self.sweep()
        time.sleep(1.1)
        self.assertIsNotNone(self.catch_up())   # r13 (P1-1): no ledger page before the bootstrap catch-up
        old = '2026-01-01 00:00:00+00'
        store(f"UPDATE merger_handoff.pr_ingest_path SET filing_at = '{old}';")   # the filings 040 will reset
        self.pager.n = 1
        ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN)   # in flight
        stale = json.loads(store(ingest.STATE))
        self.assertIsNotNone(stale['cursor'])
        store('DROP TABLE IF EXISTS merger_handoff.pr_ingest_ledger;')
        apply(MIGRATION)
        state = json.loads(store(ingest.STATE))
        self.assertEqual((state['cursor'], state['scan_started'], state['through_at']), (None, None, None))
        self.assertEqual(store('SELECT count(*) FROM merger_handoff.pr_ingest_path a JOIN merger_handoff.pr_ingest_pr r '
                               'USING (pr) WHERE a.filing_at <> r.created_at;'), '0')
        apply(ROLLBACK)
        self.assertEqual(store("SELECT count(*) FROM merger_handoff.pr_ingest_path "
                               f"WHERE filing_at = '{old}';"), '2')                 # r8: the reset stayed
        apply(MIGRATION)
        apply(MIGRATION)   # idempotent

    def test_r9_p2_040_waits_for_a_writer_in_flight_without_a_deadlock(self):
        # a writer holds the state row (as pr_ingest_page and the record block do) and then writes pr_ingest_pr.
        # r8's 040 took pr_ingest_pr (ALTER TABLE) before the state row: AB-BA, one of the two was killed
        store('DROP TABLE IF EXISTS merger_handoff.pr_ingest_ledger;')   # 040's first application
        writer = subprocess.Popen(PSQL, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                  text=True, env=database_environment())
        writer.stdin.write('BEGIN;\nSELECT 1 FROM merger_handoff.pr_ingest_state WHERE singleton FOR UPDATE;\n')
        writer.stdin.flush()
        time.sleep(0.5)
        migration = subprocess.Popen(PSQL + ['-f', str(MIGRATION)], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                     text=True, env=database_environment())
        time.sleep(1.5)
        out, err = writer.communicate('UPDATE merger_handoff.pr_ingest_pr SET draft = draft WHERE false;\nCOMMIT;\n',
                                      timeout=60)
        m_out, m_err = migration.communicate(timeout=60)
        self.assertEqual((writer.returncode, migration.returncode), (0, 0), err + m_err)
        self.assertNotIn('deadlock', err + m_err)


    # --- r9 review (r10) -----------------------------------------------------------------------------------------
    def test_r10_p1_3_a_database_clock_ahead_of_the_runner_claims_nothing_unlisted(self):
        # the database's clock runs 10 min ahead of the runner's (and GitHub's). r9: the sweep's tail came from
        # scan_started (the database's clock), so the watermark sat 8 min in the future: the catch-up listed nothing
        # updated before it, and a PR opened after the sweep was never read while the claim (runner - margin)
        # passed it. r10: every bound is certified (min of the two clocks)
        skew = timedelta(minutes=10)
        slow = lambda: ledger.utc_now() - skew   # noqa: E731
        self.site.clock = slow
        self.sender = self.new_sender(clock=slow)
        now = slow().replace(microsecond=0)
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        while True:
            answer, prs = ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager,
                                            MAIN, clock=slow, **self.owner(r14=True))
            self.sender.dirty.update(prs)
            if answer == 'complete':
                break

        def cycle():
            time.sleep(1.1)
            got = ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN,
                                  clock=slow, **self.owner())
            if got:
                self.sender.dirty.update(got[1])
            self.sender.dirty.update(ledger.read_vanished(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store,
                                                          MAIN, slow, sleep=lambda s: None, **self.owner(r14=True)))
            return self.sender.send(store, full=True)
        self.assertEqual(cycle(), 'put')
        t = slow()
        self.gh.add(2, t.replace(microsecond=0), [('proofs/b.lean', 'ADDED')], updated=t)
        for _ in range(3):
            cycle()
        self.assertLess(ingest.timestamp(json.loads(store(ingest.STATE))['through_at']), slow())
        self.assertGreater(self.site.through, t)
        self.assertEqual(self.site.read(['proofs/b.lean'])['proofs/b.lean'], ledger.iso_ms(t.replace(microsecond=0)))

    def test_r10_p1_5_merges_in_the_same_second_with_different_blobs_stay_held(self):
        # PR 2 then PR 1 merge in the same second (mergedAt is whole seconds): main's final blob is PR 1's. r9 took
        # the blob of the higher PR number (2): a site main synced between the two merges (PR 2's blob, without
        # PR 1's merge) read a.lean free while PR 1 could still land it
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'MODIFIED')])
        self.gh.add(2, now - 2 * H, [('proofs/a.lean', 'MODIFIED')])
        self.sweep()
        self.cycle(full=True)
        self.gh.merge(2, now, '2' * 40)
        self.gh.merge(1, now, '1' * 40)
        self.gh.push_main('2' * 40, 'e' * 40)
        self.site.main_sha, self.site.main_blobs = '2' * 40, {'proofs/a.lean': self.gh.blob(2, 'proofs/a.lean')}
        time.sleep(1.1)
        self.sweep()
        self.cycle(full=True)                              # (the invariant runs after every post)
        self.assertIsNotNone(self.site.read(['proofs/a.lean'])['proofs/a.lean'])
        self.gh.push_main('1' * 40, '2' * 40)               # the site syncs past PR 1's merge too
        self.site.main_sha, self.site.main_blobs = '1' * 40, {'proofs/a.lean': self.gh.blob(1, 'proofs/a.lean')}
        self.cycle()
        self.assertIsNone(self.site.read(['proofs/a.lean'])['proofs/a.lean'])

    def test_r10_p1_6_a_rename_holds_its_old_path_too(self):
        # GraphQL's files{path changeType} gives a rename's new path only; landing it deletes the old one. r9 never
        # held the old path
        now = self.now()
        self.gh.add(1, now - H, [('proofs/new.lean', 'RENAMED'), ('proofs/c.lean', 'ADDED')],
                    renamed={'proofs/new.lean': 'proofs/old.lean'})
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        got = self.site.read(['proofs/old.lean', 'proofs/new.lean', 'proofs/c.lean'])
        self.assertEqual(got, {p: ledger.iso_ms(now - H) for p in ('proofs/old.lean', 'proofs/new.lean',
                                                                    'proofs/c.lean')})
        self.gh.merge(1, now, 'a' * 40)                    # merged: the old path is absent at the merge commit
        time.sleep(1.1)
        self.sweep()
        self.cycle(full=True)
        self.assertEqual((self.site.rows['proofs/old.lean']['merged'], self.site.rows['proofs/old.lean']['blob']),
                         (True, None))

    def test_r10_p1_7_a_pr_opened_and_closed_between_two_catch_ups_is_recorded_closed(self):
        # r9 skipped a closed PR the store had never seen (0 reads): its path read free, and a reopen could land it.
        # r13 policy: closed, it holds nothing, but it is recorded closed (a reopen is then a new hold)
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.cycle(full=True)
        t = ledger.utc_now()
        self.gh.add(2, t.replace(microsecond=0), [('proofs/b.lean', 'ADDED')], updated=t)
        self.gh.prs[2].update(open=False, updated=t)
        time.sleep(1.1)
        self.cycle()
        self.assertIsNone(self.site.rows.get('proofs/b.lean', {}).get('pr'))
        self.assertEqual(store('SELECT state FROM merger_handoff.pr_ingest_gone WHERE pr = 2;'), 'CLOSED')

    def test_r10_p1_7_a_released_pr_that_reopens_is_held_again_with_new_filings(self):
        # r9 kept a released PR's old filing when it reopened (ON CONFLICT ... WHERE absent_at IS NOT NULL): a path
        # free while released got a filing from before the claims that covered it (retroactive priority)
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.cycle(full=True)
        self.gh.prs[1].update(open=False, updated=ledger.utc_now())
        time.sleep(1.1)
        self.cycle()
        self.release(1)
        self.assertEqual(self.send(full=True), 'put')
        self.assertIsNone(self.site.read(['proofs/a.lean'])['proofs/a.lean'])   # released: free
        claimed = self.site.through
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.prs[1].update(open=True, updated=t)
        self.released.discard(1)
        self.added[(1, 'proofs/a.lean')] = t   # (the truth: it may land a.lean again from its reopening on)
        time.sleep(1.1)
        self.cycle()
        got = self.site.read(['proofs/a.lean'])['proofs/a.lean']
        self.assertIsNotNone(got)
        self.assertGreater(ingest.timestamp(got), claimed)

    def test_r10_p1_8_a_rewound_site_main_reads_unknown(self):
        # PR 1 merged 2 h ago, before the store's first sweep (outside the bootstrap lookback): never recorded. The
        # site's main d has it. Then main is rewound to e (without the merge): r9 read a.lean free on main e
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.merge(1, now - 2 * H, 'a' * 40)
        self.gh.push_main('d' * 40, 'e' * 40, 'a' * 40)
        self.site.main_sha, self.site.main_blobs = 'd' * 40, {'proofs/a.lean': self.gh.blob(1, 'proofs/a.lean')}
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        self.assertIsNone(self.site.read(['proofs/a.lean'])['proofs/a.lean'])   # landed on main d
        self.site.main_sha, self.site.main_blobs = 'e' * 40, {}                 # rewound
        self.cycle(full=True)                                                    # (the invariant runs after posts)
        self.assertIsNone(self.site.read(['proofs/a.lean']))                    # unknown, never free
        self.site.main_sha = 'd' * 40                                            # main forward again: known
        if hasattr(ledger, 'QUIET'):   # r18 (Neon P2): main-not-descendant set the rewind hold: still unknown
            self.assertEqual(store('SELECT rewind_hold FROM merger_handoff.pr_ingest_ledger;'), 't')
            self.assertEqual(self.cycle(full=True), 'rewind-hold')
            self.assertIsNone(self.site.read(['proofs/a.lean']))
            store('UPDATE merger_handoff.pr_ingest_ledger SET rewind_hold = false WHERE singleton;')   # the operator
        self.assertEqual(self.cycle(full=True), 'put')

    def test_r10_p1_9_a_merged_pr_retires_once_the_sites_main_contains_its_merge(self):
        # a later commit without a PR (a landing batch) changes a.lean before the site syncs: r9 held a.lean for
        # good (the site's blob never matches the merge's)
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.cycle(full=True)
        self.gh.merge(1, now, 'a' * 40)
        time.sleep(1.1)
        self.sweep()
        self.cycle(full=True)
        self.assertTrue(self.site.rows['proofs/a.lean']['merged'])
        self.gh.push_main('c' * 40, 'e' * 40, 'a' * 40)
        self.site.main_sha, self.site.main_blobs = 'c' * 40, {'proofs/a.lean': 'f' * 40}
        self.cycle()
        self.assertIsNone(self.site.read(['proofs/a.lean'])['proofs/a.lean'])
        self.assertEqual(store('SELECT retired_main FROM merger_handoff.pr_ingest_gone WHERE pr = 1;'), 'c' * 40)

    def test_r10_p1_9_an_open_pr_never_inherits_a_retired_merged_prs_filing(self):
        # r9: bool_and(merged) false with an open PR beside the merged one, so the row kept the merged PR's older
        # filing for good (a false earlier_pr for receipts between the two)
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - H, [('proofs/a.lean', 'MODIFIED')])
        self.sweep()
        self.cycle(full=True)
        self.gh.merge(1, now, 'a' * 40)
        time.sleep(1.1)
        self.sweep()
        self.cycle(full=True)
        self.assertEqual(self.site.rows['proofs/a.lean']['filing_at'], ledger.iso_ms(now - 3 * H))   # not landed
        self.gh.push_main('c' * 40, 'e' * 40, 'a' * 40)
        self.site.main_sha, self.site.main_blobs = 'c' * 40, {'proofs/a.lean': self.gh.blob(1, 'proofs/a.lean')}
        self.cycle()
        self.assertEqual(self.site.read(['proofs/a.lean'])['proofs/a.lean'], ledger.iso_ms(now - H))   # PR 2's

    def test_r10_p1_9_a_merged_pr_over_the_file_cap_blocks_only_until_it_retires(self):
        # r9: a merged too-many-files PR was hidden for good: the ledger stayed unknown forever
        now = self.now()
        self.gh.add(1, now - H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(3, now - 2 * H, [(f'proofs/x{i}.lean', 'ADDED') for i in range(ledger.LIST_FILES + 1)])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'hidden')
        self.gh.merge(3, now, '3' * 40)
        time.sleep(1.1)
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'hidden')
        self.gh.push_main('c' * 40, 'e' * 40, '3' * 40)
        self.site.main_sha = 'c' * 40
        self.assertEqual(self.cycle(full=True), 'put')
        self.assertEqual(self.site.read(['proofs/a.lean'])['proofs/a.lean'], ledger.iso_ms(now - H))

    def test_r10_p1_9_a_seed_carries_only_held_paths(self):
        # r9's seeds carried a null row for every path ever recorded (they grew without bound); contract 10's seed
        # replaces the site's rows instead
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [('proofs/b.lean', 'ADDED')])
        self.sweep()
        self.cycle(full=True)
        self.gh.prs[2].update(open=False, updated=ledger.utc_now())
        time.sleep(1.1)
        self.cycle()
        self.release(2)
        self.assertEqual(self.send(full=True), 'put')
        seed = [p for p in self.site.posts if p.get('seed')][-1]
        self.assertEqual([r['path'] for r in seed['rows']], ['proofs/a.lean'])
        self.assertIsNone(self.site.read(['proofs/b.lean'])['proofs/b.lean'])

    def test_r10_p2_needs_040_wants_every_privilege(self):
        # r9: has_table_privilege(t, 'SELECT, INSERT, UPDATE') is true when ANY of them is held
        store("DO $$ BEGIN IF NOT EXISTS (SELECT FROM pg_roles WHERE rolname = 'pr_ledger_readonly') THEN "
              'CREATE ROLE pr_ledger_readonly; END IF; END $$;')
        store('GRANT USAGE ON SCHEMA merger_handoff TO pr_ledger_readonly;\n'
              'GRANT SELECT ON ALL TABLES IN SCHEMA merger_handoff TO pr_ledger_readonly;\n'
              'GRANT EXECUTE ON ALL FUNCTIONS IN SCHEMA merger_handoff TO pr_ledger_readonly;')
        self.assertEqual(store('SET ROLE pr_ledger_readonly;\n' + ledger.NEEDS_040), 'f')

    def test_r10_p2_a_merged_gone_row_names_its_merge_commit(self):
        store("INSERT INTO merger_handoff.pr_ingest_pr (pr, created_at, first_seen, observed_at, draft, sweep) "
              "VALUES (1, now(), now(), now(), false, 1);")
        with self.assertRaises(Exception):
            store("INSERT INTO merger_handoff.pr_ingest_gone (pr, observed_at, state, merged_at, checked_at) "
                  "SELECT 1, observed_at, 'MERGED', now(), now() FROM merger_handoff.pr_ingest_pr WHERE pr = 1;")

    # --- r10 review (r11) -----------------------------------------------------------------------------------------
    def test_r11_p1_a_the_first_seed_files_what_its_catch_up_finds_at_creation(self):
        # r10 filed a PR the store had never seen at through_at + 1 ms, and on the first seed through_at is the bound of
        # the sweep that catch-up is certifying: a merged PR (bootstrap lookback) and a PR closed during the sweep were
        # filed minutes ago instead of hours ago (receipts in between read as earlier than them: free)
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 5 * H, [('proofs/m.lean', 'ADDED')])
        self.gh.merge(2, now - 20 * M, '2' * 40)            # merged before the sweep, inside the lookback
        self.gh.add(3, now - 4 * H, [('proofs/c.lean', 'ADDED')], open=False)   # closed, never listed by the sweep
        self.sweep()
        self.gh.prs[3]['updated'] = ledger.utc_now()          # (closed during the sweep: the catch-up lists it)
        self.assertEqual(self.cycle(full=True), 'put')
        self.assertEqual(self.site.rows['proofs/m.lean']['filing_at'], ledger.iso_ms(now - 5 * H))
        self.assertNotIn('proofs/c.lean', self.site.rows)     # r13 policy: closed, recorded, holds nothing
        self.assertEqual(store('SELECT state FROM merger_handoff.pr_ingest_gone WHERE pr = 3;'), 'CLOSED')
        self.assertEqual(self.site.rows['proofs/a.lean']['filing_at'], ledger.iso_ms(now - 3 * H))
        # the floor is the claim that catch-up certified: a PR new after it is filed after it (no retroactive priority)
        certified = ingest.timestamp(json.loads(store(
            'SELECT to_json(caught_up_through) FROM merger_handoff.pr_ingest_ledger;')))
        self.assertEqual(certified, self.site.through)
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.add(4, now - 6 * H, [('proofs/d.lean', 'ADDED')], updated=t, base='other')
        self.gh.prs[4]['base'] = 'main'                       # retargeted into main after the claim
        self.added[(4, 'proofs/d.lean')] = t
        self.assertEqual(self.cycle(), 'put')
        filed = ingest.timestamp(self.site.rows['proofs/d.lean']['filing_at'])
        self.assertGreater(filed, certified)
        self.assertLessEqual(filed, t)

    def test_r11_p1_c_no_main_is_verified_before_the_bootstrap_catch_up(self):
        # r10 bound the site's main as the verified main at the first probe, mid-sweep, long before the bootstrap
        # catch-up's merge lookback: merges between that main and the lookback were never recorded, yet every later
        # main was only checked to contain it
        now = self.now()
        for n in range(1, 6):
            self.gh.add(n, now - n * H, [(f'proofs/p{n}.lean', 'ADDED')])
        verified = "SELECT coalesce(verified_main::text, 'none') FROM merger_handoff.pr_ingest_ledger;"
        self.sweep()                                           # (a put attempt after every page: invalidates)
        self.assertEqual(store(verified), 'none')
        self.assertEqual(self.send(full=True), 'not-caught-up')
        self.assertEqual(store(verified), 'none')
        self.assertEqual(self.cycle(full=True), 'put')
        self.assertEqual(store(verified), 'e' * 40)

    def test_r11_p1_d_a_released_pr_reopened_and_closed_again_is_read_again(self):
        # r10 skipped a released PR read CLOSED again (the release stood): reopened and closed between two catch-ups,
        # it was never held again, while it could be reopened (and was, once). r13 policy: read again (the release
        # ends), recorded CLOSED: it holds nothing
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.cycle(full=True)
        self.gh.prs[1].update(open=False, updated=ledger.utc_now())
        time.sleep(1.1)
        self.cycle()
        self.release(1)
        self.assertEqual(self.send(full=True), 'put')
        self.assertIsNone(self.site.read(['proofs/a.lean'])['proofs/a.lean'])   # released: free
        claimed = self.site.through
        time.sleep(1.1)
        t = ledger.utc_now()
        self.gh.prs[1].update(updated=t)                     # reopened and closed again before the next catch-up
        self.released.discard(1)
        time.sleep(1.1)
        self.assertIn(self.cycle(), ('put', 'not-newer'))
        self.assertGreater(self.site.through, claimed)
        self.assertIsNone(self.site.read(['proofs/a.lean'])['proofs/a.lean'])   # r13: closed: nothing held
        self.assertEqual(store("SELECT released_at IS NULL AND state = 'CLOSED' FROM merger_handoff.pr_ingest_gone "
                               'WHERE pr = 1;'), 't')

    # --- r11 review (r12) -----------------------------------------------------------------------------------------
    def slow_bootstrap(self, *prs):
        """The store's first sweep, its catch-up and the first seed, 10 min ago (the runner's clock lags the
        database's: every certified time is the runner's), so that later events can fall between that claim and a
        sweep page of now. prs: (number, created, files) open PRs. Returns the slow clock."""
        slow = lambda: ledger.utc_now() - 10 * M   # noqa: E731
        self.sender = self.new_sender(clock=slow)
        for number, created, files in prs:
            self.gh.add(number, created, files)
        while ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN,
                                clock=slow, **self.owner(r14=True))[0] != 'complete':
            pass
        self.slow_cycle(slow, full=True)
        return slow

    def slow_cycle(self, clock, full=False):
        time.sleep(1.1)
        got = ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN, clock=clock,
                              **self.owner())
        self.assertIsNotNone(got)
        self.sender.dirty.update(got[1])
        self.sender.dirty.update(ledger.read_vanished(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, MAIN,
                                                      clock, sleep=lambda s: None, **self.owner(r14=True)))
        self.assertEqual(self.sender.send(store, full), 'put')

    def gap_page(self, now):
        """Open PRs created 4, 3 and 2.5 min ago, then page 1 (of 2) of the next sweep, now: 040 raises the store's
        watermark to the page's last createdAt (3 min ago), past everything since the last catch-up's claim."""
        for number, ago in ((4, 4 * M), (6, 3 * M), (7, 150 * timedelta(seconds=1))):
            self.gh.add(number, now - ago, [(f'proofs/o{number}.lean', 'ADDED')])
        self.pager.n = 2
        answer, prs = ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN,
                                        **self.owner(r14=True))
        self.assertEqual(answer, 'page')
        self.sender.dirty.update(prs)
        self.assertGreaterEqual(ingest.timestamp(json.loads(store(ingest.STATE))['through_at']), now - 3 * M - M)

    def test_r12_p1_1_an_unfinished_sweep_page_never_publishes_past_the_catch_up(self):
        # Neon's repro: the last catch-up certified 11:40; PRs open and close, and open and merge, at 11:42, and an
        # existing PR is pushed and closed then; page 1 of the next sweep (OPEN PRs only) lifts through_at to 11:43.
        # r11 published through_at (11:43) and the next catch-up started from it: an 11:42 receipt read all three
        # paths free, for good. r12 publishes caught_up_through and catches up from it
        now = self.now()
        self.slow_bootstrap((1, now - 3 * H, [('proofs/a.lean', 'ADDED')]))
        certified = self.site.through
        self.sender.clock = ledger.utc_now
        t = now - 5 * M
        self.gh.add(2, t, [('proofs/b.lean', 'ADDED')], open=False)              # opened and closed
        self.gh.add(3, t, [('proofs/c.lean', 'ADDED')])
        self.gh.merge(3, t, '3' * 40)                                              # opened and merged
        self.gh.prs[1]['files'].append(('proofs/d.lean', 'ADDED'))                 # pushed, then closed
        self.gh.prs[1].update(head='e' * 40, open=False, updated=t)
        self.added[(1, 'proofs/d.lean')] = t
        self.gap_page(now)
        self.send()                                   # (the invariant runs on every post: r11 failed here)
        self.assertEqual(self.site.through, certified)
        time.sleep(1.1)
        claim, prs = self.catch_up()
        self.assertTrue({1, 2, 3} <= set(prs), prs)
        self.read()
        self.assertEqual(self.send(), 'put')
        self.assertGreater(self.site.through, t)
        got = self.site.read(['proofs/b.lean', 'proofs/c.lean', 'proofs/d.lean'], received_at=t + timedelta(seconds=1))
        self.assertIsNotNone(got['proofs/c.lean'], got)   # r13 policy: b.lean and d.lean (closed PRs) hold nothing
        self.assertEqual(store("SELECT string_agg(pr || state, ',' ORDER BY pr) FROM merger_handoff.pr_ingest_gone;"),
                         '1CLOSED,2CLOSED,3MERGED')

    def test_r12_p1_3_a_closed_pr_the_ledger_never_read_is_not_covered(self):
        # PR 2 was open 5 h to 4 h ago and closed long before the store's first sweep: no sweep or catch-up reads it.
        # r11's first seed covered every receipt up to its claim: one from 4.5 h ago read z.lean free (PR 2 can be
        # reopened). r12: the seed's from_at is the bootstrap catch-up's floor; before it the site reads unknown
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 5 * H, [('proofs/z.lean', 'ADDED')], open=False, updated=now - 4 * H)
        self.unseen.add(2)
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        self.assertIsNone(self.site.read(['proofs/z.lean'], received_at=now - 4 * H - 30 * M))
        self.assertEqual(self.site.read(['proofs/a.lean']), {'proofs/a.lean': ledger.iso_ms(now - 3 * H)})
        since = ingest.timestamp(json.loads(store('SELECT to_json(coverage_from) '
                                                  'FROM merger_handoff.pr_ingest_ledger;')))
        self.assertEqual(self.site.since, since)
        self.assertLessEqual(since, self.site.through)

    def test_r12_p1_3_the_first_verified_main_contains_the_runs_main(self):
        # PR 1 merged 2 h ago (before the bootstrap lookback: never recorded); GitHub's main (this run's checkout)
        # has it, the site's main d does not (rewound, or a stale sync). r11 verified d and read a.lean free
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.merge(1, now - 2 * H, 'a' * 40)
        self.gh.push_main(MAIN, 'a' * 40)
        self.site.main_sha, self.site.main_blobs = 'd' * 40, {}
        self.sender.anchor = MAIN
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'main-behind')   # (r11: put, and the invariant failed on it)
        self.assertIsNone(self.site.read(['proofs/a.lean']))
        self.assertEqual(store("SELECT coalesce(verified_main::text, 'none') FROM merger_handoff.pr_ingest_ledger;"),
                         'none')
        self.gh.push_main('c' * 40, MAIN)                         # the site syncs past the run's main
        self.site.main_sha, self.site.main_blobs = 'c' * 40, {'proofs/a.lean': self.gh.blob(1, 'proofs/a.lean')}
        self.assertEqual(self.cycle(full=True), 'put')
        self.assertIsNone(self.site.read(['proofs/a.lean'])['proofs/a.lean'])

    def test_r12_p1_4_a_released_pr_reopened_before_the_claim_is_read_again(self):
        # PR 1 closed, read, released (a.lean free). It is reopened (and closed again) after the last catch-up, and a
        # page of the next sweep lifts the store's watermark past that. r11 put that watermark with PR 1 still
        # released: a.lean read free at a claim after its reopening. r13 policy: closed again, it holds nothing, but
        # the catch-up before the next claim reads it (the release ends)
        now = self.now()
        slow = self.slow_bootstrap((1, now - 3 * H, [('proofs/a.lean', 'ADDED')]))
        self.gh.prs[1].update(open=False, updated=slow().replace(microsecond=0))
        self.slow_cycle(slow)
        self.release(1)
        self.assertEqual(self.send(full=True), 'put')
        self.assertIsNone(self.site.read(['proofs/a.lean'])['proofs/a.lean'])   # released: free
        claimed = self.site.through
        self.sender.clock = ledger.utc_now
        self.reopened[1] = now - 6 * M
        self.gh.prs[1].update(updated=now - 5 * M)                 # reopened 6 min ago, closed again 5 min ago
        self.gap_page(now)
        self.send()                                                # (r11: the invariant failed here)
        self.assertEqual(self.site.through, claimed)
        time.sleep(1.1)
        self.assertIn(1, self.catch_up()[1])
        self.assertIn(self.send(), ('put', 'not-newer'))
        self.assertGreater(self.site.through, claimed)
        self.assertIsNone(self.site.read(['proofs/a.lean'])['proofs/a.lean'])
        self.assertEqual(store('SELECT released_at IS NULL FROM merger_handoff.pr_ingest_gone WHERE pr = 1;'), 't')

    def test_r12_p1_5_a_merged_hold_beside_an_open_one_holds_every_readable_receipt(self):
        # PRs 1 and 2 both change a.lean after the first seed; PR 1 merges (not on the site's main yet). r11 put a
        # plain filing at PR 1's createdAt: a receipt between the seed's claim and it read free, where the merged
        # row alone holds it whatever its filing time (the receiver's c11 rule)
        now = self.now()
        self.gh.add(9, now - 3 * H, [('proofs/x.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        first = self.site.through
        time.sleep(1.1)
        t = ledger.utc_now().replace(microsecond=0)
        self.gh.add(1, t, [('proofs/a.lean', 'MODIFIED')], updated=t)
        self.gh.add(2, t, [('proofs/a.lean', 'MODIFIED')], updated=t)
        time.sleep(1.1)
        self.assertEqual(self.cycle(), 'put')
        self.assertEqual(self.site.rows['proofs/a.lean']['filing_at'], ledger.iso_ms(t))   # two open holds: createdAt
        self.gh.merge(1, ledger.utc_now(), '1' * 40)
        time.sleep(1.1)
        self.assertEqual(self.cycle(), 'put')
        row = self.site.rows['proofs/a.lean']
        self.assertEqual((row['merged'], row['pr']), (False, 1))
        self.assertLessEqual(ingest.timestamp(row['filing_at']), first)                    # r11: t
        self.assertIsNotNone(self.site.read(['proofs/a.lean'], received_at=first)['proofs/a.lean'])
        self.gh.push_main('c' * 40, 'e' * 40, '1' * 40)                                     # PR 1 lands and retires
        self.site.main_sha, self.site.main_blobs = 'c' * 40, {'proofs/a.lean': self.gh.blob(1, 'proofs/a.lean')}
        self.cycle()
        self.assertEqual((self.site.rows['proofs/a.lean']['pr'], self.site.rows['proofs/a.lean']['filing_at']),
                         (2, ledger.iso_ms(t)))                                             # PR 2's own filing

    def test_r12_p2_the_rollback_waits_for_a_main_binding_in_flight_without_a_deadlock(self):
        # BIND_SQL writes the ledger row, then pr_ingest_gone. r11's rollback dropped pr_ingest_gone (taking it)
        # before it locked the ledger: AB-BA with a binding in flight, one of the two was killed
        self.addCleanup(apply, MIGRATION)
        writer = subprocess.Popen(PSQL, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                  text=True, env=database_environment())
        writer.stdin.write('BEGIN;\nUPDATE merger_handoff.pr_ingest_ledger SET verified_main = verified_main '
                           'WHERE singleton;\n')
        writer.stdin.flush()
        time.sleep(0.5)
        rollback = subprocess.Popen(PSQL + ['-f', str(ROLLBACK)], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                    text=True, env=database_environment())
        time.sleep(1.5)
        out, err = writer.communicate('UPDATE merger_handoff.pr_ingest_gone SET retire_checked_at = clock_timestamp() '
                                      'WHERE false;\nCOMMIT;\n', timeout=60)
        r_out, r_err = rollback.communicate(timeout=60)
        self.assertEqual((writer.returncode, rollback.returncode), (0, 0), err + r_err)
        self.assertNotIn('deadlock', err + r_err)
        self.assertEqual(store("SELECT to_regclass('merger_handoff.pr_ingest_gone') IS NULL;"), 't')

    # --- r12 review (r13) -----------------------------------------------------------------------------------------
    def test_r13_p1_1_no_sweep_page_moves_the_bootstrap_floor(self):
        # Neon: the store's first sweep completed, its bootstrap catch-up failed once; PR 1 was pushed (b.lean) and
        # closed; a page of the next sweep (open PRs only) raised through_at past that, and the bootstrap catch-up
        # then used it as its floor (and the coverage start): PR 1 was never read again, b.lean read free
        now = self.now()
        slow = lambda: ledger.utc_now() - 10 * M   # noqa: E731
        self.sender = self.new_sender(clock=slow)
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        while ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN,
                                clock=slow, **self.owner(r14=True))[0] != 'complete':
            pass
        tail = json.loads(store(ingest.STATE))['through_at']
        self.gh.fail = lambda v: RuntimeError('502') if 'cursor' in v and 'field' not in v and 'number' not in v \
            else None
        with self.assertRaises(RuntimeError):
            ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN, clock=slow)
        self.gh.fail = lambda v: None
        self.sender.clock = ledger.utc_now
        t = now - 5 * M
        self.gh.prs[1]['files'].append(('proofs/b.lean', 'ADDED'))                 # pushed, then closed
        self.gh.prs[1].update(head='e' * 40, open=False, updated=t)
        self.added[(1, 'proofs/b.lean')] = t
        for number, ago in ((4, 4 * M), (6, 3 * M), (7, 150 * timedelta(seconds=1))):
            self.gh.add(number, now - ago, [(f'proofs/o{number}.lean', 'ADDED')])
        self.pager.n = 2
        try:
            ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN)
        except RuntimeError:
            pass                                                                    # r13: refused by 040
        self.assertEqual(json.loads(store(ingest.STATE))['through_at'], tail)      # r12: now - 3 min
        time.sleep(1.1)
        self.assertIsNotNone(self.catch_up())
        self.read()
        self.assertEqual(self.send(full=True), 'put')                              # (the invariant: r12 failed here)
        self.assertEqual(store("SELECT count(*) FROM merger_handoff.pr_ingest_path "
                               "WHERE pr = 1 AND path = 'proofs/b.lean';"), '1')
        self.assertEqual(self.site.since, ingest.timestamp(tail))

    def test_r13_p1_4_a_merge_before_the_coverage_start_is_held_until_it_retires(self):
        # PR 1 merged 20 min before the store's first sweep (the bootstrap catch-up's merge lookback finds it); the
        # site's main does not contain its merge commit (main rewound before this run's checkout) but has its blob at
        # a.lean (the same content landed otherwise). r12 put it merged with that blob: free while PR 1 can still land
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'MODIFIED')])
        self.gh.merge(1, now - 20 * M, '1' * 40)
        self.site.main_blobs = {'proofs/a.lean': self.gh.blob(1, 'proofs/a.lean')}
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        row = self.site.rows['proofs/a.lean']
        self.assertEqual((row['merged'], row['pr']), (False, 1))                   # r12: merged, blob
        self.assertIsNotNone(self.site.read(['proofs/a.lean'])['proofs/a.lean'])
        self.gh.push_main('c' * 40, 'e' * 40, '1' * 40)                             # a main that contains the merge
        self.site.main_sha = 'c' * 40
        self.cycle()
        self.assertIsNone(self.site.read(['proofs/a.lean'])['proofs/a.lean'])      # retired

    def test_r13_policy_a_closed_pr_holds_nothing_and_a_reopen_is_a_new_hold(self):
        # r13 policy (the site owner's call): a CLOSED PR holds nothing, so no closed PR needs reading for the ledger
        # to be complete (PR 2, closed long before the store: an 11:58 receipt under an empty seed is free by policy);
        # a reopened PR is filed anew when the ledger sees it, never at its old createdAt (r12: closed PRs held until
        # an operator's release, and a reopen of one that was not released kept its createdAt)
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 5 * H, [('proofs/z.lean', 'ADDED')], open=False, updated=now - 4 * H)
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        self.assertIsNone(self.site.read(['proofs/z.lean'])['proofs/z.lean'])
        time.sleep(1.1)
        self.gh.prs[1].update(open=False, updated=ledger.utc_now())
        time.sleep(1.1)
        self.assertEqual(self.cycle(), 'put')
        self.assertIsNone(self.site.read(['proofs/a.lean'])['proofs/a.lean'])     # r12: held (now - 3 h)
        claimed = self.site.through
        time.sleep(1.1)
        self.reopened[1] = ledger.utc_now()
        self.gh.prs[1].update(open=True, updated=self.reopened[1])
        time.sleep(1.1)
        self.assertEqual(self.cycle(), 'put')
        filed = ingest.timestamp(self.site.read(['proofs/a.lean'])['proofs/a.lean'])
        self.assertGreater(filed, claimed)                                         # r12: now - 3 h
        self.assertLessEqual(filed, self.site.through)

    def test_a_whole_run_on_one_psql_session_a_cycle_seeds_after_the_first_sweep(self):
        # sweep speed: run() reads and writes the store through one psql session a cycle (writer_admission.persistent)
        # and keeps sweeping through the bootstrap catch-ups; the seed still waits for the catch-up after the sweep
        now = self.now()
        for i in range(7):
            self.gh.add(i + 1, now - 3 * H + i * M, [(f'proofs/r{i}.lean', 'ADDED')])
        self.gh.push_main(self.site.main_sha, MAIN)   # r12 (P1-3): the site's main contains the run's own main
        ticks = iter(range(0, 10**6))
        answers = ledger.run(self.root, 'o/r', 1, MAIN, read=self.gh, db=store, sender=self.sender,
                             monotonic=lambda: next(ticks), sleep=lambda s: None)
        # (review fix 1: the bootstrap invalidates the site at once, before the page; r14 review P1-4: before
        # anything else, the catch-up included)
        self.assertEqual(answers[:3], ['no-complete-sweep', 'catch-up-none', 'complete'])
        self.assertNotIn('failed', answers)
        self.assertNotIn('catch-up-unproven', answers)
        self.assertIn('put', answers)
        self.assertTrue(self.site.seeded)
        got = self.site.read([f'proofs/r{i}.lean' for i in range(7)])
        self.assertEqual(got['proofs/r0.lean'], ledger.iso_ms(now - 3 * H))
        self.assertGreater(self.checked, 0)

    def reserve(self, github=0, site=0, github_cap=None, site_cap=None):
        return json.loads(store(ledger.RESERVE_SQL % dict(
            github=github, site=site, github_cap=ledger.HOURLY_GITHUB if github_cap is None else github_cap,
            site_cap=ledger.HOURLY_SITE if site_cap is None else site_cap)))

    def test_the_hourly_reservations_add_up_across_runs_and_restart_each_hour(self):
        # sweep speed r14 (rate): every request is reserved in the store before it is made, by every run together
        first = self.reserve(github=40, site=7)
        self.assertEqual((first['ok'], first['github'], first['site']), (True, 40, 7))
        again = self.reserve(github=5, site=1)   # another run (a restart) in the same hour
        self.assertEqual((again['ok'], again['github'], again['site'], again['hour']), (True, 45, 8, first['hour']))
        store("UPDATE merger_handoff.pr_ingest_ledger SET pace_hour = pace_hour - interval '1 hour';")
        fresh = self.reserve(github=2, site=3)   # a new hour starts from this reservation alone
        self.assertEqual((fresh['ok'], fresh['github'], fresh['site']), (True, 2, 3))
        self.assertEqual(store(ledger.NEEDS_040).strip(), 't')

    def test_a_reservation_past_the_cap_is_refused_and_counts_nothing(self):
        store('UPDATE merger_handoff.pr_ingest_ledger SET pace_hour = date_trunc(\'hour\', clock_timestamp()), '
              'pace_github = %d, pace_site = %d;' % (ledger.HOURLY_GITHUB - 1, ledger.HOURLY_SITE))
        refused = self.reserve(site=1)
        self.assertIs(refused['ok'], False)
        self.assertTrue(self.reserve(github=1)['ok'])           # the last GitHub request of the hour
        self.assertIs(self.reserve(github=1)['ok'], False)      # and no more
        got = store('SELECT pace_github, pace_site FROM merger_handoff.pr_ingest_ledger;').strip()
        self.assertEqual(got, '%d|%d' % (ledger.HOURLY_GITHUB, ledger.HOURLY_SITE))
        budget = ledger.LedgerBudget()
        pace = ledger.Pace(store, budget)
        with self.assertRaises(ingest.OverBudget):
            pace.github()
        with self.assertRaises(ledger.SiteCapped):
            pace.site()                                          # a put's exchange
        pace.site(urgent=True)   # r15 review (P2-a): an invalidate is never refused, and it is counted
        got = store('SELECT pace_site FROM merger_handoff.pr_ingest_ledger;').strip()
        self.assertEqual(got, str(ledger.HOURLY_SITE + 1))
        self.assertTrue(str(budget.reset_at).endswith(':00:00.000Z'), budget.reset_at)

    def test_concurrent_runners_never_reserve_past_the_cap(self):
        # two runners (or a dozen) at once: the reservation is one atomic UPDATE, so the cap holds exactly
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(12) as pool:
            got = list(pool.map(lambda i: self.reserve(github=1, github_cap=20)['ok'], range(48)))
        self.assertEqual(got.count(True), 20)
        self.assertEqual(store('SELECT pace_github FROM merger_handoff.pr_ingest_ledger;').strip(), '20')

    def test_a_reservation_that_waits_for_the_lock_across_the_hour_counts_in_the_new_hour(self):
        # r15 review (P2-b, Neon): r14 read the hour when its statement began, then waited for the row lock; the
        # runner holding it moved the row to the next hour (its count 1,500); r14 then saw an hour that was not the
        # row's, reset the count to its own 1 and moved pace_hour BACK: 1,502 requests made for 1,500 recorded. The
        # hour is now read under the lock and never moves back: the waiting reservation is refused (the cap is full)
        holder = subprocess.Popen(PSQL, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                  text=True, env=database_environment())
        self.addCleanup(lambda: holder.poll() is None and holder.kill())
        holder.stdin.write('BEGIN;\nSELECT FROM merger_handoff.pr_ingest_ledger WHERE singleton FOR UPDATE;\n')
        holder.stdin.flush()
        time.sleep(0.5)
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(1) as pool:
            waiting = pool.submit(self.reserve, 1)   # this hour, as its statement begins; then waits for the lock
            time.sleep(1.0)
            self.assertFalse(waiting.done(), 'the reservation did not wait for the lock')
            holder.stdin.write("UPDATE merger_handoff.pr_ingest_ledger SET pace_hour = date_trunc('hour', "
                               "clock_timestamp()) + interval '1 hour', pace_github = %d WHERE singleton;\nCOMMIT;\n"
                               % ledger.HOURLY_GITHUB)
            holder.stdin.close()
            got = waiting.result(timeout=30)
        holder.wait(timeout=30)
        self.assertIs(got['ok'], False)
        row = store('SELECT pace_github, pace_hour > clock_timestamp() FROM merger_handoff.pr_ingest_ledger;').strip()
        self.assertEqual(row, '%d|t' % ledger.HOURLY_GITHUB)   # nothing lost, the hour not moved back

    def test_the_page_slot_is_a_pace_column(self):
        # r15 review (P2-d): PAGE_SQL keeps the next page's slot in the store (across runs), never a store write.
        # r18 (review P2): and it is CLAIMED: only when free (one runner a slot). r18d: on the database's clock only
        gen = store('SELECT store_gen FROM merger_handoff.pr_ingest_ledger;').strip()
        self.assertEqual(store(ledger.page_sql()).strip(), 't')
        self.assertEqual(store(ledger.page_sql()).strip(), '')                          # the other runner: no page
        at = ingest.timestamp(ledger.ledger_state(store)['pace_page_at'])
        db_now = ingest.timestamp(json.loads(store(ledger.PG_NOW)))
        self.assertTrue(db_now < at <= db_now + ledger.PAGE_EVERY * S, (db_now, at))   # the database's now + 6 s
        store("UPDATE merger_handoff.pr_ingest_ledger SET pace_page_at = clock_timestamp() - interval '1 second';")
        self.assertEqual(store(ledger.page_sql()).strip(), 't')                         # the slot's time has passed
        store("UPDATE merger_handoff.pr_ingest_ledger SET pace_page_at = clock_timestamp() + interval '1 hour';")
        self.assertEqual(store(ledger.page_sql()).strip(), 't')                         # an old fast clock's value
        at = ingest.timestamp(ledger.ledger_state(store)['pace_page_at'])
        self.assertLessEqual(at, ingest.timestamp(json.loads(store(ledger.PG_NOW))) + ledger.PAGE_EVERY * S)
        self.assertEqual(store('SELECT store_gen FROM merger_handoff.pr_ingest_ledger;').strip(), gen)

    def test_r18_two_runners_waiting_for_one_slot_page_once(self):
        # r17 review (P2, Codex): two runners that waited for the same slot both wrote greatest(...) and both paged;
        # the claim is one UPDATE (row lock, WHERE re-checked after the wait): exactly one gets it
        from concurrent.futures import ThreadPoolExecutor
        store("UPDATE merger_handoff.pr_ingest_ledger SET pace_page_at = clock_timestamp() - interval '1 second';")
        with ThreadPoolExecutor(8) as pool:
            got = list(pool.map(lambda i: store(ledger.page_sql()).strip(), range(8)))
        self.assertEqual(got.count('t'), 1, got)

    def test_r18d_runners_with_slow_clocks_never_share_a_slot(self):
        # r18c review (P2, Codex): a slot claimed by a runner on time is "more than 12 s ahead" of two runners ~15 s
        # slow; r18's greatest(slot, their now + 6 s) left it unchanged and both paged. r18d: no runner clock in the
        # claim: the slot is taken for all of them
        from concurrent.futures import ThreadPoolExecutor
        store("UPDATE merger_handoff.pr_ingest_ledger SET pace_page_at = clock_timestamp() - interval '1 second';")
        self.assertEqual(store(ledger.page_sql()).strip(), 't')                         # the runner on time
        with ThreadPoolExecutor(2) as pool:
            got = list(pool.map(lambda i: store(ledger.page_sql()).strip(), range(2)))  # the two slow runners
        self.assertEqual(got, ['', ''])
        self.assertNotIn('%(now)s', ledger.PAGE_SQL)

    def test_r18_an_urgent_exchange_past_the_site_cap_never_refuses_github(self):
        # r17 review (P2): an invalidate counted past HOURLY_SITE (up to URGENT_SITE_CAP) made every GitHub reservation
        # of the hour fail (pace_site + 0 > site_cap): the listing stopped (exit 4) because of a safety invalidate
        store('UPDATE merger_handoff.pr_ingest_ledger SET pace_hour = date_trunc(\'hour\', clock_timestamp()), '
              'pace_github = 10, pace_site = %d;' % ledger.HOURLY_SITE)
        ledger.Pace(store).site(urgent=True)                                   # counted past the cap
        self.assertTrue(self.reserve(github=1)['ok'])                          # r17: refused
        ledger.Pace(store, ledger.LedgerBudget()).github()
        self.assertIs(self.reserve(site=1)['ok'], False)                       # a put's exchange still is
        got = store('SELECT pace_github, pace_site FROM merger_handoff.pr_ingest_ledger;').strip()
        self.assertEqual(got, '12|%d' % (ledger.HOURLY_SITE + 1))

    def test_one_clock_value_per_reservation(self):
        # P2: RESERVE_SQL reads clock_timestamp() once (an hour boundary inside the statement cannot split it)
        self.assertEqual(ledger.RESERVE_SQL.count('clock_timestamp()'), 1)


    # --- r13 review (r14) -----------------------------------------------------------------------------------------
    def shifted_cycle(self, clock, full=False):
        """A cycle (catch-up, vanished PRs, put) whose every certified time is clock's (behind the database's)."""
        time.sleep(1.1)
        got = ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN, clock=clock,
                              **self.owner())
        self.assertIsNotNone(got)
        self.sender.dirty.update(got[1])
        self.sender.dirty.update(ledger.read_vanished(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, MAIN,
                                                      clock, sleep=lambda s: None, **self.owner(r14=True)))
        return self.sender.send(store, full)

    def test_r14_p1_1_a_reopen_is_filed_no_later_than_the_reopen(self):
        # Neon: normal 5-min catch-ups; PR 1 recorded CLOSED by catch-up 1, reopened right after it (11:04), a receipt
        # at 11:06; catch-up 2 (11:10) read it open and r13 filed it at that listing - 120 s (11:08:01), after its
        # own claim (11:08): the 11:06 and 11:08 receipts read free while PR 1 was open. r14: filed at the previous
        # claim + 1 ms (the oracle now checks a reopen's filing too)
        shift = [10 * M]
        clock = lambda: ledger.utc_now() - shift[0]   # noqa: E731
        self.sender = self.new_sender(clock=clock)
        now = clock().replace(microsecond=0)
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [('proofs/b.lean', 'ADDED')])
        while ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN,
                                clock=clock, **self.owner(r14=True))[0] != 'complete':
            pass
        self.assertEqual(self.shifted_cycle(clock, full=True), 'put')              # the bootstrap seed
        time.sleep(1.1)
        self.gh.prs[1].update(open=False, updated=clock())                         # closed
        shift[0] = 9 * M
        self.assertEqual(self.shifted_cycle(clock), 'put')                         # catch-up 1: recorded CLOSED
        self.assertEqual(store('SELECT state FROM merger_handoff.pr_ingest_gone WHERE pr = 1;'), 'CLOSED')
        claim_1 = self.site.through
        shift[0] = 8 * M
        reopened = clock()
        self.reopened[1] = reopened
        self.gh.prs[1].update(open=True, updated=reopened)                         # reopened, 1 min after
        shift[0] = 3 * M                                                           # catch-up 2, 5 min later
        self.assertEqual(self.shifted_cycle(clock), 'put')                         # (the oracle: r13 failed here)
        filed = ingest.timestamp(self.site.read(['proofs/a.lean'])['proofs/a.lean'])
        self.assertLessEqual(filed, reopened)                                      # r13: reopen + 3 min
        self.assertGreater(filed, claim_1)                                         # never ahead of a covered receipt
        self.assertEqual(filed, claim_1 + timedelta(milliseconds=1))
        between = reopened + (self.site.through - reopened) / 2                    # a receipt while it is open
        self.assertLessEqual(ingest.timestamp(self.site.read(['proofs/a.lean'], received_at=between)['proofs/a.lean']),
                             between)

    def test_r14_p1_2_a_crashed_senders_committed_chunks_are_never_missing_from_a_delta(self):
        # Codex: B's catch-up committed 100 of its 101 chunks (merged PRs) and crashed before the last (the claim did
        # not move); A's own catch-up then saw those PRs recorded final (not read again), moved the claim on from the
        # one it accounted for and sent a 1-row delta: the paths only B recorded read free. r14: B's chunks moved the
        # store generation, A's next put is a seed
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        time.sleep(1.1)
        t = ledger.utc_now()
        for n in (10, 11):
            self.gh.add(n, t.replace(microsecond=0), [(f'proofs/m{n}.lean', 'ADDED')])
            self.gh.merge(n, t.replace(microsecond=0), f'{0xabc000 + n:040x}')
        b = self.new_sender()
        writes = []

        def crashing(query, **kwargs):
            if '$ledger$' in query:
                writes.append(query)
                if len(writes) == 2:
                    raise RuntimeError('B killed before its last chunk')
            return store(query, **kwargs)
        time.sleep(1.1)
        with patch.object(ledger, 'CHUNK', 1), self.assertRaises(RuntimeError):
            ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, crashing, self.pager, MAIN,
                            **self.owner(sender=b))
        self.assertEqual(store("SELECT string_agg(pr::text, ',' ORDER BY pr) FROM merger_handoff.pr_ingest_gone "
                               "WHERE state = 'MERGED';"), '10')                     # B's first chunk committed
        self.assertEqual(self.cycle(), 'put')                                      # (the oracle: r13 failed here)
        self.assertTrue(self.site.posts[-1]['seed'])                               # r13: a delta of PR 11 only
        got = self.site.read(['proofs/m10.lean', 'proofs/m11.lean'])
        self.assertIsNotNone(got['proofs/m10.lean'])
        self.assertIsNotNone(got['proofs/m11.lean'])

    def test_r14_p1_2_own_writes_chain_and_any_other_write_breaks_it(self):
        # the real store: this sender's sweep pages, catch-ups and vanished reads continue its chain (deltas); any
        # other write (here an operator's release, through 040's trigger) moves the store generation: a seed
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [('proofs/b.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        time.sleep(1.1)
        self.gh.prs[2].update(open=False, updated=ledger.utc_now())
        self.assertEqual(self.cycle(), 'put')
        self.assertFalse(self.site.posts[-1]['seed'])                              # its own writes: a delta
        self.release(2)
        self.sender.dirty.add(1)
        self.assertEqual(self.cycle(), 'put')
        self.assertTrue(self.site.posts[-1]['seed'])                               # r13: a delta
        self.sender.dirty.add(1)
        self.assertEqual(self.cycle(), 'put')
        self.assertFalse(self.site.posts[-1]['seed'])


    # --- r14 review (Codex + Neon, on r14 + receiver c12), fixed in r15 ----------------------------------------------
    def gen(self):
        return int(store('SELECT store_gen FROM merger_handoff.pr_ingest_ledger WHERE singleton;'))

    def test_r15_p1_2_a_write_between_the_view_and_the_rows_never_goes_out_as_a_delta(self):
        # Codex + Neon: store_view and ledger_rows ran in separate transactions. Between them B recorded PR 2 as
        # too-many-files (hidden); A's view was the earlier generation (its own, nothing hidden), its rows the later
        # one: PR 2's path went out as a delta tombstone and read free while PR 2 was open. r15: one snapshot
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, now - 2 * H, [('proofs/b.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        self.assertIsNotNone(self.site.read(['proofs/b.lean'])['proofs/b.lean'])
        b = self.new_sender()
        hidden = dict(pr=2, created_at=ledger.iso_ms(self.gh.prs[2]['created']), draft=False, head=self.gh.prs[2]['head'],
                      files=[], listed_at=ledger.iso_ms(ledger.utc_now()), reason='too-many-files')
        views = []

        def between(query, **kwargs):   # B's record lands right after A's view of this cycle (its second read)
            got = store(query, **kwargs)
            if "'hidden', coalesce(" in query:
                views.append(query)
                if len(views) == 2:
                    ledger.record(store, MAIN, [hidden], owner=b)
            return got
        self.sender.dirty.add(2)
        got = self.sender.send(between)
        self.assertEqual(len(views), 2)
        self.assertIn(got, ('put', 'not-newer'))
        read = self.site.read(['proofs/b.lean'])
        self.assertTrue(read is None or read['proofs/b.lean'] is not None, 'PR 2 (open) read free')   # r14: free
        self.assertEqual(self.send(), 'hidden')                                    # the next cycle: unknown
        self.assertIsNone(self.site.read(['proofs/b.lean']))

    def test_r15_p1_2_a_ledger_column_moved_by_hand_is_a_seed(self):
        # Codex: pr_ingest_ledger had no store_gen trigger: coverage_from moved 09:00 -> 11:00 by hand left the
        # generation, the next put was a delta and the site kept 09:00 (a 10:30 receipt read free). r15: any change of
        # a ledger column but the pace reservations moves it: a seed, with the new coverage start
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        since = self.site.since
        store("UPDATE merger_handoff.pr_ingest_ledger SET coverage_from = coverage_from + interval '1 second';")
        self.sender.dirty.add(1)
        self.assertEqual(self.cycle(), 'put')
        self.assertTrue(self.site.posts[-1]['seed'])                                # r14: a delta
        self.assertEqual(self.site.since, since + timedelta(seconds=1))
        self.assertIsNone(self.site.read(['proofs/a.lean'], received_at=since))     # before the new start: unknown

    def test_r15_every_write_bumps_the_store_generation_once_per_transaction(self):
        # Neon: the statement triggers fired once per statement inside the PL/pgSQL loops (a 100-PR chunk updated the
        # one ledger row thousands of times); r15: one bump per transaction, on every write path, and none for a pace
        # reservation
        now = self.now()
        for n in range(1, 4):
            self.gh.add(n, now - n * H, [(f'proofs/{n}{i}.lean', 'ADDED') for i in range(5)])
        before = self.gen()
        ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN)
        self.assertEqual(self.gen(), before + 2)                                    # pr_ingest_begin, then the page
        while ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN)[0] != 'complete':
            pass
        time.sleep(1.1)
        rows = [dict(pr=n, created_at=ledger.iso_ms(self.gh.prs[n]['created']), draft=False, head=self.gh.prs[n]['head'],
                     files=[dict(path=f'proofs/{n}{i}.lean', reason='listing-only') for i in range(5)],
                     listed_at=ledger.iso_ms(ledger.utc_now())) for n in range(1, 4)]
        before = self.gen()
        ledger.record(store, MAIN, rows)                                           # 3 PRs, 15 paths, one chunk
        self.assertEqual(self.gen(), before + 1)                                    # r14: dozens
        writes = [
            "UPDATE merger_handoff.pr_ingest_pr SET draft = NOT draft WHERE pr = 1;",
            "UPDATE merger_handoff.pr_ingest_path SET filing_at = filing_at WHERE pr = 1;",
            "UPDATE merger_handoff.pr_ingest_file SET observed_at = observed_at WHERE pr = 1;",
            "INSERT INTO merger_handoff.pr_ingest_gone (pr, observed_at, state, checked_at) SELECT pr, observed_at, "
            "'CLOSED', now() FROM merger_handoff.pr_ingest_pr WHERE pr = 3;",
            "UPDATE merger_handoff.pr_ingest_state SET through_at = through_at - interval '1 second';",
            "UPDATE merger_handoff.pr_ingest_ledger SET caught_up_through = clock_timestamp() - interval '1 hour';",
            "UPDATE merger_handoff.pr_ingest_ledger SET coverage_from = caught_up_through;",
            "UPDATE merger_handoff.pr_ingest_ledger SET verified_main = '" + 'e' * 40 + "';",
            "UPDATE merger_handoff.pr_ingest_ledger SET caught_up_sweep = caught_up_sweep + 1;",
        ]
        for sql in writes:
            before = self.gen()
            store(sql)
            self.assertEqual(self.gen(), before + 1, sql)                           # r14: 0 for the state and ledger
        before = self.gen()
        store('BEGIN;\n' + '\n'.join(writes[:3] + writes[4:]) + '\nUPDATE merger_handoff.pr_ingest_ledger SET store_gen = '
              'store_gen + 1;\nCOMMIT;')
        self.assertEqual(self.gen(), before + 1)                                    # many writes, one transaction
        before = self.gen()
        self.assertTrue(ledger.Pace(store).reserve(github=1, site=1))
        self.assertEqual(self.gen(), before)                                        # a reservation is no store write
        before = self.gen()
        ledger.bind_store(store, 'e' * 40, 'd' * 40, [], [])                       # its explicit bump, and the
        self.assertEqual(self.gen(), before + 1)                                    # trigger's: one

    def test_r15_the_main_tip_is_kept_by_the_store_and_reset_with_it(self):
        # the main-tip descent fence on the real store: recorded once verified, refused when not a descendant (kept),
        # cleared by 040's reset (the incident procedure re-anchors)
        self.assertIsNone(ledger.main_tip(store, 'a' * 40, lambda a, d: False))
        self.assertEqual(store('SELECT main_tip FROM merger_handoff.pr_ingest_ledger;'), 'a' * 40)
        self.assertIsNone(ledger.main_tip(store, 'b' * 40, lambda a, d: (a, d) == ('a' * 40, 'b' * 40)))
        self.assertEqual(ledger.main_tip(store, 'c' * 40, lambda a, d: False), 'main-rewound')
        self.assertEqual(store('SELECT main_tip FROM merger_handoff.pr_ingest_ledger;'), 'b' * 40)
        self.assertIn('main_tip = null', MIGRATION.read_text())

    def test_r16_the_bootstrap_stays_quiet_on_the_real_store_while_pages_move_its_generation(self):
        # (a guard: passes on the base too) r16's quiet rule needs an unmoved store; every bootstrap page moves
        # store_gen, so a bootstrap doubt is quiet on its phase instead (from_sweep, caught_up_sweep, claim, coverage
        # start: STORE_VIEW's own columns), which no page moves: one invalidate per doubt, not one per page
        now = self.now()
        for i in range(120):
            self.gh.add(i + 1, now - 3 * H + i * M, [(f'proofs/p{i}.lean', 'ADDED')])
        gens = []
        while True:
            answer, prs = ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, store, self.pager, MAIN,
                                            **self.owner(r14=True))
            gens.append(self.gen())
            if answer == 'complete':
                break
            self.assertEqual(self.send(), 'no-complete-sweep')
        self.assertGreater(len(set(gens)), 2)
        self.assertEqual(sum('invalidate' in p for p in self.site.posts), 1, len(gens))
        if hasattr(ledger, 'BOOTSTRAP'):
            phase = ledger.store_view(store)['phase']
            self.assertEqual(phase[:2], [int(store('SELECT from_sweep FROM merger_handoff.pr_ingest_ledger;')), 0])

    def test_r16_the_rewind_hold_is_set_on_a_diverged_main_kept_by_the_reset_and_cleared_by_the_import(self):
        # r15 review (docs): the rewind import is a precondition the SENDER checks. A main behind the tip (an old
        # job's checkout) stops its run only; a diverged one (a rewind) sets pr_ingest_ledger.rewind_hold, a store
        # write; 040's reset (the incident's step 2) keeps it; only the import's final statement clears it
        hold = 'SELECT rewind_hold FROM merger_handoff.pr_ingest_ledger;'
        self.assertIsNone(ledger.main_tip(store, 'a' * 40, lambda a, d: False))
        self.assertEqual(ledger.main_tip(store, 'z' * 40, lambda a, d: (a, d) == ('z' * 40, 'a' * 40)),
                         'main-rewound')                                         # behind: r18 (Neon P2): a hold too
        self.assertEqual(store(hold), 't')
        store('UPDATE merger_handoff.pr_ingest_ledger SET rewind_hold = false WHERE singleton;')   # the operator
        before = self.gen()
        self.assertEqual(ledger.main_tip(store, 'c' * 40, lambda a, d: False), 'main-rewound')   # diverged
        self.assertEqual(store(hold), 't')
        self.assertEqual(self.gen(), before + 1)
        self.assertEqual(ledger.main_tip(store, 'a' * 40, lambda a, d: True), 'rewind-hold')
        store('UPDATE merger_handoff.pr_ingest_ledger SET revision = 3;')
        apply(MIGRATION)                                                         # the incident's reset
        self.assertEqual(store('SELECT main_tip IS NULL AND revision = 10 FROM merger_handoff.pr_ingest_ledger;'),
                         't')
        self.assertEqual(store(hold), 't')                                       # kept
        calls = []
        self.assertEqual(ledger.main_tip(store, 'c' * 40, lambda a, d: calls.append((a, d)) or True), 'rewind-hold')
        self.assertEqual(calls, [])                                              # no GitHub read
        doc = (ROOT / 'docs/pr-ledger-put.md').read_text()
        clear = 'UPDATE merger_handoff.pr_ingest_ledger SET rewind_hold = false WHERE singleton;'
        self.assertIn(clear, doc)
        store(clear)                                                             # the import's final statement
        self.assertIsNone(ledger.main_tip(store, 'c' * 40, lambda a, d: True))
        self.assertEqual(store('SELECT main_tip FROM merger_handoff.pr_ingest_ledger;'), 'c' * 40)

    def test_r17_the_off_mode_shutdown_is_reserved_and_the_urgent_cap_is_finite_on_the_real_store(self):
        # r16 review (P2): shutdown_off's probe and invalidate are reserved in 040's hourly site count (the workflow's
        # shutdown step now has the store), and an invalidate is counted past HOURLY_SITE only up to URGENT_SITE_CAP:
        # past it, refused (no request) and owed
        sender = ledger.Sender(self.site, clock=ledger.utc_now)
        self.assertTrue(ledger.shutdown_off(store, sender))
        self.assertEqual(store('SELECT pace_site FROM merger_handoff.pr_ingest_ledger;').strip(), '2')
        store('UPDATE merger_handoff.pr_ingest_ledger SET pace_site = %d;' % ledger.HOURLY_SITE)
        ledger.Pace(store).site(urgent=True)                               # past the puts' cap: counted
        store('UPDATE merger_handoff.pr_ingest_ledger SET pace_site = %d;' % ledger.URGENT_SITE_CAP)
        posts = len(self.site.posts)
        sender = ledger.Sender(self.site, clock=ledger.utc_now)
        self.assertFalse(ledger.shutdown_off(store, sender))                # refused: owed (exit 7)
        self.assertEqual(len(self.site.posts), posts)
        self.assertEqual(sender.owed, 'ledger-off')
        self.assertEqual(store('SELECT pace_site FROM merger_handoff.pr_ingest_ledger;').strip(),
                         str(ledger.URGENT_SITE_CAP))

    # --- r16 + r17 review (Codex + Neon, with receiver c12), fixed in r18 -------------------------------------------
    def test_r18_a_hold_set_after_the_start_stops_the_next_put_on_the_real_store(self):
        # Codex P1: rewind_hold was read at start-up only (main_tip); a sender past it seeded after another run set the
        # hold and invalidated: UNKNOWN -> known/free. r18: STORE_VIEW reads it, in the put's own snapshot
        now = self.now()
        self.gh.add(1, now - 3 * H, [('proofs/a.lean', 'ADDED')])
        self.sweep()
        self.assertEqual(self.cycle(full=True), 'put')
        self.assertIsNotNone(self.site.read(['proofs/a.lean']))
        self.assertFalse(ledger.snapshot(store)[0].get('rewind_hold'))
        store(ledger.SET_HOLD_SQL)                                                # another run: a diverged main ...
        other = self.new_sender()
        self.assertEqual(other.send(store, doubt='main-rewound'), 'main-rewound')   # ... and its invalidate
        posts = len(self.site.posts)
        self.assertEqual(self.send(full=True), 'rewind-hold')
        self.assertEqual([p for p in self.site.posts[posts:] if 'gen' in p], [])   # r17: a seed
        self.assertIsNone(self.site.read(['proofs/a.lean']))
        view, _ = ledger.snapshot(store)
        self.assertEqual(ledger.unpublishable(view), 'rewind-hold')
        store('UPDATE merger_handoff.pr_ingest_ledger SET rewind_hold = false WHERE singleton;')   # the import
        self.assertIsNone(ledger.unpublishable(ledger.snapshot(store)[0]))


if __name__ == '__main__':
    unittest.main()
