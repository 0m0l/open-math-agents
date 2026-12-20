"""Phase B end to end: the slot's offer (tools/publisher_offer.sh), the lanes' offer-lane/wait/settle (the real
tools/writer_admission.py CLI), migration 035 on a real PostgreSQL, and the sole publisher (tools/writer_publish.py
SolePublisher.step) pushing to a local bare repository as origin.

One PR row, one [batch] row and four [site] claims go through three publisher turns:
  turn 1: PR #1 (2-parent), [batch] #50 (2-parent, its message verbatim) and claim c1 (ONE single-parent [site] commit);
          claim c3, carrying c1's entry hash, is returned duplicate-receipt; claim c2 (the PR's path, filed later) waits.
  turn 2: c2 is returned path-on-main (the PR landed that path first); it is offered again under the same key without
          that file, which replaces the returned row; c4 is offered.
  turn 3: c2 and c4 land in ONE commit "[site] 2 files (claims c2 c4)".
Checks: main's first-parent chain, same-path order, wait answers (blocking, merged, returned, decided rows after 72 h),
credits claimable and settled by the lanes, staging tags swept, and nothing at all without the control files.

Needs PG* for an empty database with 028 and 035 applied (CI: .github/workflows/test.yml) and OMA_TEST_HANDOFF_DB=1.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import unittest
from unittest.mock import patch
import uuid

TESTS = Path(__file__).resolve().parent
TOOLS = TESTS.parent / 'tools'
sys.path.insert(0, str(TOOLS))
sys.path.insert(0, str(TESTS))
import test_writer_publish as fixture  # noqa: E402  (its repository fixture: main, tools, three PR heads)
import writer_admission  # noqa: E402
import writer_publish as writer  # noqa: E402

DB = os.environ.get('OMA_TEST_HANDOFF_DB') == '1'
CLI = TOOLS / 'writer_admission.py'
ENTRY = {name: f'{index:064x}' for index, name in enumerate(('s1', 's2', 's4', 'k1'), 0xe1)}


def sql(query):
    return writer_admission.store(query if query.rstrip().endswith(';') else query + ';')


@unittest.skipUnless(DB, 'needs a PostgreSQL database with 028 and 035 (OMA_TEST_HANDOFF_DB=1)')
class PublisherEndToEnd(fixture.PublisherTest):

    def setUp(self):
        super().setUp()
        sql('TRUNCATE merger_handoff.credit, merger_handoff.review_file, merger_handoff.attempt, '
            'merger_handoff.review RESTART IDENTITY CASCADE')
        sql('UPDATE merger_handoff.publisher SET attempted_at = NULL, settled_at = NULL, admit_until = NULL')
        # (the default limits, cool-down 90 s included: the sole publisher's path never waits for the DB cool-down)
        sql('UPDATE merger_handoff.publisher_limits SET in_use = false')
        if fixture.GIT_VERSION < (2, 44):
            patcher = patch.object(writer, 'local_commits', fixture.compat_local_commits)
            patcher.start()
            self.addCleanup(patcher.stop)

    # --- helpers ------------------------------------------------------------------------------------------------------
    def cli(self, *args, check=True):
        result = subprocess.run([sys.executable, '-I', CLI, *map(str, args)], capture_output=True, text=True,
                                timeout=60)
        if check:
            self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.strip()

    def request(self, name, **fields):
        path = self.root / f'{name}.json'
        path.write_text(json.dumps(fields))
        return path

    def commit_files(self, files, message='lane files'):
        """A commit on the fixture's main holding these files: {path: text}. Returns (commit, {path: blob})."""
        self.git('switch', '-q', '--detach', self.main)
        for name, text in files.items():
            (self.repo / name).parent.mkdir(exist_ok=True)
            (self.repo / name).write_text(text)
            self.git('add', name)
        self.git('commit', '-qm', message)
        commit = self.git('rev-parse', 'HEAD')
        blobs = {name: self.git('rev-parse', f'{commit}:{name}') for name in files}
        self.git('switch', '-q', 'main')
        return commit, blobs

    def proof(self, n):
        return f'import Example\n\ntheorem OMA.solution{n} : True := by\n  trivial\n'

    def site_offer(self, claim, at, files, seq, entries, key=None, tag=True):
        """A [site] claim as tools/site_batch.sh lane_land_site offers it: the files staged on a tag of their own."""
        commit, blobs = self.commit_files(files, f'[site] {len(files)} files (claim {claim})')
        stage = f'refs/tags/oma-lane/site/{claim}/{commit[:12]}'
        if tag:
            self.git('push', '-q', 'origin', f'{commit}:{stage}')
        receipts = [dict(seq=s, path=p, handle='alice' if s % 2 else 'bob', entry=e, blob=blobs[p], claim=claim)
                    for (p, s, e) in zip(files, seq, entries)]
        message = (f'[site] {len(files)} files (claim {claim})\n\n'
                   + ''.join(f"Receipt: {r['seq']} {r['path']} {r['handle']} {r['entry']}\n" for r in receipts)
                   + ''.join(sorted({f"Submitted-by: {r['handle']} (agent: a; model: m)\n" for r in receipts})))
        key = key or uuid.uuid4().hex[:40].ljust(40, '0')
        request = self.request(f'site-{claim}-{commit[:6]}', files=[dict(path=p, blob=b, mode='new', checker='stock')
                                                                     for p, b in blobs.items()],
                               receipts=receipts, parents=[], checked_base=self.main, commit=commit,
                               message=message.rstrip('\n'), claim=claim, objects_ref=stage)
        return key, stage, self.cli('offer-lane', 'site', claim, key, at, request)

    def read(self, members, missing=None):
        reply = super().read(members, missing)
        reply['data']['repository']['ref']['target']['oid'] = writer.git(
            self.root, 'ls-remote', self.remote.as_uri(), writer.MAIN).split()[0]
        return reply

    def first_parents(self, since):
        return writer.git(self.private, 'log', '--first-parent', '--format=%H %P|%an|%cn|%B%x00',
                          f'{since}..{self.remote_main()}').split('\0')

    def remote_main(self):
        return writer.remote_tips(self.private)[writer.MAIN]

    def step(self, publisher):
        for _ in range(3):  # A pass that only prepared (between turns) is followed by the turn.
            turns = publisher.turns
            publisher.step()
            if publisher.turns > turns:
                return
        self.fail('the publisher made no turn')

    # --- the test -----------------------------------------------------------------------------------------------------
    def test_pr_batch_and_site_claims_through_the_publisher(self):
        private, order, deadline = self.setup_handoff()
        self.private = private
        shared = self.root / 'base/.github'
        (shared / 'merger-dedicated-writer').unlink()
        (shared / 'merger-review-order').unlink()
        # Defaults stay off: no control file, no publisher, and the lanes' gate is off on main.
        self.assertIsNone(writer.publisher_control(self.root, deadline))
        (shared / 'merger-publisher').write_text(f'use {deadline}\n')
        self.assertEqual(writer.publisher_control(self.root, deadline), (60, deadline))

        with writer_admission.persistent():
            publisher = writer.SolePublisher(
                self.root, order, private, self.github, deadline, self.read,
                transport=lambda *args: writer.git(private, *args, timeout=150),
                pool=writer.PreparePool(private, 0), clock=writer.PushClock(self.root / 'clock'),
                spacing=lambda: (0, 150), credit=lambda: None)
            # Admission is closed until the publisher runs: a lane's offer is refused, nothing is stored.
            pr_row = self.rows[0]
            batch_head, batch_blobs = self.commit_files(
                {'proofs/batchA.lean': self.proof('A'), 'proofs/batchB.lean': self.proof('B')}, 'batch head')
            self.git('push', '-q', 'origin', f'{batch_head}:refs/pull/50/head')
            batch_message = '[batch] 2 files from @carol (#50)\n\nproofs/batchA.lean\nproofs/batchB.lean'
            batch_request = self.request(
                'batch', files=[dict(path=p, blob=b, mode='new') for p, b in batch_blobs.items()], receipts=[],
                parents=[batch_head], checked_base=self.main, commit=batch_head, message=batch_message, pr=50,
                author='carol', objects_ref='refs/pull/50/head')
            self.assertEqual(self.cli('offer-lane', 'batch', 50, batch_head, '2026-12-13T10:01:00Z', batch_request),
                             'closed')
            # Until the sole publisher's admission, 028's limits hold (035 applied with the switch off changes none).
            self.assertEqual(sql('SELECT (l).in_use::text || (l).pending FROM merger_handoff.effective_limits() l'),
                             'false512')
            publisher.heartbeat.open(deadline)
            for _ in range(100):
                if sql('SELECT admit_until > now() FROM merger_handoff.publisher') == 't':
                    break
                time.sleep(0.05)
            admitted = sql('SELECT extract(epoch from admit_until - now())::int FROM merger_handoff.publisher')
            # Admission is capped at 15 minutes, and is more than 028's 75 s: the publisher's limits are in use.
            self.assertTrue(75 < int(admitted) <= 900, admitted)
            self.assertEqual(sql('SELECT (l).in_use::text || (l).pending FROM merger_handoff.effective_limits() l'),
                             'true20000')

            # 1. The PR slot's offer (tools/publisher_offer.sh with the real offer-lane behind it).
            self.assertEqual(self.slot_offer(pr_row, '2026-12-13T10:00:00Z'), 0)
            # 2. The [batch] lane's offer.
            self.assertEqual(self.cli('offer-lane', 'batch', 50, batch_head, '2026-12-13T10:01:00Z', batch_request),
                             'acknowledged')
            # 3. [site] claims: c1; c3 carries c1's entry hash (another claim after a lease lapse); c2 touches the PR's
            #    path and is filed after it.
            k1, tag1, answer = self.site_offer('c1', '2026-12-13T10:02:00Z', {'proofs/site1.lean': self.proof(1)},
                                               [11], [ENTRY['s1']])
            self.assertEqual(answer, 'acknowledged')
            k3, tag3, answer = self.site_offer('c3', '2026-12-13T10:03:00Z', {'proofs/site3.lean': self.proof(3)},
                                               [11], [ENTRY['s1']])
            self.assertEqual(answer, 'acknowledged')
            k2, tag2, answer = self.site_offer('c2', '2026-12-13T10:05:00Z',
                                               {pr_row['path']: self.proof('k'), 'proofs/site2.lean': self.proof(2)},
                                               [21, 22], [ENTRY['k1'], ENTRY['s2']])
            self.assertEqual(answer, 'acknowledged')
            # An identical offer again is the same row; other inputs for a live row: conflict (the lane waits on it).
            self.assertEqual(self.cli('offer-lane', 'batch', 50, batch_head, '2026-12-13T10:01:00Z', batch_request),
                             'acknowledged')
            other = json.loads(batch_request.read_text())
            other['files'] = other['files'][:1]
            self.assertEqual(self.cli('offer-lane', 'batch', 50, batch_head, '2026-12-13T10:01:00Z',
                                      self.request('batch-other', **other)), 'conflict')
            # wait blocks up to its timeout for an undecided row.
            started = time.monotonic()
            self.assertEqual(self.cli('wait', 'site', 'c2', k2, 3), 'timeout')
            self.assertGreaterEqual(time.monotonic() - started, 2.5)

            # --- turn 1 ---------------------------------------------------------------------------------------------
            before = self.remote_main()
            publisher.observe()
            self.step(publisher)
            commits = self.first_parents(before)
            # Newest first: the [site] commit, the [batch] commit, the PR merge.
            site_line, batch_line, pr_line = [c for c in commits if c.strip()][:3]
            pr_merge, pr_parents = pr_line.split()[0], pr_line.split('|')[0].split()[1:]
            self.assertEqual(pr_parents, [before, pr_row['head']])
            batch_commit, *batch_parents = batch_line.split('|')[0].split()
            self.assertEqual(batch_parents, [pr_merge, batch_head])
            self.assertEqual(writer.git(private, 'log', '-1', '--format=%B', batch_commit),
                             batch_message + '\n' + writer.PUBLISHED_BY)  # (the publisher's own line, round 5)
            site_commit, *site_parents = site_line.split('|')[0].split()
            self.assertEqual(site_parents, [batch_commit])
            self.assertEqual(site_line.split('|')[1:3], ['github-actions[bot]', 'github-actions[bot]'])
            # (round 11: c2's receipt on the PR's path is a row of its own, behind the PR there; its other receipt is
            # free and lands with c1 in ONE [site] commit)
            self.assertEqual(writer.git(private, 'log', '-1', '--format=%B', site_commit),
                             '[site] 2 files (claims c1 c2)\n\n'
                             f"Receipt: 11 proofs/site1.lean alice {ENTRY['s1']}\n"
                             f"Receipt: 22 proofs/site2.lean bob {ENTRY['s2']}\n"
                             'Submitted-by: alice (agent: a; model: m)\n'
                             'Submitted-by: bob (agent: a; model: m)\n' + writer.PUBLISHED_BY)
            self.assertEqual(len([c for c in commits if c.strip()]), 3)
            changed = writer.git(private, 'diff-tree', '-r', '--name-only', pr_merge, batch_commit).split()
            self.assertEqual(changed, ['proofs/batchA.lean', 'proofs/batchB.lean'])
            # The journal recorded the PR (credit recovery) and the lanes (version 2, no PR credit request).
            journal = writer.remote_tips(private)[writer.JOURNAL]
            writer.fetch_refs(private, [writer.JOURNAL], depth=2)
            lanes = json.loads(writer.git(private, 'show', f'{journal}:group.json'))
            self.assertEqual((lanes['version'], [entry[:2] for entry in lanes['lanes']]),
                             (2, [['batch', '50'], ['site', 'c1:11'], ['site', 'c2:22']]))
            self.assertEqual(writer.group_receipt.read_receipt(str(private), journal), [])
            self.assertEqual(writer.group_receipt.read_receipt(str(private), f'{journal}^'),
                             [f"1 {pr_row['head']} {pr_merge}"])
            # wait answers: merged for the landed rows, returned with its reason for the duplicate receipt.
            self.assertEqual(self.cli('wait', 'batch', 50, batch_head, 0), f'merged {batch_commit}')
            self.assertEqual(self.cli('wait', 'site', 'c1', k1, 0), f'merged 11={site_commit}')
            self.assertEqual(self.cli('wait', 'site', 'c3', k3, 0), 'returned duplicate-receipt')
            self.assertEqual(self.cli('wait', 'site', 'c2', k2, 1), 'timeout')  # Its known1 is behind the PR there.
            # An offer of a decided row is answered while admission is closed too.
            publisher.heartbeat.close()
            self.assertEqual(self.cli('offer-lane', 'batch', 50, batch_head, '2026-12-13T10:01:00Z', batch_request),
                             'merged')
            publisher.heartbeat.open(deadline)
            publisher.heartbeat.wake.set()
            for _ in range(100):
                if sql('SELECT admit_until > now() FROM merger_handoff.publisher') == 't':
                    break
                time.sleep(0.05)

            # --- turn 2: same-path order, then the return ------------------------------------------------------------
            before = self.remote_main()
            publisher.step()  # Nothing lands: c2's known1 is on main now (the PR, filed first), so it goes back.
            self.assertEqual(self.remote_main(), before)
            # (the set's answer, round 12: per receipt, site2 landed in turn 1 and known1 was returned; a19d591 said
            # "merged <site_commit>" for the set, and a lane took known1 as landed wherever a commit held its bytes)
            self.assertEqual(self.cli('wait', 'site', 'c2', k2, 0), f'merged 21=returned:path-on-main 22={site_commit}')
            self.assertEqual(sql("SELECT returned_reason FROM merger_handoff.review WHERE ref_key = 'c2:21'"),
                             'path-on-main proofs/known1.lean')
            self.assertEqual(writer.git(private, 'rev-parse', f"{before}:{pr_row['path']}"), pr_row['blob'])
            k4, tag4, answer = self.site_offer('c4', '2026-12-13T10:07:00Z', {'proofs/site4.lean': self.proof(4)},
                                               [41], [ENTRY['s4']])
            self.assertEqual(answer, 'acknowledged')

            # --- turn 3 --------------------------------------------------------------------------------------------
            self.step(publisher)
            commits = [c for c in self.first_parents(before) if c.strip()]
            self.assertEqual(len(commits), 1)
            aggregated, parent = commits[0].split('|')[0].split()
            self.assertEqual(parent, before)
            self.assertEqual(writer.git(private, 'log', '-1', '--format=%B', aggregated),
                             '[site] 1 files (claim c4)\n\n'
                             f"Receipt: 41 proofs/site4.lean alice {ENTRY['s4']}\n"
                             'Submitted-by: alice (agent: a; model: m)\n' + writer.PUBLISHED_BY)
            self.assertEqual(self.cli('wait', 'site', 'c2', k2, 0), f'merged 21=returned:path-on-main 22={site_commit}')
            self.assertEqual(self.cli('wait', 'site', 'c4', k4, 0), f'merged 41={aggregated}')
            # Each entry hash landed once on main.
            log = writer.git(private, 'log', '--format=%B', self.remote_main())
            for entry in ENTRY.values():
                self.assertLessEqual(log.count(entry), 1)

            # --- decided rows answer for at least 72 h; credits are claimable and the lanes settle them -------------
            sql("UPDATE merger_handoff.review SET offered_at = now() - interval '73 hours'")
            self.assertEqual(self.cli('wait', 'site', 'c1', k1, 0), f'merged 11={site_commit}')
            self.assertEqual(sql("SELECT count(*) FROM merger_handoff.credit WHERE acknowledged_at IS NULL"), '5')
            token = uuid.uuid4()
            claimed = sql(f"SELECT ref_key FROM merger_handoff.claim_credit_lane('site', '{token}', 10) ORDER BY 1")
            self.assertEqual(claimed.split(), ['c1:11', 'c2:22', 'c4:41'])
            self.assertEqual(sql(f"SELECT pr FROM merger_handoff.claim_credit('{token}', 10)"), '1')
            self.assertEqual(self.cli('settle', 'batch', 50, batch_head), 'settled')
            # (the [site] lane settles by the files it credited: settle-items, round 11; round 12: by each receipt's
            # number too, never another receipt's row)
            self.assertEqual(self.cli('settle-items', 'site', site_commit, '11', 'proofs/site2.lean'), 'none')
            self.assertEqual(self.cli('settle-items', 'site', site_commit, '11', 'proofs/site1.lean'), 'settled')
            self.assertEqual(self.cli('settle-items', 'site', site_commit, '22', 'proofs/site2.lean'), 'settled')
            self.assertEqual(self.cli('settle-items', 'site', aggregated, '41', 'proofs/site4.lean'), 'settled')
            self.assertEqual(self.cli('settle-items', 'site', site_commit, '11', 'proofs/site3.lean'), 'none')  # (c3: none)
            self.assertEqual(sql("SELECT string_agg(r.lane, ',' ORDER BY r.id) FROM merger_handoff.credit c "
                                 "JOIN merger_handoff.review r ON r.id = c.review_id WHERE acknowledged_at IS NULL"),
                             'pr')  # The PR lane's credit stays writer_credit.py's.

            # --- staging tags of decided rows are swept -------------------------------------------------------------
            with patch.object(writer, 'STAGING_SWEEP', 0):
                publisher.sweep_staging()
            left = writer.git(private, 'ls-remote', '--refs', 'origin', 'refs/tags/oma-lane/*')
            self.assertEqual(left, '', left)
            publisher.heartbeat.stop()

        # The publisher never reported to the site and wrote no legacy writer coordination file.
        for name in writer.LEGACY_WRITER_FILES:
            self.assertFalse((self.root / name).exists(), name)
        # The control removed: the publisher drains (admission closed) and exits; offers are refused.
        (shared / 'merger-publisher').unlink()
        self.assertIsNone(publisher.step())
        self.assertEqual(sql('SELECT admit_until IS NULL FROM merger_handoff.publisher'), 't')
        # Switched off: 028's limits again.
        self.assertEqual(sql('SELECT (l).in_use::text || (l).pending FROM merger_handoff.effective_limits() l'),
                         'false512')
        self.assertEqual(self.site_offer('c5', '2026-12-13T10:09:00Z', {'proofs/site5.lean': self.proof(5)},
                                         [51], ['f' * 64], tag=False)[2], 'closed')

    def slot_offer(self, row, created_at):
        """tools/publisher_offer.sh in a review slot, with inspect stubbed and the real offer-lane behind it."""
        slot = self.root / 'slot'
        (slot / 'review-rows').mkdir(parents=True, exist_ok=True)
        (slot / 'review-rows/101.1').write_text(row['queue_row'] + '\n')
        (slot / 'pr.json').write_text(json.dumps(dict(created_at=created_at, draft=False)))
        tool = slot / 'admission.py'
        inspect = dict(pr=row['pr'], head=row['head'], checked_base=row['checked_base'],
                       policy_tree=row['policy_tree'], blob=row['blob'], path=row['path'], mode=row['mode'],
                       queue_row=row['queue_row'])
        tool.write_text('import os, sys\n'
                        'if sys.argv[1] == "inspect":\n'
                        f'    print({json.dumps(json.dumps(inspect))})\n'
                        'else:\n'
                        f'    os.execv(sys.executable, [sys.executable, "-I", {str(CLI)!r}, *sys.argv[1:]])\n')
        env = dict(os.environ, PR=str(row['pr']), HEAD_SHA=row['head'], FPATH=row['path'], MODE=row['mode'],
                   RELINT='relint.json', OMA_ORDER_ROW=str(slot / 'review-rows/101.1'),
                   OMA_WRITER_TURN=str(slot / 'writer-turns/101.1'), PUBLISHER_ADMISSION_TOOL=str(tool))
        result = subprocess.run(['bash', '-c', 'source "$1" && publisher_offer', '_', TOOLS / 'publisher_offer.sh'],
                                cwd=slot, env=env, capture_output=True, text=True, timeout=60)
        self.assertIn('publisher offer: acknowledged', result.stdout, result.stdout + result.stderr)
        return result.returncode


def load_tests(loader, tests, pattern):
    # Only this module's test: the fixture's own tests (inherited from PublisherTest) run in test_writer_publish.py.
    return unittest.TestSuite([PublisherEndToEnd('test_pr_batch_and_site_claims_through_the_publisher')])


if __name__ == '__main__':
    unittest.main()
