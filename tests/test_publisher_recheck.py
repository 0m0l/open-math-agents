"""Round 2: the sole publisher's checks of [batch] and [site] rows at publication time, on a real PostgreSQL with 028 and
035 (OMA_TEST_HANDOFF_DB=1) and a local bare origin, with the real SolePublisher.step().

  * a [batch] row's head commit is fetched even when its blobs are already local (else commit-tree fails every turn);
  * a [batch] row goes through the turn's GraphQL read with the PR rows: a closed batch PR (or one whose head moved) is
    returned, not published;
  * a new proof of a statement flagged in review at main is returned (flagged);
  * a prerequisite changed on main since the lane's check is returned (prerequisite-changed); one landing earlier in
    the same push is fine;
  * when the lint's inputs changed since checked_base, the files are linted again on the proposed tree (lint);
  * [batch] rows get a share of the width while PR rows fill it;
  * a lane row whose commit cannot be built goes back alone (unbuildable): the rest of the push lands;
  * the push is gated under the main lock: no push once the control is gone, or while another writer holds the lock.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import unittest
from unittest.mock import patch

TESTS = Path(__file__).resolve().parent
TOOLS = TESTS.parent / 'tools'
sys.path.insert(0, str(TOOLS))
sys.path.insert(0, str(TESTS))
import test_writer_publish as fixture  # noqa: E402
import writer_admission  # noqa: E402
import writer_publish as writer  # noqa: E402

DB = os.environ.get('OMA_TEST_HANDOFF_DB') == '1'
PROOF = 'import Example\n\ntheorem OMA.solution : type_of% @Example.target := by\n  exact?\n'


def sql(query):
    return writer_admission.store(query if query.rstrip().endswith(';') else query + ';')


@unittest.skipUnless(DB, 'needs a PostgreSQL database with 028 and 035 (OMA_TEST_HANDOFF_DB=1)')
class LaneRecheck(fixture.PublisherTest):

    def setUp(self):
        super().setUp()
        sql('TRUNCATE merger_handoff.credit, merger_handoff.review_file, merger_handoff.attempt, '
            'merger_handoff.review RESTART IDENTITY CASCADE')
        sql('UPDATE merger_handoff.publisher SET attempted_at = NULL, settled_at = NULL, admit_until = NULL')
        sql('UPDATE merger_handoff.publisher_limits SET in_use = false')
        if fixture.GIT_VERSION < (2, 44):
            patcher = patch.object(writer, 'local_commits', fixture.compat_local_commits)
            patcher.start()
            self.addCleanup(patcher.stop)
        self.closed = set()   # PR numbers GitHub reports closed
        self.moved = {}       # PR number -> the head GitHub reports

    # --- helpers --------------------------------------------------------------------------------------------------
    def start(self, width=None):
        private, order, deadline = self.setup_handoff()
        self.private, self.order, self.deadline = private, order, deadline
        shared = self.root / 'base/.github'
        (shared / 'merger-dedicated-writer').unlink()
        (shared / 'merger-review-order').unlink()
        (shared / 'merger-publisher').write_text(f'use {deadline}' + (f' {width}' if width else '') + '\n')
        publisher = writer.SolePublisher(
            self.root, order, private, self.github, deadline, self.reader,
            transport=lambda *args: writer.git(private, *args, timeout=150),
            pool=writer.PreparePool(private, 0), clock=writer.PushClock(self.root / 'clock'),
            spacing=lambda: (0, 150), credit=lambda: None)
        self.addCleanup(publisher.heartbeat.stop)
        self.assertEqual(sql(f'SELECT merger_handoff.admission(to_timestamp({deadline}), true)'), 't')
        publisher.observe()
        return publisher

    def reader(self, members, missing=None):
        reply = self.read(members, missing)
        repository = reply['data']['repository']
        repository['ref']['target']['oid'] = self.remote_main()
        for member in members:
            entry = repository.get(f'p{member.pr}')
            if entry is None:
                continue
            if member.pr in self.closed:
                entry['state'] = 'CLOSED'
            if member.pr in self.moved:
                entry['headRefOid'] = self.moved[member.pr]
        return reply

    def remote_main(self):
        return writer.git(self.root, 'ls-remote', self.remote.as_uri(), writer.MAIN).split()[0]

    def commit_on(self, base, files, message='files', parents=True):
        self.git('switch', '-q', '--detach', base)
        for name, text in files.items():
            target = self.repo / name
            target.parent.mkdir(parents=True, exist_ok=True)
            if text is None:
                self.git('rm', '-q', name)
                continue
            target.write_text(text)
            self.git('add', name)
        self.git('commit', '-qm', message)
        commit = self.git('rev-parse', 'HEAD')
        self.git('switch', '-q', 'main')
        return commit

    def advance_main(self, files, message='main moves'):
        """Another commit on origin's main (a maintainer's): returns it."""
        commit = self.commit_on(self.remote_main(), files, message)
        self.git('push', '-q', 'origin', f'{commit}:{writer.MAIN}')
        return commit

    def offer_batch(self, number, files, base=None, at='2026-12-13T10:01:00Z'):
        base = base or self.remote_main()
        head = self.commit_on(base, files, f'batch {number}')
        self.git('push', '-q', 'origin', f'+{head}:refs/pull/{number}/head')
        blobs = {path: self.git('rev-parse', f'{head}:{path}') for path in files}
        message = f'[batch] {len(files)} files from @carol (#{number})\n\n' + '\n'.join(files)
        request = dict(files=[dict(path=p, blob=b, mode='new') for p, b in blobs.items()], receipts=[],
                       parents=[head], checked_base=base, commit=head, message=message, pr=number, author='carol',
                       objects_ref=f'refs/pull/{number}/head')
        item = writer_admission.lane_request('batch', str(number), head, at, request)
        self.assertEqual(writer_admission.offer(item), 'acknowledged')
        return head

    def offer_site(self, claim, files, base=None, at='2026-12-13T10:02:00Z', seq=1, times=None, audit=None,
                   checkers=True):
        base = base or self.remote_main()
        commit = self.commit_on(base, files, f'staging {claim}')
        stage = f'refs/tags/oma-lane/site/{claim}/{commit[:12]}'
        self.git('push', '-q', 'origin', f'{commit}:{stage}')
        blobs = {path: self.git('rev-parse', f'{commit}:{path}') for path in files}
        receipts = [dict(seq=seq + n, path=p, handle='alice', entry=f'{seq + n:064x}', blob=b, claim=claim)
                    for n, (p, b) in enumerate(blobs.items())]
        message = (f'[site] {len(files)} files (claim {claim})\n\n'
                   + ''.join(f"Receipt: {r['seq']} {r['path']} alice {r['entry']}\n" for r in receipts)
                   # (land mode: the checking server's accepts, as tools/site_batch.sh message() names them)
                   + ''.join(f'Land-audit: leanfast {path} {env}\n' for path, env in (audit or {}).items())
                   + 'Submitted-by: alice (agent: a; model: m)')
        # (the receipt set's key, as tools/site_batch.sh lane_site_key: the rest of a split row is a new head)
        key = hashlib.sha1(''.join(sorted(f"{r['seq']} {r['entry']}\n" for r in receipts)).encode()).hexdigest()
        # (each file's checker, as tools/site_batch.sh offers it: leanfast for a land-mode accept, else stock)
        request = dict(files=[dict(path=p, blob=b, mode='new',
                                   **({'checker': 'leanfast' if p in (audit or {}) else 'stock'} if checkers else {}),
                                   **({'filing_at': times[p]} if times else {}))
                              for p, b in blobs.items()], receipts=receipts,
                       parents=[], checked_base=base, commit=commit, message=message, claim=claim,
                       objects_ref=stage)
        self.assertEqual(writer_admission.offer(writer_admission.lane_request('site', claim, key, at, request)),
                         'acknowledged')
        return key

    def offer_pr(self, row, at='2026-12-13T09:00:00Z'):
        request = dict(files=[dict(path=row['path'], blob=row['blob'], mode=row['mode'])], receipts=[],
                       parents=[row['head']], checked_base=row['checked_base'], policy_tree=row['policy_tree'],
                       queue_row=row['queue_row'])
        self.assertEqual(writer_admission.offer(writer_admission.lane_request('pr', str(row['pr']), row['head'], at,
                                                                              request)), 'acknowledged')

    def outcome(self, lane, key, head):
        return sql(f"SELECT merger_handoff.outcome('{lane}', '{key}', '{head}')")

    def turn(self, publisher):
        before = self.remote_main()
        for _ in range(3):
            turns = publisher.turns
            publisher.step()
            if publisher.turns > turns:
                break
        return before, self.remote_main()

    # --- the cases ------------------------------------------------------------------------------------------------
    def test_batch_head_is_fetched_even_when_its_blobs_are_local(self):
        publisher = self.start()
        head = self.offer_batch(60, {'proofs/known2.lean': PROOF})
        # The same bytes are already in the publisher's clone (another row carried them): only the head is missing.
        writer.git(self.private, 'hash-object', '-w', '--stdin', data=PROOF)
        self.assertFalse(writer.local_commits(self.private, {head}))
        before, after = self.turn(publisher)
        self.assertNotEqual(after, before)
        self.assertEqual(writer.git(self.private, 'log', '-1', '--format=%P', after), f'{before} {head}')
        self.assertEqual(self.outcome('batch', '60', head), f'merged {after}')

    def test_a_batch_pr_closed_or_moved_since_its_offer_is_not_published(self):
        publisher = self.start()
        closed = self.offer_batch(61, {'proofs/known2.lean': PROOF})
        moved = self.offer_batch(62, {'proofs/known3.lean': PROOF + '\n'})
        self.closed.add(61)
        self.moved[62] = 'f' * 40
        before, after = self.turn(publisher)
        self.assertEqual(after, before)
        self.assertEqual(self.outcome('batch', '61', closed), 'returned pr-changed')
        self.assertEqual(self.outcome('batch', '62', moved), 'returned pr-changed')

    def test_a_new_proof_of_a_statement_flagged_at_main_is_returned(self):
        publisher = self.start()
        base = self.remote_main()
        key = self.offer_site('c1', {'proofs/known2.lean': PROOF}, base=base)
        good = self.offer_site('c2', {'proofs/known3.lean': PROOF}, base=base, seq=5)
        # Flagged after the lane's check.
        self.advance_main({'content/open_review.json': json.dumps({'flagged': {'known2': {'by': 'reviewer'}}})})
        publisher.observe()
        before, after = self.turn(publisher)
        self.assertEqual(self.outcome('site', 'c1', key), 'returned flagged proofs/known2.lean')
        self.assertEqual(self.outcome('site', 'c2', good), f'merged 5={after}')
        self.assertEqual(writer.git(self.private, 'diff-tree', '-r', '--name-only', before, after), 'proofs/known3.lean')

    def test_a_prerequisite_changed_since_the_check_is_returned_one_in_the_push_is_fine(self):
        publisher = self.start()
        statement = 'import Mathlib\nnamespace OMA.S_x\ntheorem main : True := trivial\nend OMA.S_x\n'
        base = self.advance_main({'statements/known2.lean': statement})
        key = self.offer_site('c1', {'proofs/known2.lean': PROOF}, base=base)
        self.advance_main({'statements/known2.lean': statement + '-- changed\n'})
        # A proof whose statement lands in the same push from another row OF ITS CLAIM (the claim's check read that very
        # file) lands. (Round 4: one whose statement another lane's row lands is returned: below.)
        batch = self.offer_batch(63, {'statements/known8.lean': statement}, at='2026-12-13T09:59:00Z')
        supplier = self.offer_site('c2', {'statements/known9.lean': statement}, seq=3)
        dependent = self.offer_site('c2', {'proofs/known9.lean': PROOF}, seq=5)
        publisher.observe()
        before, after = self.turn(publisher)
        self.assertEqual(self.outcome('site', 'c1', key), 'returned prerequisite-changed proofs/known2.lean')
        self.assertTrue(self.outcome('batch', '63', batch).startswith('merged '))
        self.assertEqual(self.outcome('site', 'c2', supplier), f'merged 3={after}')
        self.assertEqual(self.outcome('site', 'c2', dependent), f'merged 5={after}')

    def test_a_prerequisite_only_another_lanes_row_supplies_is_returned(self):
        # Round 4: the lane checked proofs/known9.lean on checked_base, where its statement is absent; a [batch] row of
        # another pull request lands statements/known9.lean in the same push. 9702379 took that as the prerequisite
        # (any selected row supplying the path), though the lane never checked the proof against that file.
        publisher = self.start()
        statement = 'import Mathlib\nnamespace OMA.S_x\ntheorem main : True := trivial\nend OMA.S_x\n'
        batch = self.offer_batch(64, {'statements/known9.lean': statement}, at='2026-12-13T09:59:00Z')
        dependent = self.offer_site('c3', {'proofs/known9.lean': PROOF}, seq=5)
        before, after = self.turn(publisher)
        self.assertTrue(self.outcome('batch', '64', batch).startswith('merged '))
        self.assertEqual(self.outcome('site', 'c3', dependent), 'returned prerequisite-changed proofs/known9.lean')
        self.assertEqual(writer.git(self.private, 'ls-tree', '--name-only', after, '--', 'proofs/known9.lean'), '')

    def test_a_prerequisite_of_an_undecided_row_outside_the_selection_is_not_taken_as_absent(self):
        # Round 4: the claim's statement row is undecided but not in this turn's selection (the frontier holds a
        # limited number of rows a lane: one here, and the proof's row was filed first); the proof is selected alone.
        # 9702379 took "absent at checked_base and not pending" from the selection only, and landed the proof on a
        # tree without its statement. The undecided rows are read from the store.
        publisher = self.start()
        statement = 'import Mathlib\nnamespace OMA.S_x\ntheorem main : True := trivial\nend OMA.S_x\n'
        dependent = self.offer_site('c4', {'proofs/known9.lean': PROOF}, seq=5, at='2026-12-13T10:00:00Z')
        supplier = self.offer_site('c4', {'statements/known9.lean': statement}, seq=3, at='2026-12-13T10:05:00Z')
        with patch.object(writer.frontier, '__defaults__', (1, None)):
            before, after = self.turn(publisher)
        self.assertEqual(self.outcome('site', 'c4', dependent), 'returned prerequisite-dropped proofs/known9.lean')
        self.assertEqual(writer.git(self.private, 'ls-tree', '--name-only', after, '--', 'proofs/known9.lean'), '')
        self.assertNotEqual(self.outcome('site', 'c4', supplier), 'returned')  # (it lands later, or waits)

    def test_lint_runs_again_on_the_proposed_tree_when_its_inputs_changed(self):
        publisher = self.start()
        base = self.remote_main()
        failing = self.offer_site('c1', {'proofs/known2.lean': PROOF}, base=base)
        passing = self.offer_site('c2', {'proofs/known3.lean': PROOF}, base=base, seq=5)
        catalog = json.loads(writer.git(self.private, 'show', f'{base}:data/catalog.json'))
        catalog['problems'] = [p for p in catalog['problems'] if p['id'] != 'known2']
        self.advance_main({'data/catalog.json': json.dumps(catalog)})  # known2 is no longer a problem
        publisher.observe()
        before, after = self.turn(publisher)
        self.assertEqual(self.outcome('site', 'c1', failing), 'returned lint proofs/known2.lean')
        self.assertEqual(self.outcome('site', 'c2', passing), f'merged 5={after}')
        self.assertEqual(writer.git(self.private, '--no-optional-locks', 'status', '--porcelain', '--', 'proofs',
                                    'statements', 'data', 'tools'), '')

    def test_batch_rows_get_a_share_of_the_width_while_pr_rows_fill_it(self):
        publisher = self.start(width=2)
        for row in self.rows[:2]:
            self.offer_pr(row)
        head = self.offer_batch(64, {'proofs/known3.lean': PROOF + '\n'})
        before, after = self.turn(publisher)
        self.assertEqual(self.outcome('batch', '64', head), f'merged {after}')
        merged = sql("SELECT count(*) FROM merger_handoff.review WHERE lane = 'pr' AND disposition = 'merged'")
        self.assertEqual(merged, '1')  # The other PR row waits for the next turn.

    def test_an_unbuildable_lane_row_goes_back_alone(self):
        publisher = self.start()
        self.offer_pr(self.rows[0])
        bad = self.offer_batch(65, {'proofs/known2.lean': PROOF})
        site = self.offer_site('c1', {'proofs/known3.lean': PROOF}, seq=5)
        real = writer.lane_commit

        def lane_commit(repo, parent, files, message, second=None):
            if second == bad:
                raise ValueError('lane commit differs from its files')
            return real(repo, parent, files, message, second)

        with patch.object(writer, 'lane_commit', lane_commit):
            before, after = self.turn(publisher)
        self.assertNotEqual(after, before)
        self.assertEqual(self.outcome('batch', '65', bad), 'returned unbuildable')
        self.assertEqual(self.outcome('site', 'c1', site), f'merged 5={after}')
        self.assertEqual(sql("SELECT disposition FROM merger_handoff.review WHERE lane = 'pr'"), 'merged')

    def test_no_push_once_the_control_is_gone_or_while_another_writer_holds_the_lock(self):
        publisher = self.start()
        self.offer_pr(self.rows[0])
        control = self.root / 'base/.github/merger-publisher'
        text = control.read_text()
        reader = self.reader

        def rollback_during_the_turn(members, missing=None):
            control.unlink(missing_ok=True)  # The switch goes off while the turn builds its chain.
            return reader(members, missing)

        self.reader = rollback_during_the_turn
        publisher.read = rollback_during_the_turn
        before = self.remote_main()
        publisher.step()
        self.assertEqual(self.remote_main(), before)
        self.assertIsNone(writer.current_plan())  # Nothing staged either.
        control.write_text(text)
        publisher.read = self.reader = reader
        # Another writer (git_merge.sh's leader at a cut-over) holds the runner's main lock: no push this turn.
        with writer.exclusive(writer.MAIN_LOCK) as held:
            self.assertTrue(held)
            before, after = self.turn(publisher)
            self.assertEqual(after, before)
        before, after = self.turn(publisher)
        self.assertNotEqual(after, before)

    # --- round 3 ----------------------------------------------------------------------------------------------------
    def test_dependents_of_a_dropped_row_are_dropped_transitively(self):
        # A statement row that cannot be built is left out; the reduction checked against that statement, and the proof
        # checked against the reduction, must not land without it (7107831 published both).
        publisher = self.start()
        statement = 'import Mathlib\nnamespace OMA.S_x\ntheorem main : True := trivial\nend OMA.S_x\n'
        base = self.remote_main()
        bad = self.offer_batch(70, {'statements/known9.lean': statement}, base=base, at='2026-12-13T09:50:00Z')
        reduction = self.offer_batch(71, {'reductions/known9.R1.lean': statement + '-- r\n'}, base=base,
                                     at='2026-12-13T09:55:00Z')
        proof = self.offer_site('c1', {'proofs/known9.R1.H1.lean': PROOF}, base=base, seq=5)
        clean = self.offer_site('c2', {'proofs/known3.lean': PROOF}, base=base, seq=9)
        real = writer.lane_commit

        def lane_commit(repo, parent, files, message, second=None):
            if second == bad:
                raise ValueError('lane commit differs from its files')
            return real(repo, parent, files, message, second)

        with patch.object(writer, 'lane_commit', lane_commit):
            before, after = self.turn(publisher)
        self.assertEqual(self.outcome('batch', '70', bad), 'returned unbuildable')
        self.assertTrue(self.outcome('batch', '71', reduction).startswith('returned prerequisite-'))
        self.assertTrue(self.outcome('site', 'c1', proof).startswith('returned prerequisite-'))
        self.assertEqual(self.outcome('site', 'c2', clean), f'merged 9={after}')
        self.assertEqual(writer.git(self.private, 'diff-tree', '-r', '--name-only', before, after), 'proofs/known3.lean')

    def test_a_dependent_of_a_pr_row_refused_by_the_chain_is_dropped(self):
        # The [batch] row is checked with the PR row's file in the chain (its prerequisite, here); group_commits then
        # refuses the PR row (RULE). 7107831 still landed the dependent.
        publisher = self.start()
        self.offer_pr(self.rows[0])
        dependent = self.offer_batch(72, {'proofs/known1.R1.H1.lean': PROOF}, at='2026-12-13T09:59:00Z')
        real_build, real_prerequisite = writer.build_chain, writer.prerequisite_of

        def build_chain(repo, tips, spool, results, names, returned=None, batch=(), site=(), failed=None):
            if returned is not None and names:
                returned.extend(names.values())  # group_commits answers RULE for the PR row
                names = {}
            return real_build(repo, tips, spool, results, names, returned, batch, site, failed)

        def prerequisite_of(path):
            return 'proofs/known1.lean' if path == 'proofs/known1.R1.H1.lean' else real_prerequisite(path)

        with patch.object(writer, 'build_chain', build_chain), patch.object(writer, 'prerequisite_of', prerequisite_of):
            before, after = self.turn(publisher)
        self.assertEqual(after, before)
        self.assertTrue(self.outcome('batch', '72', dependent).startswith('returned prerequisite-'))

    def test_one_pr_number_twice_does_not_stall_the_guard(self):
        # Two undecided rows of PR 1 (an old head and a new one): 7107831 read both in one GraphQL read, which
        # planning_subset refuses, so no PR row and no [batch] row landed any more.
        publisher = self.start()
        self.offer_pr(self.rows[0])
        self.git('switch', '-q', '--detach', self.rows[0]['head'])
        (self.repo / 'proofs/known2.lean').write_text(PROOF)
        self.git('add', 'proofs/known2.lean')
        self.git('commit', '-qm', 'second file')
        head = self.git('rev-parse', 'HEAD')
        self.git('switch', '-q', 'main')
        self.git('push', '-q', 'origin', f'{head}:refs/pull/1/head')
        second = dict(self.rows[1], id=None, pr=1, head=head, blob=self.git('rev-parse', f'{head}:proofs/known2.lean'),
                      queue_row=f"201\t{head}\t1\turl\ttime\tsuccess\tcheck-proof #1")
        self.offer_pr(second, at='2026-12-13T09:01:00Z')
        batch = self.offer_batch(73, {'proofs/known3.lean': PROOF})
        self.moved[1] = head  # GitHub: PR 1 is at its new head.
        before, after = self.turn(publisher)
        self.assertNotEqual(after, before)
        self.assertEqual(self.outcome('batch', '73', batch), f'merged {after}')
        self.turn(publisher)  # (one row of a pull request per chain: the other is in the next push)
        self.assertEqual(sql(f"SELECT disposition FROM merger_handoff.review WHERE lane = 'pr' AND head = '{head}'"),
                         'merged')
        self.assertEqual(sql("SELECT disposition FROM merger_handoff.review "
                             f"WHERE lane = 'pr' AND head = '{self.rows[0]['head']}'"), 'retry')

    def test_two_heads_of_one_batch_pr_never_land_in_one_push(self):
        # Round 4: two undecided [batch] rows of PR 80 (head H1, then H2 with other files). 9702379 read the second head
        # in a GraphQL read of its own, so both passed (each read a snapshot of its own) and both landed in one push.
        # One revision of a pull request per plan, and each number read once per snapshot.
        publisher = self.start()
        first = self.offer_batch(80, {'proofs/known2.lean': PROOF})
        # (the first head's objects are in the publisher's clone already: its row is buildable after the PR moved on)
        writer.git(self.private, 'fetch', '-q', 'origin', '+refs/pull/80/head:refs/keep/80')
        second = self.offer_batch(80, {'proofs/known3.lean': PROOF + '\n'}, at='2026-12-13T10:02:00Z')
        reads, reader = [], publisher.read

        def read(members, missing=None):
            reads.append([member.pr for member in members])
            return reader(members, missing)

        publisher.read = read
        before, after = self.turn(publisher)
        self.assertNotEqual(after, before)
        landed = [head for head in (first, second) if self.outcome('batch', '80', head).startswith('merged ')]
        self.assertEqual(len(landed), 1, landed)
        self.assertEqual(writer.git(self.private, 'rev-list', '--first-parent', '--count', f'{before}..{after}'), '1')
        self.assertTrue(reads and all(numbers.count(80) <= 1 for numbers in reads), reads)
        self.assertNotIn(80, [n for numbers in reads[1:] for n in numbers])  # (never a second read of PR 80 per plan)

    def test_width_one_alternates_between_batch_and_pr_rows(self):
        # 7107831 gave the one slot to a waiting [batch] row on every turn: PR rows waited for every batch.
        publisher = self.start(width=1)
        self.offer_pr(self.rows[0])
        first = self.offer_batch(74, {'proofs/known2.lean': PROOF})
        second = self.offer_batch(75, {'proofs/known3.lean': PROOF + '\n'})
        self.turn(publisher)
        self.turn(publisher)
        self.assertEqual(sql("SELECT disposition FROM merger_handoff.review WHERE lane = 'pr'"), 'merged')
        self.assertEqual(sum(self.outcome('batch', key, head).startswith('merged ')
                             for key, head in (('74', first), ('75', second))), 1)
        self.turn(publisher)
        self.assertTrue(self.outcome('batch', '75', second).startswith('merged '))

    def test_the_eligibility_read_is_the_last_step_before_the_push(self):
        publisher = self.start()
        self.offer_pr(self.rows[0])
        self.offer_batch(76, {'proofs/known2.lean': PROOF})
        events = []
        reader, real_commit, transport = publisher.read, writer.lane_commit, publisher.transport

        def read(members, missing=None):
            events.append('read')
            return reader(members, missing)

        def lane_commit(*args, **kwargs):
            events.append('build')
            return real_commit(*args, **kwargs)

        def push(*args):
            events.append('push')
            return transport(*args)

        publisher.read, publisher.transport = read, push
        with patch.object(writer, 'lane_commit', lane_commit):
            before, after = self.turn(publisher)
        self.assertNotEqual(after, before)
        self.assertEqual(events[-2:], ['read', 'push'])
        self.assertLess(max(i for i, e in enumerate(events) if e == 'build'), events.index('read'))

    def test_no_push_while_a_review_holds_the_dispatch_lock(self):
        # tools/merger_order.sh reserves a file turn under writer-dispatch.lock (shared): the publisher's filing-order
        # read and its push happen under that lock, exclusively, so no turn is reserved between them.
        publisher = self.start()
        self.offer_pr(self.rows[0])
        with writer.exclusive(self.root / 'writer-dispatch.lock') as held:
            self.assertTrue(held)
            before, after = self.turn(publisher)
            self.assertEqual(after, before)
        before, after = self.turn(publisher)
        self.assertNotEqual(after, before)

    def test_switching_off_closes_admission_before_a_staged_attempt_is_recovered(self):
        publisher = self.start()
        publisher.heartbeat.open(self.deadline)
        time.sleep(0.5)
        self.assertNotEqual(sql('SELECT admit_until IS NULL FROM merger_handoff.publisher'), 't')
        (self.root / 'base/.github/merger-publisher').unlink()
        plan = dict(main_before='a' * 40, main_after='b' * 40, journal_before=None, journal_after='c' * 40,
                    owner_before='d' * 40, owner_after='e' * 40, members=[])
        with patch.object(writer, 'current_plan', lambda: plan), \
                patch.object(writer.SolePublisher, 'recover', lambda this, staged: None):
            self.assertEqual(publisher.step(), 10)
        self.assertEqual(sql('SELECT admit_until IS NULL FROM merger_handoff.publisher'), 't')
        self.assertEqual(offer_closed(self), 'closed')

    def test_switch_off_keeps_ordinary_writers_out_until_the_attempt_is_resolved_and_drained(self):
        # Round 4: the cut-over barrier. With the switch off the ordinary writers no longer stand aside, so while a
        # staged attempt is unresolved, and until drain() has given every row back, writer-block-main holds them; the
        # recovery runs under the runner's main lock. 9702379 set no barrier and recovered without the lock.
        publisher = self.start()
        publisher.main_lock = self.root / 'main.lock'
        block = self.root / 'writer-block-main'
        plan = dict(main_before='a' * 40, main_after='b' * 40, journal_before=None, journal_after='c' * 40,
                    owner_before='d' * 40, owner_after='e' * 40, members=[])
        staged = [plan]
        reconciled = []
        real_store = writer.store
        (self.root / 'base/.github/merger-publisher').unlink()
        publisher.owner = None
        with patch.object(writer, 'current_plan', lambda: staged[0]), \
                patch.object(writer, 'reconcile', lambda *args: reconciled.append(1) or False), \
                patch.object(writer, 'remote_tips', lambda *args, **kw: {writer.MAIN: 'f' * 40, writer.JOURNAL: None,
                                                                         writer.OWNER: 'd' * 40}), \
                patch.object(writer, 'fence', lambda *args: 'e' * 40), \
                patch.object(writer, 'store', lambda query: 'f' if 'release_fenced' in query else real_store(query)):
            with writer.exclusive(publisher.main_lock) as held:
                self.assertTrue(held)
                self.assertEqual(publisher.step(), 10)
                self.assertTrue(block.exists())
                self.assertEqual(reconciled, [])  # (another writer holds the main lock: not recovered now)
            publisher.step()
            self.assertEqual(reconciled, [1, 1])  # (read, fenced, read again; release_fenced holds it)
            self.assertTrue(block.exists())  # (still staged)
            publisher.shutdown_barrier()
            self.assertTrue(block.exists())
        staged[0] = None
        self.assertIsNone(publisher.step())  # drained
        self.assertFalse(block.exists())
        publisher.shutdown_barrier()
        self.assertFalse(block.exists())

    def test_a_restart_with_the_control_off_gives_undecided_lane_rows_back(self):
        # Round 5: a restart with the sole publisher's control off runs the ordinary writer (writer_publish.Publisher),
        # whose waiting() holds PR reviews only: de36253 left [batch]/[site] rows offered before the switch (or in the
        # admission window a previous process left open) undecided until a sole publisher ran again, and the lanes
        # waited out their whole budget. The ordinary writer gives them back to their lanes, whatever its own control.
        self.start()
        head = self.offer_batch(93, {'proofs/r93.lean': PROOF})
        key = self.offer_site('c93', {'statements/r93s.lean': 'theorem s : True := trivial\n'}, seq=93)
        (self.root / 'base/.github/merger-publisher').unlink()
        legacy = writer.Publisher(self.root, self.order, self.private, self.github, self.deadline,
                                  self.root / 'main.lock', self.reader, lambda: True,
                                  lambda *_: self.fail('the ordinary writer pushed'))
        legacy.tick()
        self.assertEqual(self.outcome('batch', '93', head), 'returned publisher-off')
        self.assertEqual(self.outcome('site', 'c93', key), 'returned publisher-off')
        # (the control on again: a writer process still running at the switch leaves them to the sole publisher)
        self.assertEqual(sql(f'SELECT merger_handoff.admission(to_timestamp({self.deadline}), true)'), 't')
        head = self.offer_batch(94, {'proofs/r94.lean': PROOF})
        (self.root / 'base/.github/merger-publisher').write_text(f'use {self.deadline}\n')
        legacy.tick()
        self.assertEqual(self.outcome('batch', '94', head), 'pending')

    def test_every_lane_landing_carries_the_publishers_line(self):
        # Round 5: the lanes' credit sweeps read the publisher's journal only for a landing that carries this line
        # (tools/batch_lib.sh publisher_landing), so with no publisher history they make no remote call of their own.
        publisher = self.start()
        self.offer_batch(95, {'proofs/r95.lean': PROOF})
        self.offer_site('c95', {'statements/r95s.lean': 'theorem s : True := trivial\n'}, seq=95)
        before, after = self.turn(publisher)
        self.assertNotEqual(after, before)
        landed = writer.git(self.private, 'log', '--first-parent', '--format=%H', f'{before}..{after}').split()
        self.assertEqual(len(landed), 2)
        for commit in landed:
            body = writer.git(self.private, 'log', '-1', '--format=%B', commit).splitlines()
            self.assertEqual(body[-1], writer.PUBLISHED_BY, body)
            self.assertEqual(body.count(writer.PUBLISHED_BY), 1, body)

    # --- the land audit (tools/land_audit.py) on the publisher's landings ---------------------------------------------
    def fast_checker_offers(self, env):
        """PR row 1 a stock accept, PR row 2 the checking server's accept (this runner's trusted batch verdict file says
        so, as tools/batch_verdicts.sh writes it); [site] claim c1 a land-mode accept (its Land-audit: line), claim c2
        checked here."""
        for row in self.rows[:2]:
            if row['pr'] == 2:
                vid = f"b2-{row['head'][:12]}"
                row['queue_row'] = f"{vid}\t{row['head']}\t3\turl\ttime\tsuccess\tbatch #2\tbatch"
                (self.root / 'batch' / vid).mkdir(parents=True)
                (self.root / 'batch' / vid / 'verdict.json').write_text(json.dumps(
                    dict(verdict='accepted', problem='known2', checker='remote', env_commit=env)))
            self.offer_pr(row)
        statement = 'import Mathlib\nnamespace OMA.S_x\ntheorem main : True := trivial\nend OMA.S_x\n'
        fast = self.offer_site('c1', {'proofs/known3.lean': PROOF}, seq=5, audit={'proofs/known3.lean': env})
        stock = self.offer_site('c2', {'statements/known9.lean': statement}, seq=7)
        return fast, stock

    def census_plan(self, start, main):
        """tools/land_audit.py plan over origin's main from `start`: the items the audit queues."""
        mirror, state, out = self.root / 'audit-mirror.git', self.root / 'audit-state', self.root / 'audit-plan'
        writer.git(self.root, 'clone', '-q', '--bare', self.remote.as_uri(), mirror)
        state.mkdir()
        run = subprocess.run([sys.executable, '-I', str(TOOLS / 'land_audit.py'), 'plan', '--repo', str(mirror),
                              '--state', str(state), '--out', str(out), '--main', main, '--start-at', start,
                              '--max-items', '20', '--now', str(int(time.time()))],
                             capture_output=True, text=True, timeout=300)
        self.assertEqual(run.returncode, 0, run.stderr)
        return [json.loads(line) for line in (out / 'queue.jsonl').read_text().splitlines() if line.strip()]

    def test_fast_checker_landings_carry_the_land_audit_lines_the_census_reads(self):
        # The sole publisher lands a land-mode [site] row (the checking server's accept) and a [batch] remote accept's
        # PR row: each landing names it on a "Land-audit:" line, as tools/site_batch.sh and tools/git_merge.sh do, and
        # tools/land_audit.py plan queues both (the [site] commit of two claims, "(claims c1 c2)", included); the stock
        # [site] row and the stock PR row are not named.
        env = 'e' * 40
        publisher = self.start()
        fast, stock = self.fast_checker_offers(env)
        before, after = self.turn(publisher)
        self.assertEqual(self.outcome('site', 'c1', fast), f'merged 5={after}')
        self.assertEqual(self.outcome('site', 'c2', stock), f'merged 7={after}')
        self.assertEqual(sql("SELECT string_agg(disposition, ' ' ORDER BY pr) FROM merger_handoff.review "
                             "WHERE lane = 'pr'"), 'merged merged')
        site = writer.git(self.private, 'log', '-1', '--format=%ce|%P|%B', after)
        email, parents, _ = site.split('|', 2)
        self.assertEqual((email, len(parents.split())), ('41898282+github-actions[bot]@users.noreply.github.com', 1))
        self.assertIn('[site] 2 files (claims c1 c2)', site)
        self.assertIn(f'Land-audit: leanfast proofs/known3.lean {env}\n', site)
        self.assertNotIn('Land-audit: leanfast statements/', site)
        merges = {}
        for commit in writer.git(self.private, 'log', '--first-parent', '--format=%H', f'{before}..{after}').split():
            subject = writer.git(self.private, 'log', '-1', '--format=%s', commit)
            merges[subject] = writer.git(self.private, 'log', '-1', '--format=%B', commit)
        self.assertIn(f'Land-audit: leanfast proofs/known2.lean {env}', merges['proofs/known2.lean (#2)'])
        self.assertNotIn('Land-audit:', merges['proofs/known1.lean (#1)'])
        items = self.census_plan(before, after)
        got = sorted((item['source'], item.get('path') or item.get('named'), item.get('env'), item.get('pr'))
                     for item in items)
        self.assertEqual(got, [('batch-remote', 'proofs/known2.lean', env, 2),
                               ('site', 'proofs/known3.lean', env, None)])

    def test_fast_checker_rows_are_held_not_landed_under_the_land_audit_stop(self):
        # .github/land-audit-stop on main: the checking server's accepts wait for the stock check. The PR row goes back
        # to review marked held (done/landhold.<pr>.<head>: the census lists its head at once), the [site] row back to
        # its lane (site_batch.sh keeps its place and sends it to the stock check: lane_audit_back); the stock
        # rows land. Then the stop read right before the push (final_check): a turn whose build saw no stop holds them
        # too.
        env = 'e' * 40
        publisher = self.start()
        fast, stock = self.fast_checker_offers(env)
        stopped = self.advance_main({'.github/land-audit-stop': 'MISMATCH\n'}, 'land audit: stop')
        publisher.observe()
        before, after = self.turn(publisher)
        self.assertEqual(before, stopped)
        self.assertEqual(self.outcome('site', 'c1', fast), 'returned land-audit-stop')
        self.assertEqual(self.outcome('site', 'c2', stock), f'merged 7={after}')
        self.assertEqual(sql("SELECT string_agg(pr || ' ' || disposition, ',' ORDER BY pr) FROM merger_handoff.review "
                             "WHERE lane = 'pr'"), '1 merged,2 retry')
        self.assertEqual(sorted(p.name for p in (self.root / 'done').glob('landhold.*')),
                         [f"landhold.2.{self.rows[1]['head']}"])
        landed = writer.git(self.private, 'diff-tree', '-r', '--name-only', before, after).split()
        self.assertEqual(sorted(landed), ['proofs/known1.lean', 'statements/known9.lean'])
        # (the final read: the stop not seen while the chain was built, seen right before the push)
        head3 = self.rows[2]['head']
        self.rows[2]['queue_row'] = f"b3-{head3[:12]}\t{head3}\t3\turl\ttime\tsuccess\tbatch #3\tbatch"
        self.offer_pr(self.rows[2])   # (no verdict file on this runner: taken as the server's accept)
        late = self.offer_site('c3', {'proofs/known2.lean': PROOF}, base=stopped, seq=9,
                               audit={'proofs/known2.lean': env})
        reads = []

        def stop_read_late(root, repo, main):
            reads.append(main)
            return len(reads) > 2   # (land_audit_rows, then lane_check: no stop; final_check: the stop)

        with patch.object(writer, 'land_stopped', stop_read_late):
            before, after = self.turn(publisher)
        self.assertEqual(after, before)
        self.assertGreaterEqual(len(reads), 3)
        self.assertEqual(self.outcome('site', 'c3', late), 'returned land-audit-stop')
        self.assertEqual(sql("SELECT disposition FROM merger_handoff.review WHERE lane = 'pr' AND pr = 3"), 'retry')
        self.assertTrue((self.root / 'done' / f"landhold.3.{self.rows[2]['head']}").exists())

    def test_site_rows_held_by_the_land_audit_stop_go_back_in_one_call(self):
        # (before switch-on, review of e41c1b5: under the stop each [site] row went back on its own, "land-audit-stop
        # <path>": one store call per row, up to 1,500 under the main lock at the final check. Now every such row of the
        # turn goes back in ONE return_lane call, "land-audit-stop" (each row is one file); a stock row still lands)
        env = 'e' * 40
        publisher = self.start()
        fast = [self.offer_site(f'c{n}', {f'proofs/known{n}.lean': PROOF}, seq=10 * n,
                                audit={f'proofs/known{n}.lean': env}) for n in (1, 2, 3)]
        statement = 'import Mathlib\nnamespace OMA.S_x\ntheorem main : True := trivial\nend OMA.S_x\n'
        stock = self.offer_site('c9', {'statements/known9.lean': statement}, seq=90)
        calls, real = [], writer.return_lane

        def counted(rows, reason):
            calls.append((reason, len(rows)))
            return real(rows, reason)

        reads = []

        def stop_at(final):
            def read(root, repo, main):
                reads.append(main)
                return final is None or len(reads) > final
            return read

        # the stop seen by the lane checks (lane_rows), then only at the final check (after the build's reads)
        for final, stage in ((None, 'lane checks'), (1, 'final check')):
            if final is not None:
                self.git('fetch', '-q', 'origin', writer.MAIN)   # (the stock row's landing: the next offers' base)
                fast = [self.offer_site(f'c{n + 3}', {f'proofs/known{n}.lean': PROOF}, seq=10 * n + 1,
                                        audit={f'proofs/known{n}.lean': env}) for n in (1, 2, 3)]
                stock = None
            calls.clear()
            reads.clear()
            with patch.object(writer, 'return_lane', counted), patch.object(writer, 'land_stopped', stop_at(final)):
                before, after = self.turn(publisher)
            self.assertEqual([call for call in calls if call[0].startswith('land-audit-stop')],
                             [('land-audit-stop', 3)], stage)
            for n, key in zip((1, 2, 3) if final is None else (4, 5, 6), fast):   # (claims c1-c3, then c4-c6)
                self.assertEqual(self.outcome('site', f'c{n}', key), 'returned land-audit-stop', stage)
            if stock:
                self.assertEqual(self.outcome('site', 'c9', stock), f'merged 90={after}')
            else:
                self.assertEqual(after, before, stage)

    def test_a_site_row_offered_without_its_checker_goes_back_never_landed_as_stock(self):
        # (before switch-on, review of e41c1b5: a [site] row that lost its "Land-audit:" line looked stock-checked. The
        # lane's offer says each file's checker now; a row offered without one (by a lane from before the field) is
        # sent back to be planned again ("checker-unknown"), never landed as if stock-checked; a row with it lands)
        publisher = self.start()
        old = self.offer_site('c1', {'proofs/known3.lean': PROOF}, seq=5, checkers=False)
        new = self.offer_site('c2', {'proofs/known2.lean': PROOF}, seq=7)
        before, after = self.turn(publisher)
        self.assertEqual(self.outcome('site', 'c1', old), 'returned checker-unknown')
        self.assertEqual(self.outcome('site', 'c2', new), f'merged 7={after}')
        self.assertEqual(writer.git(self.private, 'diff-tree', '-r', '--name-only', before, after).split(),
                         ['proofs/known2.lean'])

    def test_rows_whose_filing_orders_crossed_land_each_file_in_its_paths_order(self):
        # Round 11: a [site] claim S {x 10:00, y 10:30} and a [batch] row B {x, y 10:10}. Rounds 8-10 split S (its y given
        # back and held until its lane offered it again). Now each of S's receipts is a row of its own: S's x lands
        # first; B (one rank on both paths) is then path-on-main on x and goes back whole; S's y is then the earliest
        # undecided filing of y and lands; B's rest, offered again, is path-on-main on y. Nothing is split or held, and
        # no lane has to answer for anything to move. (A row that goes back for a file of its own loses its places
        # until its lane offers it again, as any returned row always has: PB-INT-CHANGES round 11.)
        publisher = self.start()
        x, y = 'statements/cx.lean', 'statements/cy.lean'
        text = 'theorem c : True := trivial\n'
        times = {x: '2026-12-13T10:00:00Z', y: '2026-12-13T10:30:00Z'}
        key = self.offer_site('c71', {x: text, y: text}, at='2026-12-13T10:00:00Z', seq=71, times=times)
        head = self.offer_batch(72, {x: text + '-- b\n', y: text + '-- b\n'}, at='2026-12-13T10:10:00Z')
        before, first = self.turn(publisher)
        self.assertNotEqual(first, before)
        self.assertEqual(writer.git(self.private, 'show', f'{first}:{x}').strip(), text.strip())
        self.assertEqual(writer.git(self.private, 'ls-tree', '--name-only', first, '--', y), '')
        self.assertEqual((self.outcome('site', 'c71', key), self.outcome('batch', '72', head)), ('pending', 'pending'))
        self.git('fetch', '-q', 'origin', writer.MAIN)
        publisher.not_before = 0
        before, second = self.turn(publisher)
        self.assertEqual(self.outcome('batch', '72', head), f'returned path-on-main {x}')
        self.assertEqual(self.outcome('site', 'c71', key), f'merged 71={first} 72={second}')
        self.assertEqual(writer.git(self.private, 'show', f'{second}:{y}').strip(), text.strip())
        self.git('fetch', '-q', 'origin', writer.MAIN)
        head = self.offer_batch(72, {y: text + '-- b\n'}, at='2026-12-13T10:10:00Z')
        publisher.not_before = 0
        self.turn(publisher)
        self.assertEqual(self.outcome('batch', '72', head), f'returned path-on-main {y}')
        self.assertEqual(sql("SELECT count(*) FROM merger_handoff.review WHERE disposition IS NULL"), '0')

    def test_a_former_crossed_pair_lands_beside_rows_that_land(self):
        # Round 11: A {x 10:00, y 10:30} and B {x 10:10, y 10:20} (two [site] claims whose orders crossed): A's x and B's
        # y land at once, beside an earlier unrelated row; A's y and B's x then go back, path-on-main.
        publisher = self.start()
        x, y = 'statements/dx.lean', 'statements/dy.lean'
        text = 'theorem d : True := trivial\n'
        early = self.offer_batch(80, {'proofs/r80.lean': PROOF}, at='2026-12-13T09:00:00Z')
        a = self.offer_site('c81', {x: text, y: text}, at='2026-12-13T10:00:00Z', seq=81,
                            times={x: '2026-12-13T10:00:00Z', y: '2026-12-13T10:30:00Z'})
        b = self.offer_site('c82', {x: text + '-- b\n', y: text + '-- b\n'}, at='2026-12-13T10:10:00Z', seq=91,
                            times={x: '2026-12-13T10:10:00Z', y: '2026-12-13T10:20:00Z'})
        before, after = self.turn(publisher)
        self.assertEqual(self.outcome('batch', '80', early)[:7], 'merged ')
        self.assertEqual(writer.git(self.private, 'show', f'{after}:{x}').strip(), text.strip())
        self.assertEqual(writer.git(self.private, 'show', f'{after}:{y}').strip(), (text + '-- b\n').strip())
        self.assertEqual(writer.git(self.private, 'log', '-1', '--format=%s', after), '[site] 2 files (claims c81 c82)')
        self.git('fetch', '-q', 'origin', writer.MAIN)
        publisher.not_before = 0
        self.turn(publisher)
        self.assertEqual(self.outcome('site', 'c81', a), f'merged 81={after} 82=returned:path-on-main')
        self.assertEqual(self.outcome('site', 'c82', b), f'merged 91=returned:path-on-main 92={after}')
        self.assertEqual(sql("SELECT string_agg(ref_key || ' ' || returned_reason, ',' ORDER BY ref_key) "
                             "FROM merger_handoff.review WHERE disposition = 'retry'"),
                         f'c81:82 path-on-main {y},c82:91 path-on-main {x}')

    def test_nothing_waits_for_a_file_its_lane_never_offers_again(self):
        # Round 11 (both reviewers, blocker 1): a split row's hold ended only when its lane offered that filing again, so
        # a given-back file the site then rejected or dropped (already on main, not shorter, a week waited, filed early,
        # an unmerged prerequisite, a purge; a batch PR closed while split) held its path, and every row on it, for ever.
        # Now nothing is held: S {x 10:00, y 10:30}, B {x, y 10:10} whose pull request is then closed, and C {y, w 10:40}.
        # S's x lands; B goes back (path-on-main x) and is never offered again; S's y goes back (its statement changed
        # on main since the check) and the site drops it; C lands y and w.
        publisher = self.start()
        statement = 'import Mathlib\nnamespace OMA.S_x\ntheorem main : True := trivial\nend OMA.S_x\n'
        x, y, w = 'statements/fx.lean', 'proofs/fy.lean', 'proofs/fw.lean'
        base = self.advance_main({'statements/fy.lean': statement})
        text = 'theorem f : True := trivial\n'
        key = self.offer_site('c85', {x: text, y: PROOF}, base=base, at='2026-12-13T10:00:00Z', seq=85,
                              times={x: '2026-12-13T10:00:00Z', y: '2026-12-13T10:30:00Z'})
        head = self.offer_batch(86, {x: text + '-- b\n', y: PROOF + '-- b\n'}, base=base, at='2026-12-13T10:10:00Z')
        moved = self.advance_main({'statements/fy.lean': statement + '-- changed\n'})
        late = self.offer_batch(87, {y: PROOF + '-- c\n', w: PROOF}, base=moved, at='2026-12-13T10:40:00Z')
        publisher.observe()
        outcomes = []
        for _ in range(4):
            publisher.not_before = 0
            self.turn(publisher)
            self.git('fetch', '-q', 'origin', writer.MAIN)
            outcomes.append((self.outcome('site', 'c85', key)[:6], self.outcome('batch', '86', head),
                             self.outcome('batch', '87', late)[:6]))
            if outcomes[-1][2] == 'merged':
                break
        self.assertEqual(outcomes[0], ('pendin', 'pending', 'pendin'))   # (S's x landed; S's y waits behind B)
        self.assertEqual(outcomes[-1][1:], (f'returned path-on-main {x}', 'merged'))
        self.assertEqual(sql("SELECT returned_reason FROM merger_handoff.review WHERE ref_key = 'c85:86'"),
                         f'prerequisite-changed {y}')
        main = self.remote_main()
        self.assertEqual(writer.git(self.private, 'show', f'{main}:{y}').strip(), (PROOF + '-- c\n').strip())
        self.assertEqual(writer.git(self.private, 'show', f'{main}:{x}').strip(), text.strip())
        self.assertEqual(sql("SELECT count(*) FROM merger_handoff.review WHERE disposition IS NULL"), '0')

    def test_a_claims_statement_and_proof_land_together_or_the_statement_first(self):
        # Round 11: a claim's statement and its proof are two rows. The proof is first on its path while the statement
        # waits behind an earlier filing of its own path (B, filed at 09:00): the proof is deferred, never landed
        # without its statement nor returned. B's pull request is closed before the push: both of the claim's rows land
        # together, in one commit.
        publisher = self.start()
        statement = 'import Mathlib\nnamespace OMA.S_x\ntheorem main : True := trivial\nend OMA.S_x\n'
        s, p = 'statements/g7.lean', 'proofs/g7.lean'
        early = self.offer_batch(88, {s: statement + '-- b\n'}, at='2026-12-13T09:00:00Z')
        key = self.offer_site('c89', {s: statement, p: PROOF}, at='2026-12-13T10:00:00Z', seq=89)
        self.closed.add(88)
        deferred = []
        real = publisher.same_claim_order

        def watch(site, limit):
            kept = real(site, limit)
            deferred.append(sorted(row['ref_key'] for row in site if row not in kept))
            return kept

        with patch.object(publisher, 'same_claim_order', watch):
            before, after = self.turn(publisher)
        self.assertEqual(deferred[0], ['c89:90'])   # (the proof, while its statement waits behind B)
        self.assertEqual(self.outcome('batch', '88', early), 'returned pr-changed')
        self.assertEqual(self.outcome('site', 'c89', key), f'merged 89={after} 90={after}')
        self.assertEqual(writer.git(self.private, 'diff-tree', '-r', '--name-only', f'{after}^', after).split(), [p, s])
        # The statement goes back (its path is on main now): the proof goes back with it, never alone.
        self.git('fetch', '-q', 'origin', writer.MAIN)
        main = self.advance_main({'statements/g8.lean': statement})
        key = self.offer_site('c90', {'statements/g8.lean': statement + '-- c\n', 'proofs/g8.lean': PROOF},
                              base=after, at='2026-12-13T10:00:00Z', seq=93)
        publisher.observe()
        publisher.not_before = 0
        self.turn(publisher)
        self.assertEqual(self.outcome('site', 'c90', key), 'returned path-on-main statements/g8.lean')
        self.assertEqual(sql("SELECT returned_reason FROM merger_handoff.review WHERE ref_key = 'c90:94'"),
                         'prerequisite-dropped proofs/g8.lean')
        self.assertEqual(main, self.remote_main())

    def test_a_push_whose_confirm_is_lost_keeps_the_barrier_up_and_the_store_names_its_landings(self):
        # Round 6. (1) _publish_chain raises the ordinary writers' barrier (writer-block-main) before its stage and lifts
        # it only once nothing is staged: a publisher killed after its push left only its main lock, released by its
        # death, so with the switch off an ordinary writer could push before any recovery (7695359: no barrier). (2) The
        # store itself names the landings of that push (publisher_landings) while confirm() is lost: staged, settle
        # answers none (the lanes keep that credit owed); after the recovery confirms, confirmed and settled.
        publisher = self.start()
        self.offer_batch(96, {'proofs/r96.lean': PROOF})
        self.offer_site('c96', {'statements/r96s.lean': 'theorem s : True := trivial\n'}, seq=96)
        block = self.root / 'writer-block-main'
        real = publisher.transport
        seen = []

        def push_then_die(*args):
            seen.append(block.exists())
            real(*args)
            raise KeyboardInterrupt  # (the process killed right after its push: confirm() never runs)

        publisher.transport = push_then_die
        with self.assertRaises(KeyboardInterrupt):
            self.turn(publisher)
        self.assertEqual(seen, [True])  # (up before the push)
        plan = writer.current_plan()
        self.assertIsNotNone(plan)
        self.assertTrue(block.exists())  # (still staged: the barrier stays for the recovery)
        lanes = {m['merge'] for m in plan['members']}
        self.assertEqual(len(lanes), 2)
        self.assertEqual(writer_admission.publisher_landings(sorted(lanes) + ['0' * 40]),
                         ('035', {m: 'staged' for m in lanes}))
        # (round 12: by the row's key too: the [batch] PR 96, the [site] receipt 96)
        rows = (('batch', 'proofs/r96.lean'), ('site', 'statements/r96s.lean'))
        for merge in lanes:
            for lane, path in rows:
                self.assertEqual(writer_admission.settle_items(lane, merge, '96', [path]), 'none')
        # (a lane's own commit, main before the push: never named)
        self.assertEqual(writer_admission.publisher_landings([plan['main_before']]), ('035', {}))
        publisher.transport = real
        publisher.step()   # (the recovery: the push is on main, confirmed)
        self.assertIsNone(writer.current_plan())
        self.assertEqual(writer_admission.publisher_landings(sorted(lanes)), ('035', {m: 'confirmed' for m in lanes}))
        answers = {writer_admission.settle_items(lane, merge, '96', [path]) for merge in lanes for lane, path in rows}
        self.assertEqual(answers, {'settled', 'none'})  # (each commit settles in its own lane only)
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.credit c JOIN merger_handoff.review r '
                             "ON r.id = c.review_id WHERE r.lane <> 'pr' AND c.acknowledged_at IS NULL"), '0')
        publisher.step()
        self.assertFalse(block.exists())  # (nothing staged, the switch on: lifted)

    def test_a_turn_that_lands_leaves_no_barrier_and_a_switch_off_mid_turn_keeps_it(self):
        # Round 6: a turn that stages, pushes and confirms lifts its barrier itself; one whose switch went off while it
        # pushed leaves it up for drain() (which lifts it once everything is given back).
        publisher = self.start()
        self.offer_batch(97, {'proofs/r97.lean': PROOF})
        before, after = self.turn(publisher)
        self.assertNotEqual(after, before)
        self.assertFalse((self.root / 'writer-block-main').exists())
        self.git('fetch', '-q', 'origin', writer.MAIN)
        self.offer_batch(98, {'proofs/r98.lean': PROOF})
        real = publisher.transport
        control = self.root / 'base/.github/merger-publisher'

        def push_then_switch_off(*args):
            real(*args)
            control.unlink()

        publisher.transport = push_then_switch_off
        publisher.not_before = 0
        before, after = self.turn(publisher)
        self.assertNotEqual(after, before)
        self.assertTrue((self.root / 'writer-block-main').exists())
        self.assertIsNone(publisher.step())   # (drained)
        self.assertFalse((self.root / 'writer-block-main').exists())

    def test_unknown_filing_time_rows_are_given_back_not_published(self):
        # Round 4: a 028-era PR row (filing_known false) closes its path to real-time offers while undecided (035
        # offer), and 9702379 kept publishing it in its to_timestamp(pr) place. The sole publisher gives it back to
        # review (the re-review offers it again with its createdAt) and never publishes it as it is.
        publisher = self.start()
        row = self.rows[0]
        request = dict(files=[dict(path=row['path'], blob=row['blob'], mode=row['mode'])], receipts=[],
                       parents=[row['head']], checked_base=row['checked_base'], policy_tree=row['policy_tree'],
                       queue_row=row['queue_row'])
        item = writer_admission.lane_request('pr', str(row['pr']), row['head'], '2026-12-13T09:00:00Z', request)
        item.pop('filing_at')
        self.assertEqual(writer_admission.offer(item), 'acknowledged')
        self.assertEqual(sql("SELECT filing_known FROM merger_handoff.review WHERE lane = 'pr'"), 'f')
        before, after = self.turn(publisher)
        self.assertEqual(after, before)
        self.assertEqual(sql("SELECT disposition FROM merger_handoff.review WHERE lane = 'pr'"), 'retry')
        # Offered again with its filing time (the re-review): a known time, published.
        self.offer_pr(row)
        self.assertEqual(sql("SELECT filing_known FROM merger_handoff.review WHERE lane = 'pr'"), 't')
        before, after = self.turn(publisher)
        self.assertNotEqual(after, before)
        self.assertEqual(sql("SELECT disposition FROM merger_handoff.review WHERE lane = 'pr'"), 'merged')

    def test_stale_staging_tags_are_swept_after_a_restart_while_the_lanes_switch_is_on(self):
        publisher = self.start()
        tag = 'refs/tags/oma-lane/site/c9/0123456789ab'
        self.git('push', '-q', 'origin', f'{self.remote_main()}:{tag}')
        publisher.staging_seen[tag] = (self.remote_main(), time.time() - 3600)
        publisher.staging_idle = time.time()   # (past this process's first, ungated sweep: round 10)
        publisher.sweep_staging()  # lanes off, no lane row seen by this process: nothing read, nothing deleted
        self.assertIn(tag, writer.git(self.root, 'ls-remote', self.remote.as_uri(), tag))
        (self.root / 'base/.github/publisher-lanes').write_text(f'use {self.deadline}\n')
        publisher.staging_swept = 0
        publisher.sweep_staging()
        self.assertEqual(writer.git(self.root, 'ls-remote', self.remote.as_uri(), tag), '')
        # Round 4: the switch off again, a restarted publisher (no lane row seen), and a [site] row the lanes offered
        # before: the store's record, not the switch, says there are tags to sweep.
        (self.root / 'base/.github/publisher-lanes').unlink()
        key = self.offer_site('c8', {'proofs/known2.lean': PROOF})
        stage = sql("SELECT landing->>'objects_ref' FROM merger_handoff.review WHERE lane = 'site' AND ref_key = 'c8'")
        sql(f"SELECT merger_handoff.return_lane(ARRAY(SELECT id FROM merger_handoff.review WHERE lane = 'site'), 'held')")
        self.assertEqual(self.outcome('site', 'c8', key), 'returned held')
        publisher.lanes_seen, publisher.staging_swept = False, 0
        publisher.sweep_staging()
        self.assertEqual(writer.git(self.root, 'ls-remote', self.remote.as_uri(), stage), '')


    def test_a_staging_tag_no_row_ever_named_is_swept_whatever_the_gate(self):
        # Round 9: a tag staged by a lane that died before its offer is named by no row. Once the lanes' switch was off
        # and no [site] row was left in the store, 155b1e0's gate never read the tags again: it stayed for ever.
        publisher = self.start()
        # (round 11: the idle sweep runs where staging was ever used; here an earlier process saw the lanes' switch on)
        (self.root / writer.STAGING_MARKER).touch()
        old = 'refs/tags/oma-lane/site/c20261101000000123/0123456789ab'
        new = f"refs/tags/oma-lane/site/c{time.strftime('%Y%m%d%H%M%S', time.gmtime())}123/0123456789ab"
        for tag in (old, new):
            self.git('push', '-q', 'origin', f'{self.remote_main()}:{tag}')
        # Round 10 (nit): 1100477's idle sweep (6 h) and orphan age (24 h) outlived a publisher job: the process's FIRST
        # sweep now reads the tags whatever the gate (lanes off, no lane row seen, none in the store), and an orphan
        # goes once its claim is STAGING_ORPHAN (10 h) old.
        self.assertLessEqual(writer.STAGING_ORPHAN, 12 * 3600)
        self.assertLessEqual(writer.STAGING_IDLE_SWEEP, 3600)
        publisher.sweep_staging()
        # (the old claim's tag at once, though this process saw it only now; a claim of today keeps its grace)
        self.assertEqual(writer.git(self.root, 'ls-remote', self.remote.as_uri(), old), '')
        self.assertIn(new, writer.git(self.root, 'ls-remote', self.remote.as_uri(), new))
        # (then gated again until STAGING_IDLE_SWEEP has passed: an 11-hour-old claim's tag stays meanwhile)
        older = f"refs/tags/oma-lane/site/c{time.strftime('%Y%m%d%H%M%S', time.gmtime(time.time() - 11 * 3600))}9/0123456789ab"
        self.git('push', '-q', 'origin', f'{self.remote_main()}:{older}')
        publisher.staging_swept = 0
        publisher.sweep_staging()
        self.assertIn(older, writer.git(self.root, 'ls-remote', self.remote.as_uri(), older))
        publisher.staging_swept, publisher.staging_idle = 0, time.time() - writer.STAGING_IDLE_SWEEP
        publisher.sweep_staging()
        self.assertEqual(writer.git(self.root, 'ls-remote', self.remote.as_uri(), older), '')
        publisher.staging_seen[new] = (publisher.staging_seen[new][0], time.time() - writer.STAGING_SWEEP)
        publisher.staging_swept, publisher.staging_idle = 0, time.time() - writer.STAGING_IDLE_SWEEP
        publisher.sweep_staging()
        self.assertEqual(writer.git(self.root, 'ls-remote', self.remote.as_uri(), new), '')


    def test_the_staging_sweep_makes_no_remote_call_where_the_lanes_were_never_used(self):
        # Round 11 (Codex P2, blocker 3): staging_idle starts at 0, so round 10's first sweep of every process, and one
        # every hour, ran a staging-tag ls-remote whatever the gate, with PB4 never enabled. Now the idle sweep needs
        # durable evidence of staging: the marker (the lanes' switch or lane rows seen by some process) or a [site] row
        # the store has ever held. None here: no remote call at the start, nor hours later.
        publisher = self.start()
        calls = []
        real = writer.git

        def counting(repo, *args, **kwargs):
            if 'ls-remote' in args:
                calls.append(args)
            return real(repo, *args, **kwargs)

        with patch.object(writer, 'git', counting):
            publisher.sweep_staging()
            publisher.staging_swept, publisher.staging_idle = 0, time.time() - 2 * writer.STAGING_IDLE_SWEEP
            publisher.sweep_staging()
            self.assertEqual(calls, [])
            self.assertFalse((self.root / writer.STAGING_MARKER).exists())
            # A [site] row decided long ago is evidence enough: the idle sweep reads the tags again (once per hour).
            self.offer_site('c96', {'proofs/r96.lean': PROOF}, seq=96)
            sql("UPDATE merger_handoff.review SET disposition = 'retry'")
            sql("UPDATE merger_handoff.review SET decided_at = now() - interval '30 days'")
            calls.clear()   # (the fixture's own ls-remote of main)
            publisher.staging_swept = 0
            publisher.sweep_staging()
            self.assertEqual(len(calls), 1)
            publisher.staging_swept = 0
            publisher.sweep_staging()
            self.assertEqual(len(calls), 1)
            # The lanes' switch seen on: swept, and the marker kept for later processes.
            sql('TRUNCATE merger_handoff.review RESTART IDENTITY CASCADE')
            (self.root / 'base/.github/publisher-lanes').write_text(f'use {self.deadline}\n')
            publisher.staging_swept = 0
            publisher.sweep_staging()
            self.assertEqual(len(calls), 2)
            self.assertTrue((self.root / writer.STAGING_MARKER).exists())


def offer_closed(test):
    request = dict(files=[dict(path='proofs/late.lean', blob='1' * 40, mode='new')], receipts=[], parents=['2' * 40],
                   checked_base=test.remote_main(), commit='2' * 40, message='[batch] 1 files from @x (#90)\n',
                   pr=90, author='x', objects_ref='refs/pull/90/head')
    return writer_admission.offer(writer_admission.lane_request('batch', '90', '2' * 40, '2026-12-13T10:00:00Z',
                                                                request))


def load_tests(loader, tests, pattern):
    # Only this module's tests: the fixture's own tests (inherited from PublisherTest) run in test_writer_publish.py.
    return unittest.TestSuite(LaneRecheck(name) for name in sorted(vars(LaneRecheck)) if name.startswith('test_'))


if __name__ == '__main__':
    unittest.main()
