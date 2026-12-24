"""Round-two safety regressions; mocked remotes/database and local Git plumbing only."""
import ast
from contextlib import contextmanager, nullcontext
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import writer_mirror as mirror
import writer_publish as writer

NOW = 1_800_000_000
MAIN, HEAD, OTHER, JOURNAL, OWNER = (character * 40 for character in 'abcde')


class MirrorR2Test(unittest.TestCase):
    def setUp(self):
        temporary = TemporaryDirectory(dir=ROOT)
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.repo = self.root / 'private/repo'
        (self.repo / '.git').mkdir(parents=True)
        self.env = patch.dict(os.environ, {'OMA_PUBLISHER_MIRROR': '1',
                                        'OMA_HEAD_INDEX_MAX_AGE': '600',
                                        'GIT_ALLOW_PROTOCOL': 'file', 'GIT_TERMINAL_PROMPT': '0'})
        self.env.start()
        self.addCleanup(self.env.stop)
        self.now = patch.object(mirror.time, 'time', return_value=NOW)
        self.clock = self.now.start()
        self.addCleanup(self.now.stop)

    def document(self):
        now = self.clock.return_value
        return dict(version=1, complete=True, generated_at=now - 1, list_started_at=now - 4,
                    heads_observed_at=now - 2, watermark=now - 5, main_tip=MAIN,
                    prs=[dict(number=7, state='ok', head_sha=HEAD, base_ref='main',
                              updated_at=now - 6, author='fixture', files_count=1),
                         dict(number=8, state='ok', head_sha=OTHER, base_ref='main',
                              updated_at=now - 7, author='fixture', files_count=1)])

    def publisher(self):
        publisher = writer.SolePublisher(self.root, self.root / 'orders', self.repo, 'fixture/repo',
                                         NOW + 3600, Mock(side_effect=AssertionError('unexpected API read')),
                                         pool=Mock(), heartbeat=Mock(), credit=Mock(),
                                         clock=writer.PushClock(self.root / 'clock'))
        publisher.log = Mock()
        publisher.tips = {writer.MAIN: MAIN, writer.JOURNAL: JOURNAL, writer.OWNER: OWNER}
        publisher.head_index = mirror.HeadIndex(self.document())
        return publisher

    def row(self, **changes):
        return dict(id=1, pr=7, head=HEAD, checked_base=MAIN, policy_tree=JOURNAL,
                    blob=OWNER, path='proofs/fixture.lean', mode='new', offered_at='offer-one', **changes)

    def test_incomplete_snapshot_holds_existing_and_missing_prs(self):
        document = self.document()
        document['complete'] = False
        index = mirror.HeadIndex(document)
        self.assertEqual(index.eligible([writer.Revision(7, HEAD), writer.Revision(99, HEAD)], set(), MAIN), [])
        self.assertFalse(index.usable(writer.Revision(7, HEAD), MAIN))

    def test_non_ok_rows_with_null_heads_hold_only_their_pr(self):
        for state in ('missing', 'moved', 'nohead', 'unread'):
            with self.subTest(state=state):
                document = self.document()
                document['prs'][0] = dict(number=7, state=state, head_sha=None, base_ref=None)
                index = mirror.HeadIndex(document)
                self.assertEqual(index.eligible([writer.Revision(7, HEAD), writer.Revision(8, OTHER)],
                                                set(), MAIN), [writer.Revision(8, OTHER)])

    def test_missing_schema_fields_do_not_default_to_authorized(self):
        for key in ('version', 'complete', 'watermark', 'heads_observed_at'):
            with self.subTest(key=key):
                document = self.document()
                del document[key]
                with self.assertRaises(mirror.Hold):
                    mirror.HeadIndex(document)
        document = self.document()
        del document['prs'][0]['state']
        with self.assertRaises(mirror.Hold):
            mirror.HeadIndex(document)

    def test_fresh_generation_cannot_hide_stale_head_observation(self):
        document = self.document()
        document.update(heads_observed_at=NOW - 601, list_started_at=NOW - 602, watermark=NOW - 603)
        document['prs'][0]['updated_at'] = NOW - 604
        with self.assertRaisesRegex(mirror.Hold, 'stale'):
            mirror.HeadIndex(document)

    def test_row_after_watermark_holds_but_main_lag_is_only_a_hint(self):
        document = self.document()
        document['prs'][0]['updated_at'] = NOW - 3
        index = mirror.HeadIndex(document)
        self.assertFalse(index.usable(writer.Revision(7, HEAD), MAIN))
        self.assertTrue(index.usable(writer.Revision(8, OTHER), MAIN))
        self.assertTrue(index.usable(writer.Revision(8, OTHER), HEAD))

    def test_old_coverage_watermark_is_not_a_freshness_clock(self):
        document = self.document()
        document['watermark'] = NOW - 86400
        document['prs'][0]['updated_at'] = NOW - 86401
        self.assertTrue(mirror.HeadIndex(document).usable(writer.Revision(7, HEAD), MAIN))

    def test_observation_order_must_be_coherent(self):
        document = self.document()
        document['watermark'] = NOW
        with self.assertRaises(mirror.Hold):
            mirror.HeadIndex(document)

    def test_forged_index_sha_cannot_authorize_another_prs_head(self):
        publisher = self.publisher()
        publisher.read = Mock(side_effect=self.response)
        with patch.object(mirror, 'git', return_value=f'{OTHER}\trefs/pull/7/head\n') as command:
            self.assertEqual(publisher.guard(MAIN, [writer.Revision(7, HEAD)], set()), [])
        command.assert_called_once_with(self.repo, 'ls-remote', '--refs', 'origin', 'refs/pull/7/head', timeout=25)
        publisher.read.assert_called_once()
        self.assertEqual(publisher.guard_held, {writer.Revision(7, HEAD)})

    def test_missing_advertisement_is_uncertain_not_changed(self):
        publisher = self.publisher()
        publisher.read = Mock(side_effect=self.response)
        with patch.object(mirror, 'git', return_value=''):
            self.assertEqual(publisher.guard(MAIN, [writer.Revision(7, HEAD)], set()), [])
        self.assertEqual(publisher.guard_held, {writer.Revision(7, HEAD)})
        publisher.read.assert_called_once()

    def response(self, members, **changes):
        repository = dict(nameWithOwner='fixture/repo', ref=dict(name='main', target=dict(oid=MAIN)))
        for member in members:
            repository[f'p{member.pr}'] = dict(number=member.pr, state='OPEN', isDraft=False,
                                               baseRefName='main', headRefOid=member.head)
            repository[f'p{member.pr}'].update(changes)
        return dict(data=dict(repository=repository))

    def test_local_obsolete_offer_requires_live_evidence_before_return(self):
        document = self.document()
        document['prs'][0]['head_sha'] = OTHER
        for advertised in (HEAD, OTHER, None):
            with self.subTest(advertised=advertised):
                publisher = self.publisher()
                publisher.read = Mock(return_value=self.response([writer.Revision(7, HEAD)], headRefOid=advertised))
                publisher.return_rows = Mock()
                publisher.ordinary_order_clear = Mock(return_value=True)
                row, dropped = self.row(), []
                with patch.object(mirror.HeadIndex, 'load', return_value=mirror.HeadIndex(document)), \
                        patch.object(publisher.mirror, 'check_fresh'), \
                        patch.object(mirror, 'advertised_heads', return_value={7: advertised} if advertised else {}):
                    self.assertFalse(publisher.final_check(MAIN, [row], set(), dropped))
                self.assertEqual(dropped, [row])
                returned = [r for call in publisher.return_rows.call_args_list for r in call.args[0]]
                self.assertEqual(returned, [row] if advertised == OTHER else [])
                publisher.read.assert_called_once()

    def test_wrong_or_duplicate_advertised_ref_is_rejected(self):
        for advertisement in (f'{HEAD}\trefs/pull/8/head\n',
                              f'{HEAD}\trefs/pull/7/head\n{HEAD}\trefs/pull/7/head\n'):
            with self.subTest(advertisement=advertisement), patch.object(mirror, 'git', return_value=advertisement):
                with self.assertRaises(mirror.Hold):
                    mirror.advertised_heads(self.repo, [7])

    def test_uncertain_pr_is_held_without_returning_other_ready_pr(self):
        publisher = self.publisher()
        document = self.document()
        document['prs'][1] = dict(number=8, state='unread', head_sha=None)
        ready = self.row()
        uncertain = dict(self.row(), id=2, pr=8, head=OTHER)
        dropped = []
        publisher.return_rows = Mock()
        publisher.ordinary_order_clear = Mock(return_value=True)
        publisher.guard = Mock(return_value=[writer.Revision(7, HEAD)])
        publisher.read = Mock(side_effect=self.response)
        with patch.object(mirror.HeadIndex, 'load', return_value=mirror.HeadIndex(document)), \
                patch.object(publisher.mirror, 'check_fresh'), patch.object(writer, 'return_lane') as lane_return:
            self.assertFalse(publisher.final_check(MAIN, [ready, uncertain], set(), dropped))
        self.assertEqual(dropped, [uncertain])
        publisher.guard.assert_called_once_with(MAIN, [writer.Revision(7, HEAD)], set())
        self.assertTrue(all(not call.args[0] for call in publisher.return_rows.call_args_list))
        self.assertTrue(all(not call.args[0] for call in lane_return.call_args_list))

    def test_local_closed_or_retargeted_rows_return_even_when_index_omits_them(self):
        for lane in ('pr', 'batch'):
            for change in ({'state': 'CLOSED'}, {'baseRefName': 'other'}, {'isDraft': True}):
                with self.subTest(lane=lane, change=change):
                    publisher = self.publisher()
                    row = dict(self.row(), lane=lane, ref_key='7')
                    document = self.document()
                    document['prs'] = []
                    publisher.read = Mock(return_value=self.response([writer.Revision(7, HEAD)], **change))
                    publisher.return_rows, publisher.return_lanes = Mock(), Mock()
                    publisher.ordinary_order_clear = Mock(return_value=True)
                    with patch.object(mirror.HeadIndex, 'load', return_value=mirror.HeadIndex(document)), \
                            patch.object(publisher.mirror, 'check_fresh'):
                        dropped = []
                        self.assertFalse(publisher.final_check(MAIN, [row], set(), dropped))
                    returned = publisher.return_rows if lane == 'pr' else publisher.return_lanes
                    returned.assert_called_once_with([row], 'pr-changed')
                    self.assertEqual(dropped, [row])

    def test_graphql_not_found_does_not_poison_valid_sibling_with_missing_ref(self):
        publisher = self.publisher()
        publisher.read = None
        members = [writer.Revision(7, HEAD), writer.Revision(8, OTHER)]
        response = self.response(members)
        response['data']['repository']['p7'] = None
        response['errors'] = [dict(type='NOT_FOUND', path=['repository', 'p7'])]
        result = subprocess.CompletedProcess(['gh'], 1, json.dumps(response), 'not logged')
        with patch.object(mirror, 'advertised_heads', return_value={8: OTHER}), \
                patch.object(writer.publication_guard.subprocess, 'run', return_value=result):
            self.assertEqual(publisher.guard(MAIN, members, set()), members[1:])
        self.assertEqual(publisher.fetch_not_before, 0)

    def test_held_pr_or_batch_returns_without_blocking_ready_siblings(self):
        for lane in ('pr', 'batch'):
            with self.subTest(lane=lane):
                publisher = self.publisher()
                held_row = dict(self.row(), lane=lane, ref_key='7')
                ready = dict(self.row(), id=2, pr=8, head=OTHER)
                batch = dict(ready, id=3, lane='batch', ref_key='8')
                site = dict(id=4, lane='site', landing=dict(checker='stock'))
                siblings = [ready, batch, site]
                publisher.return_rows, publisher.return_lanes = Mock(), Mock()
                publisher.ordinary_order_clear = Mock(return_value=True)
                publisher.read = Mock(side_effect=self.response)
                with patch.object(mirror.HeadIndex, 'load', return_value=publisher.head_index), \
                        patch.object(publisher.mirror, 'check_fresh'), \
                        patch.object(mirror, 'advertised_heads', return_value={8: OTHER}), \
                        patch.object(writer, 'return_lane'), patch.object(writer, 'path_reserve_on', return_value=False):
                    dropped = []
                    self.assertFalse(publisher.final_check(MAIN, [held_row] + siblings, {7}, dropped))
                    self.assertEqual(dropped, [held_row])
                    # The next build/push check succeeds with PR, batch and site peers.
                    self.assertTrue(publisher.final_check(MAIN, siblings, {7}, []))
                returned = publisher.return_rows if lane == 'pr' else publisher.return_lanes
                returned.assert_any_call([held_row], 'held')
                for call in publisher.read.call_args_list:
                    self.assertEqual(call.args[0], [writer.Revision(8, OTHER)])

    def test_graphql_rate_limited_exit_one_preserves_rate_backoff(self):
        publisher = self.publisher()
        publisher.read = None
        response = dict(data=None, errors=[dict(type='RATE_LIMITED', message='quota exhausted')])
        result = subprocess.CompletedProcess(['gh'], 1, json.dumps(response), '')
        with patch.object(mirror, 'advertised_heads', return_value={7: HEAD}), \
                patch.object(writer.publication_guard.subprocess, 'run', return_value=result):
            self.assertEqual(publisher.guard(MAIN, [writer.Revision(7, HEAD)], set()), [])
        self.assertEqual(publisher.fetch_backoff_kind, 'rate')
        self.assertGreater(publisher.fetch_not_before, NOW)
        self.assertEqual(self.publisher().fetch_backoff_kind, 'rate')

    def test_main_advancing_past_index_does_not_starve_current_pr(self):
        publisher = self.publisher()
        response = self.response([writer.Revision(7, HEAD)])
        response['data']['repository']['ref']['target']['oid'] = OTHER
        publisher.read = Mock(return_value=response)
        with patch.object(mirror, 'advertised_heads', return_value={7: HEAD}):
            self.assertEqual(publisher.guard(OTHER, [writer.Revision(7, HEAD)], set()), [writer.Revision(7, HEAD)])

    def test_retirement_reads_complete_pending_set_and_store_failure_never_deletes(self):
        import writer_handoff
        publisher = self.publisher()
        digest = 'f' * 64
        with patch.object(writer, 'store', return_value=digest + '\n') as store, \
                patch.object(writer_handoff, 'prune_spool') as prune:
            publisher.retire_packs()
        prune.assert_called_once_with([digest], complete=True, repo=self.repo)
        self.assertIn('disposition IS NULL', store.call_args.args[0])
        self.assertNotIn('frontier', store.call_args.args[0])
        with patch.object(writer, 'store', side_effect=RuntimeError('unavailable')), \
                patch.object(writer_handoff, 'prune_spool') as prune:
            publisher.retire_packs()
        prune.assert_not_called()

    def test_periodic_step_retires_completed_spool_without_a_mirror_refresh(self):
        publisher = self.publisher()
        publisher.auth_ready = True
        publisher.hold_offline = Mock()
        (self.root / 'budget_low').touch()  # The normal step stops before remote I/O.
        spool = self.root / 'spool'
        spool.mkdir()
        old = spool / ('e' * 64 + '.pack')
        old.write_bytes(b'completed')
        os.utime(old, (NOW - 7200, NOW - 7200))
        with patch.dict(os.environ, {'OMA_LANE_OBJECT_DIR': str(spool)}), \
                patch.object(writer, 'publisher_control', return_value=(60, NOW + 3600)), \
                patch.object(writer, 'current_plan', return_value=None), \
                patch.object(writer, 'store', return_value='') as store:
            self.assertEqual(publisher.step(), 10)
            self.assertEqual(publisher.step(), 10)
        self.assertFalse(old.exists())
        store.assert_called_once()

    def test_git_failure_preserves_safe_classification_for_429_403_and_5xx(self):
        for status, kind in ((429, 'rate'), (403, 'error'), (500, 'server'), (503, 'server')):
            with self.subTest(status=status):
                command = ['git', '--no-lazy-fetch', '-C', str(self.repo), 'ls-remote', 'origin']
                diagnostic = f'fatal: unable to access remote: HTTP {status}\n'.encode()
                result = subprocess.CompletedProcess(command, 128, b'', diagnostic)
                with patch.object(mirror.subprocess, 'run', return_value=result):
                    with self.assertRaises(mirror.GitFailure) as caught:
                        mirror.git(self.repo, 'ls-remote', 'origin')
                self.assertEqual(caught.exception.stderr, diagnostic)
                self.assertEqual(writer.fetch_error(caught.exception), kind)
                self.assertNotIn(str(status), str(caught.exception))
                self.assertEqual(caught.exception.cmd, command)

    def test_rate_backoff_survives_restart_with_bounded_mirror_ceiling(self):
        publisher = self.publisher()
        failure = mirror.GitFailure(128, ['git', 'ls-remote', 'origin'], stderr=b'HTTP 429')
        with patch.object(writer.random, 'uniform', return_value=0):
            for _ in range(6):
                publisher.remote_failed(failure)
        self.assertEqual(publisher.fetch_backoff, 600)
        self.assertEqual(publisher.fetch_not_before, NOW + 600)
        self.clock.return_value = NOW + 10
        restarted = self.publisher()
        restarted.clamp_backoff()
        self.assertEqual(restarted.fetch_backoff_kind, 'rate')
        self.assertEqual(restarted.fetch_backoff, 600)
        self.assertEqual(restarted.fetch_not_before, NOW + 600)
        with patch.object(mirror, 'git', side_effect=AssertionError('backoff sent remote read')):
            self.assertIsNone(restarted.guard(MAIN, [writer.Revision(7, HEAD)], set()))

    def test_403_and_server_remote_failures_reach_backoff_and_disk(self):
        for status, kind in ((403, 'error'), (503, 'server')):
            with self.subTest(status=status):
                publisher = self.publisher()
                error = mirror.GitFailure(128, ['git', 'fetch', 'origin'], stderr=f'HTTP {status}'.encode())
                with patch.object(publisher, 'note_fetch', wraps=publisher.note_fetch) as noted, \
                        patch.object(writer.random, 'uniform', return_value=0):
                    publisher.remote_failed(error)
                noted.assert_called_once_with([kind], 1)
                saved = json.loads((self.root / writer.FETCH_WAITS).read_text())
                self.assertGreater(saved['backoff'], 0)
                self.assertGreater(saved['not_before'], NOW)
                if status == 403:
                    self.assertNotEqual(saved.get('backoff_kind'), 'rate')
                (self.root / writer.FETCH_WAITS).unlink()

    def test_switch_off_plain_403_keeps_legacy_classification(self):
        with patch.dict(os.environ, {'OMA_PUBLISHER_MIRROR': '0'}):
            self.assertEqual(writer.fetch_error(mirror.GitFailure(128, ['git', 'fetch'], stderr=b'HTTP 403')), 'error')

    def test_owned_checkout_removes_git_locks_and_keeps_advisory_inode(self):
        for name in ('index.lock', 'shallow.lock', 'config.lock'):
            (self.repo / '.git' / name).write_text('orphan')
        original = subprocess.Popen
        advisory = self.repo / '.git/oma-handoff.lock'
        advisory.touch()
        inode = advisory.stat().st_ino
        with mirror.owned_checkout(self.repo):
            self.assertFalse((self.repo / '.git/index.lock').exists())
            self.assertFalse((self.repo / '.git/shallow.lock').exists())
            self.assertFalse((self.repo / '.git/config.lock').exists())
            self.assertEqual(advisory.stat().st_ino, inode)
        self.assertIs(subprocess.Popen, original)

    def test_live_checkout_owner_refuses_successor_and_preserves_its_lock(self):
        with mirror.owned_checkout(self.repo):
            lock = self.repo / '.git/index.lock'
            lock.write_text('live')
            with self.assertRaisesRegex(mirror.Hold, 'still owned'):
                with mirror.owned_checkout(self.repo):
                    self.fail('second owner entered')
            self.assertEqual(lock.read_text(), 'live')
        with mirror.owned_checkout(self.repo):
            self.assertFalse(lock.exists())

    def test_owned_checkout_rejects_symlink_lock(self):
        target = self.root / 'target'
        target.write_text('preserved')
        (self.repo / '.git/index.lock').symlink_to(target)
        with self.assertRaises(mirror.Hold):
            with mirror.owned_checkout(self.repo):
                self.fail('symlink lock accepted')
        self.assertEqual(target.read_text(), 'preserved')

    def test_running_git_child_keeps_ownership_after_parent_context_exits(self):
        # hash-object waits for stdin; it neither modifies refs nor contacts a remote.
        subprocess.run(['git', 'init', '-q', str(self.repo)], check=True, capture_output=True)
        process = None
        try:
            with mirror.owned_checkout(self.repo):
                process = subprocess.Popen(['git', '--no-lazy-fetch', '-C', str(self.repo),
                                            'hash-object', '--stdin'], stdin=subprocess.PIPE,
                                           stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
                (self.repo / '.git/index.lock').write_text('child')
            with self.assertRaisesRegex(mirror.Hold, 'still owned'):
                with mirror.owned_checkout(self.repo):
                    self.fail('live Git child ownership lost')
            self.assertEqual((self.repo / '.git/index.lock').read_text(), 'child')
        finally:
            if process is not None:
                process.communicate(input=b'', timeout=10)
        with mirror.owned_checkout(self.repo):
            self.assertFalse((self.repo / '.git/index.lock').exists())

    def test_killed_prepared_ref_transaction_recovers_all_locks_on_restart(self):
        self.local_git(self.root, 'init', '-q', self.repo)
        with patch.dict(os.environ, {'GIT_AUTHOR_NAME': 'Fixture', 'GIT_AUTHOR_EMAIL': 'f@example.test',
                                    'GIT_COMMITTER_NAME': 'Fixture', 'GIT_COMMITTER_EMAIL': 'f@example.test'}):
            tree = self.local_git(self.repo, 'mktree', data=b'')
            commit = self.local_git(self.repo, 'commit-tree', tree, '-m', 'fixture')
        with mirror.owned_checkout(self.repo):
            process = subprocess.Popen(['git', '-C', str(self.repo), 'update-ref', '--stdin'],
                                       stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            try:
                process.stdin.write(('start\n' + ''.join(f'update {mirror.PREFIX}{name} {commit}\n'
                                    for name in ('main', 'merger-writer-owner', 'merger-writer-receipts'))
                                    + 'prepare\n').encode())
                process.stdin.flush()
                self.assertEqual(process.stdout.readline().strip(), b'start: ok')
                self.assertEqual(process.stdout.readline().strip(), b'prepare: ok')
                process.kill()
                process.wait(timeout=5)
            finally:
                process.stdin.close()
                process.stdout.close()
                if process.poll() is None:
                    process.kill()
                    process.wait(timeout=5)
        self.assertEqual(len(mirror.checkout_locks(self.repo)), 3)
        self.assertIsNotNone(writer.stale_checkout_lock(self.repo))
        with mirror.owned_checkout(self.repo):
            self.assertIsNone(writer.stale_checkout_lock(self.repo))
            mirror.Mirror(self.repo).remember({ref: commit for ref in mirror.REFS})
        self.assertEqual(mirror.Mirror(self.repo).tips(), {ref: commit for ref in mirror.REFS})

    def sync_fixture(self):
        instance = mirror.Mirror(self.repo)
        remote = {writer.MAIN: MAIN, writer.JOURNAL: JOURNAL, writer.OWNER: OWNER}
        local = {MAIN, JOURNAL, OWNER}
        commands = []

        def git(repo, *args, **kwargs):
            commands.append(args)
            if args[0] == 'ls-remote':
                return '\n'.join(f'{oid}\t{ref}' for ref, oid in remote.items())
            if args[0] == 'fetch':
                local.update(remote.values())
                return ''
            raise AssertionError('unexpected Git operation: ' + args[0])

        return instance, remote, local, commands, git

    def test_waiting_sync_observes_without_fetch_even_after_foreign_write(self):
        instance, remote, local, commands, git = self.sync_fixture()
        remote[writer.MAIN] = OTHER
        with patch.object(mirror, 'git', side_effect=git), \
                patch.object(mirror, 'present', side_effect=lambda repo, ids: set(ids) <= local), \
                patch.object(instance, 'remember') as remembered:
            observed = instance.sync({writer.MAIN: MAIN}, fetch=False)
        self.assertEqual(observed, remote)
        self.assertEqual([call[0] for call in commands], ['ls-remote'])
        self.assertFalse(instance.main_fetch_used)
        remembered.assert_not_called()

    def test_same_main_missing_auxiliary_objects_never_fetches_main(self):
        instance, remote, local, commands, git = self.sync_fixture()
        local.remove(JOURNAL)
        with patch.object(mirror, 'git', side_effect=git), \
                patch.object(mirror, 'present', side_effect=lambda repo, ids: set(ids) <= local):
            with self.assertRaisesRegex(mirror.Hold, 'without a foreign'):
                instance.sync({writer.MAIN: MAIN})
        self.assertEqual([call[0] for call in commands], ['ls-remote'])

    def test_foreign_main_repair_is_limited_to_once_per_attempt(self):
        instance, remote, local, commands, git = self.sync_fixture()
        remote[writer.MAIN] = OTHER
        with patch.object(mirror, 'git', side_effect=git), \
                patch.object(mirror, 'present', side_effect=lambda repo, ids: set(ids) <= local), \
                patch.object(instance, 'remember'):
            first = instance.sync({writer.MAIN: MAIN})
            self.assertEqual(first[writer.MAIN], OTHER)
            remote[writer.MAIN] = 'f' * 40
            with self.assertRaisesRegex(mirror.Hold, 'already used'):
                instance.sync(first)
            self.assertEqual(sum(call[0] == 'fetch' for call in commands), 1)
            instance.begin_attempt()
            self.assertEqual(instance.sync(first)[writer.MAIN], 'f' * 40)
        self.assertEqual(sum(call[0] == 'fetch' for call in commands), 2)
        self.assertFalse(any('--depth=1' in call for call in commands))

    def test_failed_main_repair_still_consumes_attempt_budget(self):
        instance, remote, local, commands, git = self.sync_fixture()
        remote[writer.MAIN] = OTHER

        def failure(repo, *args, **kwargs):
            if args[0] == 'fetch':
                commands.append(args)
                raise mirror.GitFailure(128, ['git', *args], stderr=b'HTTP 503')
            return git(repo, *args, **kwargs)

        with patch.object(mirror, 'git', side_effect=failure), \
                patch.object(mirror, 'present', side_effect=lambda repo, ids: set(ids) <= local):
            with self.assertRaises(mirror.GitFailure):
                instance.sync({writer.MAIN: MAIN})
            with self.assertRaisesRegex(mirror.Hold, 'already used'):
                instance.sync({writer.MAIN: MAIN})
        self.assertEqual(sum(call[0] == 'fetch' for call in commands), 1)

    def test_absent_pr_offer_expires_at_900s_across_restart(self):
        row = self.row()
        publisher = self.publisher()
        publisher.frontier_rows = [row]
        publisher.settle_fetch([row], [], writer.FetchOutcome())
        publisher.save_fetch_waits()
        self.assertEqual(publisher.fetch_waits[writer.wait_key(row)]['first'], NOW)
        self.clock.return_value = NOW + 899
        restarted = self.publisher()
        restarted.frontier_rows = [row]
        with patch.object(writer, 'waiting', return_value=[row]), \
                patch.object(writer, 'local_commits', return_value={MAIN}), \
                patch.object(writer, 'return_to_review') as returned, \
                patch.object(mirror, 'git', side_effect=AssertionError('expiry contacted remote')):
            self.assertEqual(restarted.expire_fetch_waits([row]), [row])
            restarted.settle_fetch([row], [], writer.FetchOutcome())
            restarted.save_fetch_waits()
            self.assertEqual(restarted.fetch_waits[writer.wait_key(row)]['first'], NOW)
            self.clock.return_value = NOW + 900
            after_restart = self.publisher()
            self.assertEqual(after_restart.expire_fetch_waits([row]), [])
            returned.assert_called_once_with(self.root, [row], 'fetch-missing')
            self.assertNotIn(writer.wait_key(row), after_restart.fetch_waits)
            after_restart.save_fetch_waits()
        self.assertEqual(json.loads((self.root / writer.FETCH_WAITS).read_text())['rows'], [])

    def test_reoffered_revision_gets_a_new_deadline_after_old_offer_retired(self):
        old = self.row()
        publisher = self.publisher()
        publisher.settle_fetch([old], [], writer.FetchOutcome())
        publisher.save_fetch_waits()
        self.clock.return_value = NOW + 901
        new = dict(old, offered_at='offer-two')
        restarted = self.publisher()
        with patch.object(writer, 'waiting', return_value=[new]), patch.object(writer, 'return_to_review') as returned:
            self.assertEqual(restarted.expire_fetch_waits([new]), [new])
            restarted.settle_fetch([new], [], writer.FetchOutcome())
        returned.assert_not_called()
        self.assertNotIn(writer.wait_key(old), restarted.fetch_waits)
        self.assertEqual(restarted.fetch_waits[writer.wait_key(new)]['first'], NOW + 901)

    def test_unavailable_lane_pack_expiry_survives_restart_and_is_local_only(self):
        row = dict(id=2, lane='site', offered_at='site-offer', checked_base=MAIN, head=HEAD)

        def waiting(*, lanes):
            lanes.append(row)
            return []

        with patch.object(writer, 'lane_problem', return_value=None), patch.object(writer, 'waiting', side_effect=waiting), \
                patch.object(writer, 'return_lane') as returned, \
                patch.object(writer, 'site_blobs_from_store', side_effect=AssertionError('expiry hydrated objects')):
            publisher = self.publisher()
            publisher.lane_inputs_missing = Mock(return_value='objects-missing')
            publisher.hold_lanes([row])
            self.assertEqual(publisher.lane_waits[writer.wait_key(row)], NOW)
            self.clock.return_value = NOW + 900
            restarted = self.publisher()
            restarted.lane_inputs_missing = Mock(return_value='objects-missing')
            restarted.expire_lane_waits()
        returned.assert_called_once_with([row], 'objects-missing')
        self.assertNotIn(writer.wait_key(row), restarted.lane_waits)
        self.assertEqual(json.loads((self.root / writer.FETCH_WAITS).read_text())['lanes'], [])


    def local_git(self, repo, *args, data=None):
        return subprocess.run(['git', '--no-lazy-fetch', '-C', str(repo), *map(str, args)], input=data,
                              capture_output=True, check=True).stdout.decode().strip()

    def test_auth_inheritance_is_scoped_in_memory_and_refuses_different_origin(self):
        # Synthetic non-credential headers only; user/system configuration is disabled.
        with patch.dict(os.environ, {'GIT_CONFIG_COUNT': '1', 'GIT_CONFIG_KEY_0': 'fixture.existing',
                                     'GIT_CONFIG_VALUE_0': 'preserved', 'GIT_CONFIG_NOSYSTEM': '1',
                                     'GIT_CONFIG_GLOBAL': '/dev/null', 'GIT_CONFIG_PARAMETERS': ''}):
            base = self.root / 'auth-base'
            for repo in (base, self.repo):
                self.local_git(self.root, 'init', '-q', repo)
                self.local_git(repo, 'remote', 'add', 'origin', 'https://github.example/fixture/repo')
            wanted = 'http.https://github.example/.extraheader'
            self.local_git(base, 'config', wanted, 'X-Fixture: current-job')
            self.local_git(base, 'config', 'http.https://other.example/.extraheader', 'X-Fixture: other')
            self.local_git(base, 'config', 'http.http://github.example/.extraheader', 'X-Fixture: insecure')
            unchanged = (self.repo / '.git/config').read_bytes()
            mirror.inherit_auth(base, self.repo)
            self.assertEqual(os.environ['GIT_CONFIG_COUNT'], '2')
            self.assertEqual(os.environ['GIT_CONFIG_KEY_0'], 'fixture.existing')
            self.assertEqual(os.environ['GIT_CONFIG_VALUE_0'], 'preserved')
            self.assertEqual(os.environ['GIT_CONFIG_KEY_1'], wanted)
            self.assertEqual(os.environ['GIT_CONFIG_VALUE_1'], 'X-Fixture: current-job')
            self.assertEqual(self.local_git(self.repo, 'config', '--get', wanted), 'X-Fixture: current-job')
            self.assertEqual((self.repo / '.git/config').read_bytes(), unchanged)
            self.local_git(self.repo, 'remote', 'set-url', 'origin', 'https://other.example/fixture/repo')
            with self.assertRaisesRegex(mirror.Hold, 'differs'):
                mirror.inherit_auth(base, self.repo)
            self.assertEqual(os.environ['GIT_CONFIG_COUNT'], '2')

    def test_poison_named_ref_preserves_hydrated_site_and_prepares_local_pr(self):
        publisher = self.publisher()
        missing, local = self.row(), dict(self.row(), id=2, pr=8, head=OTHER, path='proofs/other.lean')
        site = dict(id=3, lane='site', landing={'object_pack': 'f' * 64})
        publisher.frontier_rows, publisher.lanes = [missing, local], [site]
        publisher.hold_lanes = Mock()
        publisher.pool.check = Mock(return_value=[True])
        commands = []

        def command(repo, *args, **kwargs):
            commands.append(args)
            if args[0] == 'for-each-ref':
                return ''
            if args[0] == 'fetch':
                raise mirror.GitFailure(128, ['git', *args],
                                        stderr=b"fatal: couldn't find remote ref refs/pull/7/head\n")
            raise AssertionError('unexpected Git operation: ' + args[0])

        with patch.object(writer, 'lane_problem', return_value=None), \
                patch.object(mirror, 'hydrate_packs') as hydrated, \
                patch.object(writer, 'site_blobs_from_store'), \
                patch.object(writer, 'local_commits', return_value={OTHER}), \
                patch.object(mirror, 'git', side_effect=command), \
                patch.object(mirror, 'advertised_heads', return_value={7: HEAD}), \
                patch.object(writer, 'writer_blockers', return_value=[]), \
                patch.object(writer.writer_paths, 'refresh') as paths_refreshed, \
                patch.object(publisher.mirror, 'check_storage'), \
                patch.object(publisher, 'remote_failed', wraps=publisher.remote_failed) as failed, \
                patch.object(writer, 'checkout_inputs', return_value=[local]):
            publisher.mirror_inputs([missing, local])
            self.assertEqual(publisher._prepare(2, [missing, local]), [local])
        hydrated.assert_called_once_with(self.repo, [site])
        paths_refreshed.assert_called_once()
        failed.assert_not_called()
        self.assertEqual(publisher.fetch_not_before, 0)
        self.assertEqual(publisher.lanes, [site])
        fetch = next(command for command in commands if command[0] == 'fetch')
        self.assertIn('+refs/pull/7/head:refs/oma-heads/7', fetch)
        self.assertFalse(any(HEAD in str(argument) for argument in fetch))

    def plan(self):
        return dict(main_before=OTHER, main_after=MAIN, journal_before=OTHER, journal_after=JOURNAL,
                    owner_before=OTHER, owner_after=OWNER, members=[dict(lane='site', id=3)])

    def confirmations(self, clear=False):
        db = writer.writer_finalize.database(self.repo / '.git/publisher-finalization.sqlite3')
        try:
            if clear:
                with db:
                    db.execute('DELETE FROM push_confirmations')
            return {row[0] for row in db.execute('SELECT push_confirmed_main FROM push_confirmations')}
        finally:
            db.close()

    def test_startup_keeps_mirror_checkout_and_publisher_when_control_expires(self):
        source = (ROOT / 'tools/merger_loop.sh').read_text()
        start = source[source.index('start_durable_writer() {'):source.index('request_durable_writer_stop() {')]
        script = '''
prepare_writer_checkout() { mkdir -p "$1/base"; }
publisher_requested() { return 1; }
python3() { printf '%s\\n' "$5" > "$ROOT/selected"; }
''' + start + '\nstart_durable_writer\nwait "$WRITER_PID"\ncat "$ROOT/selected"\n'
        entry = ast.parse((ROOT / 'tools/writer_publish.py').read_text()).body[-1]
        entry = compile(ast.Module(body=[entry], type_ignores=[]), str(ROOT / 'tools/writer_publish.py'), 'exec')
        control = self.root / 'base' / writer.PUBLISHER_CONTROL
        control.parent.mkdir(parents=True)
        (self.root / 'base/tools').mkdir()
        (self.root / 'base/tools/merge_by_git').touch()
        for switch in (None, '0', '1'):
            for line in ('off\n', f'use {NOW - 1}\n', f'use {NOW + 3600}\n'):
                with self.subTest(switch=switch, control=line), patch.dict(os.environ):
                    os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                    if switch is not None:
                        os.environ['OMA_PUBLISHER_MIRROR'] = switch
                    control.write_text(line)
                    result = subprocess.run(['bash', '-eu', '-c', script], capture_output=True, text=True,
                                            env={**os.environ, 'ROOT': str(self.root), 'ORDER_DIR': 'orders',
                                                 'REPO': 'fixture/repo', 'END': str(NOW + 3600),
                                                 'OMA_DEDICATED_WRITER_STORE': '1', 'OMA_WRITER_PG_URL': 'fixture'})
                    self.assertEqual(result.returncode, 0, result.stderr)
                    repo = self.root / ('publisher-mirror' if switch == '1' else 'writer-sparse') / 'base'
                    self.assertEqual(result.stdout.strip(), str(repo))
                    sole, legacy = Mock(), Mock()
                    legacy.return_value.deadline = NOW - 1
                    namespace = dict(vars(writer), __name__='__main__', SolePublisher=sole, Publisher=legacy,
                                     PreparePool=Mock())
                    with patch.object(writer.writer_admission, 'persistent', side_effect=nullcontext), \
                            patch.object(sys, 'argv', ['writer_publish.py', str(self.root), 'orders', str(repo),
                                                     'fixture/repo', str(NOW + 3600)]):
                        if switch == '1' or writer.publisher_control(self.root, NOW + 3600):
                            with self.assertRaises(SystemExit) as exited:
                                exec(entry, namespace)
                            self.assertEqual(exited.exception.code, 0)
                            sole.assert_called_once()
                            self.assertEqual(sole.call_args.args[2], repo)
                            sole.return_value.run.assert_called_once()
                            legacy.assert_not_called()
                        else:
                            exec(entry, namespace)
                            legacy.assert_called_once()
                            sole.assert_not_called()

    def test_control_off_recovery_retries_storage_and_history_without_holding_main_lock(self):
        for failure in ('sqlite', 'missing-history'):
            with self.subTest(failure=failure):
                self.clock.return_value = NOW
                self.confirmations(clear=True)
                publisher = self.publisher()
                publisher.main_lock = self.root / 'main.lock'
                publisher.auth_ready = True
                publisher.hand_off_credit = Mock()
                instance, remote, local, commands, remote_git = self.sync_fixture()
                publisher.mirror = instance
                if failure == 'missing-history':
                    remote[writer.MAIN] = OTHER
                staged, attempts, sleeps = [self.plan()], [], []
                database = writer.writer_finalize.database

                def refresh():
                    # Even a slow refresh/compaction cannot monopolize main.
                    with writer.exclusive(publisher.main_lock) as locked:
                        self.assertTrue(locked)
                    attempts.append(1)
                    if len(attempts) == 1:
                        raise mirror.Hold('distributor unavailable')
                    local.add(OTHER)

                def open_database(path):
                    if failure == 'sqlite' and len(attempts) == 1:
                        raise sqlite3.OperationalError('fixture storage failure')
                    return database(path)

                def confirm(query, members):
                    self.assertEqual(self.confirmations(), {remote[writer.MAIN]})
                    staged[0] = None
                    return 't'

                def sleep(delay):
                    self.assertTrue(publisher.log.called)
                    self.assertGreater(delay, 0)
                    self.assertLessEqual(delay, 30)
                    with writer.exclusive(publisher.main_lock) as locked:
                        self.assertTrue(locked)
                    if staged[0] is not None:
                        self.assertEqual(staged[0], self.plan())
                        sleeps.append(delay)
                        self.assertEqual(len(sleeps), 1, 'recovery failed to progress on its retry')
                    self.clock.return_value += delay
                    if publisher.drained:
                        (self.root / 'writer-stop').touch()

                with patch.object(writer, 'publisher_control', return_value=None), \
                        patch.object(writer, 'current_plan', side_effect=lambda: staged[0]), \
                        patch.object(instance, 'refresh', side_effect=refresh), patch.object(instance, 'remember'), \
                        patch.object(mirror, 'git', side_effect=remote_git), \
                        patch.object(mirror, 'present', side_effect=lambda repo, ids: set(ids) <= local), \
                        patch.object(writer, 'local_commits', side_effect=lambda repo, ids: ids & local), \
                        patch.object(writer, 'git', return_value=OTHER + '\n' + MAIN), \
                        patch.object(writer.writer_finalize, 'database', side_effect=open_database), \
                        patch.object(writer, 'store_members', side_effect=confirm), \
                        patch.object(writer, 'store', return_value=''), patch.object(writer, 'waiting', return_value=[]), \
                        patch.object(writer, 'return_to_review') as returned, patch.object(writer, 'return_lane'), \
                        patch.object(writer, 'record_publications', return_value=True), \
                        patch.object(writer, 'restore_completed'), patch.object(writer.time, 'sleep', side_effect=sleep):
                    publisher._run()
                (self.root / 'writer-stop').unlink(missing_ok=True)
                self.assertEqual(len(sleeps), 1 if failure == 'sqlite' else 0)
                self.assertIsNone(staged[0])
                self.assertIsNone(publisher.inflight)
                self.assertTrue(publisher.drained)
                returned.assert_called_once_with(self.root, [], 'publisher-off')
                self.assertFalse((self.root / 'writer-block-main').exists())
                self.assertEqual(sum(command[0] == 'fetch' for command in commands),
                                 1 if failure == 'missing-history' else 0)

    def test_control_deleted_recovery_fetches_live_history_once_per_backoff_then_drains(self):
        instance, remote, local, commands, remote_git = self.sync_fixture()
        remote[writer.MAIN], remote[writer.JOURNAL] = OTHER, 'f' * 40
        staged, fetches = [self.plan()], []

        def transport(repo, *args, **kwargs):
            if args[0] == 'fetch':
                fetches.append(self.clock.return_value)
                self.assertIn(writer.MAIN, args)
                self.assertEqual(kwargs['timeout'], 35)
                self.assertFalse(any(arg.startswith('--depth') for arg in args))
                if len(fetches) <= 2:
                    raise mirror.GitFailure(128, ['git', *args], stderr=b'HTTP 429')
            return remote_git(repo, *args, **kwargs)

        def confirm(*args):
            staged[0] = None
            return 't'

        with patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '0'}), \
                patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(writer, 'current_plan', side_effect=lambda: staged[0]), \
                patch.object(instance, 'refresh', side_effect=mirror.Hold('bundle lags')), \
                patch.object(mirror, 'git', side_effect=transport), \
                patch.object(mirror, 'present', side_effect=lambda repo, ids: set(ids) <= local), \
                patch.object(writer, 'local_commits', side_effect=lambda repo, ids: ids & local), \
                patch.object(writer, 'git', side_effect=lambda repo, *args, **kw:
                             remote[writer.JOURNAL] + '\n' + JOURNAL if args[-1] == remote[writer.JOURNAL]
                             else OTHER + '\n' + MAIN), \
                patch.object(mirror.subprocess, 'run', side_effect=AssertionError('REST called')), \
                patch.object(writer.random, 'uniform', return_value=0), \
                patch.object(writer, 'store_members', side_effect=confirm), \
                patch.object(writer, 'store', return_value=''), patch.object(writer, 'waiting', return_value=[]), \
                patch.object(writer, 'return_to_review') as drained, patch.object(writer, 'return_lane'), \
                patch.object(writer, 'record_publications', return_value=True), patch.object(writer, 'restore_completed'):
            for backoff in (300, 600):
                publisher = self.publisher()
                publisher.auth_ready = True
                publisher.main_lock = self.root / 'main.lock'
                publisher.mirror = instance
                publisher.hand_off_credit = Mock()
                with self.assertRaises(mirror.GitFailure):
                    publisher.step()
                self.assertEqual(publisher.fetch_backoff, backoff)
                until = publisher.fetch_not_before
                before = len(commands), len(fetches)
                self.clock.return_value = until - 1
                publisher.step()
                self.assertEqual((len(commands), len(fetches)), before)
                self.assertIsNotNone(staged[0])
                self.clock.return_value = until
            publisher.step()
            publisher.step()
            self.assertEqual(fetches, [NOW, NOW + 300, NOW + 900])
            self.assertIsNone(staged[0])
            self.assertTrue(publisher.drained)
            self.assertEqual(publisher.fetch_backoff, 0)
            drained.assert_called_once_with(self.root, [], 'publisher-off')
            self.assertFalse((self.root / 'writer-block-main').exists())

    def test_control_off_idle_mirror_never_pulses_barrier_or_initializes_auth(self):
        publisher = self.publisher()
        barrier = self.root / 'writer-block-main'
        with patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(writer, 'current_plan', return_value=None), \
                patch.object(mirror, 'inherit_auth', side_effect=mirror.Hold('auth unavailable')) as auth, \
                patch.object(publisher.mirror, 'refresh') as refresh, \
                patch.object(writer, 'store', return_value=''), patch.object(writer, 'waiting', return_value=[]), \
                patch.object(writer, 'return_to_review'), patch.object(writer, 'return_lane'), \
                patch.object(publisher, 'drain', wraps=publisher.drain) as drain, \
                patch.object(publisher, 'barrier', wraps=publisher.barrier) as events:
            for _ in range(40):  # Past two ordinary 91s spacing windows; no process exit.
                self.assertEqual(publisher.step(), 5)
                self.assertFalse(barrier.exists())
            publisher.shutdown_barrier()
            drain.assert_called_once()
            self.assertEqual([call.args[0] for call in events.call_args_list], [False])
            auth.assert_not_called()
            refresh.assert_called_once_with()
            self.assertFalse(publisher.auth_ready)

    def test_idle_mirror_resumes_recovery_and_drains_again_after_reenable(self):
        publisher = self.publisher()
        publisher.drained = publisher.admission_closed = True
        publisher.auth_ready = True
        config, staged = [None], [self.plan()]
        with patch.object(writer, 'publisher_control', side_effect=lambda *args: config[0]), \
                patch.object(writer, 'current_plan', side_effect=lambda: staged[0]), \
                patch.object(publisher, 'recover') as recover, \
                patch.object(writer, 'store', return_value=''), patch.object(writer, 'waiting', return_value=[]), \
                patch.object(writer, 'return_to_review'), patch.object(writer, 'return_lane'), \
                patch.object(publisher, 'hold_offline'), patch.object(publisher, 'retire_packs'), \
                patch.object(publisher, 'observe') as observe, patch.object(publisher, 'turn'), \
                patch.object(publisher, 'spacing', return_value=(0, 1)), \
                patch.object(publisher, 'drain', wraps=publisher.drain) as drain:
            self.assertEqual(publisher.step(), 10)
            recover.assert_called_once_with(staged[0])
            self.assertTrue((self.root / 'writer-block-main').exists())
            staged[0] = None
            self.assertEqual(publisher.step(), 5)
            self.assertTrue(publisher.drained)
            config[0] = (1, NOW + 3600)
            self.assertEqual(publisher.step(), 1)
            observe.assert_called_once()
            self.assertFalse(publisher.drained)
            config[0] = None
            self.assertEqual(publisher.step(), 5)
            self.assertEqual(drain.call_count, 2)
            self.assertFalse((self.root / 'writer-block-main').exists())

    def test_control_off_store_failure_blocks_only_until_recovery_is_known_empty(self):
        for operation in ('close', 'current_plan'):
            with self.subTest(operation=operation):
                publisher = self.publisher()
                with patch.object(writer, 'publisher_control', return_value=None), \
                        patch.object(writer, 'current_plan', return_value=None) as plan, \
                        patch.object(writer, 'store', return_value=''), patch.object(writer, 'waiting', return_value=[]), \
                        patch.object(writer, 'return_to_review'), patch.object(writer, 'return_lane'):
                    failing = publisher.heartbeat.close if operation == 'close' else plan
                    failing.side_effect = RuntimeError('store unavailable')
                    with self.assertRaisesRegex(RuntimeError, 'store unavailable'):
                        publisher.step()
                    self.assertTrue((self.root / 'writer-block-main').exists())
                    failing.side_effect = None
                    self.assertEqual(publisher.step(), 5)
                    self.assertFalse((self.root / 'writer-block-main').exists())

    def test_recovery_lock_contention_and_fence_hold_log_bounded_retry(self):
        publisher = self.publisher()
        publisher.main_lock = self.root / 'main.lock'
        publisher.auth_ready = True
        before = {writer.MAIN: OTHER, writer.JOURNAL: OTHER, writer.OWNER: OTHER}
        with patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(writer, 'current_plan', return_value=self.plan()), \
                patch.object(publisher.mirror, 'refresh'), \
                patch.object(publisher.mirror, 'sync', return_value=before) as sync, \
                patch.object(writer, 'fence', return_value=OWNER), \
                patch.object(writer, 'remote_tips', return_value=before), \
                patch.object(writer, 'store', return_value='f'):
            with writer.exclusive(publisher.main_lock):
                self.assertEqual(publisher.step(), 10)
                sync.assert_not_called()
            self.assertEqual(publisher.inflight, self.plan())
            self.assertIn('retry in 10s', publisher.log.call_args.args[0])
            self.assertEqual(publisher.step(), 10)
            self.assertEqual(publisher.inflight, self.plan())
            self.assertIn('retry in 10s', publisher.log.call_args.args[0])
        with writer.exclusive(publisher.main_lock) as locked:
            self.assertTrue(locked)

    def test_recovery_saves_exact_live_evidence_before_store_settlement(self):
        (self.root / 'base/tools').mkdir(parents=True)
        (self.root / 'base/tools/merge_by_git').touch()
        control = self.root / 'base' / writer.PUBLISHER_CONTROL
        control.parent.mkdir(parents=True)
        for condition in ('soak', 'expired', 'control-off', 'missing-objects', 'lost-store-reply'):
            with self.subTest(condition=condition):
                self.confirmations(clear=True)
                publisher = self.publisher()
                publisher.main_lock = self.root / 'main.lock'
                publisher.hand_off_credit = Mock()
                if condition == 'expired':
                    publisher.deadline = NOW - 1
                control.write_text('off\n' if condition == 'control-off' else f'use {NOW + 3600}\n')
                instance, remote, local, commands, git = self.sync_fixture()
                publisher.mirror = instance

                def confirm(query, members):
                    self.assertIn('merger_handoff.confirm(', query)
                    self.assertEqual(self.confirmations(), {MAIN})
                    # The store has committed before its reply is lost.
                    if condition == 'lost-store-reply':
                        raise RuntimeError('confirmation reply lost')
                    return 't'

                with patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '0' if condition == 'soak' else '1'}), \
                        patch.object(instance, 'refresh'), patch.object(mirror.Mirror, 'remember'), \
                        patch.object(mirror, 'git', side_effect=git), \
                        patch.object(mirror, 'present', return_value=condition != 'missing-objects'), \
                        patch.object(writer, 'store_members', side_effect=confirm) as confirmed, \
                        patch.object(writer, 'record_publications', return_value=True), \
                        patch.object(writer, 'restore_completed'), \
                        patch.object(writer.writer_finalize, 'reconcile') as adapter:
                    if condition == 'lost-store-reply':
                        with self.assertRaisesRegex(RuntimeError, 'reply lost'):
                            publisher.recover(self.plan())
                    else:
                        publisher.recover(self.plan())
                        self.assertIsNone(publisher.inflight)
                    confirmed.assert_called_once()
                    adapter.assert_not_called()
                    # A restart/later main observation cannot erase L's evidence.
                    remote[writer.MAIN] = OTHER
                    mirror.Mirror(self.repo).sync({}, fetch=False)
                    self.assertEqual(self.confirmations(), {MAIN, OTHER})

    def test_post_fence_recovery_saves_live_evidence_before_settlement(self):
        publisher = self.publisher()
        publisher.hand_off_credit = Mock()
        instance, remote, local, commands, git = self.sync_fixture()
        publisher.mirror = instance
        before = {writer.MAIN: OTHER, writer.JOURNAL: OTHER, writer.OWNER: OTHER}
        initial = '\n'.join(f'{oid}\t{ref}' for ref, oid in before.items())

        def confirm(query, members):
            self.assertEqual(self.confirmations(), {OTHER, MAIN})
            return 't'

        with patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '0'}), \
                patch.object(instance, 'refresh'), patch.object(instance, 'remember'), \
                patch.object(mirror, 'git', return_value=initial), \
                patch.object(mirror, 'publication_refs', side_effect=[initial, '\n'.join(
                    f'{oid}\t{ref}' for ref, oid in remote.items())]), \
                patch.object(mirror, 'present', return_value=False), \
                patch.object(writer, 'fence', return_value=OWNER), \
                patch.object(writer, 'git', side_effect=git), \
                patch.object(writer, 'store_members', side_effect=confirm) as confirmed, \
                patch.object(writer, 'record_publications', return_value=True), \
                patch.object(writer, 'restore_completed'):
            publisher._recover(self.plan())
        confirmed.assert_called_once()
        self.assertIsNone(publisher.inflight)

    def test_adoption_and_rejection_recovery_save_live_evidence_during_soak(self):
        for route in ('adopt', 'rejected'):
            with self.subTest(route=route):
                self.confirmations(clear=True)
                publisher = self.publisher()
                publisher.inflight, publisher.owner = self.plan(), OTHER
                publisher.hand_off_credit = Mock()
                instance, remote, local, commands, git = self.sync_fixture()
                publisher.mirror = instance

                def check_evidence(*args):
                    self.assertEqual(self.confirmations(), {MAIN})
                    return 't'

                with patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '0'}), \
                        patch.object(instance, 'refresh'), patch.object(mirror.Mirror, 'remember'), \
                        patch.object(instance, 'tips', return_value=dict.fromkeys(writer.REFS)), \
                        patch.object(mirror, 'git', side_effect=git), \
                        patch.object(mirror, 'present', return_value=False), \
                        patch.object(writer, 'current_plan', return_value=None), \
                        patch.object(writer, 'store_members', side_effect=check_evidence), \
                        patch.object(writer, 'record_publications', side_effect=check_evidence), \
                        patch.object(writer, 'restore_completed'):
                    if route == 'adopt':
                        publisher.observe()
                        self.assertIsNone(publisher.inflight)
                    else:
                        self.assertTrue(writer.release_rejected(self.repo, self.plan()))

    def test_confirmation_write_failure_keeps_attempt_staged(self):
        publisher = self.publisher()
        instance, remote, local, commands, git = self.sync_fixture()
        publisher.mirror = instance
        with patch.object(instance, 'refresh'), patch.object(instance, 'remember') as remember, \
                patch.object(mirror, 'git', side_effect=git), \
                patch.object(writer.writer_finalize, 'record_push', side_effect=OSError('disk full')), \
                patch.object(writer, 'store_members') as confirm:
            with self.assertRaisesRegex(OSError, 'disk full'):
                publisher._recover(self.plan())
        confirm.assert_not_called()
        remember.assert_not_called()
        self.assertEqual(publisher.inflight, self.plan())

    def test_switch_off_live_observation_has_no_confirmation_io(self):
        instance, remote, local, commands, git = self.sync_fixture()
        for value in (None, '0'):
            with self.subTest(switch=value), patch.dict(os.environ), \
                    patch.object(mirror, 'git', side_effect=git), \
                    patch.object(writer, 'git', side_effect=git), \
                    patch.object(mirror, 'present', return_value=False), \
                    patch.object(writer.writer_finalize, 'database', side_effect=AssertionError('confirmation IO')):
                os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                if value is not None:
                    os.environ['OMA_PUBLISHER_MIRROR'] = value
                self.assertEqual(writer.remote_tips(self.repo), remote)
                self.assertEqual(instance.sync({}, fetch=False), remote)

    def test_push_result_and_exact_ls_remote_are_journaled_before_store_confirmation(self):
        plan = self.plan()
        after = {writer.MAIN: MAIN, writer.JOURNAL: JOURNAL, writer.OWNER: OWNER}
        for outcome in ('success', 'lost-ack', 'descendant'):
            with self.subTest(outcome=outcome):
                db = writer.writer_finalize.database(self.repo / '.git/publisher-finalization.sqlite3')
                with db:
                    db.execute('DELETE FROM push_confirmations')
                db.close()
                observed = dict(after, **{writer.MAIN: OTHER}) if outcome == 'descendant' else after
                transport = Mock(side_effect=None if outcome == 'success' else
                                 subprocess.TimeoutExpired(['git', 'push'], 10))

                def confirm(*args):
                    db = writer.writer_finalize.database(self.repo / '.git/publisher-finalization.sqlite3')
                    try:
                        evidence = db.execute('SELECT push_confirmed_main FROM push_confirmations').fetchall()
                    finally:
                        db.close()
                    self.assertEqual(evidence, [] if outcome == 'descendant' else [(MAIN,)])
                    raise RuntimeError('store confirmation reply lost')

                with patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '0'}), \
                        patch.object(writer, 'git', return_value='enabled'), \
                        patch.object(writer, 'store_members', return_value='t'), \
                        patch.object(writer, 'current_plan', return_value=plan), \
                        patch.object(mirror.Mirror, 'remember'), \
                        patch.object(writer, 'remote_tips', return_value=observed), \
                        patch.object(writer, 'reconcile', side_effect=confirm):
                    with self.assertRaisesRegex(RuntimeError, 'reply lost'):
                        writer._publish_chain(self.repo, plan, self.root, transport, 300, 150, Mock())

    def test_settled_finalizes_at_live_u_and_restores_sole_writer_context(self):
        publisher = self.publisher()
        publisher.owner, publisher.hand_off_credit = OWNER, Mock()
        observed = dict(publisher.tips, **{writer.MAIN: OTHER})

        def reconcile(repo, main, journal, *, observed_at, checkpoint):
            self.assertEqual(checkpoint, self.root / 'publisher-finalized.cursor')
            self.assertEqual(os.environ.get('OMA_MAIN_WRITER'), 'sole-publisher')
            self.assertEqual((repo, main, journal, observed_at), (self.repo, OTHER, JOURNAL, NOW - 3))
            return {'held': False}

        with patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '1', 'OMA_MAIN_WRITER': 'prior-context'}), \
                patch.object(writer, 'publisher_control', return_value=object()), \
                patch.object(mirror, 'present', return_value=True), \
                patch.object(publisher.mirror, 'remember') as remembered, \
                patch.object(writer.writer_finalize, 'reconcile', side_effect=reconcile) as adapter, \
                patch.object(writer, 'record_publications', return_value=True), \
                patch.object(writer, 'restore_completed'):
            publisher.settled(self.plan(), observed, observed_at=NOW - 3)
            self.assertEqual(os.environ['OMA_MAIN_WRITER'], 'prior-context')
        adapter.assert_called_once()
        remembered.assert_called_once_with(observed)
        self.assertIsNone(publisher.inflight)

    def test_settled_without_remote_observation_cannot_confirm_planned_tip(self):
        publisher = self.publisher()
        publisher.hand_off_credit = Mock()
        with patch.object(writer, 'record_publications', return_value=True), \
                patch.object(writer, 'restore_completed'), \
                patch.object(publisher, 'finalize_confirmed') as finalize:
            publisher.settled(self.plan())
        finalize.assert_not_called()

    def test_finalization_requires_both_switches_owner_and_sole_publisher_control(self):
        for condition in ('mirror-off', 'credit-off', 'control-off', 'wrong-owner', 'no-journal'):
            with self.subTest(condition=condition):
                publisher = self.publisher()
                publisher.owner = OWNER
                tips = dict(publisher.tips)
                if condition == 'mirror-off':
                    publisher.mirror = None
                elif condition == 'wrong-owner':
                    tips[writer.OWNER] = OTHER
                elif condition == 'no-journal':
                    tips[writer.JOURNAL] = None
                with patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '0' if condition == 'credit-off' else '1'}), \
                        patch.object(writer, 'publisher_control', return_value=None if condition == 'control-off' else object()), \
                        patch.object(mirror, 'present') as present, \
                        patch.object(writer.writer_finalize, 'reconcile') as adapter:
                    publisher.finalize_confirmed(tips)
                present.assert_not_called()
                adapter.assert_not_called()

    def test_adapter_failure_restores_unset_context_marker(self):
        publisher = self.publisher()
        publisher.owner = OWNER
        with patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '1'}), \
                patch.object(writer, 'publisher_control', return_value=object()), \
                patch.object(mirror, 'present', return_value=True), \
                patch.object(publisher.mirror, 'remember'), \
                patch.object(writer.writer_finalize, 'reconcile', side_effect=RuntimeError('fixture failure')):
            os.environ.pop('OMA_MAIN_WRITER', None)
            with self.assertRaisesRegex(RuntimeError, 'fixture failure'):
                publisher.finalize_confirmed(publisher.tips)
            self.assertNotIn('OMA_MAIN_WRITER', os.environ)


    def test_cached_recovery_cannot_retire_attempt_before_live_observation(self):
        publisher = self.publisher()
        publisher.hand_off_credit = Mock()
        with patch.object(publisher.mirror, 'refresh'), \
                patch.object(publisher.mirror, 'tips', return_value=dict(publisher.tips)), \
                patch.object(publisher.mirror, 'sync', side_effect=mirror.Hold('remote unavailable')) as probe, \
                patch.object(writer, 'reconcile') as confirm, \
                patch.object(publisher, 'finalize_confirmed') as finalize, \
                patch.object(writer, 'record_publications', return_value=True), \
                patch.object(writer, 'restore_completed'), \
                patch.object(writer.writer_finalize, 'record_push') as record:
            with self.assertRaisesRegex(mirror.Hold, 'remote unavailable'):
                publisher._recover(self.plan())
        finalize.assert_not_called()
        record.assert_not_called()
        probe.assert_called_once_with({}, read_all=True, fetch=False)
        confirm.assert_not_called()
        self.assertEqual(publisher.inflight, self.plan())

    def test_live_recovery_keeps_observed_u_and_finalizes_outside_publication_lock(self):
        publisher = self.publisher()
        publisher.hand_off_credit = Mock()
        observed = dict(publisher.tips, **{writer.MAIN: OTHER})
        locked = [False]

        @contextmanager
        def exclusive(path):
            locked[0] = True
            try:
                yield True
            finally:
                locked[0] = False

        def reconcile(repo, main, journal, *, observed_at, checkpoint):
            self.assertEqual(checkpoint, self.root / 'publisher-finalized.cursor')
            self.assertFalse(locked[0])
            self.assertEqual((main, journal, observed_at), (OTHER, JOURNAL, NOW))
            self.assertEqual(os.environ.get('OMA_MAIN_WRITER'), 'sole-publisher')
            return {'held': False}

        with patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '1'}), \
                patch.object(writer, 'exclusive', side_effect=exclusive), \
                patch.object(publisher.mirror, 'refresh'), \
                patch.object(publisher.mirror, 'tips', return_value=dict.fromkeys(writer.REFS)), \
                patch.object(publisher.mirror, 'sync', return_value=observed) as probe, \
                patch.object(writer, 'reconcile', return_value=True), \
                patch.object(writer, 'local_commits', side_effect=lambda repo, ids: ids), \
                patch.object(writer, 'record_publications', return_value=True), \
                patch.object(writer, 'restore_completed'), \
                patch.object(writer, 'publisher_control', return_value=object()), \
                patch.object(mirror, 'present', return_value=True), \
                patch.object(publisher.mirror, 'remember'), \
                patch.object(writer.writer_finalize, 'reconcile', side_effect=reconcile) as adapter:
            publisher.recover(self.plan())
        probe.assert_called_once_with({}, read_all=True, fetch=False)
        adapter.assert_called_once()
        self.assertIsNone(publisher.pending_finalization)

    def test_live_observation_reconciles_journal_without_fetching_main(self):
        publisher = self.publisher()
        publisher.owner = OWNER
        tips = dict(publisher.tips)
        (self.root / writer.HANDOFF_DEADLINE).write_text(f'{NOW - 1}\n')
        with patch.object(publisher.mirror, 'refresh'), \
                patch.object(publisher.mirror, 'tips', return_value=tips), \
                patch.object(publisher.mirror, 'sync', return_value=tips) as probe, \
                patch.object(mirror, 'present', return_value=True), \
                patch.object(publisher.mirror, 'remember'), \
                patch.object(publisher, 'finalize_confirmed') as finalize:
            publisher.observe()
        probe.assert_called_once_with(tips, read_all=True, fetch=False)
        finalize.assert_called_once_with(tips, observed_at=NOW)
        self.assertFalse((self.root / writer.HANDOFF_DEADLINE).exists())

    def test_rejected_foreign_main_persists_fenced_owner_before_releasing_attempt(self):
        plan = self.plan()
        before = {writer.MAIN: 'f' * 40, writer.JOURNAL: plan['journal_before'], writer.OWNER: plan['owner_before']}
        after = dict(before, **{writer.OWNER: OWNER})
        instance, events = Mock(), []
        instance.sync.side_effect = [before, after]
        instance.remember.side_effect = lambda tips: events.append(('remember', tips))
        with patch.object(mirror, 'Mirror', return_value=instance), \
                patch.object(writer, 'reconcile', return_value=False), \
                patch.object(writer, 'fence', return_value=OWNER), \
                patch.object(writer, 'store', side_effect=lambda sql: events.append(('release', sql)) or 't'):
            self.assertFalse(writer.release_rejected(self.repo, plan))
        self.assertEqual(events[0], ('remember', {writer.OWNER: OWNER}))
        self.assertEqual(events[1][0], 'release')
        self.assertIn('DELETE FROM merger_handoff.attempt', events[1][1])
        self.assertEqual(instance.sync.call_count, 2)
        self.assertTrue(all(call.kwargs.get('fetch') is False for call in instance.sync.call_args_list))

    def shallow_fixture(self):
        self.local_git(self.root, 'init', '-q', self.repo)
        tree = self.local_git(self.repo, 'mktree', data=b'')

        def commit(parent=None):
            data = (f'tree {tree}\n' + (f'parent {parent}\n' if parent else '')
                    + 'author Fixture <fixture@example.test> 1800000000 +0000\n'
                    + 'committer Fixture <fixture@example.test> 1800000000 +0000\n\nfixture\n')
            return self.local_git(self.repo, 'hash-object', '-t', 'commit', '-w', '--stdin', data=data.encode())

        parent = commit()
        child = commit(parent)
        self.local_git(self.repo, 'update-ref', 'refs/heads/main', child)
        distribution = self.root / 'distribution'
        distribution.mkdir()
        bundle = distribution / 'base.bundle'
        self.local_git(self.repo, 'bundle', 'create', bundle, 'refs/heads/main')
        manifest = dict(base=dict(url='base.bundle', tip=child,
                                 sha256=hashlib.sha256(bundle.read_bytes()).hexdigest()),
                        chain=[], fetched_at=NOW)
        (distribution / 'manifest.json').write_text(json.dumps(manifest))
        return distribution, child, commit

    def test_refresh_removes_shallow_boundary_only_with_complete_reachable_parent_graph(self):
        distribution, child, commit = self.shallow_fixture()
        instance = mirror.Mirror(self.repo)
        with patch.dict(os.environ, {'OMA_MIRROR_URL': str(distribution)}):
            instance.refresh()
            shallow = self.repo / '.git/shallow'
            shallow.write_text(child + '\n')
            instance.refresh()
            self.assertFalse(shallow.exists())
            self.assertEqual(self.local_git(self.repo, 'rev-parse', '--is-shallow-repository'), 'false')
            orphan = commit('f' * 40)
            self.local_git(self.repo, 'update-ref', 'refs/heads/poison', orphan)
            shallow.write_text(orphan + '\n')
            with self.assertRaises(mirror.GitFailure):
                instance.refresh()
            self.assertEqual(shallow.read_text(), orphan + '\n')


    def test_stale_or_missing_pr_ref_holds_only_that_row_then_rereads(self):
        for stale in (None, OTHER):
            with self.subTest(stale=stale):
                publisher = self.publisher()
                publisher.read = Mock(side_effect=self.response)
                publisher.return_rows = Mock()
                publisher.ordinary_order_clear = Mock(return_value=True)
                pr = self.row()
                peer = dict(self.row(), id=2, pr=8, head=OTHER)
                site = dict(id=3, lane='site', landing={}, files=[])
                advertised = {8: OTHER, **({7: stale} if stale else {})}
                with patch.object(mirror.HeadIndex, 'load', return_value=publisher.head_index), \
                        patch.object(publisher.mirror, 'check_fresh'), \
                        patch.object(writer, 'path_reserve_on', return_value=False), \
                        patch.object(mirror, 'advertised_heads', return_value=advertised) as refs, \
                        patch.object(writer, 'return_lane') as lanes:
                    dropped = []
                    self.assertFalse(publisher.final_check(MAIN, [pr, peer, site], set(), dropped))
                    self.assertEqual(dropped, [pr])
                    self.assertTrue(all(not c.args[0] for c in publisher.return_rows.call_args_list))
                    self.assertTrue(all(not c.args[0] for c in lanes.call_args_list))
                    self.assertTrue(publisher.final_check(MAIN, [peer, site], set(), []))
                    refs.return_value = {7: HEAD}
                    self.assertTrue(publisher.final_check(MAIN, [pr, site], set(), []))

    def test_control_off_cold_recovery_needs_no_bundle_bootstrap(self):
        publisher = self.publisher()
        (self.repo / '.git').rmdir()
        real_git = mirror.git

        def git(repo, *args, **kwargs):
            if Path(repo) == self.root / 'base':
                return str(self.root / 'local-origin')
            return real_git(repo, *args, **kwargs)

        with patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(writer, 'current_plan', return_value=self.plan()), \
                patch.object(mirror, 'git', side_effect=git), patch.object(mirror, 'inherit_auth'), \
                patch.object(publisher.mirror, 'refresh', side_effect=mirror.Hold('stale mirror')) as refresh, \
                patch.object(publisher, 'recover') as recover:
            self.assertEqual(publisher.step(), 10)
            recover.assert_called_once()
            refresh.assert_not_called()
            self.assertTrue((self.repo / '.git/objects').is_dir())

    def test_handoff_deadline_survives_restart_and_releases_without_store_or_mirror(self):
        publisher = self.publisher()
        with patch.object(writer, 'publisher_control', return_value=None):
            publisher.barrier(True)
            deadline = (self.root / writer.HANDOFF_DEADLINE).read_text()
            self.clock.return_value += 60
            publisher.barrier(True)
            self.assertEqual((self.root / writer.HANDOFF_DEADLINE).read_text(), deadline)
            self.clock.return_value = NOW + writer.HANDOFF_SECONDS
            restarted = self.publisher()
            with patch.object(writer, 'current_plan', side_effect=RuntimeError('store down')) as read_plan, \
                    patch.object(restarted.mirror, 'refresh', side_effect=AssertionError('mirror read')):
                with self.assertRaisesRegex(RuntimeError, 'store down'):
                    restarted.step()
                read_plan.assert_called_once()
            restarted.barrier(True)
            self.assertFalse((self.root / 'writer-block-main').exists())
            self.assertIsNone(restarted.tips)
            self.assertEqual((self.root / writer.HANDOFF_DEADLINE).read_text(), deadline)

            # Store recovery after expiry must still confirm the old push and drain every lane.
            staged = [self.plan()]
            restarted.auth_ready = True
            restarted.main_lock = self.root / 'main.lock'
            rows = [self.row()]
            lanes = [dict(id=2, lane='batch'), dict(id=3, lane='site')]

            def confirm(query, members):
                self.assertIn('merger_handoff.confirm(', query)
                staged[0] = None
                return 't'

            with patch.object(writer, 'current_plan', side_effect=lambda: staged[0]), \
                    patch.object(restarted.mirror, 'refresh', side_effect=mirror.Hold('mirror down')), \
                    patch.object(restarted.mirror, 'sync', return_value={
                        writer.MAIN: MAIN, writer.JOURNAL: JOURNAL, writer.OWNER: OWNER}), \
                    patch.object(writer, 'store_members', side_effect=confirm) as confirmed, \
                    patch.object(writer, 'fence', side_effect=AssertionError('fenced after handoff')), \
                    patch.object(writer, 'record_publications', return_value=True), \
                    patch.object(writer, 'restore_completed'), \
                    patch.object(writer, 'store', return_value='\n'.join(map(json.dumps, lanes))), \
                    patch.object(writer, 'waiting', return_value=rows), \
                    patch.object(writer, 'return_to_review') as returned, patch.object(writer, 'return_lane') as lane:
                restarted.step()
                restarted.step()
            confirmed.assert_called_once()
            returned.assert_called_once_with(self.root, rows, 'publisher-off')
            lane.assert_called_once_with(lanes, 'publisher-off')
            self.assertTrue(restarted.drained)
            self.assertIsNone(restarted.inflight)
            self.assertFalse((self.root / writer.HANDOFF_DEADLINE).exists())
            self.assertFalse((self.root / 'writer-block-main').exists())

    def test_stale_settled_deadline_does_not_skip_drain_or_reenable_observation(self):
        publisher = self.publisher()
        publisher.auth_ready = True
        deadline = self.root / writer.HANDOFF_DEADLINE
        deadline.write_text(f'{NOW - 1}\n')
        (self.root / 'writer-block-main').touch()
        config = [None]
        rows, lanes = [self.row()], [dict(id=2, lane='batch'), dict(id=3, lane='site')]
        with patch.object(writer, 'publisher_control', side_effect=lambda *args: config[0]), \
                patch.object(writer, 'current_plan', return_value=None), \
                patch.object(writer, 'store', return_value='\n'.join(map(json.dumps, lanes))), \
                patch.object(writer, 'waiting', return_value=rows), \
                patch.object(writer, 'return_to_review') as returned, patch.object(writer, 'return_lane') as lane, \
                patch.object(publisher, 'hold_offline'), patch.object(publisher, 'retire_packs'), \
                patch.object(publisher, 'observe') as observe, patch.object(publisher, 'turn'), \
                patch.object(publisher, 'spacing', return_value=(0, 1)):
            self.assertEqual(publisher.step(), 5)
            returned.assert_called_once_with(self.root, rows, 'publisher-off')
            lane.assert_called_once_with(lanes, 'publisher-off')
            self.assertTrue(publisher.drained)
            self.assertIsNone(publisher.tips)
            self.assertFalse(deadline.exists())
            self.assertFalse((self.root / 'writer-block-main').exists())
            config[0] = (1, NOW + 3600)
            self.assertEqual(publisher.step(), 1)
            observe.assert_called_once()

    def test_settlement_removes_deadline_and_next_store_failure_gets_full_grace(self):
        publisher = self.publisher()
        deadline = self.root / writer.HANDOFF_DEADLINE
        deadline.write_text(f'{NOW - 1}\n')
        (self.root / 'writer-block-main').touch()
        with patch.object(writer, 'record_publications', return_value=True), \
                patch.object(writer, 'restore_completed'):
            publisher.settled(self.plan())
        self.assertFalse(deadline.exists())
        self.assertFalse((self.root / 'writer-block-main').exists())
        with patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(writer, 'current_plan', side_effect=RuntimeError('store down')):
            with self.assertRaisesRegex(RuntimeError, 'store down'):
                publisher.step()
            self.assertEqual(int(deadline.read_text()), NOW + writer.HANDOFF_SECONDS)
            self.clock.return_value += writer.HANDOFF_SECONDS - 1
            publisher.barrier(True)
            self.assertTrue((self.root / 'writer-block-main').exists())
            self.clock.return_value += 1
            publisher.barrier(True)
            self.assertFalse((self.root / 'writer-block-main').exists())

    def test_expired_unlanded_attempt_drains_all_lanes_within_four_passes(self):
        self.expired_unlanded_drain(OTHER)

    def test_expired_unlanded_attempt_drains_after_ordinary_main_advance(self):
        self.expired_unlanded_drain(HEAD)

    def test_unpushed_attempt_fetches_only_refs_after_ordinary_main_and_journal_advance(self):
        origin, lost = self.root / 'origin.git', self.root / 'lost-runner'
        self.local_git(self.root, 'init', '--bare', '-q', origin)
        for repo in (lost, self.repo):
            self.local_git(self.root, 'init', '-q', repo)
            self.local_git(repo, 'remote', 'add', 'origin', origin)
        tree = self.local_git(lost, 'mktree', data=b'')

        def commit(label, parent=None):
            return self.local_git(lost, '-c', 'user.name=fixture', '-c', 'user.email=fixture@example.invalid',
                                  'commit-tree', tree, *(['-p', parent] if parent else []), '-m', label)

        m0, j0, o0 = (commit(label) for label in ('M0', 'J0', 'O0'))
        m2, j2 = commit('M2 ordinary', m0), commit('J2 ordinary', j0)
        self.local_git(lost, 'push', '--quiet', '--atomic', 'origin',
                       f'{m2}:{writer.MAIN}', f'{j2}:{writer.JOURNAL}', f'{o0}:{writer.OWNER}')
        # These expected commits existed only on the lost runner, never on origin.
        m1, j1 = commit('M1 unpushed', m0), commit('J1 unpushed', j0)
        plan = dict(self.plan(), main_before=m0, main_after=m1, journal_before=j0, journal_after=j1,
                    owner_before=o0)
        for oid in (m1, j1):
            with self.assertRaises(subprocess.CalledProcessError):
                self.local_git(origin, 'cat-file', '-e', oid)
        self.assertEqual(writer.local_commits(self.repo, {m1, j1, m2, j2}), set())
        self.expired_unlanded_drain(m2, plan=plan, journal=j2)
        self.assertEqual(writer.local_commits(self.repo, {m1, j1, m2, j2}), {m2, j2})
        self.assertEqual(self.local_git(self.repo, 'rev-parse', '--is-shallow-repository'), 'false')
        # Also reach the journal check: main equality must not hold on a missing J1.
        tips = {writer.MAIN: m2, writer.JOURNAL: j2, writer.OWNER: o0}
        self.assertFalse(writer.landed(self.repo, dict(plan, main_after=m2), tips, deep=True))

    def expired_unlanded_drain(self, main, *, plan=None, journal=None):
        publisher = self.publisher()
        publisher.main_lock = self.root / 'main.lock'
        publisher.auth_ready = True
        plan = plan or self.plan()
        rows = [self.row(), dict(self.row(), id=4, pr=8)]
        lanes = [dict(id=2, lane='batch'), dict(id=3, lane='site'),
                 dict(id=5, lane='batch'), dict(id=6, lane='site')]
        plan['members'] = [dict(id=1, lane='pr'), *lanes[:2]]
        staged, outcomes, releases = [plan], {}, []
        deadline = self.root / writer.HANDOFF_DEADLINE
        deadline.write_text(f'{NOW - 1}\n')
        (self.root / 'writer-block-main').touch()
        tips = {writer.MAIN: main, writer.JOURNAL: journal or plan['journal_before'],
                writer.OWNER: plan['owner_before']}
        observed = dict(tips, **{writer.OWNER: 'f' * 40})

        def store(sql):
            if 'merger_handoff.release_fenced(' in sql:
                self.assertIs(staged[0], plan)
                self.assertEqual(sql, f'SELECT merger_handoff.release_fenced('
                                 f'{writer.literal(observed[writer.OWNER])}, '
                                 f'{writer.literal(observed[writer.JOURNAL])});')
                releases.append(sql)
                staged[0] = None
            else:
                self.assertIsNone(staged[0], 'rows must remain owned until retirement')
                if 'merger_handoff.waiting()' in sql:
                    return '\n'.join(map(json.dumps, lanes))
                if 'merger_handoff.return_to_review(' in sql:
                    outcomes.update({row['id']: 'retry' for row in rows})
                elif 'merger_handoff.return_lane(' in sql:
                    self.assertIn(writer.literal('publisher-off'), sql)
                    outcomes.update({row['id']: 'returned publisher-off' for row in lanes})
                else:
                    self.fail(f'unexpected SQL: {sql}')
            return 't'

        with patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(writer, 'current_plan', side_effect=lambda: staged[0]), \
                patch.object(publisher.mirror, 'refresh', side_effect=mirror.Hold('mirror down')), \
                patch.object(publisher.mirror, 'sync', return_value=tips) as live, \
                patch.object(writer, 'fetch_refs', wraps=writer.fetch_refs) as fetched, \
                patch.object(writer, 'fence', return_value=observed[writer.OWNER]) as fence, \
                patch.object(writer, 'remote_tips', return_value=observed) as reread, \
                patch.object(writer, 'store_members', side_effect=AssertionError('confirmed unlanded push')), \
                patch.object(writer, 'store', side_effect=store), \
                patch.object(writer, 'waiting', return_value=rows), \
                patch.object(writer, 'restore_request') as restored, \
                patch.object(publisher, 'drain', wraps=publisher.drain) as drain:
            for elapsed in (0, 10, 3600, 7200):
                self.clock.return_value = NOW + elapsed
                publisher.step()
                self.assertFalse((self.root / 'writer-block-main').exists())
            drain.assert_called_once()
            self.assertFalse(deadline.exists(), 'settlement must not renew the handoff')
            live.assert_called_once_with({}, read_all=True, fetch=False)
            fence.assert_called_once_with(self.repo, tips)
            reread.assert_called_once_with(self.repo)
            self.assertEqual(restored.call_count, len(rows))
            if journal:
                fetched.assert_called_once_with(self.repo, [writer.MAIN, writer.JOURNAL], timeout=35)
            else:
                fetched.assert_not_called()
        self.assertEqual(len(releases), 1)
        self.assertIsNone(staged[0])
        self.assertIsNone(publisher.inflight)
        self.assertTrue(publisher.drained)
        self.assertEqual(outcomes, {1: 'retry', 4: 'retry', 2: 'returned publisher-off',
                                    3: 'returned publisher-off', 5: 'returned publisher-off',
                                    6: 'returned publisher-off'})

    def test_slow_recovery_without_live_refs_keeps_attempt_after_handoff(self):
        publisher = self.publisher()
        publisher.main_lock = self.root / 'main.lock'

        def refresh():
            self.clock.return_value += writer.HANDOFF_SECONDS
            raise mirror.Hold('mirror down')

        with patch.object(writer, 'publisher_control', return_value=None):
            publisher.barrier(True)
            with patch.object(publisher.mirror, 'refresh', side_effect=refresh), \
                    patch.object(publisher.mirror, 'sync', side_effect=mirror.Hold('live refs unavailable')), \
                    patch.object(writer, 'store', side_effect=AssertionError('retired without live refs')), \
                    patch.object(writer, 'fence', side_effect=AssertionError('fenced after handoff')):
                with self.assertRaisesRegex(mirror.Hold, 'live refs unavailable'):
                    publisher.recover(self.plan())
        self.assertEqual(publisher.inflight, self.plan())
        self.assertTrue((self.root / writer.HANDOFF_DEADLINE).exists())
        self.assertFalse((self.root / 'writer-block-main').exists())
        self.assertIn('attempt retained', publisher.log.call_args.args[0])

    def test_expired_unlanded_retirement_requires_fence_live_reads_and_store_ack(self):
        plan = self.plan()
        before = {writer.MAIN: plan['main_before'], writer.JOURNAL: plan['journal_before'],
                  writer.OWNER: plan['owner_before']}
        for failure in ('fence', 'live', 'store', 'store-error'):
            with self.subTest(failure=failure):
                publisher = self.publisher()
                tips = dict(before)
                observed = dict(tips, **{writer.OWNER: 'f' * 40, writer.JOURNAL: HEAD})
                deadline = self.root / writer.HANDOFF_DEADLINE
                deadline.write_text(f'{NOW - 1}\n')
                error = RuntimeError('unavailable')
                with patch.object(writer, 'publisher_control', return_value=None), \
                        patch.object(publisher.mirror, 'sync', return_value=tips), \
                        patch.object(writer, 'reconcile', return_value=False), \
                        patch.object(writer, 'fence', return_value=observed[writer.OWNER],
                                     side_effect=error if failure == 'fence' else None), \
                        patch.object(writer, 'remote_tips', return_value=observed,
                                     side_effect=error if failure == 'live' else None), \
                        patch.object(writer, 'store', return_value='f',
                                     side_effect=error if failure == 'store-error' else None) as store:
                    with self.assertRaisesRegex(RuntimeError, 'unavailable') if failure != 'store' else nullcontext():
                        publisher._recover(plan)
                self.assertEqual(publisher.inflight, plan)
                self.assertEqual(deadline.read_text(), f'{NOW - 1}\n')
                self.assertFalse((self.root / 'writer-block-main').exists())
                if failure != 'store-error':
                    self.assertIn('attempt retained', publisher.log.call_args.args[0])
                self.assertEqual(store.call_count, int(failure.startswith('store')))
                if store.called:
                    self.assertIn(writer.literal(observed[writer.JOURNAL]), store.call_args.args[0])

    def test_retirement_keeps_deadline_through_exit_and_store_blip_until_drain(self):
        publisher = self.publisher()
        deadline = self.root / writer.HANDOFF_DEADLINE
        deadline.write_text(f'{NOW - 1}\n')
        (self.root / 'writer-block-main').touch()
        tips = {writer.MAIN: OTHER, writer.JOURNAL: OTHER, writer.OWNER: 'f' * 40}
        with patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(publisher.mirror, 'sync', return_value=tips), \
                patch.object(writer, 'fence', side_effect=AssertionError('new fence after handoff')), \
                patch.object(writer, 'store', return_value='t') as store:
            publisher._recover(self.plan())
        self.assertIn('merger_handoff.release_fenced(', store.call_args.args[0])
        self.assertIsNone(publisher.inflight)
        self.assertEqual(deadline.read_text(), f'{NOW - 1}\n')
        with patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(writer, 'current_plan', return_value=None) as staged:
            publisher.shutdown_barrier()
            restarted = self.publisher()
            staged.side_effect = RuntimeError('store down')
            with self.assertRaisesRegex(RuntimeError, 'store down'):
                restarted.step()
            self.assertEqual(deadline.read_text(), f'{NOW - 1}\n')
            self.assertFalse((self.root / 'writer-block-main').exists())
            staged.side_effect = None
            with patch.object(writer, 'store', return_value=''), patch.object(writer, 'waiting', return_value=[]), \
                    patch.object(writer, 'return_to_review'), patch.object(writer, 'return_lane'):
                restarted.step()
            self.assertTrue(restarted.drained)
        self.assertFalse(deadline.exists())
        self.assertFalse((self.root / 'writer-block-main').exists())

    def test_shell_releases_expired_handoff_only_with_mirror_switch_on(self):
        base = self.root / 'base'
        (base / 'tools').mkdir(parents=True)
        (base / 'tools/merge_by_git').touch()
        (self.root / writer.HANDOFF_DEADLINE).write_text('1000000000\n')
        command = f'source "{ROOT}/tools/merger_spacing.sh"; merger_publisher_use || :'
        for switch in (None, '0', '1'):
            with self.subTest(switch=switch):
                environment = {**os.environ, 'GITHUB_WORKSPACE': str(self.root)}
                environment.pop('OMA_PUBLISHER_MIRROR', None)
                if switch is not None:
                    environment['OMA_PUBLISHER_MIRROR'] = switch
                for name in writer.LEGACY_WRITER_FILES:
                    (self.root / name).touch()
                subprocess.run(['bash', '-c', command], check=True, cwd=self.root, env=environment)
                for name in writer.LEGACY_WRITER_FILES:
                    self.assertEqual((self.root / name).exists(), switch != '1')

    def test_git_rate_limit_never_retries_or_falls_back_to_rest(self):
        for diagnostic in (b'HTTP 429', 'fatal: returned error: 429', b'HTTP 403\nx-ratelimit-remaining: 0',
                           b'secondary rate limit', b'abuse detection'):
            with self.subTest(diagnostic=diagnostic):
                failure = mirror.GitFailure(128, ['git', 'ls-remote'], stderr=diagnostic)
                with patch.object(mirror, 'git', side_effect=failure) as git, \
                        patch.object(mirror.time, 'sleep') as sleep, \
                        patch.object(mirror.subprocess, 'run') as rest:
                    with self.assertRaises(mirror.GitFailure) as caught:
                        mirror.publication_refs(self.repo)
                self.assertIs(caught.exception, failure)
                git.assert_called_once()
                sleep.assert_not_called()
                rest.assert_not_called()

    def test_hour_of_429s_has_at_most_seven_calls_across_restarts(self):
        def publisher():
            result = self.publisher()
            result.auth_ready = True
            result.tips = None
            for method in ('hold_offline', 'retire_packs', 'expire_fetch_waits', 'expire_lane_waits'):
                setattr(result, method, Mock())
            result.mirror.refresh = Mock()
            result.mirror.tips = Mock(return_value={})
            return result

        for jitter in (0, 1):
            with self.subTest(jitter=jitter):
                (self.root / writer.FETCH_WAITS).unlink(missing_ok=True)
                self.clock.return_value = NOW
                current = publisher()
                calls = []

                def refused(repo, *args, **kwargs):
                    self.assertEqual(args[0], 'ls-remote')
                    calls.append(self.clock.return_value)
                    raise mirror.GitFailure(128, ['git', *args], stderr=b'HTTP 429')

                with patch.object(writer, 'publisher_control', return_value=(60, NOW + 3600)), \
                        patch.object(writer, 'current_plan', return_value=None), \
                        patch.object(mirror, 'git', side_effect=refused), \
                        patch.object(mirror.subprocess, 'run', side_effect=AssertionError('REST called')), \
                        patch.object(mirror.time, 'sleep', side_effect=AssertionError('immediate retry')), \
                        patch.object(writer.random, 'uniform', side_effect=lambda lo, hi: jitter * hi) as draw:
                    for elapsed in range(3600):
                        self.clock.return_value = NOW + elapsed
                        if elapsed in (1, 301, 1501):
                            current = publisher()
                        before = len(calls)
                        blocked = self.clock.return_value < current.fetch_not_before
                        try:
                            current.step()
                        except mirror.GitFailure as failure:
                            current.remote_failed(failure)
                        self.assertEqual(len(calls), before + (not blocked))
                    self.assertEqual(draw.call_count, len(calls))
                self.assertEqual(len(calls), 7 if jitter == 0 else 6)
                self.assertEqual(calls[1] - calls[0], 300 + jitter * 60)
                self.assertTrue(all(b - a == 600 + jitter * 120 for a, b in zip(calls[1:], calls[2:])))
                self.assertEqual(current.fetch_backoff, 600)

    def test_short_remote_retry_jitters_and_does_not_call_rest_after_success(self):
        raw = '\n'.join(f'{oid}\t{ref}' for ref, oid in self.publisher().tips.items())
        failure = mirror.GitFailure(128, ['git', 'ls-remote'], stderr=b'HTTP 503')
        with patch.object(mirror, 'git', side_effect=[failure, raw]) as git, \
                patch.object(mirror.time, 'sleep') as sleep, \
                patch.object(mirror.random, 'uniform', return_value=1), \
                patch.object(mirror.subprocess, 'run', side_effect=AssertionError('REST called')):
            self.assertEqual(mirror.publication_refs(self.repo), raw)
        self.assertEqual(git.call_count, 2)
        sleep.assert_called_once_with(1)

    def test_remote_retry_falls_back_to_exact_rest_refs_including_main(self):
        failure = mirror.GitFailure(128, ['git', 'ls-remote'], stderr=b'HTTP 503')
        tips = self.publisher().tips

        def response(command, **kwargs):
            ref = 'refs/' + command[-1].split('/git/ref/')[1]
            self.assertEqual(kwargs['timeout'], 8)
            return subprocess.CompletedProcess(command, 0, json.dumps(
                {'ref': ref, 'object': {'type': 'commit', 'sha': tips[ref]}}).encode(), b'')

        with patch.object(mirror, 'git', side_effect=[failure] * 3 + ['https://github.com/fixture/repo.git']), \
                patch.object(mirror.time, 'sleep') as sleep, \
                patch.object(mirror.subprocess, 'run', side_effect=response) as rest:
            raw = mirror.publication_refs(self.repo)
        self.assertEqual(dict(line.split('\t')[::-1] for line in raw.splitlines()), tips)
        self.assertEqual(sleep.call_count, 2)
        self.assertEqual(rest.call_count, 3)
        self.assertEqual(rest.call_args_list[0].args[0][-1], 'repos/fixture/repo/git/ref/heads/main')

    def test_success_resets_mirror_rate_backoff_on_disk(self):
        publisher = self.publisher()
        failure = mirror.GitFailure(128, ['git', 'ls-remote'], stderr=b'HTTP 429')
        with patch.object(writer.random, 'uniform', return_value=0):
            publisher.remote_failed(failure)
            self.assertEqual(publisher.fetch_backoff, 300)
            self.clock.return_value = publisher.fetch_not_before
            publisher.remote_failed(failure)
            self.assertEqual(publisher.fetch_backoff, 600)
            self.clock.return_value = publisher.fetch_not_before
            publisher.remote_succeeded()
            restarted = self.publisher()
            self.assertEqual((restarted.fetch_backoff, restarted.fetch_not_before), (0, 0))
            restarted.remote_failed(failure)
            self.assertEqual(restarted.fetch_backoff, 300)

    def test_invalid_rest_main_does_not_return_partial_or_cached_refs(self):
        failure = mirror.GitFailure(128, ['git', 'ls-remote'], stderr=b'HTTP 503')
        response = subprocess.CompletedProcess(['gh'], 0, b'{"ref":"refs/heads/other"}', b'')
        with patch.object(mirror, 'git', side_effect=[failure] * 3 + ['https://github.com/fixture/repo']), \
                patch.object(mirror.time, 'sleep'), patch.object(mirror.subprocess, 'run', return_value=response):
            with self.assertRaises(mirror.GitFailure) as caught:
                mirror.publication_refs(self.repo)
        self.assertIs(caught.exception, failure)

    def test_off_sync_keeps_original_single_git_read(self):
        tips = self.publisher().tips
        raw = '\n'.join(f'{oid}\t{ref}' for ref, oid in tips.items())
        with patch.dict(os.environ, {'OMA_PUBLISHER_MIRROR': '0'}), \
                patch.object(mirror, 'publication_refs', side_effect=AssertionError('new retry path')), \
                patch.object(mirror, 'git', return_value=raw) as git, \
                patch.object(mirror, 'present', return_value=False):
            self.assertEqual(mirror.Mirror(self.repo).sync({}, fetch=False), tips)
        git.assert_called_once_with(self.repo, 'ls-remote', '--refs', 'origin', *mirror.REFS, timeout=25)


if __name__ == '__main__':
    unittest.main()
