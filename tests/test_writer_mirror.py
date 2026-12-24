"""HTTP-less bundle/index fixtures and a local bare GitHub. No services or packages."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import threading
import time
import unittest
from unittest.mock import patch, Mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import writer_mirror as mirror
import writer_publish as writer
import writer_paths


class MirrorTest(unittest.TestCase):
    def setUp(self):
        self.tmp = TemporaryDirectory(dir=ROOT)
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.seed, self.remote = self.root / 'seed', self.root / 'github.git'
        self.repo, self.dist = self.root / 'persistent/repo', self.root / 'distribution'
        self.dist.mkdir()
        self.env = patch.dict(os.environ, {
            'OMA_PUBLISHER_MIRROR': '1', 'OMA_MIRROR_URL': str(self.dist),
            'OMA_HEAD_INDEX_URL': (self.dist / 'heads.json').as_uri(),
            'OMA_HEAD_INDEX_MAX_AGE': '900', 'OMA_LANE_OBJECT_DIR': str(self.root / 'offers'),
            'OMA_HEAD_INDEX_NON_DRAFT': '1',
            'OMA_LANE_OBJECT_URL': str(self.root / 'offers'), 'OMA_SITE_BLOB_URL': '', 'OMA_PUBLISHER_TURN_BYTES': '',
            'GIT_AUTHOR_NAME': 'Fixture', 'GIT_AUTHOR_EMAIL': 'fixture@example.test',
            'GIT_COMMITTER_NAME': 'Fixture', 'GIT_COMMITTER_EMAIL': 'fixture@example.test',
            # A bundle names no HEAD: clone then takes the machine's default branch name.
            'GIT_CONFIG_COUNT': '1', 'GIT_CONFIG_KEY_0': 'init.defaultBranch', 'GIT_CONFIG_VALUE_0': 'main',
            # Test commands must never attempt internet access, even accidentally.
            'GIT_ALLOW_PROTOCOL': 'file', 'GIT_TERMINAL_PROMPT': '0'})
        self.env.start()
        self.addCleanup(self.env.stop)
        self.g(self.root, 'init', '-q', '-b', 'main', self.seed)
        self.g(self.root, 'init', '-q', '--bare', '-b', 'main', self.remote)
        (self.seed / 'tools').mkdir()
        (self.seed / 'tools/merge_by_git').touch()
        self.main = self.commit('initial')
        self.g(self.seed, 'remote', 'add', 'origin', self.remote.as_uri())
        self.owner = self.g(self.seed, 'commit-tree', self.main + '^{tree}', '-m', 'owner')
        self.journal = self.g(self.seed, 'commit-tree', self.main + '^{tree}', '-m', 'journal')
        self.g(self.seed, 'update-ref', writer.OWNER, self.owner)
        self.g(self.seed, 'update-ref', writer.JOURNAL, self.journal)
        self.g(self.seed, 'push', '-q', 'origin', *writer.REFS)
        self.bundle('base.bundle', self.main)
        self.manifest = dict(base=dict(url='base.bundle', sha256=self.digest('base.bundle'), tip=self.main),
                             chain=[], fetched_at=time.time(), failures=0)
        self.save_manifest()
        self.index([])
        self.m = mirror.Mirror(self.repo)
        self.m.refresh(self.remote.as_uri())
        self.tips = self.m.sync({}, read_all=True)

    def g(self, repo, *args, data=None):
        result = subprocess.run(['git', '-C', str(repo), *map(str, args)], input=data,
                                capture_output=True, text=True, check=True)
        return result.stdout.strip()

    def commit(self, text):
        (self.seed / 'example').write_text(text)
        self.g(self.seed, 'add', '.')
        self.g(self.seed, 'commit', '-qm', text)
        return self.g(self.seed, 'rev-parse', 'HEAD')

    def bundle(self, name, tip, previous=None):
        self.g(self.seed, 'bundle', 'create', self.dist / name, *writer.REFS,
               *(['^' + previous] if previous else []))

    def digest(self, name):
        return hashlib.sha256((self.dist / name).read_bytes()).hexdigest()

    def save_manifest(self):
        (self.dist / 'manifest.json').write_text(json.dumps(self.manifest))

    def index(self, heads, generated=None):
        now = time.time() if generated is None else generated
        document = dict(version=1, complete=True, generated_at=now, heads_observed_at=now,
                        list_started_at=now, watermark=now,
                        main_tip=self.main, prs=[dict(number=n, head_sha=h, base_ref='main', state='ok',
                        updated_at=now - 1, author='fixture', files_count=1) for n, h in heads])
        (self.dist / 'heads.json').write_text(json.dumps(document))
        return document

    def publisher(self):
        publisher = writer.SolePublisher(self.root, self.root / 'orders', self.repo, 'fixture/repo',
                                         int(time.time()) + 3600, Mock(side_effect=AssertionError('GitHub API')),
                                         pool=Mock(), heartbeat=Mock(), credit=Mock(),
                                         clock=writer.PushClock(self.root / 'clock'),
                                         main_lock=self.root / 'main.lock')
        publisher.mirror = self.m
        publisher.tips, publisher.owner = dict(self.tips), self.owner
        publisher.head_index = mirror.HeadIndex.load()
        return publisher

    def test_base_chain_checksum_and_persistence(self):
        next_tip = self.commit('delta')
        self.bundle('delta.bundle', next_tip, self.main)
        self.manifest['chain'] = [dict(url='delta.bundle', sha256=self.digest('delta.bundle'),
                                       **{'from': self.main, 'to': next_tip})]
        self.save_manifest()
        self.m.refresh()
        self.assertTrue(mirror.present(self.repo, [next_tip]))
        # Bundle refresh must not overwrite publisher-owned refs or origin.
        self.assertEqual(self.m.tips(), self.tips)
        self.assertEqual(self.g(self.repo, 'remote', 'get-url', 'origin'), self.remote.as_uri())
        self.manifest['chain'][0]['sha256'] = '0' * 64
        self.save_manifest()
        with self.assertRaisesRegex(mirror.Hold, 'checksum'):
            self.m.refresh()
        self.assertEqual(self.m.tips(), self.tips)

    def test_idle_bootstrap_and_refresh_import_only_private_bundle_refs(self):
        publisher = self.publisher()
        publisher.repo = self.root / 'cold/repo'
        publisher.mirror = mirror.Mirror(publisher.repo)
        publisher.drained = publisher.admission_closed = True
        now = time.time()
        real_git = mirror.git
        remote_refs = self.g(self.remote, 'show-ref')

        def git(repo, *args, **kwargs):
            return (self.remote.as_uri() if Path(repo) == self.root / 'base'
                    else real_git(repo, *args, **kwargs))

        with patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(writer, 'current_plan', return_value=None), \
                patch.object(writer, 'store', side_effect=AssertionError('warm-up SQL')), \
                patch.object(writer, 'mirror_barrier', side_effect=AssertionError('warm-up deadline')), \
                patch.object(publisher, 'barrier', side_effect=AssertionError('warm-up barrier')), \
                patch.object(publisher, 'recover', side_effect=AssertionError('warm-up recovery')), \
                patch.object(publisher, 'turn', side_effect=AssertionError('warm-up publication')), \
                patch.object(mirror, 'inherit_auth', side_effect=AssertionError('warm-up auth')), \
                patch.object(publisher.mirror, 'sync', side_effect=AssertionError('warm-up live refs')), \
                patch.object(writer.writer_finalize, 'record_push', side_effect=AssertionError('warm-up receipts')), \
                patch.object(mirror.time, 'time', return_value=now) as clock, \
                patch.object(mirror, 'git', side_effect=git) as commands:
            self.assertEqual(publisher.step(), 5)
            self.assertTrue(mirror.present(publisher.repo, [self.main]))
            refs = self.g(publisher.repo, 'show-ref')
            self.assertEqual(publisher.mirror.tips(), dict.fromkeys(writer.REFS))
            next_tip = self.commit('idle delta')
            self.bundle('idle.bundle', next_tip, self.main)
            self.manifest['chain'] = [dict(url='idle.bundle', sha256=self.digest('idle.bundle'),
                                           **{'from': self.main, 'to': next_tip})]
            self.save_manifest()
            clock.return_value = now + 59
            publisher.step()
            self.assertFalse(mirror.present(publisher.repo, [next_tip]))
            clock.return_value = now + 60
            publisher.step()
            self.assertTrue(mirror.present(publisher.repo, [next_tip]))
            # Only the bundle namespace advances; bootstrap's local main stays put.
            self.assertEqual(self.g(publisher.repo, 'rev-parse', 'refs/heads/main'), self.main)
            self.assertEqual(self.g(publisher.repo, 'rev-parse', 'HEAD'), self.main)
            self.assertNotEqual(self.g(publisher.repo, 'show-ref'), refs)
            self.assertFalse(any('push' in c.args or 'ls-remote' in c.args for c in commands.call_args_list))
            self.assertFalse(any('fetch' in c.args and 'origin' in c.args for c in commands.call_args_list))
        self.assertFalse((self.root / 'writer-block-main').exists())
        self.assertFalse((self.root / writer.HANDOFF_DEADLINE).exists())
        self.assertFalse((publisher.repo / '.git/publisher-finalization.sqlite3').exists())
        self.assertEqual(self.g(self.remote, 'show-ref'), remote_refs)

    def test_cold_control_off_checkout_can_resume_after_bundle_refresh(self):
        publisher = self.publisher()
        publisher.repo = self.root / 'cold/repo'
        publisher.mirror = mirror.Mirror(publisher.repo)
        plan = self.plan()
        real_git = mirror.git

        def git(repo, *args, **kwargs):
            return (self.remote.as_uri() if Path(repo) == self.root / 'base'
                    else real_git(repo, *args, **kwargs))

        with patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(writer, 'current_plan', return_value=plan), \
                patch.object(mirror, 'inherit_auth'), \
                patch.object(publisher.mirror, 'refresh', side_effect=mirror.Hold('mirror down')) as refresh, \
                patch.object(publisher, 'recover'), patch.object(mirror, 'git', side_effect=git):
            # The dispatcher supplies only the local origin URL during cold recovery.
            self.assertEqual(publisher.step(), 10)
            refresh.assert_not_called()
        publisher.mirror.refresh()
        self.assertEqual(writer.checkout_inputs(publisher.repo, self.tips, []), [])
        self.assertEqual(self.g(publisher.repo, 'rev-parse', 'HEAD'), self.main)
        self.assertEqual(self.g(publisher.repo, 'config', '--get', 'core.sparseCheckout'), 'true')
        self.assertIn('!/proofs/', (publisher.repo / '.git/info/sparse-checkout').read_text())
        self.assertTrue((publisher.repo / 'tools/merge_by_git').is_file())
        self.assertEqual(self.g(publisher.repo, 'remote', 'get-url', 'origin'), self.remote.as_uri())

    def test_stale_manifest_holds_even_persistent_repo_without_origin_fallback(self):
        self.manifest['fetched_at'] = time.time() - 21601
        self.save_manifest()
        with patch.object(mirror, 'git', wraps=mirror.git) as calls:
            with self.assertRaises(mirror.Hold):
                self.m.refresh()
        self.assertFalse(any('origin' in call.args for call in calls.call_args_list))

    def test_chain_discontinuity_and_wrong_tip_hold(self):
        self.manifest['chain'] = [dict(url='base.bundle', sha256=self.digest('base.bundle'),
                                       **{'from': 'f' * 40, 'to': self.main})]
        self.save_manifest()
        with self.assertRaises(mirror.Hold):
            self.m.refresh()
        self.manifest['chain'] = []
        self.manifest['base']['tip'] = 'f' * 40
        self.save_manifest()
        with self.assertRaises(mirror.Hold):
            mirror.Mirror(self.root / 'cold/repo').refresh(self.remote.as_uri())

    def test_foreign_write_only_fetches_delta_on_mismatch(self):
        with patch.object(mirror, 'git', wraps=mirror.git) as calls:
            self.assertEqual(self.m.sync(self.tips), self.tips)
        self.assertEqual(sum('ls-remote' in c.args for c in calls.call_args_list), 1)
        self.assertFalse(any('fetch' in c.args for c in calls.call_args_list))
        foreign = self.commit('foreign')
        self.g(self.seed, 'push', '-q', 'origin', writer.MAIN)
        with patch.object(mirror, 'git', wraps=mirror.git) as calls:
            observed = self.m.sync(self.tips)
        self.assertEqual(observed[writer.MAIN], foreign)
        self.assertEqual(sum('fetch' in c.args for c in calls.call_args_list), 1)
        self.assertFalse(any('--depth=1' in c.args for c in calls.call_args_list))
        self.assertEqual(mirror.Mirror(self.repo).tips(), observed)

    def test_index_uncertain_rows_hold_and_main_lag_does_not_authorize(self):
        document = self.index([(1, self.main), (2, self.main)])
        document['prs'][1]['state'] = 'unread'
        document['prs'][1]['head_sha'] = None
        index = mirror.HeadIndex(document)
        members = [writer.Revision(n, self.main) for n in (1, 2, 3)]
        self.assertEqual(index.eligible(members, set(), self.main), members[:1])
        self.assertEqual(index.eligible(members, set(), 'f' * 40), members[:1])
        document['complete'] = False
        self.assertEqual(mirror.HeadIndex(document).eligible(members, set(), self.main), [])
        pub = self.publisher()
        pub.read = Mock(return_value=dict(data=dict(repository=dict(
            nameWithOwner='fixture/repo', ref=dict(name='main', target=dict(oid=self.main)),
            p1=dict(number=1, headRefOid=self.main, state='OPEN', isDraft=False, baseRefName='main')))))
        with patch.object(mirror, 'advertised_heads', return_value={1: self.main}):
            self.assertEqual(pub.guard('f' * 40, members[:1], set()), [])
        self.index([], time.time() - 901)
        with self.assertRaises(mirror.Hold):
            mirror.HeadIndex.load()
        pub.read.assert_called_once()

    def test_index_files_count_is_optional(self):
        document = self.index([(1, self.main)])
        del document['prs'][0]['files_count']
        self.assertTrue(mirror.HeadIndex(document).usable(writer.Revision(1, self.main)))
        for count in (0, 3):
            with self.subTest(files_count=count):
                document['prs'][0]['files_count'] = count
                self.assertTrue(mirror.HeadIndex(document).usable(writer.Revision(1, self.main)))

    def test_index_invalid_files_count_holds(self):
        for count in (-1, '3', True, False, None, 3.0):
            with self.subTest(files_count=count):
                document = self.index([(1, self.main)])
                document['prs'][0]['files_count'] = count
                with self.assertRaisesRegex(mirror.Hold, 'invalid head index row'):
                    mirror.HeadIndex(document)

    def test_one_batched_head_fetch_for_singles_batch_and_no_per_row_fallback(self):
        heads = []
        for n in (1, 2, 3):
            self.g(self.seed, 'switch', '-q', '--detach', self.main)
            head = self.commit('head' + str(n))
            self.g(self.seed, 'push', '-q', 'origin', f'{head}:refs/pull/{n}/head')
            heads.append((n, head))
        self.index(heads)
        pub = self.publisher()
        pub.frontier_rows = [dict(id=n, pr=n, head=h, path=f'proofs/item{n}.lean', checked_base=self.main)
                             for n, h in heads[:2]]
        pub.lanes = [dict(lane='batch', id=3, ref_key='3', head=heads[2][1], checked_base=self.main,
                         parents=[heads[2][1]], files=[dict(path='proofs/batch.lean', blob=self.main, mode='new')],
                         landing=dict(message='[batch] 1 file from @fixture (#3)', objects_ref='refs/pull/3/head'))]
        with patch.object(writer, 'writer_blockers', return_value=[]), \
                patch.object(writer, 'import_review_objects', side_effect=AssertionError('shallow import')), \
                patch.object(writer, 'waiting', return_value=[]), \
                patch.object(mirror, 'git', wraps=mirror.git) as calls:
            pub.mirror_inputs(pub.frontier_rows)
            pub.mirror_inputs(pub.frontier_rows)  # Already local: not fetched again.
        fetches = [c for c in calls.call_args_list if 'fetch' in c.args and 'origin' in c.args]
        self.assertEqual(len(fetches), 1)
        for number, head in heads:
            self.assertIn(f'+refs/pull/{number}/head:refs/oma-heads/{number}', fetches[0].args)
        self.assertFalse(pub.direct_fetch(60, subprocess.TimeoutExpired('ls-remote', 25)))

    def test_lane_pack_handoff_with_1200_blobs_and_local_blocker_checks(self):
        files = []
        for n in range(1200):
            blob = self.g(self.seed, 'hash-object', '-w', '--stdin', data=f'fixture {n}\n')
            files.append(dict(path=f'proofs/item{n}.lean', blob=blob, mode='new'))
        request = self.root / 'offer.json'
        request.write_text(json.dumps(dict(files=files, checked_base=self.main)))
        mirror.offer_pack(self.seed, 'site', '0' * 40, request)
        landing = json.loads(request.read_text())
        row = dict(lane='site', files=files, landing=landing)
        with patch.object(writer, 'fetch_refs', side_effect=AssertionError('remote fetch')):
            self.assertEqual(writer.fetch_lane_objects(self.repo, [row]), [])
        tree = writer.files_tree(self.repo, self.main, files)
        commit = self.g(self.repo, 'commit-tree', tree, '-p', self.main, '-m', 'site')
        self.assertEqual(len(self.g(self.repo, 'ls-tree', '-r', '--name-only', commit, 'proofs').splitlines()), 1200)
        pairs = [(commit, files[0]['path']), (commit, 'absent'), ('f' * 40, 'absent')]
        self.assertEqual(writer_paths.local_files(self.repo, pairs), {pairs[0]: True, pairs[1]: False})

    def test_batch_pack_includes_commit_history_and_hash_mismatch_holds(self):
        self.g(self.seed, 'switch', '-q', '--detach', self.main)
        head = self.commit('batch head')
        blob = self.g(self.seed, 'rev-parse', head + ':example')
        request = self.root / 'batch.json'
        request.write_text(json.dumps(dict(files=[dict(blob=blob)], checked_base=self.main)))
        mirror.offer_pack(self.seed, 'batch', head, request)
        pack = json.loads(request.read_text())['object_pack']
        row = dict(landing=dict(object_pack=pack))
        mirror.hydrate_packs(self.repo, [row])
        self.assertTrue(mirror.present(self.repo, [head, blob]))
        (self.repo / '.git' / ('oma-pack-' + pack)).unlink()
        (self.root / 'offers' / (pack + '.pack')).write_bytes(b'corrupt')
        with self.assertRaisesRegex(mirror.Hold, 'checksum'):
            mirror.hydrate_packs(self.repo, [row])

    def test_partial_batch_handoff_gets_complete_history_in_one_publisher_fetch(self):
        self.g(self.seed, 'switch', '-q', '--detach', self.main)
        first = self.commit('unchecked intermediate')
        absent = self.g(self.seed, 'rev-parse', first + ':example')
        head = self.commit('checked final')
        blob = self.g(self.seed, 'rev-parse', head + ':example')
        self.g(self.seed, 'push', '-q', 'origin', f'{head}:refs/pull/3/head')
        (self.seed / '.git/objects' / absent[:2] / absent[2:]).unlink()
        self.g(self.seed, 'config', 'remote.origin.promisor', 'true')
        request = self.root / 'partial.json'
        request.write_text(json.dumps(dict(files=[dict(blob=blob)], checked_base=self.main)))
        mirror.offer_pack(self.seed, 'batch', head, request)
        row = dict(id=3, lane='batch', ref_key='3', head=head, checked_base=self.main,
                   files=[dict(path='proofs/fixture.lean', blob=blob)], landing=json.loads(request.read_text()))
        mirror.hydrate_packs(self.repo, [row])
        self.assertFalse(mirror.present(self.repo, [head]))
        self.index([(3, head)])
        pub = self.publisher()
        pub.frontier_rows, pub.lanes = [], [row]
        pub.hold_lanes = Mock()
        with patch.object(writer, 'lane_problem', return_value=None), \
                patch.object(writer, 'writer_blockers', return_value=[]), \
                patch.object(mirror, 'git', wraps=mirror.git) as calls:
            pub.mirror_inputs([])
            pub.mirror_inputs([])
        fetches = [call for call in calls.call_args_list if 'fetch' in call.args and 'origin' in call.args]
        self.assertEqual(len(fetches), 1)
        self.assertIn('+refs/pull/3/head:refs/oma-heads/3', fetches[0].args)
        self.assertTrue(mirror.present(self.repo, [head, first, absent, blob]))
        self.g(self.repo, 'rev-list', '--objects', '--missing=error', head, '^' + self.main)

    def plan(self):
        after = self.g(self.repo, 'commit-tree', self.main + '^{tree}', '-p', self.main, '-m', 'publish')
        journal = self.g(self.repo, 'commit-tree', self.main + '^{tree}', '-p', self.journal, '-m', 'receipt')
        owner = self.g(self.repo, 'commit-tree', self.main + '^{tree}', '-p', self.owner, '-m', 'new owner')
        return dict(main_before=self.main, main_after=after, journal_before=self.journal, journal_after=journal,
                    owner_before=self.owner, owner_after=owner, members=[dict(id=1, merge=after)])

    def push_fixture(self, transport, plan, expect_confirm=False):
        state, queries = {'plan': None}, []
        def sql(query):
            queries.append(query)
            if 'merger_handoff.stage(' in query:
                state['plan'] = plan
                return 't'
            if query.startswith('WITH locked AS MATERIALIZED'):
                state['plan'] = None
                return 't'
            if 'merger_handoff.confirm(' in query:
                self.assertTrue(expect_confirm)
                state['plan'] = None
                return 't'
            raise AssertionError('unexpected SQL')
        clock = writer.PushClock(self.root / 'clock')
        with patch.object(writer, 'store', side_effect=sql), \
                patch.object(writer, 'current_plan', side_effect=lambda: state['plan']):
            result = writer._publish_chain(self.repo, plan, self.root, transport, 300, 150, clock)
        return result, state['plan'], queries, clock

    def test_definite_push_rejection_fences_and_releases_immediately(self):
        plan = self.plan()
        foreign = self.commit('racing main')
        self.g(self.seed, 'push', '-q', 'origin', writer.MAIN)
        result, pending, queries, clock = self.push_fixture(writer.push_transport(self.repo, 20), plan)
        self.assertFalse(result)
        self.assertIsNone(pending)
        self.assertTrue(writer.definite_reject(clock.failure))
        self.assertTrue(any('a.sole' in q and 'a.owner_after' in q for q in queries))
        self.assertEqual(self.g(self.remote, 'rev-parse', writer.MAIN), foreign)
        self.assertNotEqual(self.g(self.remote, 'rev-parse', writer.OWNER), self.owner)
        self.assertFalse((self.root / 'writer-block-main').exists())
        self.assertFalse((self.root / writer.HANDOFF_DEADLINE).exists())
        self.assertLess(clock.read()[1], time.time() + 2)

    def test_push_timeout_unknown_keeps_stage_barrier_and_deadline(self):
        plan = self.plan()
        def timeout(*args):
            raise subprocess.TimeoutExpired(['git', 'push'], 150)
        result, pending, queries, clock = self.push_fixture(timeout, plan)
        self.assertFalse(result)
        self.assertEqual(pending, plan)
        self.assertFalse(any('DELETE FROM' in q for q in queries))
        self.assertTrue((self.root / 'writer-block-main').exists())
        self.assertTrue((self.root / writer.HANDOFF_DEADLINE).exists())
        self.assertGreater(clock.read()[1], time.time() + 150)

    def test_push_timeout_after_landing_confirms_and_recovery_uses_local_chain(self):
        plan = self.plan()
        def lost_reply(*args):
            writer.push_transport(self.repo, 20)(*args)
            raise subprocess.TimeoutExpired(['git', 'push'], 150)
        result, pending, _, _ = self.push_fixture(lost_reply, plan, expect_confirm=True)
        self.assertTrue(result)
        self.assertIsNone(pending)
        self.assertFalse((self.root / writer.HANDOFF_DEADLINE).exists())
        tips = self.m.tips()
        descendant = self.g(self.repo, 'commit-tree', self.main + '^{tree}', '-p', plan['main_after'], '-m', 'next')
        tips[writer.MAIN] = descendant
        with patch.object(writer, 'fetch_refs', side_effect=AssertionError('unneeded remote fetch')), \
                patch.object(mirror, 'git', wraps=mirror.git) as calls:
            self.assertTrue(writer.landed(self.repo, plan, tips, True))
        self.assertFalse(any('fetch' in c.args for c in calls.call_args_list))

    def test_expired_handoff_inflight_push_beats_fence_and_gets_credit(self):
        self.expired_handoff_race(push_wins=True)

    def test_expired_handoff_fence_rejects_late_atomic_push_before_drain(self):
        self.expired_handoff_race(push_wins=False)

    def expired_handoff_race(self, *, push_wins):
        plan, pub = self.plan(), self.publisher()
        pub.auth_ready = True
        pub.log, pub.hand_off_credit = Mock(), Mock()
        staged, credits, released, retried = [plan], {}, [], []
        deadline = self.root / writer.HANDOFF_DEADLINE
        deadline.write_text(f'{int(time.time()) - 1}\n')
        (self.root / 'writer-block-main').touch()
        # Pause receive-pack after it has the atomic push, before updating refs.
        hook = self.remote / 'hooks/pre-receive'
        hook.write_text('''#!/bin/sh
while read old new ref; do
    if [ "$ref" = refs/heads/main ]; then
        : > push-waiting
        tries=0
        while [ ! -e accept-push ]; do
            [ "$tries" -lt 500 ] || exit 1
            tries=$((tries + 1))
            sleep 0.02
        done
    fi
done
''')
        hook.chmod(0o755)
        before = {ref: plan[name + '_before'] for ref, name in zip(writer.REFS, ('main', 'journal', 'owner'))}
        after = {ref: plan[name + '_after'] for ref, name in zip(writer.REFS, ('main', 'journal', 'owner'))}
        command = ['git', '-C', str(self.repo), 'push', '--atomic',
                   *(f'--force-with-lease={ref}:{before[ref]}' for ref in writer.REFS), 'origin',
                   *(f'{after[ref]}:{ref}' for ref in writer.REFS)]
        push = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

        def accept():
            (self.remote / 'accept-push').touch()
            return push.communicate(timeout=15)

        self.addCleanup(accept)
        end = time.monotonic() + 5
        while not (self.remote / 'push-waiting').exists() and time.monotonic() < end:
            time.sleep(0.01)
        self.assertTrue((self.remote / 'push-waiting').exists(), 'atomic push did not reach receive-pack')
        self.assertIsNone(push.poll())
        real_fence = writer.fence

        def fence(repo, tips):
            self.assertFalse((self.root / 'writer-block-main').exists())
            self.assertEqual(tips, before)
            if push_wins:
                accept()
                self.assertEqual(push.returncode, 0)
            return real_fence(repo, tips)

        def store(query):
            if 'merger_handoff.confirm(' in query:
                self.assertTrue(push_wins)
                self.assertIs(staged[0], plan)
                credits.update({member['id']: member['merge'] for member in plan['members']})
                staged[0] = None
                return 't'
            if 'merger_handoff.release_fenced(' in query:
                self.assertFalse(push_wins)
                self.assertIsNone(push.poll(), 'the old push is still in flight at retirement')
                observed = writer.remote_tips(self.repo)
                self.assertNotIn(observed[writer.OWNER], (plan['owner_before'], plan['owner_after']))
                self.assertEqual(observed[writer.MAIN], before[writer.MAIN])
                self.assertEqual(observed[writer.JOURNAL], before[writer.JOURNAL])
                self.assertIn(writer.literal(observed[writer.OWNER]), query)
                self.assertIn(writer.literal(observed[writer.JOURNAL]), query)
                released.append(query)
                staged[0] = None
                _, stderr = accept()
                self.assertNotEqual(push.returncode, 0)
                self.assertIn(writer.OWNER, stderr)
                self.assertEqual(writer.remote_tips(self.repo), observed, 'late atomic push changed refs')
                return 't'
            self.assertIn('merger_handoff.waiting()', query)
            self.assertIsNone(staged[0])
            return ''

        with patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(writer, 'current_plan', side_effect=lambda: staged[0]), \
                patch.object(pub.mirror, 'refresh'), \
                patch.object(writer, 'fence', side_effect=fence), \
                patch.object(writer, 'store', side_effect=store), \
                patch.object(writer, 'waiting', side_effect=lambda: [] if credits else plan['members']), \
                patch.object(writer, 'return_to_review', side_effect=lambda root, rows, reason: retried.extend(rows)), \
                patch.object(writer, 'return_lane'), patch.object(writer, 'record_publications', return_value=True), \
                patch.object(writer, 'restore_completed'):
            if push_wins:
                # The fence loses its lease; retain the attempt until the next live read confirms it.
                with self.assertRaises(subprocess.CalledProcessError):
                    pub._recover(plan)
                self.assertIs(staged[0], plan)
                self.assertEqual(released, [])
                self.assertEqual(retried, [])
                self.assertIn('attempt retained', pub.log.call_args.args[0])
            else:
                pub._recover(plan)
            for _ in range(2):
                pub.step()
                self.assertFalse((self.root / 'writer-block-main').exists())
        self.assertIsNone(staged[0])
        self.assertTrue(pub.drained)
        self.assertFalse(deadline.exists())
        self.assertEqual(credits, {1: plan['main_after']} if push_wins else {})
        self.assertEqual(len(released), 0 if push_wins else 1)
        self.assertEqual(retried, [] if push_wins else plan['members'])
        self.assertEqual(pub.hand_off_credit.call_count, int(push_wins))

    def test_transport_timeouts_are_bounded_and_default_limits_unchanged(self):
        pub = self.publisher()
        pub.gap = 600
        for _ in range(8):
            pub.note_fetch(['timeout'], 1)
            self.assertLessEqual(pub.fetch_backoff, 120)
        self.assertEqual(writer.turn_bytes(), 150_000_000)
        self.assertEqual(writer.member_cap(60), 1500)
        self.assertEqual(writer.scan_limit(), 8192)
        with patch.dict(os.environ, {'OMA_PUBLISHER_MIRROR': '0'}):
            self.assertEqual(writer.turn_bytes(), 40_000_000)   # OFF keeps c90ff80's 40 MB
            self.assertEqual(writer.member_cap(60), 500)
            self.assertEqual(writer.scan_limit(), 1536)

    def test_cadence_reads_main_control_file_and_ambiguous_status_is_not_rejection(self):
        control = self.root / 'base/.github/merger-push-gap'
        control.parent.mkdir(parents=True)
        for gap in (300, 600):
            control.write_text(str(gap) + '\n')
            self.assertEqual(writer.spacing_values(self.root)[0], gap)
        timeout = subprocess.CalledProcessError(124, ['git', 'push'],
            stderr="cannot lock ref 'refs/heads/main': is at " + '1' * 40 + ' but expected ' + '2' * 40)
        self.assertFalse(writer.definite_reject(timeout))
        uncertain = subprocess.CalledProcessError(1, ['git', 'push'],
            output='!\tx:refs/heads/main\t[rejected] (stale info)\n', stderr='fatal: unexpected disconnect')
        self.assertFalse(writer.definite_reject(uncertain))

    def test_failed_turn_probe_does_not_inherit_a_600_second_idle_gap(self):
        pub = self.publisher()
        for error, bound in ((mirror.Hold('input unavailable'), 30),
                             (subprocess.TimeoutExpired(['git', 'ls-remote'], 25), 120)):
            stop = self.root / 'writer-stop'
            stop.unlink(missing_ok=True)
            pub.not_before = time.time() + 600
            with patch.object(pub, 'step', side_effect=error), \
                    patch.object(pub, 'shutdown_barrier'), patch.object(writer, 'published_by_guard', return_value=None), \
                    patch.object(writer.time, 'sleep', side_effect=lambda _: stop.touch()):
                pub.run()
            if isinstance(error, mirror.Hold):
                self.assertGreater(pub.not_before, time.time() + 590)
            else:
                self.assertLessEqual(pub.not_before, time.time() + bound)

    def test_shell_offer_hands_over_pack_before_admission_and_off_keeps_request_bytes(self):
        self.g(self.seed, 'switch', '-q', '--detach', self.main)
        head = self.commit('offered head')
        blob = self.g(self.seed, 'rev-parse', head + ':example')
        request = self.root / 'shell-offer.json'
        body = dict(files=[dict(path='proofs/example.lean', blob=blob, mode='new')], checked_base=self.main,
                    commit=head, message='[batch] 1 file from @fixture (#7)', objects_ref='refs/pull/7/head')
        request.write_text(json.dumps(body) + '\n')
        script = '''
ROOT=$1 WS=$2
source "$ROOT/tools/batch_lib.sh"
lane_cli() {
  python3 -I - "$ROOT/tools" "$2" "$3" "$4" "$5" "$6" <<'PY'
import json, sys
sys.path.insert(0, sys.argv[1])
import writer_admission
item = writer_admission.lane_request(*sys.argv[2:6], json.load(open(sys.argv[6])))
assert len(item['landing']['object_pack']) == 64
print('acknowledged')
PY
}
lane_wait() { echo timeout; }
lane_offer_wait batch 7 "$3" 2026-12-01T00:00:00Z "$4" 1
'''
        result = subprocess.run(['bash', '-c', script, '_', ROOT, self.seed, head, request],
                                capture_output=True, text=True, check=True)
        self.assertEqual(result.stdout.strip(), 'timeout')
        self.assertIn('object_pack', json.loads(request.read_text()))
        request.write_text(json.dumps(body, indent=2))
        before = request.read_bytes()
        with patch.dict(os.environ, {'OMA_PUBLISHER_MIRROR': '0'}):
            mirror.offer_pack(self.seed, 'batch', head, request)
        self.assertEqual(request.read_bytes(), before)

    def test_parallel_site_reader_exceeds_256_and_preserves_hash_validation(self):
        datas = {hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest(): data
                 for data in (f'blob-{n}'.encode() for n in range(1100))}
        rows = [dict(lane='site', files=[dict(blob=b)]) for b in datas]
        active, peak = 0, 0
        lock = threading.Lock()
        def read(url, token, deadline):
            nonlocal active, peak
            with lock:
                active += 1
                peak = max(peak, active)
            time.sleep(.001)
            with lock:
                active -= 1
            return datas[url.rsplit('/', 1)[1]]
        with patch.dict(os.environ, {'OMA_SITE_BLOB_URL': 'https://fixture.invalid/{blob}',
                                    'OMA_SITE_BLOB_WORKERS': '8'}), \
                patch.object(writer, 'site_blob_read', side_effect=read):
            self.assertEqual(writer.site_blobs_from_store(self.repo, rows), 1100)
        self.assertGreater(peak, 1)
        self.assertLessEqual(peak, 8)

    def test_full_publisher_turn_then_idle_turn_and_restart_keep_own_push(self):
        # Existing checked-row fixture and SQL fake, with real bundle cloning,
        # head fetching, preparation, commits, receipts, fencing and atomic push.
        sys.path.insert(0, str(ROOT / 'tests'))
        import test_writer_publish as fixture
        fx = fixture.SolePublisherTest('runTest')
        fx.setUp()
        self.addCleanup(fx.doCleanups)
        _, order, deadline = fx.setup_handoff()
        fx.use(deadline)
        dist = self.root / 'full-dist'
        dist.mkdir()
        bundle = dist / 'base.bundle'
        self.g(fx.remote, 'bundle', 'create', bundle, writer.MAIN, writer.OWNER)
        (dist / 'manifest.json').write_text(json.dumps(dict(
            base=dict(url='base.bundle', sha256=hashlib.sha256(bundle.read_bytes()).hexdigest(), tip=fx.main),
            chain=[], fetched_at=time.time(), failures=0)))
        (dist / 'heads.json').write_text(json.dumps(dict(version=1, complete=True, generated_at=time.time(), heads_observed_at=time.time()-1,
            list_started_at=time.time()-2, watermark=time.time()-3, main_tip=fx.main,
            prs=[dict(number=r['pr'], head_sha=r['head'], base_ref='main', updated_at=time.time()-4,
                      author='fixture', files_count=1, state='ok') for r in fx.rows])))
        repo = fx.root / 'mirror-private/base'
        with patch.dict(os.environ, {'OMA_MIRROR_URL': str(dist),
                                    'OMA_HEAD_INDEX_URL': str(dist / 'heads.json')}):
            reader = Mock(side_effect=fx.live_read)
            pub = fx.sole(repo, order, deadline, read=reader)
            pub.mirror.refresh(fx.remote.as_uri())
            pub.heartbeat.open(deadline)
            self.addCleanup(pub.heartbeat.stop)
            pub.observe()
            for row in fx.rows:
                self.assertEqual(fx.offer(row), 'acknowledged')
            def sql(query, **kwargs):
                if 'SELECT stage_members' in query:
                    return '1500'
                return fx.fake(query)
            with patch.object(writer, 'store', side_effect=sql), \
                    patch.object(writer, 'import_review_objects', return_value=set()):
                pub.turn(60, 300, 150)
                self.assertEqual(pub.turns, 1)
                self.assertEqual(len(fx.fake.credits), 3)
                landed = pub.tips[writer.MAIN]
                self.assertEqual(self.g(fx.remote, 'rev-parse', writer.MAIN), landed)
                self.assertGreater(pub.clock.due(300), time.time() + 290)
                with patch.object(mirror, 'git', wraps=mirror.git) as calls:
                    pub.turn(60, 300, 150)
                self.assertEqual(sum('ls-remote' in c.args for c in calls.call_args_list), 1)
                self.assertFalse(any('fetch' in c.args for c in calls.call_args_list))
                # A lagging base cannot rewind the persisted publication chain.
                restarted = fx.sole(repo, order, deadline, read=reader)
                restarted.observe()
                self.assertEqual(restarted.tips[writer.MAIN], landed)
                self.assertEqual(restarted.mirror.tips()[writer.MAIN], landed)
            self.assertTrue(reader.called)  # Live open/draft/base check is mandatory.


if __name__ == '__main__':
    unittest.main()
