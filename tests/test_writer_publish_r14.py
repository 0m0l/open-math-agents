"""Offline regressions for fixed, actual-pack-sized mirror handoff deadlines."""
import ast
from contextlib import contextmanager
import os
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'tests'), str(ROOT / 'tools')]
import test_writer_publish_r9 as fixture
import writer_publish as writer

NOW = fixture.NOW


class PublisherR14Test(unittest.TestCase):
    setUp = fixture.PublisherR9Test.setUp
    publisher = fixture.PublisherR9Test.publisher

    @contextmanager
    def attempt(self, size, commits=60, delay=0, stage_error=False):
        plan = dict(main_before='a' * 40, journal_before='b' * 40, owner_before='c' * 40,
                    main_after='d' * 40, journal_after='e' * 40, owner_after='f' * 40,
                    members=[dict(id=n, merge=f'{n:040x}') for n in range(commits)])
        before = dict(zip(writer.REFS, (plan[name + '_before'] for name in ('main', 'journal', 'owner'))))
        clock = writer.PushClock(self.root / 'clock')
        now, saved = [NOW], []

        def stage(*args):
            saved.append(int((self.root / writer.HANDOFF_DEADLINE).read_text()))
            now[0] += delay
            if stage_error:
                raise RuntimeError('lost stage reply')
            return 't'

        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='150000000'), \
                patch.object(writer.time, 'time', side_effect=lambda: now[0]), \
                patch.object(writer, 'git', return_value='tools/merge_by_git'), \
                patch.object(writer, 'staged_pack_bytes', return_value=size) as measure, \
                patch.object(writer, 'store_members', side_effect=stage) as staged, \
                patch.object(writer, 'remote_tips', return_value=before), \
                patch.object(writer, 'reconcile', return_value=False), \
                patch.object(writer, 'current_plan', return_value=plan), \
                patch.object(writer.subprocess, 'run', return_value=subprocess.CompletedProcess([], 124, '', '')) as push:
            yield plan, clock, now, saved, measure, staged, push

    def check_attempt(self, size, commits, seconds):
        with self.attempt(size, commits) as (plan, clock, now, saved, measure, staged, push):
            self.assertFalse(writer.publish_chain(self.repo, plan, self.root, None, 300, 150, clock))
            self.assertEqual(saved, [NOW + seconds])
            self.assertEqual(writer.mirror_barrier(self.root), saved[0])
            measure.assert_called_once_with(self.repo, plan)
            kill = int(push.call_args.args[0][3])
            self.assertLessEqual(kill + 30, seconds)
            self.assertLessEqual(clock.read()[1], saved[0])
            self.assertTrue((self.root / 'writer-block-main').exists())

    def test_small_turn_uses_330_seconds(self):
        self.check_attempt(1024, 60, 330)

    def test_large_pack_scales_from_actual_bytes(self):
        self.check_attempt(100_000_001, 60, 406)

    def test_widest_push_scales_from_actual_bytes(self):
        self.check_attempt(100_000_000, 200, 780)

    def test_small_widest_push_stays_at_floor(self):
        self.check_attempt(1024, 200, 330)

    def test_over_cap_pack_never_exceeds_maximum(self):
        for commits, seconds in ((60, 593), (200, 1155)):
            with self.subTest(commits=commits):
                self.check_attempt(500_000_000, commits, seconds)

    def test_scaling_rounding_and_configured_maximum(self):
        for cap in ('1', '40000000', '80000000', '150000000', '200000000', '0', '', 'bad'):
            for commits in (1, 60, 61, 120, 200):
                for size in (0, 1024, 40_000_001, 100_000_000, 150_000_000, 500_000_000):
                    with self.subTest(cap=cap, commits=commits, size=size), \
                            patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES=cap):
                        maximum = writer.turn_kill(150, commits)
                        actual = writer.turn_kill(150, commits, size)
                        self.assertLessEqual(actual, maximum)
                        self.assertGreaterEqual(max(330, actual + 30), 330)
        self.assertEqual(writer.turn_kill(150, 60, 100_000_001), 376)

    def test_stage_delay_cannot_renew_deadline_or_overrun_it(self):
        with self.attempt(100_000_000, delay=100) as (plan, clock, now, saved, measure, staged, push):
            self.assertFalse(writer.publish_chain(self.repo, plan, self.root, None, 300, 150, clock))
            self.assertEqual(saved, [NOW + 405])
            self.assertEqual(writer.mirror_barrier(self.root), saved[0])
            self.assertEqual(push.call_args.args[0][3], '275')
            self.assertEqual(clock.read()[1], NOW + 385)

    def test_expired_during_stage_does_not_start_transport(self):
        with self.attempt(1024, delay=331) as (plan, clock, now, saved, measure, staged, push):
            self.assertFalse(writer.publish_chain(self.repo, plan, self.root, None, 300, 150, clock))
            push.assert_not_called()
            self.assertEqual(writer.mirror_barrier(self.root), NOW + 330)
            self.assertTrue((self.root / 'writer-block-main').exists())

    def test_lost_stage_reply_retains_fixed_deadline(self):
        with self.attempt(100_000_000, delay=100, stage_error=True) as data:
            plan, clock, now, saved, measure, staged, push = data
            with self.assertRaisesRegex(RuntimeError, 'lost stage reply'):
                writer.publish_chain(self.repo, plan, self.root, None, 300, 150, clock)
            push.assert_not_called()
            now[0] += 100
            self.assertEqual(writer.mirror_barrier(self.root), NOW + 405)

    def test_restart_recovery_and_shell_handoff_read_same_deadline(self):
        with self.attempt(100_000_000, 200) as (plan, clock, now, saved, measure, staged, push):
            writer.publish_chain(self.repo, plan, self.root, None, 300, 150, clock)
            expected = NOW + 780
        # New instances and a changed byte allowance cannot renew or recompute it.
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='40000000'), \
                patch.object(writer.time, 'time', return_value=expected - 1) as time, \
                patch.object(writer, 'publisher_control', return_value=None):
            restarted = self.publisher()
            restarted.main_lock = self.root / 'main.lock'
            restarted.barrier(True)
            with patch.object(restarted.mirror, 'refresh'), \
                    patch.object(restarted.mirror, 'sync', side_effect=writer.writer_mirror.Hold('offline')):
                with self.assertRaises(writer.writer_mirror.Hold):
                    restarted.recover(plan)
            self.assertEqual(writer.mirror_barrier(self.root), expected)
            self.assertTrue((self.root / 'writer-block-main').exists())
            time.return_value = expected
            self.publisher().barrier(True)
            self.assertFalse((self.root / 'writer-block-main').exists())
            self.assertEqual(writer.mirror_barrier(self.root), expected)
        # Use a new shell, its own clock, and the persisted file, as the ordinary merger does.
        command = 'source "$1"; unset EPOCHSECONDS; now=$2; date() { echo "$now"; }; merger_publisher_use || :'
        for at, blocked in ((expected - 1, True), (expected, False)):
            (self.root / 'writer-block-main').touch()
            subprocess.run(['bash', '-c', command, '_', str(ROOT / 'tools/merger_spacing.sh'), str(at)],
                           cwd=self.root, env=dict(os.environ, GITHUB_WORKSPACE=str(self.root)), check=True)
            self.assertEqual((self.root / 'writer-block-main').exists(), blocked)
            self.assertEqual(int((self.root / writer.HANDOFF_DEADLINE).read_text()), expected)

    def test_measures_compressed_pack_for_all_three_refs(self):
        self.repo.mkdir(parents=True)
        def git(*args, data=None):
            return subprocess.check_output(['git', '-C', str(self.repo), *args], input=data).decode().strip()
        git('init', '-q')
        git('config', 'user.name', 'Fixture')
        git('config', 'user.email', 'fixture@example.invalid')
        empty = git('mktree', data=b'')
        before = git('commit-tree', empty, '-m', 'before')
        plan = dict.fromkeys(('main_before', 'journal_before', 'owner_before'), before)
        for name in ('main', 'journal', 'owner'):
            blob = git('hash-object', '-w', '--stdin', data=(name.encode() + b'\n') * 200_000)
            tree = git('mktree', data=f'100644 blob {blob}\t{name}\n'.encode())
            plan[name + '_after'] = git('commit-tree', tree, '-p', before, '-m', name)
        revisions = '\n'.join([plan[name + '_after'] for name in ('main', 'journal', 'owner')] + ['^' + before])
        expected = subprocess.check_output(['git', '-C', str(self.repo), 'pack-objects', '--stdout', '--revs',
                                            '--thin', '--delta-base-offset'], input=(revisions + '\n').encode())
        self.assertEqual(writer.staged_pack_bytes(self.repo, plan), len(expected))
        self.assertLess(len(expected), 20_000)

    def test_switch_unset_and_zero_match_baseline_staging_and_push(self):
        result = subprocess.run(['git', '--no-lazy-fetch', 'show', '5cb9ea8:tools/writer_publish.py'],
                                cwd=ROOT, capture_output=True, text=True)
        if result.returncode:
            self.skipTest('5cb9ea8 baseline objects unavailable offline')
        source = result.stdout
        nodes = [node for node in ast.parse(source).body if isinstance(node, ast.FunctionDef)
                 and node.name in ('_publish_chain', 'turn_kill')]
        for mode in (None, '0'):
            with self.attempt(1000) as data, patch.dict(os.environ):
                plan, clock, now, saved, measure, staged, push = data
                os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                if mode is not None:
                    os.environ['OMA_PUBLISHER_MIRROR'] = mode
                scope = dict(vars(writer))
                exec(compile(ast.Module(body=nodes, type_ignores=[]), '<baseline>', 'exec'), scope)
                results = []
                for function in (scope['_publish_chain'], writer._publish_chain):
                    staged.reset_mock()
                    staged.side_effect = None
                    staged.return_value = 't'
                    transport, timer = Mock(), Mock()
                    result = function(self.repo, plan, self.root, transport, 300, 150, timer)
                    results.append((result, staged.call_args_list, transport.call_args_list, timer.mock_calls))
                self.assertEqual(*results)
                measure.assert_not_called()
                self.assertFalse((self.root / writer.HANDOFF_DEADLINE).exists())
                for size in (0, 100_000_000, 500_000_000):
                    self.assertEqual(writer.turn_kill(150, 200, size), scope['turn_kill'](150, 200))


if __name__ == '__main__':
    unittest.main()
