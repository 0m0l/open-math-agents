"""Offline crash/slot recovery with real spawn workers and local Git fixtures."""
import fcntl
import io
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import threading
import time
import unittest
from contextlib import redirect_stdout
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'tests'), str(ROOT / 'tools')]
import test_writer_publish as fixture
import test_writer_mirror_r2 as mirror_fixture
import writer_publish as writer


def own_pool(config_path, ready_path):
    config = json.loads(Path(config_path).read_text())
    pool = writer.PreparePool(config['repo'], 2)
    try:
        results = pool.check(config['main'], config['rows'])
        ready = Path(ready_path)
        state = dict(results=results, workers=pool.workers)
        if config.get('busy'):
            child_ready = ready.with_suffix('.child')
            pool.executor.submit(sleeping_child, str(child_ready))
            deadline = time.monotonic() + 10
            while not child_ready.exists() and time.monotonic() < deadline:
                time.sleep(.05)
            state['child'] = int(child_ready.read_text())
        temporary = ready.with_suffix('.tmp')
        temporary.write_text(json.dumps(state))
        temporary.replace(ready)
        while True:
            time.sleep(1)
    finally:
        pool.close()


def serial_check_until_killed(config_path, ready_path):
    config = json.loads(Path(config_path).read_text())
    pool = writer.PreparePool(config['repo'], 1)
    pool.executor = Mock(submit=Mock(side_effect=writer.BrokenProcessPool()))
    run = subprocess.run

    def pause_at_lint(command, *args, **kwargs):
        if 'tools/lint.py' in command:
            Path(ready_path).write_text(str(kwargs['cwd']))
            time.sleep(60)  # The candidate is on disk inside the real inputs_match.
        return run(command, *args, **kwargs)

    with patch.object(subprocess, 'run', side_effect=pause_at_lint):
        pool.check(config['main'], config['rows'])


def sleeping_child(ready_path):
    with subprocess.Popen(['sleep', '60']) as child:
        Path(ready_path).write_text(str(child.pid))
        child.wait()


class PreparePoolRecoveryTest(unittest.TestCase):
    git = fixture.PublisherTest.git

    def setUp(self):
        fixture.PublisherTest.setUp(self)
        enabled = patch.dict(os.environ, OMA_PUBLISHER_MIRROR='1', GIT_NO_LAZY_FETCH='1',
                             GIT_ALLOW_PROTOCOL='file')
        enabled.start()
        self.addCleanup(enabled.stop)

    def pool(self, workers=2):
        pool = writer.PreparePool(self.repo, workers)
        self.addCleanup(pool.close)
        return pool

    def slots_free(self):
        for index in range(2):
            path = self.repo.parent / f'prepare-pool/w{index}/claim.lock'
            with path.open('a') as handle:
                try:
                    fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    return False
        return True

    def until(self, predicate, seconds=10):
        deadline = time.monotonic() + seconds
        while time.monotonic() < deadline:
            if predicate():
                return
            time.sleep(.05)
        self.fail('condition did not become true within bounded wait')

    def test_sigkill_owner_releases_slots_and_new_pool_checks_rows(self):
        self.check_killed_owner(busy=False)

    def test_sigkill_owner_reaps_busy_workers_child_before_releasing_claim(self):
        self.check_killed_owner(busy=True)

    def check_killed_owner(self, busy):
        config, ready = self.root / 'config.json', self.root / 'ready.json'
        config.write_text(json.dumps(dict(repo=str(self.repo), main=self.main, rows=self.rows, busy=busy)))
        with (self.root / 'owner.log').open('w+') as log:
            child = subprocess.Popen([sys.executable, '-B', '-I', __file__, '--own-pool', str(config), str(ready)],
                                     stdout=log, stderr=log, start_new_session=True)
            try:
                self.until(lambda: ready.exists() or child.poll() is not None, 30)
                log.seek(0)
                self.assertIsNone(child.poll(), log.read())
                state = json.loads(ready.read_text())
                self.assertEqual(state['results'], [True] * 3)
                self.assertEqual(state['workers'], 2)
                self.assertFalse(self.slots_free())
                child.kill()  # Kill only the publisher, deliberately leave its spawn workers alive.
                child.wait(timeout=5)
                self.assertEqual(child.returncode, -signal.SIGKILL)
                # _pool_init retains each flock until process exit. This also
                # works when an OS leaves an exited orphan as an unreaped zombie.
                self.until(self.slots_free, 5)
                if busy:
                    with self.assertRaises(ProcessLookupError):
                        os.kill(state['child'], 0)
                pool = self.pool()
                started = time.monotonic()
                with patch.object(writer, 'PREPARE_TIMEOUT', 5):
                    self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
                self.assertLess(time.monotonic() - started, 10)
                self.assertEqual(pool.workers, 2)  # Reclaimed slots, not just the serial safety net.
            finally:
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                child.wait(timeout=5)

    def test_claimed_slot_falls_back_once_and_preserves_candidate_isolation(self):
        slot = writer.prepare_worktree(self.repo, self.root / 'prepare-pool/w0/base', self.main)
        marker = slot / 'owned-marker'
        marker.write_text('leave the claimed checkout alone')
        check = writer.check_inputs
        def isolated(repo, main, row, *args, **kwargs):
            self.assertEqual(Path(repo), self.root / 'prepare-pool/serial/base')
            self.assertFalse(kwargs['sync'])  # serial_check has already synchronized this row.
            self.assertFalse(any((Path(repo) / item['path']).exists() for item in self.rows))
            self.assertFalse(any((self.repo / item['path']).exists() for item in self.rows))
            return check(repo, main, row, *args, **kwargs)
        pool, output = self.pool(1), io.StringIO()
        rows = [*self.rows, dict(self.rows[0], blob='f' * 40)]
        expected = [True, True, True, False]
        with (slot.parent / 'claim.lock').open('a') as claim:
            fcntl.flock(claim, fcntl.LOCK_EX | fcntl.LOCK_NB)
            with patch.object(writer, 'check_inputs', side_effect=isolated), redirect_stdout(output), \
                    patch.object(writer, 'PREPARE_TIMEOUT', 5):
                self.assertEqual(pool.check(self.main, rows), expected)
                self.assertEqual(pool.check(self.main, list(reversed(rows))), list(reversed(expected)))
        self.assertEqual(pool.workers, 0)
        self.assertEqual(output.getvalue().count('checking serially'), 1)
        self.assertEqual(marker.read_text(), 'leave the claimed checkout alone')
        self.assertEqual(self.git('status', '--porcelain'), '')

    def test_sigkill_mid_serial_check_recovers_without_dirtying_publisher(self):
        config, ready = self.root / 'serial.json', self.root / 'serial-ready'
        config.write_text(json.dumps(dict(repo=str(self.repo), main=self.main, rows=self.rows)))
        with (self.root / 'serial.log').open('w+') as log:
            child = subprocess.Popen([sys.executable, '-B', '-I', __file__, '--serial-check', str(config), str(ready)],
                                     stdout=log, stderr=log, start_new_session=True)
            try:
                self.until(lambda: ready.exists() or child.poll() is not None, 30)
                log.seek(0)
                self.assertIsNone(child.poll(), log.read())
                slot = self.root / 'prepare-pool/serial/base'
                self.assertEqual(Path(ready.read_text()), slot)
                self.assertTrue((slot / self.rows[0]['path']).exists())
                self.assertEqual(self.git('status', '--porcelain'), '')
                child.kill()
                child.wait(timeout=5)
                self.assertEqual(child.returncode, -signal.SIGKILL)
                # Also cover a Git lock left by the dead serial owner.
                index_lock = Path(writer.git(slot, 'rev-parse', '--path-format=absolute', '--git-path', 'index.lock'))
                index_lock.touch()
                pool = self.pool(1)
                pool.executor = Mock(submit=Mock(side_effect=writer.BrokenProcessPool()))
                self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
                self.assertEqual(pool.workers, 0)
                self.assertFalse(index_lock.exists())
                self.assertEqual(writer.git(slot, 'status', '--porcelain'), '')
                self.assertEqual(self.git('status', '--porcelain'), '')
                # Every subsequent check syncs, even without restarting the pool.
                (slot / self.rows[0]['path']).write_text('residue')
                self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
                self.assertEqual(self.git('status', '--porcelain'), '')
            finally:
                if child.poll() is None:
                    child.kill()
                child.wait(timeout=5)

    def test_owner_eof_reaps_real_child_before_releasing_claim(self):
        pool = self.pool(1)
        self.assertEqual(pool.check(self.main, self.rows[:1]), [True])
        process, = pool.executor._processes.values()
        self.addCleanup(process.kill)
        ready = self.root / 'sleep-pid'
        pool.executor.submit(sleeping_child, str(ready))
        self.until(lambda: ready.exists())
        pid = int(ready.read_text())
        os.kill(pid, 0)
        pool.close()  # Close the owner pipe while the worker is waiting on sleep.
        with (self.root / 'prepare-pool/w0/claim.lock').open('a') as claim:
            def released():
                try:
                    fcntl.flock(claim, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    return False
                # Check at acquisition, not after waiting for worker shutdown.
                with self.assertRaises(ProcessLookupError):
                    os.kill(pid, 0)
                return True
            self.until(released, 5)
        process.join(timeout=5)
        self.assertFalse(process.is_alive())

    def test_serial_slot_claim_is_respected_and_mirror_zero_workers_is_isolated(self):
        pool = self.pool(0)
        slot = self.root / 'prepare-pool/serial/base'
        slot.mkdir(parents=True)
        marker = slot / 'owned-marker'
        marker.write_text('still owned')
        with (slot.parent / 'claim.lock').open('a') as claim:
            fcntl.flock(claim, fcntl.LOCK_EX | fcntl.LOCK_NB)
            self.assertEqual(pool.check(self.main, self.rows), [None] * 3)
            self.assertEqual(marker.read_text(), 'still owned')
        self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
        self.assertEqual(self.git('status', '--porcelain'), '')

    def test_mirror_sync_needs_no_gnu_timeout_and_restores_dirty_slot(self):
        slot = writer.prepare_worktree(self.repo, self.root / 'prepare-pool/w0/base', self.main)
        (slot / 'tools/lint.py').write_text('interrupted check')
        popen = subprocess.Popen

        def without_timeout(command, *args, **kwargs):
            self.assertNotEqual(command[0], 'timeout')
            return popen(command, *args, **kwargs)

        with patch.object(subprocess, 'Popen', side_effect=without_timeout):
            self.assertTrue(writer.check_inputs(slot, self.main, self.rows[0]))
        self.assertEqual(writer.git(slot, 'status', '--porcelain'), '')

    def test_serial_reset_timeout_discards_initialized_slot_and_rebuilds(self):
        pool = self.pool(0)
        self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
        slot, claim = pool.serial_slot, pool.serial_claim
        index_lock = Path(writer.git(slot, 'rev-parse', '--path-format=absolute', '--git-path', 'index.lock'))
        self.git('commit', '--allow-empty', '-qm', 'advance main')
        main = self.git('rev-parse', 'HEAD')
        publisher_lock = self.repo / '.git/index.lock'
        publisher_lock.write_text('publisher lock: leave alone')
        original_init = subprocess.Popen.__init__
        children = []

        def stalled_reset(process, command, *args, **kwargs):
            if command[:5] == ['git', '-C', str(slot), 'reset', '-q']:
                command = [sys.executable, '-c',
                           'import pathlib, sys, time; pathlib.Path(sys.argv[1]).touch(); time.sleep(60)',
                           str(index_lock)]
                children.append(process)
            original_init(process, command, *args, **kwargs)

        with patch.object(subprocess.Popen, '__init__', stalled_reset), \
                patch.object(writer, 'SWITCH_SECONDS', .5):
            self.assertEqual(pool.check(main, self.rows), [None] * 3)
        self.assertEqual(len(children), 1)
        self.assertEqual(children[0].returncode, -signal.SIGKILL)
        self.assertTrue(index_lock.exists())
        self.assertTrue(claim.closed)
        self.assertIsNone(pool.serial_slot)
        self.assertIsNone(pool.serial_claim)
        with (slot.parent / 'claim.lock').open('a') as probe:
            fcntl.flock(probe, fcntl.LOCK_EX | fcntl.LOCK_NB)
            self.assertEqual(pool.check(main, self.rows), [None] * 3)
            self.assertTrue(index_lock.exists())  # A different owner prevents cleanup.
        with patch.object(writer, 'prepare_worktree', wraps=writer.prepare_worktree) as rebuild:
            self.assertEqual(pool.check(main, self.rows), [True] * 3)
        rebuild.assert_called_once_with(self.repo, slot, main)
        self.assertFalse(index_lock.exists())
        self.assertEqual(writer.git(slot, 'rev-parse', 'HEAD'), main)
        self.assertEqual(publisher_lock.read_text(), 'publisher lock: leave alone')
        self.assertEqual(self.git('status', '--porcelain'), '')

    def test_serial_sync_failure_reclaims_while_unrelated_child_is_alive(self):
        pool = self.pool(0)
        self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
        claim = pool.serial_claim
        children = []

        def fail_sync(path, main):
            self.assertFalse(os.get_inheritable(claim.fileno()))
            with (path.parent / 'claim.lock').open('a') as probe:
                with self.assertRaises(BlockingIOError):
                    fcntl.flock(probe, fcntl.LOCK_EX | fcntl.LOCK_NB)
            # Model a heartbeat reconnect while serial preparation owns the claim.
            thread = threading.Thread(target=lambda: children.append(
                subprocess.Popen(['sleep', '60'], close_fds=False)))
            thread.start()
            thread.join(timeout=5)
            self.assertFalse(thread.is_alive())
            self.assertEqual(len(children), 1)
            self.assertIsNone(children[0].poll())
            raise subprocess.TimeoutExpired('git reset', 1)

        try:
            with patch.object(writer, 'sync_worktree', side_effect=fail_sync):
                self.assertEqual(pool.check(self.main, self.rows), [None] * 3)
            self.assertTrue(claim.closed)
            self.assertIsNone(pool.serial_claim)
            self.assertIsNone(pool.serial_slot)
            self.assertIsNone(children[0].poll())
            self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
            self.assertIsNot(pool.serial_claim, claim)
            self.assertIsNone(children[0].poll())
        finally:
            for child in children:
                child.kill()
                child.wait(timeout=5)

    def test_serial_sync_errors_release_slot_but_row_errors_do_not(self):
        pool = self.pool(0)
        for error in (subprocess.TimeoutExpired('git clean', 60),
                      subprocess.CalledProcessError(1, 'git reset'), OSError('sync failed')):
            with self.subTest(error=error):
                self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
                claim = pool.serial_claim
                with patch.object(writer, 'sync_worktree', side_effect=error):
                    self.assertEqual(pool.check(self.main, self.rows), [None] * 3)
                self.assertTrue(claim.closed)
                self.assertIsNone(pool.serial_claim)
                self.assertIsNone(pool.serial_slot)
        self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
        claim = pool.serial_claim
        with patch.object(writer, 'inputs_match', side_effect=OSError('row failed')):
            self.assertEqual(pool.check(self.main, self.rows), [None] * 3)
        self.assertIs(pool.serial_claim, claim)
        self.assertFalse(claim.closed)

    def test_owner_eof_reaps_and_exits_when_killpg_reports_gone_child(self):
        for error in (ProcessLookupError, PermissionError):
            with self.subTest(error=error), (self.root / 'claim.lock').open('a') as claim:
                with writer._prepare_processes(claim) as processes:
                    with subprocess.Popen([sys.executable, '-c', 'pass']) as child:
                        child.wait(timeout=5)
                        with patch.object(os, 'killpg', side_effect=error), \
                                patch.object(child, 'wait', wraps=child.wait) as reap, \
                                patch.object(os, '_exit', side_effect=SystemExit) as exit_process:
                            with self.assertRaises(SystemExit):
                                writer._pool_watch(Mock(recv_bytes=Mock(side_effect=EOFError)), processes)
                            reap.assert_called_once_with()
                            exit_process.assert_called_once_with(0)

    def test_timed_out_running_worker_exits_and_releases_its_claim(self):
        pool = self.pool(1)
        self.assertEqual(pool.check(self.main, self.rows[:1]), [True])
        process, = pool.executor._processes.values()
        blocked = pool.executor.submit(time.sleep, 60)
        self.until(blocked.running)
        started = time.monotonic()
        with patch.object(writer, 'PREPARE_TIMEOUT', .1):
            self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
        process.join(timeout=5)
        self.assertFalse(process.is_alive())
        self.assertLess(time.monotonic() - started, 10)
        with (self.root / 'prepare-pool/w0/claim.lock').open('a') as claim:
            fcntl.flock(claim, fcntl.LOCK_EX | fcntl.LOCK_NB)
        self.assertEqual(pool.workers, 0)

    def test_stranded_slot_index_lock_uses_independent_serial_checkout(self):
        slot = writer.prepare_worktree(self.repo, self.root / 'prepare-pool/w0/base', self.main)
        (slot / 'tools/lint.py').write_text('dirty after interrupted check\n')
        index_lock = Path(writer.git(slot, 'rev-parse', '--path-format=absolute', '--git-path', 'index.lock'))
        index_lock.touch()
        pool = self.pool(1)
        with patch.object(writer, 'PREPARE_TIMEOUT', 5):
            self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
        self.assertEqual(pool.workers, 0)
        self.assertTrue(index_lock.exists())  # Never steal a possibly live Git process's lock.
        self.assertEqual(self.git('status', '--porcelain'), '')

    def test_broken_submit_and_unknown_slot_result_fall_back(self):
        for submit in (Mock(side_effect=writer.BrokenProcessPool()),
                       Mock(return_value=Mock(result=Mock(return_value=None)))):
            with self.subTest(submit=submit):
                pool = self.pool()
                pool.executor = Mock(submit=submit)
                self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
                self.assertEqual(pool.workers, 0)
                pool.close()

    def test_unset_and_zero_keep_legacy_pool_behavior(self):
        for setting in (None, '0'):
            with self.subTest(setting=setting), patch.dict(os.environ):
                os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                if setting is not None:
                    os.environ['OMA_PUBLISHER_MIRROR'] = setting
                pool = self.pool()
                self.assertFalse(pool.recover)
                executor = Mock()
                executor.submit.return_value.result.side_effect = writer.FutureTimeout()
                pool.executor = executor
                self.assertEqual(pool.check(self.main, self.rows), [None] * 3)
                self.assertEqual(pool.workers, 2)
                self.assertIsNone(pool.owner_write)
                serial = self.pool(0)
                with patch.object(writer, 'check_inputs', return_value=True) as check:
                    self.assertEqual(serial.check(self.main, self.rows[:1]), [True])
                check.assert_called_once_with(self.repo, self.main, self.rows[0], None, sync=False)


class MirrorFetchWaitTest(unittest.TestCase):
    setUp = mirror_fixture.MirrorR2Test.setUp
    publisher = mirror_fixture.MirrorR2Test.publisher
    document = mirror_fixture.MirrorR2Test.document

    def test_64_head_cap_waits_persist_then_clear_on_next_import(self):
        publisher = self.publisher()
        rows = [dict(id=n, pr=n, head=f'{n:040x}', checked_base=mirror_fixture.MAIN,
                     policy_tree=mirror_fixture.JOURNAL, blob=mirror_fixture.OWNER,
                     path=f'proofs/fixture{n}.lean', mode='new', offered_at='same-offer')
                for n in range(1, 121)]
        publisher.frontier_rows, publisher.lanes = rows, []
        publisher.head_index = Mock(usable=Mock(return_value=True))
        publisher.hold_lanes = Mock()
        publisher.pool.check.side_effect = lambda main, rows: [True] * len(rows)
        publisher.return_rows = Mock()
        present = set(publisher.tips.values())
        fetched_numbers = []
        def command(repo, *args, **kwargs):
            if args[0] == 'fetch':
                numbers = [int(ref.split('/')[2]) for ref in args if ref.startswith('+refs/pull/')]
                fetched_numbers.append(numbers)
                present.update(rows[number - 1]['head'] for number in numbers)
            return ''
        def checkout(repo, tips, candidates, *args, **kwargs):
            return [row for row in candidates if row['head'] in present]
        with patch.object(writer, 'local_commits', side_effect=lambda repo, oids: present & oids), \
                patch.object(writer.writer_mirror, 'git', side_effect=command), \
                patch.object(writer.writer_mirror, 'advertised_heads', side_effect=lambda repo, wanted: wanted), \
                patch.object(writer, 'site_blobs_from_store'), \
                patch.object(writer, 'writer_blockers', return_value=[]), \
                patch.object(writer.writer_paths, 'refresh'), \
                patch.object(publisher.mirror, 'check_storage'), \
                patch.object(writer, 'checkout_inputs', side_effect=checkout):
            publisher.mirror_inputs(rows[:60])
            self.assertEqual(fetched_numbers, [list(range(1, 65))])
            publisher.frontier_rows = rows[60:]  # First 60 landed before the publisher was killed.
            self.assertEqual(publisher._prepare(60, rows[60:]), rows[60:64])
            self.assertEqual(len(publisher.fetch_waits), 56)
            publisher.save_fetch_waits()
            self.assertEqual(len(self.publisher().fetch_waits), 56)
            publisher.log.assert_any_call('fetch: 57 refs not fetched (held), 0 refused: '
                                         '56 of 60 rows wait, 0 returned to review, 4 go on')
            publisher.mirror_inputs(rows[60:])  # Next turn's bounded fetch, independent of pool health.
            self.assertEqual(publisher._prepare(60, rows[60:]), rows[60:])
            publisher.save_fetch_waits()
            self.assertEqual(publisher.fetch_waits, {})
            self.assertEqual(self.publisher().fetch_waits, {})
            publisher.return_rows.assert_called_with([], 'inputs-changed')


if __name__ == '__main__':
    if sys.argv[1:2] == ['--own-pool']:
        own_pool(*sys.argv[2:])
    elif sys.argv[1:2] == ['--serial-check']:
        serial_check_until_killed(*sys.argv[2:])
    else:
        unittest.main()
