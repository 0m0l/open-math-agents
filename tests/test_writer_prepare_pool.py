"""Offline crash/slot recovery with real spawn workers and local Git fixtures."""
import fcntl
import io
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import threading
import time
import unittest
from contextlib import contextmanager, redirect_stdout
from types import SimpleNamespace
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


def serial_reset_until_killed(config_path, ready_path):
    config = json.loads(Path(config_path).read_text())
    pool = writer.PreparePool(config['repo'], 0)
    assert pool.check(config['main'], config['rows']) == [True] * len(config['rows'])
    slot = pool.serial_slot
    (slot / 'tools/lint.py').write_text('interrupted check')
    original_init = subprocess.Popen.__init__

    def stalled_reset(process, command, *args, **kwargs):
        if command[:5] == ['git', '-C', str(slot), 'reset', '-q']:
            command = [sys.executable, '-c',
                       'import os, pathlib, sys, time; '
                       'ready = pathlib.Path(sys.argv[1]); temporary = ready.with_suffix(".tmp"); '
                       'temporary.write_text(str(os.getpid())); temporary.replace(ready); '
                       '\nwhile not ready.with_suffix(".release").exists(): time.sleep(.05)\n'
                       'os.execvp(sys.argv[2], sys.argv[2:])', ready_path, *command]
        original_init(process, command, *args, **kwargs)

    with patch.object(subprocess.Popen, '__init__', stalled_reset):
        pool.check(config['main'], config['rows'])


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
                if child.poll() is None:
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

    def test_locked_interrupted_add_is_repaired_and_serial_checks_prepare_again(self):
        for checkout in ('present', 'missing', 'incomplete'):
            with self.subTest(checkout=checkout):
                slot = writer.prepare_worktree(self.repo, self.root / 'prepare-pool/serial/base', self.main)
                # git worktree add writes this lock while it initializes the
                # checkout. SIGKILL can strand it with or without checkout files.
                self.git('worktree', 'lock', '--reason', 'initializing', str(slot))
                index_lock = Path(writer.git(slot, 'rev-parse', '--path-format=absolute', '--git-path', 'index.lock'))
                index_lock.touch()
                if checkout == 'missing':
                    shutil.rmtree(slot)
                elif checkout == 'incomplete':
                    (slot / '.git').unlink()
                pool, output = self.pool(0), io.StringIO()
                with redirect_stdout(output), patch.object(writer, 'git', wraps=writer.git) as command:
                    self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
                    self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
                operations = [call.args[1:3] for call in command.call_args_list]
                self.assertEqual(operations.count(('worktree', 'unlock')), 1)
                self.assertEqual(operations.count(('worktree', 'remove')), 1)
                self.assertEqual(operations.count(('worktree', 'add')), 1)
                self.assertEqual(output.getvalue().count('repairing locked prepare worktree'), 1)
                self.assertNotIn('locked', self.git('worktree', 'list', '--porcelain'))
                self.assertFalse(index_lock.exists())
                self.assertEqual(self.git('status', '--porcelain'), '')
                pool.close()

    def test_locked_worktree_repair_failure_is_bounded_and_releases_claim(self):
        slot = writer.prepare_worktree(self.repo, self.root / 'prepare-pool/serial/base', self.main)
        self.git('worktree', 'lock', '--reason', 'initializing', str(slot))
        pool = self.pool(0)
        with patch.object(writer, 'prepare_worktree', side_effect=subprocess.CalledProcessError(1, 'git add')) as add:
            self.assertEqual(pool.check(self.main, self.rows), [None] * 3)
        add.assert_called_once_with(self.repo, slot, self.main)
        self.assertIsNone(pool.serial_claim)
        self.assertIsNone(pool.serial_slot)
        self.assertEqual(pool.check(self.main, self.rows), [True] * 3)

    def test_sigkill_during_serial_reset_keeps_claim_until_git_exits(self):
        config, ready = self.root / 'reset.json', self.root / 'reset-ready'
        config.write_text(json.dumps(dict(repo=str(self.repo), main=self.main, rows=self.rows)))
        with (self.root / 'reset.log').open('w+') as log:
            child = subprocess.Popen([sys.executable, '-B', '-I', __file__, '--serial-reset', str(config), str(ready)],
                                     stdout=log, stderr=log, start_new_session=True)
            try:
                self.until(lambda: ready.exists() or child.poll() is not None, 30)
                log.seek(0)
                self.assertIsNone(child.poll(), log.read())
                reset_pid = int(ready.read_text())
                child.kill()
                child.wait(timeout=5)
                os.kill(reset_pid, 0)  # Git has its own session and survived its owner.
                slot = self.root / 'prepare-pool/serial/base'
                with (slot.parent / 'claim.lock').open('a') as probe:
                    with self.assertRaises(BlockingIOError):
                        fcntl.flock(probe, fcntl.LOCK_EX | fcntl.LOCK_NB)
                pool = self.pool(0)
                with patch.object(writer, 'rebuild_prepare_worktree', wraps=writer.rebuild_prepare_worktree) as rebuild:
                    self.assertEqual(pool.check(self.main, self.rows), [None] * 3)
                rebuild.assert_not_called()
                ready.with_suffix('.release').touch()

                def released():
                    with (slot.parent / 'claim.lock').open('a') as probe:
                        try:
                            fcntl.flock(probe, fcntl.LOCK_EX | fcntl.LOCK_NB)
                        except BlockingIOError:
                            return False
                        return True

                self.until(released, 5)
                self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
                self.assertIsNone(getattr(writer._PREPARE_GIT, 'claim', None))
                self.assertEqual(self.git('status', '--porcelain'), '')
            finally:
                if child.poll() is None:
                    child.kill()
                child.wait(timeout=5)
                ready.with_suffix('.release').touch()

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

    def test_owner_eof_never_signals_reaped_child(self):
        with (self.root / 'claim.lock').open('a') as claim:
            with writer._prepare_processes(claim) as processes:
                with subprocess.Popen([sys.executable, '-c', 'pass']) as child:
                    child.wait(timeout=5)
                    with patch.object(os, 'killpg') as kill_group, \
                            patch.object(child, 'wait', wraps=child.wait) as reap, \
                            patch.object(os, '_exit', side_effect=SystemExit):
                        with self.assertRaises(SystemExit):
                            writer._pool_watch(Mock(recv_bytes=Mock(side_effect=EOFError)), processes)
                        kill_group.assert_not_called()
                        reap.assert_called_once_with()

    def test_owner_eof_reaps_and_exits_when_killpg_reports_gone_child(self):
        killpg = os.killpg
        for error in (ProcessLookupError, PermissionError):
            with self.subTest(error=error), (self.root / 'claim.lock').open('a') as claim:
                with writer._prepare_processes(claim) as processes:
                    with subprocess.Popen(['sleep', '60']) as child:
                        def gone(pid, sig):
                            killpg(pid, sig)
                            raise error
                        with patch.object(os, 'killpg', side_effect=gone) as kill_group, \
                                patch.object(child, 'wait', wraps=child.wait) as reap, \
                                patch.object(os, '_exit', side_effect=SystemExit) as exit_process:
                            with self.assertRaises(SystemExit):
                                writer._pool_watch(Mock(recv_bytes=Mock(side_effect=EOFError)), processes)
                            kill_group.assert_called_once_with(child.pid, signal.SIGKILL)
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
        self.assertEqual(pool.workers, 1)
        self.assertTrue(index_lock.exists())  # Never steal a possibly live Git process's lock.
        self.assertEqual(self.git('status', '--porcelain'), '')

    def test_broken_submit_falls_back(self):
        pool = self.pool()
        pool.executor = Mock(submit=Mock(side_effect=writer.BrokenProcessPool()))
        self.assertEqual(pool.check(self.main, self.rows), [True] * 3)
        self.assertEqual(pool.workers, 0)

    def test_one_unknown_only_rechecks_its_row_and_keeps_pool_for_next_turn(self):
        for index in range(len(self.rows)):
            with self.subTest(index=index):
                pool = self.pool()
                results = [True, False, True]
                results[index] = None
                futures = [Mock(result=Mock(return_value=value)) for value in results]
                executor = pool.executor = Mock(submit=Mock(side_effect=futures * 2))
                expected = list(results)
                expected[index] = True
                with patch.object(writer, 'check_inputs', wraps=writer.check_inputs) as check:
                    for turn in range(2):
                        self.assertEqual(pool.check(self.main, self.rows), expected)
                        self.assertEqual(check.call_count, turn + 1)
                        check.assert_called_with(pool.serial_slot, self.main, self.rows[index], None, sync=False)
                        self.assertIs(pool.executor, executor)
                        self.assertEqual(pool.workers, 2)
                        executor.shutdown.assert_not_called()
                self.assertEqual([call.args[1:3] for call in executor.submit.call_args_list],
                                 [(self.main, row) for row in self.rows] * 2)
                pool.close()

    def test_serial_unknown_does_not_erase_or_duplicate_known_pool_results(self):
        pool = self.pool()
        pool.executor = Mock(submit=Mock(side_effect=[Mock(result=Mock(return_value=value))
                                                     for value in (True, None, False)]))
        with patch.object(pool, 'serial_check', return_value=[None]) as serial:
            self.assertEqual(pool.check(self.main, self.rows), [True, None, False])
        serial.assert_called_once_with(self.main, self.rows[1:2], None)
        self.assertEqual(pool.workers, 2)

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
    publisher = mirror_fixture.MirrorR2Test.publisher
    document = mirror_fixture.MirrorR2Test.document

    def setUp(self):
        mirror_fixture.MirrorR2Test.setUp(self)
        os.environ.pop('OMA_PUBLISHER_FETCH_HEADS', None)  # Restored by the fixture's environment patch.

    @contextmanager
    def fetching(self, setting=None):
        with patch.dict(os.environ):
            if setting is not None:
                os.environ['OMA_PUBLISHER_FETCH_HEADS'] = setting
            publisher = self.publisher()
            # Filing order deliberately differs from PR number order, and the
            # frontier is wider than even a width-200 selection.
            rows = [dict(id=n, pr=n, head=f'{n:040x}', checked_base=mirror_fixture.MAIN,
                         policy_tree=mirror_fixture.JOURNAL, blob=mirror_fixture.OWNER,
                         path=f'proofs/fixture{n}.lean', mode='new', offered_at='same-offer')
                    for n in range(240, 0, -1)]
            publisher.frontier_rows = rows
            publisher.head_index = Mock(usable=Mock(return_value=True))
            publisher.hold_lanes = Mock()
            publisher.return_rows = Mock()
            publisher.pool.check.side_effect = lambda main, rows: [True] * len(rows)
            state = SimpleNamespace(publisher=publisher, rows=rows, fetches=[], error=None,
                                    present=set(publisher.tips.values()), live={r['pr']: r['head'] for r in rows})

            def command(repo, *args, **kwargs):
                if args[0] == 'fetch':
                    numbers = [int(ref.split('/')[2]) for ref in args if ref.startswith('+refs/pull/')]
                    state.fetches.append(numbers)
                    self.assertEqual(kwargs['timeout'], 120)
                    if state.error is not None:
                        raise state.error
                    state.present.update(state.live[number] for number in numbers)
                    return ''
                if args[0] == 'for-each-ref':
                    return ''
                if args == ('rev-parse', 'HEAD'):
                    return mirror_fixture.MAIN
                raise AssertionError(f'unexpected Git operation: {args}')

            with patch.object(writer, 'local_commits', side_effect=lambda repo, oids: state.present & oids), \
                    patch.object(writer.writer_mirror, 'git', side_effect=command), \
                    patch.object(writer.writer_mirror, 'advertised_heads',
                                 side_effect=lambda repo, wanted: state.live) as advertised, \
                    patch.object(writer.writer_mirror, 'hydrate_packs') as hydrated, \
                    patch.object(writer, 'lane_problem', return_value=None), \
                    patch.object(writer, 'site_blobs_from_store'), \
                    patch.object(writer, 'frontier', side_effect=lambda **kwargs: rows), \
                    patch.object(writer, 'writer_blockers', return_value=[]), \
                    patch.object(writer.writer_paths, 'refresh'), \
                    patch.object(publisher, 'expire_lane_waits'), \
                    patch.object(publisher.mirror, 'check_fresh'), \
                    patch.object(publisher.mirror, 'check_storage'):
                state.advertised, state.hydrated = advertised, hydrated
                yield state

    def test_default_fetches_64_in_legacy_numeric_order(self):
        for numeric in (False, True):
            with self.subTest(numeric=numeric), self.fetching() as state:
                selected = sorted(state.rows, key=lambda row: row['pr'])[:64] if numeric else state.rows[:200]
                state.publisher.mirror_inputs(selected)
                self.assertEqual(state.fetches, [list(range(1, 65))])
                state.advertised.assert_called_once()

    def test_explicit_64_prioritizes_selection_then_numeric_frontier(self):
        for numeric in (False, True):
            with self.subTest(numeric=numeric), self.fetching('64') as state:
                selected = sorted(state.rows, key=lambda row: row['pr'])[:64] if numeric else state.rows[:2]
                state.publisher.mirror_inputs(selected)
                expected = list(range(1, 65)) if numeric else [240, 239, *range(1, 63)]
                self.assertEqual(state.fetches, [expected])

    def test_width_200_turn_fetches_and_prepares_200_selected_rows_once(self):
        with self.fetching('200') as state:
            publisher, rows = state.publisher, state.rows
            publisher.owner = publisher.tips[writer.OWNER]
            publisher.finalize_confirmed = Mock()
            publisher.drain_unknown_filing = Mock()
            # Stop at the audit boundary, after the real turn/select/prepare
            # path. This test does not stage or publish any commits.
            publisher.land_audit_rows = Mock(return_value=[])
            with patch.object(publisher.mirror, 'begin_attempt'), \
                    patch.object(publisher.mirror, 'refresh'), \
                    patch.object(publisher.mirror, 'tips', return_value=publisher.tips), \
                    patch.object(publisher.mirror, 'sync', return_value=publisher.tips), \
                    patch.object(writer.writer_mirror.HeadIndex, 'load', return_value=publisher.head_index):
                publisher.turn(200, 180, 300)
            self.assertEqual(state.fetches, [[r['pr'] for r in rows[:200]]])
            publisher.land_audit_rows.assert_called_once_with(mirror_fixture.MAIN, rows[:200])
            publisher.pool.check.assert_called_once_with(mirror_fixture.MAIN, rows[:200])
            self.assertFalse(publisher.mirror_turn)
            for _ in range(3):
                self.assertEqual(publisher.prepare(200), rows[:200])
            self.assertEqual(len(state.fetches), 1)
            state.advertised.assert_called_once()
            self.assertEqual(publisher.fetch_waits, {})

    def test_invalid_fetch_heads_falls_back_to_legacy_64_and_order(self):
        for value in ('', 'invalid', '64.0', '1e2'):
            with self.subTest(value=value), self.fetching(value) as state:
                state.publisher.mirror_inputs(state.rows[:200])
                self.assertEqual(state.fetches, [list(range(1, 65))])

    def test_fetch_heads_clamps_integer_values_to_1_through_200(self):
        for value, limit in (('-5', 1), ('0', 1), ('1', 1), ('201', 200), ('999999999999', 200)):
            with self.subTest(value=value), self.fetching(value) as state:
                state.publisher.mirror_inputs(state.rows[:200])
                self.assertEqual(state.fetches, [[r['pr'] for r in state.rows[:limit]]])

    def test_local_unindexed_and_moved_heads_do_not_consume_cap_or_duplicate_refs(self):
        with self.fetching('64') as state:
            state.present.add(state.rows[0]['head'])
            state.live[239] = 'f' * 40  # Advertised head moved after the index snapshot.
            state.publisher.head_index.usable.side_effect = lambda member, main: member.pr != 238
            selected = state.rows[:5] + [state.rows[3]]
            state.publisher.mirror_inputs(selected)
            self.assertEqual(state.fetches, [[237, 236, *range(1, 63)]])

    def test_lane_pack_hydration_keeps_64_cap_and_order(self):
        for value in (None, '1', '200', 'invalid'):
            with self.subTest(value=value), self.fetching(value) as state:
                lanes = [dict(id=n, lane='site', landing=dict(object_pack=f'{n:064x}')) for n in range(80)]
                state.publisher.lanes = lanes + [lanes[0]]
                state.publisher.mirror_inputs(state.rows[:200])
                self.assertEqual([call.args[1][0] for call in state.hydrated.call_args_list], lanes[:64])
                state.publisher.hold_lanes.assert_called_once_with(lanes + [lanes[0]])

    def test_opt_in_fetch_429_keeps_backoff_and_wait_accounting(self):
        with self.fetching('200') as state, patch.object(writer.random, 'uniform', return_value=0):
            state.error = subprocess.CalledProcessError(128, ['git', 'fetch'], stderr='HTTP 429')
            publisher = state.publisher
            publisher.mirror_turn = True
            self.assertEqual(publisher.prepare(200), [])
            self.assertEqual(len(state.fetches), 1)
            self.assertEqual(len(state.fetches[0]), 200)
            self.assertEqual(publisher.fetch_not_before, mirror_fixture.NOW + 300)
            self.assertEqual(publisher.fetch_backoff_kind, 'rate')
            self.assertEqual(len(publisher.fetch_waits), 200)
            self.assertTrue(all(wait['misses'] == 0 for wait in publisher.fetch_waits.values()))
            publisher.mirror_inputs(state.rows[:200])
            state.advertised.assert_called_once()  # Active cooldown suppresses even the advertisement read.
            self.assertEqual(len(state.fetches), 1)
            restarted = self.publisher()
            self.assertEqual(restarted.fetch_not_before, publisher.fetch_not_before)
            self.assertEqual(restarted.fetch_waits, publisher.fetch_waits)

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
    elif sys.argv[1:2] == ['--serial-reset']:
        serial_reset_until_killed(*sys.argv[2:])
    else:
        unittest.main()
