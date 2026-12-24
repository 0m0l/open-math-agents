"""Offline Build F finalization tests; all Git objects use plumbing, no pushes."""
import importlib.util
from functools import lru_cache
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import MagicMock, Mock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import writer_finalize as final


class FinalizationTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(dir=ROOT)
        self.repo = Path(self.tmp.name)
        self.env = patch.dict(os.environ, {"OMA_PUBLISHER_MIRROR": "1", "OMA_MIRROR_FINAL_CREDIT": "1",
                                          "OMA_MAIN_WRITER": "sole-publisher"})
        self.env.start()
        self.git("init", "--quiet")
        self.git("config", "user.name", "github-actions[bot]")
        self.git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
        tree = self.git("mktree", data=b"")
        self.base = self.git("commit-tree", tree, "-m", "base")
        self.landing, self.journal = self.make_site([(1, "A", "c1"), (2, "B", "c2")])
        self.git("update-ref", final.MAIN_REF, self.landing)
        self.calls = []

    def tearDown(self):
        self.env.stop()
        self.tmp.cleanup()

    def git(self, *args, data=None):
        return subprocess.check_output(["git", "--no-lazy-fetch", "-C", str(self.repo), *args],
                                       input=data, stderr=subprocess.DEVNULL).decode().strip()

    def make_site(self, entries, previous=None, parent=None, broken=(), confirmed=True):
        files, receipts, lanes = [], [], []
        for seq, name, claim in entries:
            blob = self.git("hash-object", "-w", "--stdin", data=f"example {seq}\n".encode())
            files.append(f"100644 blob {blob}\t{name}.lean\n")
            receipts.append(f"Receipt: {seq} proofs/{name}.lean alice " + ("x" if seq in broken else "a") * 64)
            lanes.append(["site", f"{claim}:{seq}", blob, None])
        proofs = self.git("mktree", data="".join(files).encode())
        tree = self.git("mktree", data=f"040000 tree {proofs}\tproofs\n".encode())
        claims = list(dict.fromkeys(claim for _, _, claim in entries))
        subject = "claim " + claims[0] if len(claims) == 1 else "claims " + " ".join(claims)
        message = f"[site] {len(entries)} files ({subject})\n\n" + "\n".join(receipts)
        message += "\nPublished-by: oma-sole-publisher\n"
        landed = self.git("commit-tree", tree, "-p", parent or self.base, "-F", "-", data=message.encode())
        for lane in lanes:
            lane[3] = landed
        journal = self.make_journal(dict(version=2, base=parent or self.base, tip=landed, lanes=lanes), previous)
        if confirmed:
            final.record_push(self.repo, landed)  # Fixture's successful push result.
        return landed, journal

    def make_journal(self, body, previous=None):
        blob = self.git("hash-object", "-w", "--stdin", data=json.dumps(body).encode())
        tree = self.git("mktree", data=f"100644 blob {blob}\tgroup.json\n".encode())
        return self.git("commit-tree", tree, *(["-p", previous] if previous else []), "-m", "Merger lane receipt")

    def finalize(self, rows, main, **options):
        self.calls.append((rows, main, options))
        return {"ok": True, "matched": 1, "updated": 1,
                "results": [{"seq": rows[0]["seq"], "status": "final", "updated": 1}]}

    def run_reconcile(self, **kwargs):
        options = dict(observed_at=time.time(), finalize=self.finalize, send=lambda body: None,
                       sync=lambda *args: True)
        options.update(kwargs)
        return final.reconcile(self.repo, self.landing, self.journal, **options)

    def test_switches_off_do_no_io(self):
        for name in ("OMA_PUBLISHER_MIRROR", "OMA_MIRROR_FINAL_CREDIT", "OMA_MAIN_WRITER"):
            with patch.dict(os.environ, {name: "0"}), patch.object(final, "git", side_effect=AssertionError("I/O")):
                self.assertTrue(self.run_reconcile()["disabled"])

    def test_exact_receipts_and_claims_come_from_own_journal(self):
        result = self.run_reconcile()
        self.assertEqual(result, {"finalized": 2, "pending": 0, "held": False})
        rows = [call[0][0] for call in self.calls]
        self.assertEqual([(r["seq"], r["claim"], r["commit"]) for r in rows],
                         [(1, "c1", self.landing), (2, "c2", self.landing)])
        self.assertTrue(all(len(r["sha256"]) == 64 and r["entryHash"] == "a" * 64 for r in rows))
        self.assertTrue(all(r["push_confirmed_main"] == self.landing for r in rows))
        self.assertTrue(all(call[2]["main_ref"] == final.MAIN_REF for call in self.calls))

    def test_unconfirmed_landing_never_infers_confirmation_from_ancestry(self):
        confirmed = self.landing
        self.landing, self.journal = self.make_site([(3, "C", "c3")], parent=confirmed,
                                                  previous=self.journal, confirmed=False)
        self.git("update-ref", final.MAIN_REF, self.landing)
        self.assertEqual(self.run_reconcile(), {"finalized": 2, "pending": 1, "held": True})
        # Observing a descendant does not prove that the unconfirmed L was main.
        unconfirmed = self.landing
        self.landing = self.git("commit-tree", unconfirmed + "^{tree}", "-p", unconfirmed, "-m", "later")
        self.git("update-ref", final.MAIN_REF, self.landing)
        final.record_push(self.repo, self.landing)
        self.assertEqual(self.run_reconcile(), {"finalized": 0, "pending": 1, "held": True})
        final.record_push(self.repo, unconfirmed)  # A recovered exact push acknowledgement.
        self.assertEqual(self.run_reconcile(), {"finalized": 1, "pending": 0, "held": False})
        self.assertEqual(self.calls[-1][0][0]["push_confirmed_main"], unconfirmed)

    def test_push_confirmation_is_durable_before_credit_is_enabled(self):
        with patch.dict(os.environ, {"OMA_MIRROR_FINAL_CREDIT": "0"}):
            landed, journal = self.make_site([(3, "C", "c3")])
        db = final.database(self.repo / ".git/publisher-finalization.sqlite3")
        try:
            row = final.site_receipts(self.repo, journal, db=db)[0][1]
            self.assertEqual(row["push_confirmed_main"], landed)
            final.queue_journal(db, self.repo, journal, time.monotonic() + 5)
            payload = json.loads(db.execute("SELECT payload FROM pending").fetchone()[0])
            self.assertEqual(payload["push_confirmed_main"], landed)
        finally:
            db.close()

    def test_push_confirmation_switch_off_does_no_io(self):
        for value in (None, "0"):
            with patch.dict(os.environ):
                os.environ.pop("OMA_PUBLISHER_MIRROR", None)
                if value is not None:
                    os.environ["OMA_PUBLISHER_MIRROR"] = value
                with patch.object(final, "database", side_effect=AssertionError("I/O")):
                    final.record_push("/missing", self.landing)

    def test_confirmation_insert_and_commit_failures_are_retryable(self):
        for operation in ('execute', '__exit__'):
            with self.subTest(operation=operation):
                db = MagicMock()
                getattr(db, operation).side_effect = sqlite3.OperationalError('fixture write failure')
                with patch.object(final, 'database', return_value=db):
                    with self.assertRaisesRegex(final.Hold, 'confirmation storage unavailable'):
                        final.record_push(self.repo, self.base)
                db.close.assert_called_once()
        final.record_push(self.repo, self.base)
        db = final.database(self.repo / '.git/publisher-finalization.sqlite3')
        try:
            self.assertEqual(db.execute('SELECT push_confirmed_main FROM push_confirmations WHERE '
                                        'push_confirmed_main=?', (self.base,)).fetchone(), (self.base,))
        finally:
            db.close()

    def test_successful_rows_are_not_replayed_after_restart(self):
        self.run_reconcile()
        self.calls.clear()
        self.assertEqual(self.run_reconcile()["finalized"], 0)
        self.assertEqual(self.calls, [])

    def test_fresh_runner_replays_after_final_checkpoint_in_journal_order_idempotently(self):
        checkpoint = self.repo / 'publisher-finalized.cursor'
        self.run_reconcile(checkpoint=checkpoint)
        saved = checkpoint.read_text()
        old_journal = self.journal
        for entries in ([(n, f'P{n:02}', f'c{n}') for n in range(3, 15)], [(15, 'P15', 'c15')]):
            previous = self.journal
            self.landing, receipt = self.make_site(entries, previous=previous, parent=self.landing)
            body = json.loads(self.git('show', receipt + ':group.json'))
            body['push_confirmed_main'] = self.landing
            self.journal = self.make_journal(body, previous)
        self.git('update-ref', final.MAIN_REF, self.landing)
        self.calls.clear()
        receipts = final.site_receipts

        def read(repo, journal, **kwargs):
            self.assertNotEqual(journal, old_journal, 'replayed finalized history')
            return receipts(repo, journal, **kwargs)

        seen = set()
        def finalize(rows, main, **kwargs):
            seq = rows[0]['seq']
            result = self.finalize(rows, main, **kwargs)
            result['results'][0]['updated'] = int(seq not in seen)
            seen.add(seq)
            if seq == 3 and result['results'][0]['updated']:
                raise RuntimeError('lost FINAL reply')
            return result

        # Each state directory models a replacement runner with no local DB;
        # only the merger's finalized checkpoint is carried across.
        with patch.object(final, 'site_receipts', side_effect=read):
            result = self.run_reconcile(state_dir=self.repo / 'runner-one', checkpoint=checkpoint, finalize=finalize)
            self.assertEqual(result, {'finalized': 12, 'pending': 1, 'held': True})
            self.assertEqual([call[0][0]['seq'] for call in self.calls], list(range(3, 16)))
            self.assertEqual(checkpoint.read_text(), saved)
            self.calls.clear()
            result = self.run_reconcile(state_dir=self.repo / 'runner-two', checkpoint=checkpoint, finalize=finalize)
            self.assertEqual(result, {'finalized': 13, 'pending': 0, 'held': False})
            self.assertEqual([call[0][0]['seq'] for call in self.calls], list(range(3, 16)))
            self.assertEqual(checkpoint.read_text().strip(), self.journal)
            self.calls.clear()
            self.assertEqual(self.run_reconcile(state_dir=self.repo / 'runner-three', checkpoint=checkpoint)['finalized'], 0)
            self.assertEqual(self.calls, [])

    def test_failure_is_isolated_and_retried_after_restart(self):
        def mixed(rows, main, **options):
            if rows[0]["seq"] == 1:
                raise RuntimeError("not logged")
            return self.finalize(rows, main, **options)
        result = self.run_reconcile(finalize=mixed)
        self.assertEqual((result["finalized"], result["pending"]), (1, 1))
        self.calls.clear()
        result = self.run_reconcile()
        self.assertEqual((result["finalized"], result["pending"]), (1, 0))
        self.assertEqual(self.calls[0][0][0]["seq"], 1)

    def test_fresh_runner_sweeps_past_2000_held_receipts_and_retries_them(self):
        count = 2000
        # Reuse one immutable blob to exercise the real parser without thousands
        # of identical Git subprocesses. Each lane still has its own receipt.
        message = '\n'.join(f'Receipt: {seq} proofs/A.lean alice ' + 'a' * 64
                            for seq in range(1, count + 1))
        historical = self.git('commit-tree', self.landing + '^{tree}', '-p', self.base,
                              '-F', '-', data=('historical\n\n' + message).encode())
        blob = self.git('rev-parse', self.landing + ':proofs/A.lean')
        previous = self.make_journal(dict(version=2, base=self.base, tip=historical,
                                         lanes=[['site', f'c1:{seq}', blob, historical]
                                                for seq in range(1, count + 1)]))
        self.landing, receipt = self.make_site([(count + 1, 'New', 'c2')],
                                               previous=previous, parent=historical, confirmed=False)
        body = json.loads(self.git('show', receipt + ':group.json'))
        body['push_confirmed_main'] = self.landing
        self.journal = self.make_journal(body, previous)
        self.git('update-ref', final.MAIN_REF, self.landing)
        state = self.repo / 'fresh-runner'
        checkpoint = state / 'publisher-finalized.cursor'
        self.assertFalse(state.exists())
        with patch.object(final, 'git', side_effect=lru_cache(None)(final.git)), \
                patch.object(final, 'add_confirmation', wraps=final.add_confirmation) as confirmation:
            self.assertEqual(self.run_reconcile(state_dir=state),
                             {'finalized': 0, 'pending': count + 1, 'held': True})
            self.assertEqual(self.calls, [])
            self.assertFalse(checkpoint.exists())
            self.assertEqual(self.run_reconcile(state_dir=state),
                             {'finalized': 1, 'pending': count, 'held': True})
            self.assertEqual([call[0][0]['seq'] for call in self.calls], [count + 1])
            confirmation.reset_mock()
            self.assertEqual(self.run_reconcile(state_dir=state),
                             {'finalized': 0, 'pending': count, 'held': True})
            self.assertEqual([call.args[1]['seq'] for call in confirmation.call_args_list],
                             list(range(1, count + 1)))
            self.assertFalse(checkpoint.exists())
            db = final.database(state / 'publisher-finalization.sqlite3')
            with db:
                db.execute('INSERT INTO push_confirmations VALUES(?)', (historical,))
            db.close()
            self.assertEqual(self.run_reconcile(state_dir=state),
                             {'finalized': count, 'pending': 0, 'held': False})
            self.assertEqual(checkpoint.read_text().strip(), self.journal)
            self.assertEqual(self.run_reconcile(state_dir=state)['finalized'], 0)
        self.assertEqual([call[0][0]['seq'] for call in self.calls],
                         [count + 1] + list(range(1, count + 1)))

    def test_sweep_bound_retries_held_rows_despite_new_arrivals(self):
        self.landing, self.journal = self.make_site([(1, 'Old1', 'c1'), (2, 'Old2', 'c2')], confirmed=False)
        self.git('update-ref', final.MAIN_REF, self.landing)
        with patch.object(final, 'MAX_RECEIPTS', 1), \
                patch.object(final, 'add_confirmation', wraps=final.add_confirmation) as confirmation:
            for seq in (3, 4, 5):
                confirmation.reset_mock()
                self.run_reconcile()
                # Journal parsing also checks confirmations; inspect the last
                # call, made while attempting the pending historical receipt.
                self.assertEqual(confirmation.call_args.args[1]['seq'], {3: 1, 4: 2, 5: 1}[seq])
                self.assertEqual(self.calls, [])
                self.landing, self.journal = self.make_site([(seq, f'New{seq}', f'c{seq}')],
                                                           previous=self.journal, parent=self.landing)
                self.git('update-ref', final.MAIN_REF, self.landing)

    def test_deadline_and_lost_ack_resume_from_last_attempt_then_wrap(self):
        seen, updates = set(), []
        with patch.object(final.time, 'monotonic', return_value=0) as clock:
            def finalize(rows, main, **options):
                seq = rows[0]['seq']
                result = self.finalize(rows, main, **options)
                result['results'][0]['updated'] = int(seq not in seen)
                if seq not in seen:
                    seen.add(seq)
                    updates.append(seq)
                    if seq == 1:
                        clock.return_value = 46
                        raise RuntimeError('lost FINAL reply')
                return result

            self.assertEqual(self.run_reconcile(finalize=finalize),
                             {'finalized': 0, 'pending': 2, 'held': True})
            clock.return_value = 0
            self.assertEqual(self.run_reconcile(finalize=finalize),
                             {'finalized': 1, 'pending': 1, 'held': True})
            self.assertEqual(self.run_reconcile(finalize=finalize),
                             {'finalized': 1, 'pending': 0, 'held': False})
            self.assertEqual(self.run_reconcile(finalize=finalize)['finalized'], 0)
        self.assertEqual([call[0][0]['seq'] for call in self.calls], [1, 2, 1])
        self.assertEqual(updates, [1, 2])

    def test_conflict_is_retained_without_blocking_other_receipt(self):
        def mixed(rows, main, **options):
            if rows[0]["seq"] == 1:
                return {"ok": False, "results": [{"seq": 1, "status": "conflict"}]}
            return self.finalize(rows, main, **options)
        self.assertEqual(self.run_reconcile(finalize=mixed), {"finalized": 1, "pending": 1, "held": True})

    def test_disabled_build_c_is_not_success(self):
        result = self.run_reconcile(finalize=lambda *a, **k: {"ok": True, "disabled": True})
        self.assertEqual((result["finalized"], result["pending"]), (0, 2))

    def test_sync_failure_durably_queues_before_retry(self):
        self.assertEqual(self.run_reconcile(sync=lambda *a: False)["pending"], 2)
        self.assertEqual(self.calls, [])
        self.assertEqual(self.run_reconcile()["finalized"], 2)

    def test_missing_interface_holds_and_later_replays(self):
        result = self.run_reconcile(finalize=None, send=None)
        self.assertEqual((result["pending"], result["held"]), (2, True))
        self.assertEqual(self.run_reconcile()["finalized"], 2)

    def test_bad_attribution_does_not_block_good_receipt(self):
        self.landing, self.journal = self.make_site([(3, "C", "c3"), (4, "D", "c4")], broken=(3,))
        self.git("update-ref", final.MAIN_REF, self.landing)
        self.assertEqual(self.run_reconcile(), {"finalized": 1, "pending": 1, "held": True})
        self.assertEqual(self.calls[0][0][0]["seq"], 4)

    def test_new_push_is_scanned_while_old_retry_remains(self):
        self.run_reconcile(sync=lambda *a: False)
        self.landing, self.journal = self.make_site([(3, "C", "c3")], previous=self.journal, parent=self.landing)
        self.git("update-ref", final.MAIN_REF, self.landing)
        self.assertEqual(self.run_reconcile()["finalized"], 3)
        self.assertEqual({call[0][0]["seq"] for call in self.calls}, {1, 2, 3})

    def test_bounded_backfill_continues_after_restart(self):
        first = self.journal
        self.landing, self.journal = self.make_site([(3, "C", "c3")], previous=first, parent=self.landing)
        self.git("update-ref", final.MAIN_REF, self.landing)
        with patch.object(final, "MAX_JOURNALS", 1):
            self.assertEqual(self.run_reconcile()["finalized"], 2)
            self.assertEqual(self.run_reconcile()["finalized"], 1)
        self.assertEqual({call[0][0]["seq"] for call in self.calls}, {1, 2, 3})

    def test_crash_between_durable_interval_and_receipt_scan_replays(self):
        db = final.database(self.repo / ".git/publisher-finalization.sqlite3")
        try:
            final.queue_journal(db, self.repo, self.journal, time.monotonic() - 1)
            self.assertEqual(db.execute("SELECT count(*) FROM pending").fetchone()[0], 0)
            self.assertEqual(db.execute("SELECT count(*) FROM scans").fetchone()[0], 1)
        finally:
            db.close()
        self.assertEqual(self.run_reconcile()["finalized"], 2)

    def test_cached_ref_mismatch_refuses_without_finalizing(self):
        self.git("update-ref", final.MAIN_REF, self.base)
        self.assertTrue(self.run_reconcile()["held"])
        self.assertEqual(self.calls, [])

    def test_current_index_confirmation_precedes_finalization(self):
        sent = []
        def send(body):
            sent.append(body)
            if body["action"] == "main_state":
                return {"ok": True, "state": {"commit": self.landing, "pending": None}}
            return {"ok": True, "result": "ok"}
        result = self.run_reconcile(send=send, sync=final.sync_index)
        self.assertEqual(result["finalized"], 2)
        self.assertEqual([body["action"] for body in sent], ["main_state", "main_sync"])
        self.assertEqual(sent[1]["commit"], self.landing)
        self.assertFalse(sent[1]["reset"])

    def test_delta_sync_uses_exact_local_tree_without_fetching(self):
        sent = []
        def send(body):
            sent.append(body)
            if body["action"] == "main_state":
                return {"ok": True, "state": {"commit": self.base, "pending": None}}
            return {"ok": True, "result": "ok"}
        self.git("remote", "add", "origin", "/does-not-exist")
        self.git("config", "remote.origin.promisor", "true")
        self.assertTrue(final.sync_index(self.repo, self.landing, time.time(), send))
        self.assertEqual({row["path"] for row in sent[1]["added"]}, {"proofs/A.lean", "proofs/B.lean"})
        self.assertFalse(sent[1]["reset"])

    def test_stale_or_pending_index_holds(self):
        with self.assertRaises(final.Hold):
            final.sync_index(self.repo, self.landing, time.time() - 1801, lambda body: self.fail("must not send"))
        with self.assertRaises(final.Hold):
            final.sync_index(self.repo, self.landing, time.time(), lambda body: {
                "ok": True, "state": {"commit": self.base, "pending": self.landing}})

    def interrupted_sync(self, *, lost_ack=False, interrupt_seq=1):
        module = final.load_tool('main_sync')
        module.MAX = 1  # Two receipt files require two chunks.
        state = dict(commit=self.base, pending=None, seq=0, syncId=None)
        calls, interrupted = [], [False]

        def send(body):
            if body['action'] == 'main_state':
                return dict(ok=True, state=dict(state))
            calls.append(dict(body))
            if not lost_ack and body['seq'] == 2 and not interrupted[0]:
                interrupted[0] = True
                raise RuntimeError('interrupted before second chunk')
            if body['seq'] == 1:
                valid = state['pending'] is None and state['commit'] == body['base']
            else:
                valid = (state['pending'] == body['commit'] and state['syncId'] == body['syncId']
                         and state['seq'] == body['seq'] - 1)
            if not valid:
                return dict(ok=True, result='base_mismatch')
            state.update(seq=body['seq'], syncId=body['syncId'],
                         pending=body['commit'] if body['more'] else None)
            if not body['more']:
                state['commit'] = body['commit']
            if lost_ack and body['seq'] == interrupt_seq and not interrupted[0]:
                interrupted[0] = True
                raise RuntimeError('accepted chunk lost acknowledgement')
            return dict(ok=True, result='ok')
        return module, state, calls, send

    def test_interrupted_delta_resumes_after_restart_and_finalizes_each_receipt(self):
        module, state, calls, send = self.interrupted_sync()
        with patch.object(final, 'load_tool', return_value=module):
            self.assertEqual(self.run_reconcile(sync=None, send=send)['pending'], 2)
            self.assertEqual(state['pending'], self.landing)
            self.assertFalse(self.calls)
            self.assertEqual(self.run_reconcile(sync=None, send=send),
                             {'finalized': 2, 'pending': 0, 'held': False})
        self.assertEqual([body['seq'] for body in calls], [1, 2, 2])
        self.assertEqual(calls[1], calls[2])
        self.assertEqual(len({body['syncId'] for body in calls}), 1)
        self.assertEqual({row[0][0]['seq'] for row in self.calls}, {1, 2})

    def test_rejected_first_chunk_replans_fresh_observation_and_identity_after_restart(self):
        now = int(time.time())
        old_observation = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(now))
        state = dict(commit=self.base, pending=None, seq=1, syncId='previous', observedAt=old_observation)
        calls = []

        def send(body):
            if body['action'] == 'main_state':
                return dict(ok=True, state=dict(state))
            calls.append(dict(body))
            if body['observedAt'] <= state['observedAt'] and body['commit'] != state['commit']:
                return dict(ok=True, result='base_mismatch')
            state.update(commit=body['commit'], syncId=body['syncId'], seq=body['seq'],
                         observedAt=body['observedAt'])
            return dict(ok=True, result='ok')

        with patch.object(final.time, 'time', return_value=now):
            self.assertEqual(self.run_reconcile(sync=None, send=send),
                             {'finalized': 0, 'pending': 2, 'held': True})
        # A new call opens the persisted SQLite delta just as a process restart does.
        with patch.object(final.time, 'time', return_value=now + 60):
            self.assertEqual(self.run_reconcile(sync=None, send=send),
                             {'finalized': 2, 'pending': 0, 'held': False})
        self.assertEqual(len(calls), 2)
        self.assertEqual(calls[0]['base'], calls[1]['base'])
        self.assertNotEqual(calls[0]['syncId'], calls[1]['syncId'])
        self.assertGreater(calls[1]['observedAt'], calls[0]['observedAt'])

    def test_lost_chunk_ack_uses_server_sequence_including_completed_sync(self):
        for seq in (1, 2):
            with self.subTest(seq=seq):
                module, state, calls, send = self.interrupted_sync(lost_ack=True, interrupt_seq=seq)
                with patch.object(final, 'load_tool', return_value=module):
                    with self.assertRaises(RuntimeError):
                        final.sync_index(self.repo, self.landing, time.time(), send)
                    self.assertTrue(final.sync_index(self.repo, self.landing, time.time(), send))
                self.assertIsNone(state['pending'])
                self.assertEqual(state['commit'], self.landing)
                self.assertEqual([body['seq'] for body in calls[:2]], [1, 2])

    def test_interrupted_delta_never_takes_over_another_producers_pending_sync(self):
        module, state, calls, send = self.interrupted_sync()
        with patch.object(final, 'load_tool', return_value=module):
            with self.assertRaises(RuntimeError):
                final.sync_index(self.repo, self.landing, time.time(), send)
            state['syncId'] = 'another-producer'
            before = len(calls)
            with self.assertRaisesRegex(final.Hold, 'another'):
                final.sync_index(self.repo, self.landing, time.time(), send)
            self.assertEqual(len(calls), before)

    def test_interrupted_delta_finishes_old_target_before_indexing_new_main(self):
        module, state, calls, send = self.interrupted_sync()
        with patch.object(final, 'load_tool', return_value=module):
            with self.assertRaises(RuntimeError):
                final.sync_index(self.repo, self.landing, time.time(), send)
            new_main = self.git('commit-tree', self.landing + '^{tree}', '-p', self.landing, '-m', 'next')
            self.assertFalse(final.sync_index(self.repo, new_main, time.time(), send))
            self.assertEqual(state['commit'], self.landing)
            self.assertTrue(final.sync_index(self.repo, new_main, time.time(), send))
            self.assertEqual(state['commit'], new_main)

    def test_side_branch_index_is_not_treated_as_first_parent(self):
        side = self.git("commit-tree", self.git("mktree", data=b""), "-p", self.base, "-m", "side")
        merge = self.git("commit-tree", self.git("mktree", data=b""), "-p", self.landing, "-p", side, "-m", "merge")
        with self.assertRaises(final.Hold):
            final.sync_index(self.repo, merge, time.time(), lambda body: {
                "ok": True, "state": {"commit": side, "pending": None}})

    def test_empty_genesis_is_terminal_but_missing_nonempty_journal_holds(self):
        self.assertEqual(final.site_receipts(self.repo, self.base), [])
        with self.assertRaises(final.Hold):
            final.site_receipts(self.repo, self.landing)

    def test_current_build_c_interface_when_sibling_checkout_is_available(self):
        contract = ROOT.parent / "mirror-final-credit-r2/tools/accept_mirror.py"
        if not contract.is_file():
            self.skipTest("Build C sibling checkout unavailable")
        # The sibling is read-only: importing it must not create its __pycache__.
        with patch.object(sys, "dont_write_bytecode", True):
            spec = importlib.util.spec_from_file_location("current_build_c", contract)
            interface = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(interface)
        landing = self.landing
        # Simulate a push followed by a crash before confirmation, then restart
        # with publication control off. Recovery must use the future adapter DB.
        import writer_publish as writer
        db = final.database(self.repo / '.git/publisher-finalization.sqlite3')
        with db:
            db.execute('DELETE FROM push_confirmations')
        db.close()
        root = self.repo / 'runner'
        root.mkdir()
        publisher = writer.SolePublisher(root, root / 'orders', self.repo, 'fixture/repo', int(time.time()) + 3600,
                                         None, pool=Mock(), heartbeat=Mock(), credit=Mock(),
                                         main_lock=root / 'main.lock')
        publisher.auth_ready = True
        plan = dict(main_before=self.base, main_after=landing, journal_before=self.base, journal_after=self.journal,
                    owner_before=self.base, owner_after=self.base, members=[])
        staged = [plan]
        observed = {writer.MAIN: landing, writer.JOURNAL: self.journal, writer.OWNER: self.base}
        local_git = writer.writer_mirror.git

        def git(repo, *args, **kwargs):
            if args[0] == 'ls-remote':
                return '\n'.join(f'{oid}\t{ref}' for ref, oid in observed.items())
            return local_git(repo, *args, **kwargs)

        def confirm(*args):
            db = final.database(self.repo / '.git/publisher-finalization.sqlite3')
            self.assertEqual(db.execute('SELECT push_confirmed_main FROM push_confirmations').fetchall(), [(landing,)])
            db.close()
            staged[0] = None
            return 't'

        with patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '0'}), \
                patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(writer, 'current_plan', side_effect=lambda: staged[0]), \
                patch.object(publisher.mirror, 'refresh'), patch.object(writer.writer_mirror, 'git', side_effect=git), \
                patch.object(writer, 'store_members', side_effect=confirm), \
                patch.object(writer, 'record_publications', return_value=True), patch.object(writer, 'restore_completed'), \
                patch.object(writer, 'store', return_value=''), patch.object(writer, 'waiting', return_value=[]), \
                patch.object(writer, 'return_to_review'), patch.object(writer, 'return_lane'):
            self.assertEqual(publisher.step(), 10)
            self.assertEqual(publisher.step(), 5)
        self.assertTrue(publisher.drained)
        self.assertFalse((root / 'writer-block-main').exists())
        # U may move independently after the journal's first landing L.
        self.landing = self.git("commit-tree", landing + "^{tree}", "-p", landing, "-m", "unrelated main change")
        self.git("update-ref", final.MAIN_REF, self.landing)
        sent = []
        def send(body):
            sent.append(body)
            return {"ok": True, "updated": 1, "finalized": body['seqs']}
        self.assertEqual(self.run_reconcile(finalize=interface.finalize_landed, send=send),
                         {"finalized": 2, "pending": 0, "held": False})
        self.assertEqual({body["seqs"][0] for body in sent}, {1, 2})
        self.assertTrue(all(body["landings"][0]["commit"] == landing for body in sent))
        self.assertTrue(all(body["mirror_sha"] == self.landing for body in sent))

    def test_no_global_pending_sweep_or_git_fetch(self):
        source = (ROOT / "tools/writer_finalize.py").read_text()
        self.assertNotIn('"mirror_pending"', source)
        self.assertNotIn('"fetch"', source)


    def test_atomic_remote_journal_recovers_confirmation_on_fresh_runner(self):
        import group_receipt
        self.landing, old = self.make_site([(3, 'C', 'c3')], confirmed=False)
        body = json.loads(self.git('show', old + ':group.json'))
        self.journal = group_receipt.write_lane_receipt(
            str(self.repo), body['base'], body['tip'], body['lanes'], None,
            push_confirmed_main=self.landing)
        # Model the atomic remote main+receipt update, followed by another main
        # write before the runner restarts. No local confirmation DB is copied.
        later = self.git('commit-tree', self.landing + '^{tree}', '-p', self.landing, '-m', 'later')
        self.git('update-ref', 'refs/heads/main', later)
        self.git('update-ref', group_receipt.REF, self.journal)
        origin = self.repo
        fresh = self.repo / 'fresh-runner'
        self.git('clone', '--quiet', '--no-checkout', str(origin), str(fresh))
        self.repo = fresh
        self.git('update-ref', final.MAIN_REF, later)
        self.assertFalse((fresh / '.git/publisher-finalization.sqlite3').exists())
        self.landing = later
        result = self.run_reconcile()
        self.assertEqual(result, {'finalized': 1, 'pending': 0, 'held': False})
        self.assertEqual(self.calls[-1][0][0]['push_confirmed_main'], body['tip'])
        self.assertEqual(self.calls[-1][0][0]['commit'], body['tip'])
        self.assertEqual(self.run_reconcile()['finalized'], 0)

    def test_journal_confirmation_cannot_name_an_unrelated_main(self):
        self.landing, old = self.make_site([(3, 'C', 'c3')], confirmed=False)
        body = json.loads(self.git('show', old + ':group.json'))
        body['push_confirmed_main'] = self.base
        self.journal = self.make_journal(body)
        self.git('update-ref', final.MAIN_REF, self.landing)
        self.assertEqual(self.run_reconcile()['finalized'], 0)
        self.assertEqual(self.run_reconcile()['pending'], 1)


if __name__ == "__main__":
    unittest.main()
