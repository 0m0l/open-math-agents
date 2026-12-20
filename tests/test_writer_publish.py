"""Exercise the dedicated publisher against a disposable remote."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

TOOLS = Path(__file__).resolve().parents[1] / 'tools'
sys.path.insert(0, str(TOOLS))
import writer_publish as writer
from merger_turn import WriterTurn



class BlobStore:
    """A local HTTPS object store for the R2 reader (writer_publish.site_blob_read): GET /<name> answers routes[name],
    bytes (200) or a function of the request handler. Every request is recorded with its Authorization header. Its
    certificate is trusted through SSL_CERT_FILE, and 127.0.0.1 bypasses any proxy (env())."""

    def __init__(self, directory, routes):
        import http.server
        import ssl
        import threading
        self.routes, self.asked = routes, []
        self.cert, key = Path(directory) / 'cert.pem', Path(directory) / 'key.pem'
        if not self.cert.exists():
            subprocess.run(['openssl', 'req', '-x509', '-newkey', 'rsa:2048', '-nodes', '-keyout', key, '-out', self.cert,
                            '-days', '1', '-subj', '/CN=127.0.0.1', '-addext', 'subjectAltName=IP:127.0.0.1'],
                           check=True, capture_output=True)
        store = self

        class Handler(http.server.BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_GET(self):
                name = self.path.rsplit('/', 1)[1]
                store.asked.append((name, self.headers.get('Authorization')))
                route = store.routes.get(name)
                try:
                    if route is None:
                        self.send_error(404)
                    elif callable(route):
                        route(self)
                    else:
                        self.send_response(200)
                        self.send_header('Content-Length', str(len(route)))
                        self.end_headers()
                        self.wfile.write(route)
                except OSError:
                    pass   # the reader gave up (deadline): nothing more to send

        self.server = http.server.ThreadingHTTPServer(('127.0.0.1', 0), Handler)
        self.server.daemon_threads = True
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.load_cert_chain(self.cert, key)
        self.server.socket = context.wrap_socket(self.server.socket, server_side=True)
        self.port = self.server.server_address[1]
        threading.Thread(target=self.server.serve_forever, daemon=True).start()

    def url(self, name='{blob}'):
        return f'https://127.0.0.1:{self.port}/{name}'

    def env(self):
        return {'SSL_CERT_FILE': str(self.cert), 'no_proxy': '127.0.0.1', 'NO_PROXY': '127.0.0.1'}

    def close(self):
        self.server.shutdown()
        self.server.server_close()


class PublisherTest(unittest.TestCase):
    github = 'fixture/repository'

    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        # The sole publisher's main lock (git_merge.sh's lock 8 on a runner): a private one per test.
        lock = patch.object(writer, 'MAIN_LOCK', self.root / 'main.lock', create=True)
        lock.start()
        self.addCleanup(lock.stop)
        self.repo = self.root / 'base'
        self.remote = self.root / 'remote.git'
        writer.git(self.root, 'init', '-q', '-b', 'main', self.repo)
        writer.git(self.root, 'init', '-q', '--bare', '-b', 'main', self.remote)
        self.git('config', 'user.name', 'Writer test')
        self.git('config', 'user.email', 'writer@example.test')
        self.git('remote', 'add', 'origin', self.remote.as_uri())
        (self.repo / 'tools').mkdir()
        for name in ('lint.py', 'prooflen.py', 'group_commits.py'):
            shutil.copy(TOOLS / name, self.repo / 'tools' / name)
        (self.repo / 'tools/merge_by_git').touch()
        (self.repo / 'data').mkdir()
        (self.repo / 'data/catalog.json').write_text(json.dumps({'problems': [
            dict(id=f'known{pr}', kind='known', module='Example', decl='Example.target') for pr in (1, 2, 3)]}))
        self.git('add', '.')
        self.git('commit', '-qm', 'main')
        self.main = self.git('rev-parse', 'HEAD')
        tree = self.git('mktree', data='')
        owner = self.git('commit-tree', tree, '-m', 'owner')
        self.git('push', '-q', 'origin', f'{self.main}:{writer.MAIN}', f'{owner}:{writer.OWNER}')
        self.tips = writer.remote_tips(self.repo)
        self.rows = []
        for pr in (1, 2, 3):
            self.git('switch', '-q', '--detach', self.main)
            path = f'proofs/known{pr}.lean'
            file = self.repo / path
            file.parent.mkdir(exist_ok=True)
            file.write_text('import Example\n\ntheorem OMA.solution : type_of% @Example.target := by\n  exact?\n')
            self.git('add', path)
            self.git('commit', '-qm', f'proof {pr}')
            head = self.git('rev-parse', 'HEAD')
            self.rows.append(dict(id=pr, pr=pr, head=head, path=path, mode='new', checked_base=self.main,
                                  policy_tree=self.git('rev-parse', f'{self.main}:tools'),
                                  blob=self.git('rev-parse', f'{head}:{path}')))
        self.git('switch', '-q', 'main')

    def setup_handoff(self):
        shared = self.root / 'base/.github'
        shared.mkdir()
        (self.root / 'done').mkdir()
        (self.root / 'review-rows').mkdir()
        order = self.root / 'order'
        order.mkdir()
        deadline = int(time.time()) + 300
        (shared / 'merger-dedicated-writer').write_text(f'use 8 {deadline} 32\n')
        (shared / 'merger-review-order').write_text(f'use {deadline}\n')
        private = self.root / 'publisher/base'
        shutil.copytree(self.repo, private)
        for row in self.rows:
            row['queue_row'] = f"{100+row['pr']}\t{row['head']}\t1\turl\ttime\tsuccess\tcheck-proof #{row['pr']}"
            self.git('push', '-q', 'origin', f"{row['head']}:refs/pull/{row['pr']}/head")
        return private, order, deadline

    def git(self, *args, **kwargs):
        return writer.git(self.repo, *args, **kwargs)

    def read(self, members, missing=None):
        state = {f'p{member.pr}': dict(number=member.pr, state='OPEN', isDraft=False,
                                      baseRefName='main', headRefOid=member.head) for member in members}
        reply = dict(data=dict(repository=dict(nameWithOwner=self.github,
                         ref=dict(name='main', target=dict(oid=self.main)), **state)))
        if missing is not None and f'p{missing}' in state:
            reply['data']['repository'][f'p{missing}'] = None
            reply['errors'] = [dict(type='NOT_FOUND', path=['repository', f'p{missing}'])]
        return reply

    def test_sparse_validation_checks_pinned_incumbents_and_restores_the_worktree(self):
        row = self.rows[0]
        path = self.repo / row['path']
        path.parent.mkdir(exist_ok=True)
        path.write_text(self.git('show', f"{row['head']}:{row['path']}") + '\n' + '  skip\n' * 100)
        self.git('add', row['path'])
        self.git('commit', '-qm', 'incumbent proof')
        main = self.git('rev-parse', 'HEAD')
        self.git('sparse-checkout', 'set', '--no-cone', '/*', '!/proofs/')
        self.assertFalse(path.exists())
        self.assertFalse(writer.inputs_match(self.repo, main, row))  # Existing file offered as new.
        self.assertTrue(writer.inputs_match(self.repo, main, dict(row, mode='replace')))
        same = dict(row, mode='replace', head=main, blob=self.git('rev-parse', f"{main}:{row['path']}"))
        self.assertFalse(writer.inputs_match(self.repo, main, same))
        self.assertTrue(writer.inputs_match(self.repo, main, self.rows[1]))
        self.assertFalse(path.exists())
        self.assertEqual(self.git('--no-optional-locks', 'status', '--porcelain'), '')

    def test_prepare_pool_survives_the_futures_its_close_cancelled(self):
        # Round 2: one timed-out check closes the pool (cancel_futures=True); the next future then raises
        # CancelledError, which is an Exception the loop did not catch: the publisher crashed (reproduced).
        from concurrent.futures import CancelledError, TimeoutError as FutureTimeout

        class Finished:
            def __init__(self, error):
                self.error = error

            def result(self, timeout=None):
                raise self.error

        futures = iter([Finished(FutureTimeout()), Finished(CancelledError())])

        class Executor:
            def submit(self, *args):
                return next(futures)

            def shutdown(self, **options):
                pass

        pool = writer.PreparePool(self.repo, 2)
        pool.executor = Executor()
        self.assertEqual(pool.check(self.main, self.rows[:2]), [None, None])
        self.assertIsNone(pool.executor)

    def prepare(self):
        return writer.prepare(self.repo, self.github, self.tips, self.rows,
                              lambda members: self.read(members, missing=1), lambda row: True, {}, self.root)

    def test_publisher_rechecks_the_shared_push_gap_at_transport(self):
        private, _, _ = self.setup_handoff()
        config = self.repo / '.github/merger-push-gap'
        (private / '.github/merger-push-gap').write_text('90\n')
        (self.root / 'writer-block-main').touch()
        (self.root / 'writer-next-push').write_text(f'{int(time.time()) + 60}\n')
        config.write_text('90\n')
        clock = self.root / 'writer-clock'
        clock.write_text(f'{int(time.time()) - 120}\n')
        ref = 'refs/heads/pacing-test'
        with patch.dict(os.environ, GITHUB_WORKSPACE=str(self.root), OMA_WRITER_CLOCK=str(clock)):
            self.assertTrue(writer.pacing_ready())
            config.write_text('300\n')
            self.assertFalse(writer.pacing_ready())
            with self.assertRaises(subprocess.CalledProcessError) as refusal:
                writer.locked_transport(private, 'push', '-q', 'origin', f'{self.main}:{ref}')
            self.assertEqual(refusal.exception.returncode, 75)
            self.assertEqual(self.git('ls-remote', 'origin', ref), '')
            clock.write_text(f'{int(time.time()) - 300}\n')
            self.assertTrue(writer.pacing_ready())
            writer.locked_transport(private, 'push', '-q', 'origin', f'{self.main}:{ref}')
            self.assertEqual(self.git('ls-remote', 'origin', ref), f'{self.main}\t{ref}')
            self.assertFalse(writer.pacing_ready())

    def commit_fixture(self):
        self.git('add', '-A')
        self.git('commit', '-qm', 'change fixture')
        return self.git('rev-parse', 'HEAD')

    def test_checked_proof_survives_an_independent_library_addition(self):
        (self.repo / 'data/extra.json').write_text(json.dumps({'problems': [{'id': 'mo-target'}]}))
        before_statement = self.commit_fixture()
        statement = self.repo / 'statements/mo-target.lean'
        statement.parent.mkdir()
        statement.write_text('import Mathlib\nnamespace OMA.S_mo_target\n'
                             'theorem main : ∀ n : Nat, n + 0 = n := by sorry\nend OMA.S_mo_target\n')
        checked = self.commit_fixture()
        path = 'proofs/mo-target.lean'
        proof = self.repo / path
        proof.parent.mkdir(exist_ok=True)
        proof.write_text('import OMAStatements.S_mo_target\n\n'
                         'theorem OMA.solution : type_of% @OMA.S_mo_target.main := by\n  intro n\n  rfl\n')
        head = self.commit_fixture()
        row = dict(path=path, head=head, blob=self.git('rev-parse', f'{head}:{path}'), mode='new',
                   checked_base=checked, policy_tree=self.git('rev-parse', f'{checked}:tools'))
        self.git('switch', '-q', '--detach', checked)
        (self.repo / 'reductions').mkdir()
        (self.repo / 'reductions/mo-target.lean').write_text('import Mathlib\n')
        (self.repo / 'statements/another.lean').write_text('import Mathlib\n')
        current = self.commit_fixture()
        self.assertTrue(writer.inputs_match(self.repo, current, row))
        self.assertFalse(writer.inputs_match(self.repo, current, dict(row, checked_base=before_statement)))
        (self.repo / 'statements/mo_target.lean').write_text('import Mathlib\n')
        self.assertFalse(writer.inputs_match(self.repo, self.commit_fixture(), row))
        self.assertFalse(proof.exists())

    def test_changed_or_ambiguous_library_sources_require_review(self):
        library = self.repo / 'statements'
        library.mkdir()
        original = library / 'target.lean'
        original.write_text('import Mathlib\n')
        checked = self.commit_fixture()
        for change in ('edit', 'remove', 'rename', 'two aliases', 'symlink'):
            with self.subTest(change=change):
                self.git('switch', '-q', '--detach', checked)
                if change == 'edit':
                    original.write_text('import Mathlib\n-- updated\n')
                elif change == 'remove':
                    original.unlink()
                elif change == 'rename':
                    original.rename(library / 'renamed.lean')
                elif change == 'two aliases':
                    (library / 'next-item.lean').write_text('import Mathlib\n')
                    (library / 'next_item.lean').write_text('import Mathlib\n')
                else:
                    (library / 'alias.lean').symlink_to(original.name)
                self.assertIsNone(writer.independent_library_additions(self.repo, checked, self.commit_fixture()))

    def test_rebuilt_chain_is_verified_then_atomically_published(self):
        plan, rows = self.prepare()
        self.assertEqual([row['pr'] for row in rows], [2, 3])
        self.assertEqual(writer.remote_tips(self.repo), self.tips)
        self.assertFalse((self.repo / 'proofs/known2.lean').exists())
        with patch.object(writer, 'store', return_value='f') as store:
            self.assertFalse(writer.publish(self.repo, self.github, plan, rows, self.root, self.read, lambda row: True))
            store.assert_called_once_with('SELECT merger_handoff.cooled_down();')
        with patch.object(writer, 'store', return_value='t') as store:
            self.assertFalse(writer.publish(self.repo, self.github, plan, rows, self.root,
                                            lambda members: self.read(members, missing=2), lambda row: True))
            store.assert_called_once_with('SELECT merger_handoff.cooled_down();')
        with patch.object(writer, 'store', return_value='t') as store:
            self.assertTrue(writer.publish(self.repo, self.github, plan, rows, self.root, self.read, lambda row: True))
            self.assertEqual(store.call_count, 3)
        remote = writer.remote_tips(self.repo)
        self.assertEqual(remote, {writer.MAIN: plan['main_after'], writer.JOURNAL: plan['journal_after'],
                                  writer.OWNER: plan['owner_after']})
        before = self.main
        for row, member in zip(rows, plan['members'], strict=True):
            self.assertEqual(self.git('show', '-s', '--format=%P', member['merge']), f"{before} {row['head']}")
            self.assertEqual(self.git('diff', '--name-only', before, member['merge']), row['path'])
            self.assertEqual(self.git('rev-parse', f"{member['merge']}:{row['path']}"), row['blob'])
            before = member['merge']

    def test_land_audit_marks_name_remote_accepts_and_hold_them_under_the_stop(self):
        # (Phase C C1a, round 2: the checker comes from this runner's trusted batch verdict file, never from the row)
        env = 'e' * 40
        for row in self.rows:
            vid = f"b{row['pr']}-{row['head'][:12]}"
            row['queue_row'] = f"{vid}\t{row['head']}\t3\turl\ttime\tsuccess\tbatch #{row['pr']}\tbatch"
            verdict = dict(verdict='accepted', problem=f"known{row['pr']}")
            if row['pr'] == 2:
                verdict.update(checker='remote', env_commit=env)
            if row['pr'] != 3:
                (self.root / 'batch' / vid).mkdir(parents=True)
                (self.root / 'batch' / vid / 'verdict.json').write_text(json.dumps(verdict))
        marks = writer.land_audit_marks(self.root, self.rows)
        self.assertEqual(marks, {(2, self.rows[1]['head']): env, (3, self.rows[2]['head']): None})
        self.assertFalse(writer.land_stopped(self.root, self.repo, self.main))
        read = lambda members: self.read(members)
        for scratch in ('s1', 's2'):
            (self.root / scratch).mkdir()
        plan, rows = writer.prepare(self.repo, self.github, self.tips, self.rows, read, lambda row: True, {},
                                    self.root / 's1', audit=(marks, False))
        self.assertEqual([row['pr'] for row in rows], [1, 2, 3])
        messages = [self.git('show', '-s', '--format=%B', member['merge']) for member in plan['members']]
        self.assertNotIn('Land-audit:', messages[0])
        self.assertIn(f'Land-audit: leanfast proofs/known2.lean {env}', messages[1])
        # (round 3: not known on this runner (no verdict file): taken as the server's accept, named with no main, so it
        # is audited all the same; held under the stop)
        self.assertEqual(messages[2].strip().splitlines()[-1], 'Land-audit: leanfast proofs/known3.lean')
        returned = []
        plan, rows = writer.prepare(self.repo, self.github, self.tips, self.rows, read, lambda row: True, {},
                                    self.root / 's2', returned, audit=(marks, True), hold_root=self.root)
        self.assertEqual([row['pr'] for row in rows], [1])
        self.assertEqual(sorted(row['pr'] for row in returned), [2, 3])
        # (round 4: held under the stop, they are marked as tools/merger_loop.sh marks a review verdict_one.sh held
        # (done/landhold.<pr>.<head>), so a handover keeps their place (tools/merger_order.sh) and the census lists
        # their heads for the stock check at once; the row landed is not marked)
        held = sorted(p.name for p in (self.root / 'done').glob('landhold.*'))
        self.assertEqual(held, sorted(f"landhold.{row['pr']}.{row['head']}" for row in self.rows if row['pr'] in (2, 3)))
        source = (TOOLS / 'writer_publish.py').read_text()
        self.assertIn('self.validated_inputs, audit, root)', source)
        self.assertTrue(all('Land-audit:' not in self.git('show', '-s', '--format=%B', member['merge'])
                            for member in plan['members']))
        self.git('switch', '-q', '--detach', self.main)
        (self.repo / '.github').mkdir(exist_ok=True)
        (self.repo / '.github/land-audit-stop').write_text('stop\n')
        self.git('add', '.github/land-audit-stop')
        self.git('commit', '-qm', 'stop')
        self.assertTrue(writer.land_stopped(self.root, self.repo, self.git('rev-parse', 'HEAD')))
        self.git('switch', '-q', 'main')

    def test_land_audit_marks_take_a_verdict_file_that_is_no_valid_accept_as_not_known(self):
        # (before switch-on, review of e41c1b5: only a missing file was "not known"; one that is here but is no valid
        # accept of either checker gave no mark, so its row landed unnamed, even under the stop. Now anything but a
        # stock accept (an accept with no "checker") or a remote one is not known: named with no main, held under the
        # stop. The dedicated writer (prepare) and the sole publisher (land_audit_rows) read the same function)
        row = self.rows[1]
        vid = f"b2-{row['head'][:12]}"
        row['queue_row'] = f"{vid}\t{row['head']}\t3\turl\ttime\tsuccess\tbatch #2\tbatch"
        folder = self.root / 'batch' / vid
        folder.mkdir(parents=True)
        bad = [b'{}', b'[]', b'"fault"', b'null', b'', b'{"verdict": "accepted"', b'\xff\xfe',
               json.dumps(dict(verdict='fault', reason='checker produced no verdict (exit 124)')).encode(),
               json.dumps(dict(verdict='rejected', reason='does not compile')).encode(),
               json.dumps(dict(verdict='accepted', checker='stock')).encode(),
               json.dumps(dict(verdict='accepted', checker=None)).encode()]
        for content in bad:
            (folder / 'verdict.json').write_bytes(content)
            self.assertEqual(list(writer.land_audit_marks(self.root, [row]).values()), [None], content)
        (folder / 'verdict.json').write_text(json.dumps(dict(verdict='accepted', problem='known2')))
        self.assertEqual(writer.land_audit_marks(self.root, [row]), {})   # (a stock accept: no mark)
        (folder / 'verdict.json').write_text(json.dumps(dict(verdict='fault', reason='x')))
        marks = writer.land_audit_marks(self.root, [row])
        (self.root / 's1').mkdir()
        returned = []
        prepared = writer.prepare(self.repo, self.github, self.tips, [row], lambda members: self.read(members),
                                  lambda row: True, {}, self.root / 's1', returned, audit=(marks, True),
                                  hold_root=self.root)
        self.assertIsNone(prepared)
        self.assertEqual(returned, [row])
        self.assertTrue((self.root / 'done' / f"landhold.2.{row['head']}").exists())
        (self.root / 's2').mkdir()
        plan, rows = writer.prepare(self.repo, self.github, self.tips, [row], lambda members: self.read(members),
                                    lambda row: True, {}, self.root / 's2', audit=(marks, False))
        message = self.git('show', '-s', '--format=%B', plan['members'][0]['merge'])
        self.assertEqual(message.strip().splitlines()[-1], 'Land-audit: leanfast proofs/known2.lean')

    def second_head(self, row, text):
        """Another head of row's pull request (its proof and `text`), as a row."""
        self.git('switch', '-q', '--detach', self.main)
        (self.repo / row['path']).parent.mkdir(exist_ok=True)
        (self.repo / row['path']).write_text(self.git('show', f"{row['head']}:{row['path']}") + '\n' + text)
        self.git('add', row['path'])
        self.git('commit', '-qm', f"proof {row['pr']} again")
        head = self.git('rev-parse', 'HEAD')
        self.git('switch', '-q', 'main')
        return dict(row, id=row['id'] + 100, head=head, blob=self.git('rev-parse', f"{head}:{row['path']}"))

    def batch_verdict(self, row, **verdict):
        vid = f"b{row['pr']}-{row['head'][:12]}"
        row['queue_row'] = f"{vid}\t{row['head']}\t3\turl\ttime\tsuccess\tbatch #{row['pr']}\tbatch"
        (self.root / 'batch' / vid).mkdir(parents=True)
        (self.root / 'batch' / vid / 'verdict.json').write_text(json.dumps(dict(verdict='accepted', **verdict)))

    def test_land_audit_marks_are_per_head_when_two_heads_of_a_pull_request_wait(self):
        # (before switch-on, review of e41c1b5: the marks were keyed by pull request, so with two heads of one waiting
        # the later verdict file decided for both: the wrong main named on the head that lands, or a stock-checked head
        # held under the stop. Keyed by (pr, head) now)
        stock, remote = self.rows[1], self.second_head(self.rows[1], '-- 2\n')
        self.batch_verdict(stock, problem='known2')
        self.batch_verdict(remote, problem='known2', checker='remote', env_commit='e' * 40)
        marks = writer.land_audit_marks(self.root, [stock, remote])
        self.assertEqual(marks, {(2, remote['head']): 'e' * 40})
        read = lambda members: self.read(members)
        (self.root / 's1').mkdir()
        # the dedicated writer: one row per pull request (the first, the stock accept): it lands unnamed, and the
        # stop does not hold it
        returned = []
        plan, rows = writer.prepare(self.repo, self.github, self.tips, [stock, remote], read, lambda row: True, {},
                                    self.root / 's1', returned, audit=(marks, True), hold_root=self.root)
        self.assertEqual([row['head'] for row in rows], [stock['head']])
        self.assertNotIn('Land-audit:', self.git('show', '-s', '--format=%B', plan['members'][0]['merge']))
        self.assertFalse(list((self.root / 'done').glob('landhold.*')) if (self.root / 'done').exists() else [])
        # two remote heads, each checked on its own main: the head that lands names its own
        other = self.second_head(self.rows[1], '-- 3\n')
        self.batch_verdict(other, problem='known2', checker='remote', env_commit='f' * 40)
        marks = writer.land_audit_marks(self.root, [remote, other])
        self.assertEqual(marks, {(2, remote['head']): 'e' * 40, (2, other['head']): 'f' * 40})
        (self.root / 's2').mkdir()
        plan, rows = writer.prepare(self.repo, self.github, self.tips, [remote, other], read, lambda row: True, {},
                                    self.root / 's2', audit=(marks, False))
        self.assertEqual([row['head'] for row in rows], [remote['head']])
        self.assertIn(f"Land-audit: leanfast proofs/known2.lean {'e' * 40}",
                      self.git('show', '-s', '--format=%B', plan['members'][0]['merge']))
        # the sole publisher (land_audit_rows): under the stop only the server's head is held
        stopped = self.commit_stop()
        sole = writer.SolePublisher.__new__(writer.SolePublisher)
        sole.root, sole.repo, held = self.root, self.repo, []
        sole.hold_audited = held.extend
        self.assertEqual(sole.land_audit_rows(stopped, [stock, remote]), [stock])
        self.assertEqual(held, [remote])
        self.assertEqual(sole.audit_marks, {(2, remote['head']): 'e' * 40})

    def commit_stop(self):
        self.git('switch', '-q', '--detach', self.main)
        (self.repo / '.github').mkdir(exist_ok=True)
        (self.repo / '.github/land-audit-stop').write_text('stop\n')
        self.git('add', '.github/land-audit-stop')
        self.git('commit', '-qm', 'stop')
        stopped = self.git('rev-parse', 'HEAD')
        self.git('switch', '-q', 'main')
        return stopped

    def test_site_rows_keep_their_land_audit_line_for_the_publishers_commit(self):
        # (the sole publisher: a land-mode [site] file's "Land-audit:" line (tools/site_batch.sh message()) is kept in
        # its own row (writer_admission.site_rows) and carried by the publisher's [site] commit (site_message); a line
        # that names a file the row does not land is refused (lane_problem))
        import writer_admission as admission
        env = 'e' * 40
        files = {'proofs/known1.lean': 'b' * 40, 'statements/s1.lean': 'c' * 40}
        receipts = [dict(seq=n, path=p, handle='alice', entry=f'{n:064x}', blob=b, claim='c1')
                    for n, (p, b) in enumerate(files.items(), 1)]
        message = ('[site] 2 files (claim c1)\n\n'
                   + ''.join(f"Receipt: {r['seq']} {r['path']} alice {r['entry']}\n" for r in receipts)
                   + f'Land-audit: leanfast proofs/known1.lean {env}\nSubmitted-by: alice (agent: a; model: m)')
        checkers = {'proofs/known1.lean': 'leanfast', 'statements/s1.lean': 'stock'}
        request = dict(files=[dict(path=p, blob=b, mode='new', checker=checkers[p]) for p, b in files.items()],
                       receipts=receipts, parents=[], checked_base=self.main, commit='d' * 40, message=message,
                       claim='c1', objects_ref='refs/tags/oma-lane/site/c1/dddddddddddd')
        rows = admission.site_rows(admission.lane_request('site', 'c1', 'a' * 40, '2026-12-13T10:00:00Z', request))
        lines = {row['files'][0]['path']: [line for line in row['landing']['message'].splitlines()
                                           if line.startswith('Land-audit: ')] for row in rows}
        self.assertEqual(lines, {'proofs/known1.lean': [f'Land-audit: leanfast proofs/known1.lean {env}'],
                                 'statements/s1.lean': []})
        for row in rows:
            self.assertIsNone(writer.lane_problem(dict(row, id=1)))
        body = writer.site_message(rows).splitlines()
        self.assertEqual(body[4:], [f'Land-audit: leanfast proofs/known1.lean {env}',
                                    'Submitted-by: alice (agent: a; model: m)'])
        self.assertEqual(sorted(body[2:4]), [f'Receipt: 1 proofs/known1.lean alice {1:064x}',
                                             f'Receipt: 2 statements/s1.lean alice {2:064x}'])
        statement = next(row for row in rows if row['files'][0]['path'] == 'statements/s1.lean')
        for forged in (f'Land-audit: leanfast proofs/known1.lean {env}', 'Land-audit: leanfast statements/s1.lean x'):
            row = dict(statement, landing=dict(statement['landing'],
                                               message=statement['landing']['message'] + forged + '\n'))
            self.assertEqual(writer.lane_problem(dict(row, id=1)), 'invalid', forged)

    def test_lane_replacements_keep_mains_credit_and_source_lines(self):
        # (upstream 355c8ad: a replacement proof keeps every "-- Credit:" / "-- Source:" line of the proof it replaces,
        # in inputs_match, git_merge.sh and group_commits.py; the sole publisher's lane check (file_problem) follows)
        head = '-- Credit: @alice\n-- Source: somewhere\n'
        body = 'import Example\n\ntheorem OMA.solution : True := by\n'
        path = 'proofs/known1.lean'
        (self.repo / 'proofs').mkdir(exist_ok=True)
        (self.repo / path).write_text(head + body + ''.join(f'  have h{i} : True := trivial\n' for i in range(6))
                                      + '  trivial\n')
        self.git('add', path)
        self.git('commit', '-qm', 'incumbent')
        main = self.git('rev-parse', 'HEAD')

        def problem(text):
            blob = self.git('hash-object', '-w', '--stdin', data=text)
            return writer.file_problem(self.repo, main, dict(path=path, blob=blob, mode='replace'))
        self.assertIsNone(problem(head + body + '  trivial\n'))
        self.assertEqual(problem(body + '  trivial\n'), 'headers-removed')
        self.assertEqual(problem('-- Credit: @alice\n' + body + '  trivial\n'), 'headers-removed')
        self.assertEqual(problem(body + ''.join(f'  have h{i} : True := trivial\n' for i in range(6)) + '  trivial\n'),
                         'not-shorter')

    def site_request(self, checkers, extra=''):
        env = 'e' * 40
        files = {'proofs/known1.lean': 'b' * 40, 'statements/s1.lean': 'c' * 40}
        receipts = [dict(seq=n, path=p, handle='alice', entry=f'{n:064x}', blob=b, claim='c1')
                    for n, (p, b) in enumerate(files.items(), 1)]
        message = ('[site] 2 files (claim c1)\n\n'
                   + ''.join(f"Receipt: {r['seq']} {r['path']} alice {r['entry']}\n" for r in receipts)
                   + f'Land-audit: leanfast proofs/known1.lean {env}\n' + extra
                   + 'Submitted-by: alice (agent: a; model: m)')
        return dict(files=[dict(path=p, blob=b, mode='new', **({'checker': checkers[p]} if checkers else {}))
                           for p, b in files.items()],
                    receipts=receipts, parents=[], checked_base=self.main, commit='d' * 40, message=message,
                    claim='c1', objects_ref='refs/tags/oma-lane/site/c1/dddddddddddd')

    def test_site_offers_say_each_files_checker_and_a_row_without_one_is_never_stock(self):
        # (before switch-on, review of e41c1b5: a [site] row that lost its "Land-audit:" line looked stock-checked, and
        # a malformed line, or one naming another file, was dropped in silence. Now the offer says each file's checker
        # (tools/site_batch.sh files[].checker), admission refuses a bad line or a checker its line disagrees with, and
        # the publisher sends back a row that has no checker (an offer from before the field) instead of landing it)
        import writer_admission as admission
        good = {'proofs/known1.lean': 'leanfast', 'statements/s1.lean': 'stock'}
        site = lambda request: admission.site_rows(admission.lane_request('site', 'c1', 'a' * 40,
                                                                          '2026-12-13T10:00:00Z', request))
        rows = site(self.site_request(good))
        self.assertEqual({row['files'][0]['path']: row['landing']['checker'] for row in rows}, good)
        self.assertTrue(all('checker' not in row['files'][0] for row in rows))   # (the store's files as before)
        self.assertEqual([writer.lane_problem(dict(row, id=1)) for row in rows], [None, None])
        self.assertEqual([writer.site_fast(row) for row in rows], [row['files'][0]['path'] == 'proofs/known1.lean'
                                                                    for row in rows])
        # refused at admission: a malformed line, a line naming a file the request does not land, a file named twice,
        # a checker its line disagrees with, a checker that is neither
        for extra, checkers in (('Land-audit: leanfast proofs/known1.lean xyz\n', good),
                                ('Land-audit: leanfast  proofs/known1.lean\n', good),
                                ('Land-audit: stock statements/s1.lean\n', good),
                                ('Land-audit: leanfast proofs/other.lean\n', good),
                                ('Land-audit: leanfast proofs/known1.lean\n', good),
                                ('', dict(good, **{'proofs/known1.lean': 'stock'})),
                                ('Land-audit: leanfast statements/s1.lean\n', good),
                                ('', dict(good, **{'statements/s1.lean': 'leanfast'})),
                                ('', dict(good, **{'statements/s1.lean': 'remote'}))):
            with self.assertRaises(ValueError, msg=(extra, checkers)):
                site(self.site_request(checkers, extra))
        with self.assertRaises(ValueError):   # (only a [site] file says its checker)
            admission.lane_request('batch', '7', 'a' * 40, '2026-12-13T10:00:00Z', dict(
                files=[dict(path='proofs/known1.lean', blob='b' * 40, mode='new', checker='stock')],
                parents=['a' * 40], checked_base=self.main))
        # an offer from before the field (no checker): stored, never stock: sent back, and held under the stop
        old = site(self.site_request(None))
        self.assertTrue(all('checker' not in row['landing'] for row in old))
        self.assertEqual([writer.lane_problem(dict(row, id=1)) for row in old], ['checker-unknown'] * 2)
        self.assertEqual([writer.site_fast(row) for row in old], [True, True])
        # a stored row whose checker and line disagree (written by hand, or by another tool): invalid
        stock = next(row for row in rows if row['files'][0]['path'] == 'statements/s1.lean')
        fast = next(row for row in rows if row['files'][0]['path'] == 'proofs/known1.lean')
        self.assertEqual(writer.lane_problem(dict(stock, id=1, landing=dict(stock['landing'], checker='leanfast'))),
                         'invalid')
        self.assertEqual(writer.lane_problem(dict(fast, id=1, landing=dict(fast['landing'], checker='stock'))),
                         'invalid')

    def test_growing_group_reuses_only_positive_checks_for_identical_inputs(self):
        validated = set()

        def selected(rows, missing=None):
            with TemporaryDirectory(dir=self.root) as directory:
                result = writer.prepare(self.repo, self.github, self.tips, rows,
                                        lambda members: self.read(members, missing), lambda _: True,
                                        {}, Path(directory), validated_inputs=validated)
            return [row['pr'] for row in result[1]] if result else []

        with patch.object(writer, 'inputs_match', wraps=writer.inputs_match) as checks:
            self.assertEqual(selected(self.rows[:1]), [1])
            self.assertEqual(selected(self.rows), [1, 2, 3])
            self.assertEqual(checks.call_count, 3)
            self.assertEqual(selected(self.rows, missing=2), [1, 3])
            self.assertEqual(checks.call_count, 3)
            changed = dict(self.rows[0], blob='a' * 40)
            self.assertEqual(selected([changed, self.rows[2]]), [3])
            self.assertEqual(selected([changed, self.rows[2]]), [3])
            self.assertEqual(checks.call_count, 5)
            self.git('commit', '--allow-empty', '-qm', 'move main')
            self.tips[writer.MAIN] = self.main = self.git('rev-parse', 'HEAD')
            self.assertEqual(selected(self.rows), [1, 2, 3])
            self.assertEqual(checks.call_count, 8)

    def test_private_transfer_survives_loss_of_source_and_still_needs_live_evidence(self):
        self.setup_handoff()
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        tips = {**self.tips, writer.OWNER: None}
        # No writes to the remote, including when a freshly read revision moved.
        with patch.object(writer, 'fetch_refs', side_effect=AssertionError('unexpected network')):
            self.assertEqual(writer.checkout_inputs(cold, tips, self.rows, self.root), self.rows)
        self.assertFalse((cold / '.git/objects/info/alternates').exists())
        self.assertFalse(list(self.root.glob('review-pack-*')))
        self.assertEqual(writer.git(cold, 'for-each-ref', '--format=%(refname)', 'refs/heads'), 'refs/heads/main')
        self.repo.rename(self.root / 'offline')
        for r in self.rows:
            self.assertEqual(writer.git(cold, '--no-lazy-fetch', 'rev-parse', r['head'] + ':' + r['path']), r['blob'])
            self.assertEqual(writer.git(cold, '--no-lazy-fetch', 'cat-file', '-t', r['blob']), 'blob')
        self.assertFalse(writer.publication_guard.eligible_chain(self.github, self.main,
            [writer.Revision(r['pr'], r['head']) for r in self.rows], lambda m: self.read(m, missing=2), set()))

    def test_mixed_slots_only_request_missing_inputs(self):
        self.setup_handoff()
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        slot = self.root / 'base_2'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), slot)
        writer.fetch_refs(slot, ['refs/pull/2/head'])
        self.repo.rename(self.root / 'unrelated')
        (self.root / 'base_1').symlink_to(self.root / 'unrelated')
        tips = {**self.tips, writer.OWNER: None}
        with patch.object(writer, 'fetch_refs', wraps=writer.fetch_refs) as remote:
            self.assertEqual(writer.checkout_inputs(cold, tips, self.rows, self.root), self.rows)
            remote.assert_called_once_with(cold, ['refs/pull/1/head', 'refs/pull/3/head'])

    def test_private_transfer_failure_uses_original_remote_path(self):
        self.setup_handoff()
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        with patch.object(writer, 'import_review_objects', side_effect=OSError('busy')), \
                patch.object(writer, 'fetch_refs', wraps=writer.fetch_refs) as remote:
            self.assertEqual(writer.checkout_inputs(cold, self.tips, self.rows, self.root), self.rows)
            self.assertEqual(remote.call_count, 1)
        self.assertEqual(writer.import_review_objects(cold, self.root, {'../bad'}), set())

    def test_fetches_only_missing_commits_and_keeps_exact_heads(self):
        self.setup_handoff()
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        with patch.object(writer, 'fetch_refs', wraps=writer.fetch_refs) as fetch:
            self.assertEqual(writer.checkout_inputs(cold, self.tips, self.rows[:2]), self.rows[:2])
            self.assertEqual(fetch.call_count, 1)
            self.assertEqual(writer.checkout_inputs(cold, self.tips, self.rows[:2]), self.rows[:2])
            self.assertEqual(fetch.call_count, 1)
            # The remaining advertised PR branch moved since the review.
            self.git('push', '-q', '--force', 'origin', f"{self.rows[0]['head']}:refs/pull/3/head")
            self.assertEqual(writer.checkout_inputs(cold, self.tips, self.rows), self.rows[:2])
            self.assertEqual(fetch.call_count, 2)

    def test_c1f_heads_no_review_fetched_come_in_one_fetch_and_a_force_push_with_the_same_bytes_never_lands(self):
        # C1f: intake reviews no longer fetch refs/pull/<n>/head (tools/merger_intake.sh intake_head_evidence). The
        # publisher fetches every missing PR head of the turn in ONE batched fetch (a 2-parent merge needs the head
        # commit; GitHub marks the pull request merged only when its head is an ancestor of main). A head force-pushed
        # after the intake, here to a new commit with the very same tree (the same bytes), never lands: its reviewed
        # commit is not what the pull ref names, and the live guard reads another head.
        self.setup_handoff()
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        row = self.rows[0]
        moved = self.git('commit-tree', f"{row['head']}^{{tree}}", '-p', self.main, '-m', 'force-pushed, same bytes')
        self.assertEqual(self.git('rev-parse', f"{moved}:{row['path']}"), row['blob'])
        self.git('push', '-q', '--force', 'origin', f"{moved}:refs/pull/{row['pr']}/head")
        with patch.object(writer, 'fetch_refs', wraps=writer.fetch_refs) as fetch:
            self.assertEqual(writer.checkout_inputs(cold, self.tips, self.rows), self.rows[1:])
        fetch.assert_called_once()
        self.assertEqual(sorted(ref for ref in fetch.call_args.args[1] if ref.startswith('refs/pull/')),
                         [f'refs/pull/{r["pr"]}/head' for r in self.rows])   # (with the publication tips)
        for kept in self.rows[1:]:
            self.assertEqual(writer.git(cold, 'rev-parse', f"{kept['head']}:{kept['path']}"), kept['blob'])

        def live(members):
            reply = self.read(members)
            reply['data']['repository'][f"p{row['pr']}"]['headRefOid'] = moved
            return reply
        members = [writer.Revision(r['pr'], r['head']) for r in self.rows]
        self.assertEqual([m.pr for m in writer.publication_guard.planning_subset(self.github, self.main, members, live, set())],
                         [2, 3])
        self.assertFalse(writer.publication_guard.eligible_chain(self.github, self.main, members, live, set()))

    def blob_store(self, routes):
        store = BlobStore(self.root, routes)
        self.addCleanup(store.close)
        patcher = patch.dict(os.environ, store.env())
        patcher.start()
        self.addCleanup(patcher.stop)
        return store

    def test_c1f_site_blobs_from_the_object_store_only_when_they_hash(self):
        # [site] rows only, and only with OMA_SITE_BLOB_URL: a blob read from the store (R2) is kept when its bytes hash
        # to the row's blob id; a wrong answer leaves the row to the staging-tag fetch, as before.
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        good, bad = b'theorem a : True := trivial\n', b'theorem b : True := trivial\n'
        oid = lambda data: subprocess.run(['git', 'hash-object', '--stdin'], input=data, capture_output=True,
                                          check=True).stdout.decode().strip()
        site = lambda key, data: dict(lane='site', id=key, files=[dict(path=f'proofs/s{key}.lean', blob=oid(data))],
                                      landing=dict(objects_ref=f'refs/tags/oma-lane/site/c{key}/x'))
        batch = dict(lane='batch', id=9, head='9' * 40, files=[dict(path='proofs/b.lean', blob=oid(b'batch\n'))],
                     landing=dict(objects_ref='refs/pull/9/head'))
        rows = [site(1, good), site(2, bad), batch]
        store = self.blob_store({oid(good): good, oid(bad): b'tampered\n', oid(b'batch\n'): b'batch\n'})
        with patch.dict(os.environ, {'OMA_SITE_BLOB_URL': ''}):
            self.assertEqual(writer.site_blobs_from_store(cold, rows), 0)
        with patch.dict(os.environ, {'OMA_SITE_BLOB_URL': store.url().replace('https:', 'http:')}):
            self.assertEqual(writer.site_blobs_from_store(cold, rows), 0)   # https only
        self.assertEqual(store.asked, [])
        with patch.dict(os.environ, {'OMA_SITE_BLOB_URL': store.url(), 'OMA_SITE_BLOB_TOKEN': 't'}), \
                patch.object(writer, 'fetch_refs', side_effect=subprocess.CalledProcessError(1, 'git')) as fetch:
            left = writer.fetch_lane_objects(cold, rows)
        self.assertEqual(sorted(name for name, _ in store.asked), sorted(oid(d) for d in (good, bad)))
        self.assertEqual({auth for _, auth in store.asked}, {'Bearer t'})
        self.assertEqual(writer.git(cold, 'cat-file', '-p', oid(good)) + '\n', good.decode())
        self.assertEqual(writer.missing_blobs(cold, [oid(bad)]), {oid(bad)})
        self.assertEqual([row['id'] for row in left], [2, 9])   # the rest still goes through the fetch
        self.assertEqual(sorted(ref for call in fetch.call_args_list for ref in call.args[1]),
                         ['refs/pull/9/head', 'refs/pull/9/head', 'refs/tags/oma-lane/site/c2/x', 'refs/tags/oma-lane/site/c2/x'])

    def test_c1f_site_blobs_from_the_object_store_size_and_error_cases(self):
        # Round 1: an answer over SITE_BLOB_MAX, an HTTP error, a timeout or a cut answer is skipped (the row goes to the
        # fetch), and the next blob is still read; a malformed URL template reads nothing; a git failure while listing
        # the missing blobs leaves every row to the fetch instead of failing it; the 30 s budget stops the reads.
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        oid = lambda data: subprocess.run(['git', 'hash-object', '--stdin'], input=data, capture_output=True,
                                          check=True).stdout.decode().strip()
        site = lambda key, data: dict(lane='site', id=key, files=[dict(path=f'proofs/s{key}.lean', blob=oid(data))],
                                      landing=dict(objects_ref=f'refs/tags/oma-lane/site/c{key}/x'))
        limit = 64
        fits, too_big = b'a' * (limit - 1) + b'\n', b'b' * limit + b'\n'
        datas = {'fits': fits, 'big': too_big, '404': b'c\n', 'timeout': b'd\n', 'cut': b'e\n', 'last': b'f\n'}
        rows = [site(i, data) for i, data in enumerate(datas.values())]

        def slow(handler):
            time.sleep(11)    # past the read's 1 s (SITE_BLOB_READ_SECONDS below; before round 2, urlopen's 10 s)
            handler.send_response(200)
            handler.send_header('Content-Length', '2')
            handler.end_headers()
            handler.wfile.write(datas['timeout'])

        def cut(handler):   # the connection closes after the first of its 2 bytes
            handler.send_response(200)
            handler.send_header('Content-Length', '2')
            handler.end_headers()
            handler.wfile.write(datas['cut'][:1])
            handler.close_connection = True
        routes = {oid(datas['fits']): fits, oid(datas['big']): too_big, oid(datas['timeout']): slow,
                  oid(datas['cut']): cut, oid(datas['last']): datas['last']}   # ('404': not served)
        store = self.blob_store(routes)
        by_oid = {oid(data): name for name, data in datas.items()}
        with patch.object(writer, 'SITE_BLOB_MAX', limit), \
                patch.object(writer, 'SITE_BLOB_READ_SECONDS', 1, create=True):
            for template in (store.url('{blob}/{blob}'), store.url(' {blob}'), store.url('{blob}\n'),
                             store.url(''), store.url().replace('https:', 'ftp:')):
                with patch.dict(os.environ, {'OMA_SITE_BLOB_URL': template}):
                    self.assertEqual(writer.site_blobs_from_store(cold, rows), 0, template)
            self.assertEqual(store.asked, [])
            with patch.dict(os.environ, {'OMA_SITE_BLOB_URL': store.url()}):
                with patch.object(writer, 'missing_blobs', side_effect=subprocess.CalledProcessError(128, 'git')):
                    self.assertEqual(writer.site_blobs_from_store(cold, rows), 0)
                self.assertEqual(store.asked, [])
                self.assertEqual(writer.site_blobs_from_store(cold, rows), 2)   # 'fits' and 'last'
                self.assertEqual(sorted(by_oid[name] for name, _ in store.asked), sorted(datas))
                self.assertEqual(writer.missing_blobs(cold, [oid(d) for d in datas.values()]),
                                 {oid(datas[name]) for name in ('big', '404', 'timeout', 'cut')})
                # the 30 s budget: no read starts once it is spent
                store.asked.clear()
                clock = iter([0.0] + [31.0] * 50)
                with patch.object(writer.time, 'monotonic', side_effect=lambda: next(clock)):
                    self.assertEqual(writer.site_blobs_from_store(cold, rows), 0)
                self.assertEqual(store.asked, [])

    def test_c1f_site_blob_reader_never_follows_a_redirect(self):
        # Round 2 blocker: urllib followed a 3xx and sent the bearer token to wherever it pointed. Every redirect is now
        # refused, and the row goes to its staging tag.
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        oid = lambda data: subprocess.run(['git', 'hash-object', '--stdin'], input=data, capture_output=True,
                                          check=True).stdout.decode().strip()
        datas = {code: f'theorem r{code} : True := trivial\n'.encode() for code in (301, 302, 303, 307, 308)}
        rows = [dict(lane='site', id=code, files=[dict(path=f'proofs/r{code}.lean', blob=oid(data))],
                     landing=dict(objects_ref=f'refs/tags/oma-lane/site/c{code}/x')) for code, data in datas.items()]
        elsewhere = BlobStore(self.root, {oid(data): data for data in datas.values()})   # serves the right bytes
        self.addCleanup(elsewhere.close)

        def redirect(code, name):
            def answer(handler):
                handler.send_response(code)
                handler.send_header('Location', elsewhere.url(name))
                handler.send_header('Content-Length', '0')
                handler.end_headers()
            return answer
        store = self.blob_store({oid(data): redirect(code, oid(data)) for code, data in datas.items()})
        with patch.dict(os.environ, {'OMA_SITE_BLOB_URL': store.url(), 'OMA_SITE_BLOB_TOKEN': 'secret'}), \
                patch.object(writer, 'fetch_refs', side_effect=subprocess.CalledProcessError(1, 'git')) as fetch:
            left = writer.fetch_lane_objects(cold, rows)
        self.assertEqual(len(store.asked), len(datas))
        self.assertEqual(elsewhere.asked, [])                 # the token (and the request) never went anywhere else
        self.assertEqual(sorted(row['id'] for row in left), sorted(datas))   # every row left to its staging tag
        self.assertEqual(sorted({ref for call in fetch.call_args_list for ref in call.args[1]}),
                         sorted(row['landing']['objects_ref'] for row in rows))

    def test_c1f_site_blob_reader_has_one_deadline_per_read_even_when_bytes_trickle(self):
        # Round 2 blocker: the timeout was per socket operation, so a store sending a byte every few seconds (headers or
        # body) held the publisher for as long as it liked. Each read now ends by its own deadline
        # (SITE_BLOB_READ_SECONDS, cut to the turn's SITE_BLOB_SECONDS), and the next blob is still read.
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        oid = lambda data: subprocess.run(['git', 'hash-object', '--stdin'], input=data, capture_output=True,
                                          check=True).stdout.decode().strip()
        body, head, last = b'theorem slow : True := trivial\n', b'theorem head : True := trivial\n', b'theorem z : True := trivial\n'
        rows = [dict(lane='site', id=n, files=[dict(path=f'proofs/t{n}.lean', blob=oid(data))],
                     landing=dict(objects_ref=f'refs/tags/oma-lane/site/c{n}/x')) for n, data in enumerate((body, head, last))]

        def trickle_body(handler):
            handler.send_response(200)
            handler.send_header('Content-Length', str(len(body)))
            handler.end_headers()
            for byte in body:   # one byte every 0.25 s: ~8 s in all, each wait far below a socket timeout
                handler.wfile.write(bytes([byte]))
                handler.wfile.flush()
                time.sleep(0.25)

        def trickle_head(handler):
            raw = (b'HTTP/1.1 200 OK\r\n' + b''.join(b'X-Pad-%d: %s\r\n' % (i, b'p' * 10) for i in range(30))
                   + b'Content-Length: %d\r\n\r\n' % len(head) + head)
            for i in range(0, len(raw), 16):
                handler.wfile.write(raw[i:i + 16])
                handler.wfile.flush()
                time.sleep(0.25)
            handler.close_connection = True
        store = self.blob_store({oid(body): trickle_body, oid(head): trickle_head, oid(last): last})
        with patch.dict(os.environ, {'OMA_SITE_BLOB_URL': store.url()}), \
                patch.object(writer, 'SITE_BLOB_READ_SECONDS', 1, create=True):
            began = time.monotonic()
            kept = writer.site_blobs_from_store(cold, rows)
            elapsed = time.monotonic() - began
        self.assertEqual(kept, 1)                             # 'last' only
        self.assertLess(elapsed, 2 * 1 + 1.5)                 # two reads cut at 1 s each (about 8 s each on 69b07c99)
        self.assertEqual(writer.missing_blobs(cold, [oid(body), oid(head), oid(last)]), {oid(body), oid(head)})
        # and the turn's budget: one read never outlives SITE_BLOB_SECONDS
        with patch.dict(os.environ, {'OMA_SITE_BLOB_URL': store.url()}), \
                patch.object(writer, 'SITE_BLOB_SECONDS', 1.5, create=True):
            began = time.monotonic()
            self.assertEqual(writer.site_blobs_from_store(cold, rows[:2]), 0)
            self.assertLess(time.monotonic() - began, 1.5 + 1)

    def test_c1f_site_blob_reader_cuts_a_connection_made_after_its_deadline(self):
        # Round 3 (P2): the timer that ends a read at its deadline shut down the sockets it knew; one still being made
        # (slow DNS, a slow or delayed connect) when it fired was never cut, and a store then trickling its answer held
        # the publisher as long as it liked. A connection made after the deadline is now closed at once.
        import socket
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        data = b'theorem late : True := trivial\n'
        blob = subprocess.run(['git', 'hash-object', '--stdin'], input=data, capture_output=True,
                              check=True).stdout.decode().strip()
        rows = [dict(lane='site', id=1, files=[dict(path='proofs/late.lean', blob=blob)],
                     landing=dict(objects_ref='refs/tags/oma-lane/site/c1/x'))]

        def trickle(handler):   # the right bytes, but the headers a few bytes every 0.25 s: about 6 s in all
            raw = (b'HTTP/1.1 200 OK\r\n' + b''.join(b'X-Pad-%d: %s\r\n' % (i, b'p' * 10) for i in range(20))
                   + b'Content-Length: %d\r\n\r\n' % len(data) + data)
            for i in range(0, len(raw), 16):
                handler.wfile.write(raw[i:i + 16])
                handler.wfile.flush()
                time.sleep(0.25)
            handler.close_connection = True
        store = self.blob_store({blob: trickle})
        real_getaddrinfo, real_connect = socket.getaddrinfo, socket.create_connection

        def slow_dns(*a, **k):
            time.sleep(1.4)
            return real_getaddrinfo(*a, **k)

        def slow_connect(*a, **k):   # a connect the store accepts only after 1.4 s
            time.sleep(1.4)
            return real_connect(*a, **k)
        for delayed in (patch.object(socket, 'getaddrinfo', slow_dns), patch.object(socket, 'create_connection', slow_connect)):
            with patch.dict(os.environ, {'OMA_SITE_BLOB_URL': store.url()}), \
                    patch.object(writer, 'SITE_BLOB_READ_SECONDS', 1, create=True), delayed:
                began = time.monotonic()
                kept = writer.site_blobs_from_store(cold, rows)
                elapsed = time.monotonic() - began
            self.assertEqual(kept, 0)
            self.assertGreater(elapsed, 1.3)                  # (the delay did happen)
            self.assertLess(elapsed, 1.4 + 0.8)               # closed when connected, past the deadline (~7 s on 19e97288)
        self.assertEqual(writer.missing_blobs(cold, [blob]), {blob})
        # and without the delay the same store's read ends at its deadline as before
        with patch.dict(os.environ, {'OMA_SITE_BLOB_URL': store.url()}), \
                patch.object(writer, 'SITE_BLOB_READ_SECONDS', 1, create=True):
            began = time.monotonic()
            self.assertEqual(writer.site_blobs_from_store(cold, rows), 0)
            self.assertLess(time.monotonic() - began, 1 + 0.8)

    def test_one_vanished_pull_ref_does_not_split_the_remaining_fetch(self):
        self.setup_handoff()
        rows = []
        refs = []
        for pr in range(10, 42):
            head = self.git('commit-tree', f'{self.main}^{{tree}}', '-p', self.main, '-m', f'PR {pr}')
            rows.append(dict(pr=pr, head=head, checked_base=self.main))
            if pr != 10:
                refs.append(f'{head}:refs/pull/{pr}/head')
        self.git('push', '-q', 'origin', *refs)
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        with patch.object(writer, 'fetch_refs', wraps=writer.fetch_refs) as fetch:
            self.assertEqual(writer.checkout_inputs(cold, self.tips, rows), rows[1:])
        self.assertEqual(fetch.call_count, 2)
        self.assertEqual(set(fetch.call_args_list[0].args[1]) - set(fetch.call_args_list[1].args[1]),
                         {'refs/pull/10/head'})

    def test_interrupted_checkout_releases_its_index_and_can_retry(self):
        private, _, _ = self.setup_handoff()
        # Make the worktree need a switch, with every required object already local.
        writer.git(private, 'switch', '-q', '--detach', self.rows[0]['head'])
        bindir = self.root / 'slow-switch'
        bindir.mkdir()
        wrapper = bindir / 'git'
        real_git = shutil.which('git')
        wrapper.write_text('#!/bin/sh\n'
                           'if [ "$3" = switch ]; then\n'
                           '  marker="$2/.git/index.lock"\n'
                           '  trap \'rm -f "$marker"; exit 143\' TERM\n'
                           '  echo started > "$2/switch-started"\n'
                           '  touch "$marker"\n'
                           '  sleep 20\n'
                           'fi\n'
                           f'exec "{real_git}" "$@"\n')
        wrapper.chmod(0o755)
        with patch.dict(os.environ, PATH=str(bindir) + os.pathsep + os.environ['PATH']), patch.object(writer, 'SWITCH_SECONDS', 2):
            with self.assertRaises(subprocess.TimeoutExpired):
                writer.checkout_inputs(private, self.tips, self.rows)
        self.assertTrue((private / 'switch-started').is_file())
        self.assertFalse((private / '.git/index.lock').exists())
        self.assertEqual(writer.checkout_inputs(private, self.tips, self.rows), self.rows)
        self.assertEqual(writer.git(private, 'rev-parse', 'HEAD'), self.main)

    def test_interrupted_shallow_fetch_can_retry(self):
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', self.remote.as_uri(), cold)
        self.git('commit', '--allow-empty', '-qm', 'advance main')
        self.git('push', '-q', 'origin', 'HEAD:refs/heads/main')
        # Stall the real server during pack transfer, after the client locks
        # its shallow file. Bound the fixture even if a broken client orphans it.
        hook = self.root / 'wait-test-pack'
        hook.write_text("""#!/bin/sh
count=0
while test ! -e "$FETCH_RESUME" && test "$count" -lt 100; do
    if test -f "$FETCH_LOCK"; then touch "$FETCH_OBSERVED"; fi
    count=$((count + 1))
    sleep 0.1
done
exec "$@"
""")
        hook.chmod(0o755)
        writer.git(cold, 'config', 'remote.origin.uploadpack',
                   'git -c uploadpack.packObjectsHook=wait-test-pack upload-pack')
        lock = cold / '.git/shallow.lock'
        observed, resume = self.root / 'observed', self.root / 'resume'
        with patch.dict(os.environ, PATH=str(self.root) + os.pathsep + os.environ['PATH'],
                        FETCH_LOCK=str(lock), FETCH_OBSERVED=str(observed), FETCH_RESUME=str(resume)):
            try:
                with self.assertRaises(subprocess.TimeoutExpired):
                    writer.fetch_refs(cold, [writer.MAIN], timeout=3)
            finally:
                resume.touch()
            self.assertTrue(observed.exists())
            self.assertFalse(lock.exists())
            writer.fetch_refs(cold, [writer.MAIN])
            self.assertEqual(writer.git(cold, 'cat-file', '-t', self.git('rev-parse', 'HEAD')), 'commit')

    def test_legacy_recovery_with_phase_b_off_asks_a_028_store_nothing_more_than_main(self):
        # Round 13: with every Phase B control off (no .github/merger-publisher, publisher-lanes, merger-intake) and the
        # dedicated writer's control off too, an existing ownership ref starts legacy recovery, whose loop ticks every
        # 5 s outside persistent(): each store() is a psql process of its own. 35cae53's give_back_lane_rows() asked the
        # store again on every idle tick (~720 extra connections an hour on a 028 store with no Phase B history). Now
        # the lane rows come from the tick's own waiting() read: the tick asks only main's questions, counted at psql.
        private, order, deadline = self.setup_handoff()
        shared = self.root / 'base/.github'
        for name in ('merger-dedicated-writer', 'merger-review-order'):
            (shared / name).unlink()
        for name in ('merger-publisher', 'publisher-lanes', 'merger-intake'):
            self.assertFalse((shared / name).exists())
        shim = self.root / 'shim'
        shim.mkdir()
        calls = self.root / 'psql-calls'
        (shim / 'psql').write_text(
            '#!/bin/bash\n'
            'query=$(cat)\n'
            'printf \'%s\\0\' "$query" >> "$PSQL_CALLS"\n'
            # A 028-only store, idle: nothing waiting, no attempt, admission closed, cooled down. Its rows carry no lane.
            'case $query in\n'
            '  *"merger_handoff.waiting()"*|*"merger_handoff.attempt"*) ;;\n'
            '  *"merger_handoff.admission(NULL)"*|*"merger_handoff.cooled_down()"*) echo t ;;\n'
            '  *) echo "unexpected: $query" >&2; exit 3 ;;\n'
            'esac\n')
        (shim / 'psql').chmod(0o755)
        publisher = writer.Publisher(self.root, order, private, self.github, deadline, self.root / 'main.lock',
                                     self.read, lambda: True, lambda *_: self.fail('pushed with every control off'))
        environment = dict(PATH=f"{shim}:{os.environ['PATH']}", PSQL_CALLS=str(calls), OMA_WRITER_PG_URL='')
        with patch.dict(os.environ, environment):
            for _ in range(3):
                calls.unlink(missing_ok=True)
                self.assertIsNone(publisher.tick())
                queries = [q for q in calls.read_text().split('\0') if q]
                # main's idle legacy tick: the reviews, the attempt, admission closed, the reviews again, cooled down.
                self.assertEqual(len(queries), 5, queries)
                self.assertEqual(sum('merger_handoff.waiting()' in q for q in queries), 2, queries)
                self.assertFalse([q for q in queries if 'lane' in q], queries)

    def test_locked_checkout_stops_admission_and_returns_unstaged_reviews(self):
        private, order, deadline = self.setup_handoff()
        lock = private / '.git/shallow.lock'
        lock.write_text('owned by previous fetch\n')
        with self.assertRaises(subprocess.CalledProcessError):
            writer.fetch_refs(private, [writer.MAIN])
        grant = self.root / 'writer-publisher-ready'
        grant.write_text(str(deadline))
        publisher = writer.Publisher(self.root, order, private, self.github, deadline,
                                     self.root / 'main.lock', self.read, lambda: True, None)
        with (patch.object(writer, 'store', return_value='t'),
              patch.object(writer, 'current_plan', return_value=None),
              patch.object(writer, 'waiting', return_value=self.rows),
              patch.object(writer, 'give_back_lane_rows'),  # (a store that answers 't' to everything holds no lane row)
              patch.object(writer, 'return_to_review') as returned):
            self.assertTrue(writer.replace_locked_checkout(self.root, private, deadline))
            self.assertFalse(grant.exists())
            self.assertFalse(writer.replace_locked_checkout(self.root, private, deadline))
            publisher.tick()
            returned.assert_called_once_with(self.root, self.rows)
        self.assertEqual(lock.read_text(), 'owned by previous fetch\n')
        self.assertEqual(writer.remote_tips(private), self.tips)

    def test_locked_checkout_keeps_a_staged_push_fenced_after_expiry(self):
        private, _, _ = self.setup_handoff()
        (private / '.git/shallow.lock').touch()
        with (patch.object(writer, 'store', return_value='t'),
              patch.object(writer, 'current_plan', return_value={'main_after': self.main})):
            self.assertTrue(writer.replace_locked_checkout(self.root, private, 0))
        self.assertTrue((self.root / 'writer-block-main').exists())

    def test_index_lock_before_the_first_push_closes_admission(self):
        private, _, deadline = self.setup_handoff()
        grant = self.root / 'writer-publisher-ready'
        grant.write_text(str(deadline))
        lock = private / '.git/index.lock'
        lock.touch()
        with (patch.object(writer, 'store', return_value='t'),
              patch.object(writer, 'current_plan', return_value=None)):
            self.assertTrue(writer.replace_locked_checkout(self.root, private, deadline))
            self.assertFalse(writer.replace_locked_checkout(self.root, private, deadline))
        self.assertFalse(grant.exists())
        self.assertTrue(lock.exists())
        self.assertEqual(writer.remote_tips(private), self.tips)

    def test_unknown_older_turn_and_diff_cannot_authorize_a_plan(self):
        self.assertIsNone(writer.prepare(self.repo, self.github, self.tips, self.rows, self.read,
                                         lambda row: False, {}, self.root))
        (self.repo / 'data/catalog.json').write_text('{}')
        with self.assertRaisesRegex(ValueError, 'clean checkout'):
            self.prepare()

    def test_one_hour_control_obeys_merge_expiry_order_and_runner_deadline(self):
        _, _, deadline = self.setup_handoff()
        shared = self.root / 'base/.github'
        flag = shared / 'merger-dedicated-writer'
        flag.write_text('use 16 pr-37 32\n')
        cache = self.root / 'writer-pr-37.until'
        self.assertIsNone(writer.control(self.root, deadline))
        cache.write_text(f'{deadline + 60}\n')
        self.assertEqual(writer.control(self.root, deadline - 10), (32, deadline - 10))
        self.assertEqual(writer.control(self.root, deadline + 90), (32, deadline))
        cache.write_text(f'{deadline - 30}\n')
        self.assertEqual(writer.control(self.root, deadline), (32, deadline - 30))
        with patch.object(writer.time, 'time', return_value=deadline - 30):
            self.assertIsNone(writer.control(self.root, deadline))
        flag.unlink()
        self.assertIsNone(writer.control(self.root, deadline))

    def test_disabling_git_writer_stops_durable_admission_and_publication(self):
        _, _, deadline = self.setup_handoff()
        self.assertEqual(writer.control(self.root, deadline), (32, deadline))
        self.git('rm', '-q', 'tools/merge_by_git')
        self.git('commit', '-qm', 'disable git writer')
        self.tips[writer.MAIN] = self.main = self.git('rev-parse', 'HEAD')
        self.assertIsNone(writer.control(self.root, deadline))
        plan = {f'{name}_{phase}': self.tips[ref] for name, ref in
                (('main', writer.MAIN), ('journal', writer.JOURNAL), ('owner', writer.OWNER))
                for phase in ('before', 'after')}
        with patch.object(writer, 'store') as store:
            self.assertFalse(writer.publish(self.repo, self.github, plan, self.rows, self.root,
                                            self.read, lambda row: True))
        store.assert_not_called()

    def test_ordinary_turn_blocks_only_its_own_file(self):
        _, order, _ = self.setup_handoff()
        older = order / '0001.lock'
        older.touch()
        older.with_suffix('.lock.row').write_text('80.1\n')
        older.with_suffix('.lock.path').write_text('proofs/known2.lean\n')
        pr_dir = self.root / 'review-rows/.pr'
        pr_dir.mkdir()
        (pr_dir / '80.1').write_text('1\n')
        (pr_dir.parent / '80.1').write_text(f"80\t{'a'*40}\t1\turl\ttime\tsuccess\tcheck-proof #1\n")
        blockers = writer.writer_blockers(self.root, order, [])
        self.assertFalse(writer.writer_turn_clear(blockers, 2, 'proofs/known2.lean'))
        self.assertTrue(writer.writer_turn_clear(blockers, 2, 'proofs/known3.lean'))
        self.assertEqual(writer.scan_candidates(self.rows, 2, blockers, set()),
                         ([self.rows[0], self.rows[2]], 3, 1, 'full'))
        older.with_suffix('.lock.path').unlink()
        blockers = writer.writer_blockers(self.root, order, [])
        self.assertFalse(writer.writer_turn_clear(blockers, 2, 'proofs/known3.lean'))

    def test_scan_fills_past_blocked_files_and_preserves_first_sibling(self):
        rows = [dict(pr=n, head=f'{n:040x}', path=f'proofs/{n}.lean') for n in range(1, 66)]
        blocked = [WriterTurn(0, row['path']) for row in rows[:31]]
        deferred = {writer.Revision(rows[31]['pr'], rows[31]['head'])}
        rows.insert(32, dict(pr=100, head='a' * 40, path=rows[31]['path']))
        self.assertEqual(writer.scan_candidates(rows, 32, blocked, deferred),
                         (rows[33:65], 65, 32, 'full'))
        self.assertEqual(writer.scan_candidates(rows[:36], 32, blocked, deferred),
                         (rows[33:36], 36, 32, 'queue-exhausted'))
        with patch.object(writer, 'SCAN_LIMIT', 35):
            self.assertEqual(writer.scan_candidates(rows, 32, blocked, deferred),
                             (rows[33:35], 35, 32, 'scan-limit'))

    def test_unknown_older_reviews_only_reserve_files_their_exact_heads_can_contain(self):
        _, order, _ = self.setup_handoff()
        prior = self.rows[0]
        journal = self.root / 'review-rows'
        row = f"51\t{prior['head']}\t1\turl\ttime\tsuccess\tlegacy"
        (journal / '51.1').write_text(row + '\n')
        lease = order / '0001.lock'
        lease.touch()
        Path(str(lease) + '.row').write_text('51.1\n')
        lookup = {}
        def read(repo, pairs):
            self.assertEqual(repo, self.github)
            return {(head, path): bool(self.git('ls-tree', head, '--', path)) for head, path in pairs}
        for source in ('live', 'saved'):
            turns = writer.writer_blockers(self.root, order, [])
            self.assertEqual(turns, [WriterTurn(0, '', '51.1', prior['head'], source)])
            self.assertFalse(writer.writer_turn_clear(turns, 12, self.rows[1]['path']))
            writer.writer_paths.refresh(self.github, turns, self.rows, lookup, read)
            trace = []
            selected, _, blocked, _ = writer.scan_candidates(self.rows, 32, turns, set(), lookup, trace)
            self.assertEqual(selected, self.rows[1:])
            self.assertEqual(blocked, 1)
            self.assertTrue(all(r['before']['key'] == '51.1' for r in trace))
            self.assertEqual([r['result'] for r in trace], ['order', 'selected', 'selected'])
            self.assertFalse(writer.writer_turn_clear(turns, 12, prior['path'], lookup))
            lease.unlink(missing_ok=True)
        pending = [dict(queue_row=row)]
        self.assertEqual(writer.writer_blockers(self.root, order, pending), [])
        # A new predecessor appearing at the final locked check cannot reuse evidence for an older head.
        self.assertFalse(writer.writer_turn_clear([WriterTurn(0, '', '52.1', self.rows[2]['head'])],
                                                  12, self.rows[1]['path'], lookup))

    def test_return_to_review_keeps_the_dispatchers_later_form_of_a_returned_review(self):
        # Warm-restore round 2: return_to_review runs while the merger's dispatcher can rewrite review-rows/<key>
        # (merger_order.sh save_merger_turn, which takes no lock the publisher holds). A file that is another queue form
        # of the same review (same run id, head and attempt: a later url/time, the ranking's mode field) no longer stalls
        # the return: it is kept as it is (not rewritten under a concurrent writer) and logged, the turn is written and
        # the store is told. Another review in that file is still refused before the store is told anything.
        (self.root / 'review-rows').mkdir()
        head = self.rows[0]['head']
        stored = f'101\t{head}\t1\turl\t2026-12-18T14:00:00Z\tsuccess\tÉtude d’un lemme'
        row = dict(self.rows[0], queue_row=stored)
        live = self.root / 'review-rows/101.1'
        sent = []

        def store(sql):
            sent.append(sql)
            return 't'

        later = f'101\t{head}\t1\turl2\t2026-12-18T14:40:00Z\tsuccess\tÉtude d’un lemme\tnew\n'
        live.write_text(later, encoding='utf-8')
        from contextlib import redirect_stderr, redirect_stdout
        from io import StringIO
        with patch.object(writer, 'store', side_effect=store), redirect_stderr(StringIO()) as err, \
                redirect_stdout(StringIO()):
            writer.return_to_review(self.root, [row], 'test')
        self.assertEqual(live.read_text(encoding='utf-8'), later)
        self.assertEqual((self.root / 'writer-turns/101.1').read_text(), f"1\t{row['path']}\n")
        self.assertIn('review row 101.1 kept: the dispatcher holds a later queue form of it', err.getvalue())
        self.assertEqual(len(sent), 1)
        self.assertIn('merger_handoff.return_to_review(ARRAY[1]::bigint[])', sent[0])
        foreign = f"101\t{self.rows[1]['head']}\t1\turl\ttime\tsuccess\tother\n"
        live.write_text(foreign)
        sent.clear()
        with patch.object(writer, 'store', side_effect=store):
            with self.assertRaisesRegex(ValueError, 'saved queue row disagree'):
                writer.return_to_review(self.root, [row], 'test')
        self.assertEqual((live.read_text(), sent), (foreign, []))

    def test_live_batch_verdict_releases_other_problems_before_the_exact_file_is_known(self):
        _, order, _ = self.setup_handoff()
        lease = order / '0001.lock'
        lease.write_text(json.dumps(dict(verdict='accepted', problem='mo-first')))
        Path(str(lease) + '.row').write_text('51.1\n')
        (self.root / 'review-rows' / '51.1').write_text(f"51\t{'a'*40}\t1\turl\ttime\tsuccess\tlegacy\n")
        turns = writer.writer_blockers(self.root, order, [])
        others = [dict(pr=n, head=f'{n:040x}', path=f'proofs/other-{n}.lean') for n in range(1, 64)]
        siblings = [dict(pr=64+i, head='b'*40, path=f'{folder}/mo-first.lean')
                    for i, folder in enumerate(('proofs', 'statements', 'reductions'))]
        trace = []
        selected, _, blocked, _ = writer.scan_candidates(others+siblings, 100, turns, set(), trace=trace)
        self.assertEqual((selected, blocked), (others, 3))
        self.assertTrue(all(r['before'] and not r['after'] for r in trace[:63]))
        writer.writer_paths.refresh(self.github, turns, others, {}, lambda *_: self.fail('unnecessary GitHub read'))
        # Re-read live leases just as the final publication does. A different
        # or unreadable acceptance cannot inherit the earlier worker's scope.
        lease.write_text('{"verdict":"accepted","problem":')
        turns = writer.writer_blockers(self.root, order, [])
        self.assertFalse(any(writer.writer_turn_clear(turns, r['pr'], r['path']) for r in others))
        Path(str(lease) + '.path').write_text('proofs/mo-first.lean\n')
        turns = writer.writer_blockers(self.root, order, [])
        self.assertFalse(writer.writer_turn_clear(turns, 100, siblings[0]['path']))
        self.assertTrue(writer.writer_turn_clear(turns, 100, siblings[1]['path']))

    def test_absence_needs_the_requested_repository_commit_and_an_explicit_path_response(self):
        head, path = self.rows[0]['head'], self.rows[1]['path']
        head_data = {'__typename': 'Commit', 'oid': head}
        data = dict(nameWithOwner=self.github, h0=head_data, f0=None)
        parse = lambda response: writer.writer_paths.parse_files(self.github, [(head, path)], {head:'h0'}, response)
        self.assertEqual(parse({'data': {'repository': data}}), {(head,path):False})
        for invalid in (dict(data,nameWithOwner='other/repo'), dict(data,h0=None),
                        dict(data,h0={'__typename':'Commit','oid':'0'*40}), dict(data,f0={}),
                        {k:v for k,v in data.items() if k!='f0'}):
            self.assertEqual(parse({'data':{'repository':invalid}}), {})
        self.assertEqual(parse({'data':{'repository':data},'errors':[{'type':'RATE_LIMITED'}]}), {})
        self.assertEqual(parse({'data':{'repository':dict(data,f0={'oid':'a'*40})}}), {(head,path):True})

    def test_failed_final_members_leave_other_files_publishable(self):
        private, order, deadline = self.setup_handoff()
        calls = []

        def read(members):
            calls.append([member.pr for member in members])
            if len(calls) == 2:
                changed = self.read(members, missing=1)
                changed['data']['repository']['p2']['headRefOid'] = 'a' * 40
                return changed
            return self.read(members)

        publisher = writer.Publisher(self.root, order, private, self.github, deadline,
                                     self.root / 'main.lock', read, lambda: True, None)
        with (patch.object(writer, 'store', return_value='t'),
              patch.object(writer, 'current_plan', return_value=None),
              patch.object(writer, 'waiting', return_value=self.rows),
              patch.object(writer, 'give_back_lane_rows'),  # (a store that answers 't' to everything holds no lane row)
              patch.object(writer, 'restore_completed')):
            publisher.tick()
            fenced = writer.remote_tips(private)
            self.assertEqual(fenced[writer.MAIN], self.main)
            self.assertIsNone(fenced[writer.JOURNAL])
            self.assertEqual({member.pr for member in publisher.deferred}, {1, 2})
            publisher.tick()
        self.assertEqual(calls, [[1, 2, 3], [1, 2, 3], [3], [3]])
        after = writer.remote_tips(private)
        self.assertEqual(writer.git(private, 'diff', '--name-only', self.main, after[writer.MAIN]),
                         self.rows[2]['path'])

    @unittest.skipUnless(os.environ.get('OMA_TEST_WRITER_LIFECYCLE_DB') == '1', 'requires isolated Postgres fixture')
    def test_a_row_offered_again_on_the_035_store_does_not_inherit_its_fetch_wait(self):
        """035 offer() replaces a returned PR row in place (same id, new offered_at). A wait kept from its previous
        offer (a lost return reply, a restart) must not apply to the new one: keyed on (id, offered_at)."""
        if writer.store("SELECT to_regclass('merger_handoff.review_file') IS NOT NULL;") != 't':
            self.skipTest('migration 035 is not applied')

        def reset():
            writer.store('TRUNCATE merger_handoff.credit, merger_handoff.review_file, merger_handoff.attempt, '
                         'merger_handoff.review RESTART IDENTITY CASCADE;')
            writer.store('UPDATE merger_handoff.publisher SET attempted_at = NULL, settled_at = NULL, '
                         'admit_until = NULL;')
            writer.store('UPDATE merger_handoff.publisher_limits SET in_use = false;')
        reset()
        self.addCleanup(reset)
        private, order, deadline = self.setup_handoff()
        self.assertEqual(writer.store(f'SELECT merger_handoff.admission(to_timestamp({deadline}), true);'), 't')
        row = self.rows[0]
        request = dict(files=[dict(path=row['path'], blob=row['blob'], mode=row['mode'])], receipts=[],
                       parents=[row['head']], checked_base=row['checked_base'], policy_tree=row['policy_tree'],
                       queue_row=row['queue_row'])

        def offer():
            return writer_admission.offer(writer_admission.lane_request(
                'pr', str(row['pr']), row['head'], '2026-12-13T09:00:00Z', request))

        def sole():
            publisher = writer.SolePublisher(
                self.root, order, private, self.github, deadline, self.read, pool=writer.PreparePool(private, 0),
                heartbeat=writer.AdmissionHeartbeat(send=lambda until: None), clock=writer.PushClock(self.root / 'clock'),
                spacing=lambda: (30, 150), credit=lambda: None)
            self.addCleanup(publisher.heartbeat.stop)
            return publisher

        self.assertEqual(offer(), 'acknowledged')
        [first] = writer.frontier()
        self.assertTrue(first['offered_at'])
        publisher = sole()
        old = writer.wait_key(first)
        now = time.time()
        publisher.fetch_waits[old] = dict(pr=first['pr'], head=first['head'], first=now - writer.FETCH_DEFER_LIMIT - 1,
                                          last=now, misses=4, next=now)
        publisher.save_fetch_waits()
        # The row goes back to review; the reply is lost (the publisher still has its wait), then the re-review offers
        # the same head again: the store updates the same row.
        writer.return_to_review(self.root, [first], 'fetch-missing')
        self.assertEqual(offer(), 'acknowledged')
        [again] = writer.frontier()
        self.assertEqual((again['id'], again['head']), (first['id'], first['head']))
        self.assertNotEqual(again['offered_at'], first['offered_at'])
        # A restarted publisher loads the old wait, which does not apply to the new offer: nothing goes back.
        restarted = sole()
        self.assertEqual(list(restarted.fetch_waits), [old])
        restarted.frontier_rows = [again]
        with patch('sys.stdout', new_callable=__import__('io').StringIO):
            self.assertEqual(restarted.expire_fetch_waits([again]), [again])
        self.assertEqual(restarted.fetch_waits, {})
        self.assertEqual([row['id'] for row in writer.frontier()], [first['id']])   # Still undecided, in place.

    @unittest.skipUnless(os.environ.get('OMA_TEST_WRITER_LIFECYCLE_DB') == '1', 'requires isolated Postgres fixture')
    def test_process_replacement_after_lost_push_and_confirmation_reply(self):
        private, order, deadline = self.setup_handoff()
        from writer_admission import offer, review_state, snapshot

        def transport(*args):
            # While metadata and transport run, ordinary admission must wait.
            with writer.exclusive(self.root / 'writer-dispatch.lock') as acquired:
                self.assertFalse(acquired)
            writer.git(private, *args)
            raise subprocess.TimeoutExpired('git push', 35)

        def publisher(send, checkout=private):
            return writer.Publisher(self.root, order, checkout, self.github, deadline, self.root / 'main.lock',
                                    self.read, lambda: True, send)

        original = publisher(transport)
        original.tick()
        self.assertTrue((self.root / 'writer-publisher-ready').is_file())
        for row in self.rows:
            self.assertEqual(offer(row, 8), 'acknowledged')

        real_store = writer.store

        def missed_reply(sql):
            if 'merger_handoff.confirm(' in sql:
                raise RuntimeError('database reply unavailable')
            return real_store(sql)

        with patch.object(writer, 'store', side_effect=missed_reply):
            with self.assertRaisesRegex(RuntimeError, 'database reply unavailable'):
                original.tick()
        self.assertTrue((self.root / 'writer-block-main').exists())
        self.assertIsNotNone(writer.current_plan())
        self.assertFalse(list((self.root / 'done').glob('pr.*')))

        # The successor inspects the actual Git receipts before permitting a
        # second attempt or any ordinary writer to reuse the cooldown.
        lock = private / '.git/index.lock'
        lock.touch()
        with self.assertRaises(subprocess.CalledProcessError):
            writer.git(private, 'switch', '--quiet', '--detach', self.main)
        self.assertTrue(writer.replace_locked_checkout(self.root, private, deadline))
        self.assertTrue(lock.exists())
        replacement = self.root / 'replacement/base'
        shutil.copytree(self.repo, replacement)
        successor = publisher(lambda *_: self.fail('recovery opened transport'), replacement)
        successor.tick()
        self.assertIsNone(writer.current_plan())
        self.assertEqual(real_store('SELECT merger_handoff.cooled_down();'), 'f')
        self.assertTrue((self.root / 'writer-block-main').exists())
        self.assertEqual(len(list((self.root / 'done').glob('pr.*'))), 3)
        for row in self.rows:
            self.assertEqual(review_state(row['pr'], row['head']), 'merged')
        self.assertEqual(real_store('SELECT count(*) FROM merger_handoff.credit;'), '3')

        cold = self.root / 'cold-runner'
        (cold / 'done').mkdir(parents=True)
        (cold / 'review-rows').mkdir()
        snapshot(cold, restore=True)
        self.assertEqual(len(list((cold / 'done').glob('pr.*'))), 3)
        self.assertFalse(list((cold / 'review-rows').iterdir()))

        extra = self.rows[0] | {'pr': 5, 'queue_row': self.rows[0]['queue_row'].replace('101\t', '105\t', 1)}
        writer.admission(self.root, deadline)
        self.assertEqual(offer(extra, 8), 'acknowledged')
        real_store("UPDATE merger_handoff.publisher SET settled_at = now() - interval '2 minutes', attempted_at = NULL;")
        (self.root / 'base/.github/merger-dedicated-writer').unlink()
        successor.tick()
        self.assertFalse((self.root / 'writer-publisher-ready').exists())
        self.assertFalse((self.root / 'writer-block-main').exists())
        self.assertEqual(review_state(5, extra['head'], extra['path']), 'ordinary')
        self.assertEqual((self.root / 'review-rows/105.1').read_text(), extra['queue_row'] + '\n')
        snapshot(cold, restore=True)
        self.assertEqual((cold / 'review-rows/105.1').read_text(), extra['queue_row'] + '\n')
        self.assertEqual((cold / 'writer-turns/105.1').read_text(), f"5\t{extra['path']}\n")
        from writer_admission import verify_teardown
        from merger_turn import checkpoint

        saved = self.root / 'stopped-checkpoint'
        saved.mkdir()
        (saved / 'queue.tsv').touch()
        (saved / 'done.list').write_text(''.join(f'{p.name}\n' for p in (cold / 'done').iterdir()))
        checkpoint(cold / 'review-rows', saved)
        self.assertIn('credits have not settled', verify_teardown(saved))
        real_store('UPDATE merger_handoff.credit SET acknowledged_at = now();')
        (saved / 'writer-turns.tsv').write_text('')
        self.assertIn('filing-order claim for PR #5', verify_teardown(saved))
        checkpoint(cold / 'review-rows', saved)
        self.assertIsNone(verify_teardown(saved))


# --- PB3: the sole publisher (.github/merger-publisher use) --------------------------------------------------------
# The durable store is stubbed at the Python boundary (store): FakeHandoff answers the SQL the publisher sends with the
# semantics migration 035 must give it (PB3-CHANGES.md, "needs from 035"). Git, the remote and the checks are real.
import re as _re
import threading as _threading
from datetime import datetime, timezone
import writer_admission

GIT_VERSION = tuple(int(part) for part in _re.findall(r'\d+', subprocess.check_output(['git', '--version'], text=True))[:2])


def compat_local_commits(repo, oids):
    # git < 2.44 has no --no-lazy-fetch (the runners have a newer git). Same answer for these non-partial clones.
    ordered = sorted(oids)
    if not ordered:
        return set()
    records = writer.git(repo, 'cat-file', '--batch-check=%(objectname) %(objecttype)',
                         data='\n'.join(ordered) + '\n').splitlines()
    return {oid for oid, record in zip(ordered, records, strict=True) if record == f'{oid} commit'}


def _literals(sql):
    return [bytes.fromhex(value).decode() for value in _re.findall(r"decode\('([0-9a-f]*)', 'hex'\)", sql)]


class FakeHandoff:
    """merger_handoff after migration 035, at the Python boundary."""

    def __init__(self):
        self.rows, self.attempt, self.admit_until = {}, None, None
        self.attempted_at = self.settled_at = None
        self.credits = []
        self.lock = _threading.Lock()
        self.sql = []

    def admission(self, until):
        with self.lock:
            self.admit_until = until

    def admitting(self, at=None):
        return self.admit_until is not None and self.admit_until > (at or time.time())

    def offer(self, row, filing_at):
        with self.lock:
            existing = self.rows.get(row['id'])
            if existing is not None:
                return existing['disposition'] or 'acknowledged'
            if not self.admitting():
                return 'closed'
            self.rows[row['id']] = dict(row, lane='pr', ref_key=str(row['pr']), filing_at=filing_at, disposition=None,
                                        offered_at=datetime.now(timezone.utc).isoformat())
            return 'acknowledged'

    def undecided(self):
        return sorted((r for r in self.rows.values() if r['disposition'] is None), key=lambda r: (r['filing_at'], r['id']))

    def __call__(self, sql):
        with self.lock:
            self.sql.append(sql)
            if 'merger_handoff.admission(NULL)' in sql:
                self.admit_until = None
                return 't'
            if match := _re.search(r'merger_handoff\.admission\(to_timestamp\((\d+)\)(, true)?\)', sql):
                self.admit_until = int(match[1])
                return 't'
            if 'merger_handoff.frontier_by_lane(' in sql:
                seen, out = set(), []
                for row in self.undecided():
                    if row['path'] not in seen:
                        seen.add(row['path'])
                        out.append(json.dumps({k: v for k, v in row.items() if k != 'disposition'}))
                return '\n'.join(out)
            if 'FROM merger_handoff.attempt' in sql:
                return json.dumps(self.attempt) if self.attempt else ''
            if 'merger_handoff.stage(' in sql:
                plan = json.loads(_literals(sql)[0])
                gap = int(_re.search(r'::jsonb, (\d+)\)', sql)[1])
                now = time.time()
                if self.attempt or (self.attempted_at and self.attempted_at + gap > now):
                    return 'f'
                if any(self.rows[m['id']]['disposition'] is not None for m in plan['members']):
                    return 'f'
                self.attempt, self.attempted_at = plan, now
                return 't'
            if 'merger_handoff.confirm(' in sql:
                main, journal = _literals(sql)
                if not self.attempt or (self.attempt['main_after'], self.attempt['journal_after']) != (main, journal):
                    return 'f'
                for member in self.attempt['members']:
                    self.rows[member['id']]['disposition'] = 'merged'
                    self.credits.append((member['id'], member['merge']))
                self.attempt, self.settled_at = None, time.time()
                return 't'
            if 'merger_handoff.return_to_review(' in sql:
                if self.attempt:
                    return 'f'
                for number in _re.search(r'ARRAY\[([0-9,]*)\]', sql)[1].split(','):
                    if self.rows.get(int(number), {}).get('disposition', 'x') is None:
                        self.rows[int(number)]['disposition'] = 'retry'
                return 't'
            if 'merger_handoff.completed()' in sql:
                merges = dict(self.credits)
                return '\n'.join(json.dumps(dict(pr=r['pr'], head=r['head'], merge=merges[r['id']],
                                                 queue_row=r['queue_row']))
                                 for r in self.rows.values() if r['id'] in merges)
            if 'merger_handoff.waiting()' in sql:
                return '\n'.join(json.dumps(r) for r in self.undecided())
            if 'merger_handoff.return_lane(' in sql:
                for number in _re.search(r'ARRAY\[([0-9,]*)\]', sql)[1].split(','):
                    if self.rows.get(int(number), {}).get('disposition', 'x') is None:
                        self.rows[int(number)]['disposition'] = 'returned'
                return 't'
            if 'merger_handoff.release_fenced(' in sql:
                self.attempt = None
                return 't'
            if "WHERE lane = 'site'" in sql:  # The staging sweep's gate: the store's record of [site] rows.
                return 't' if any(r.get('lane') == 'site' for r in self.rows.values()) else 'f'
        raise AssertionError(f'unexpected SQL: {sql}')


class SolePublisherTest(PublisherTest):

    def setUp(self):
        super().setUp()
        self.fake = FakeHandoff()
        for name, target in (('store', self.fake),):
            for module in (writer, writer_admission):
                patcher = patch.object(module, name, target)
                patcher.start()
                self.addCleanup(patcher.stop)
        if GIT_VERSION < (2, 44):
            patcher = patch.object(writer, 'local_commits', compat_local_commits)
            patcher.start()
            self.addCleanup(patcher.stop)

    def use(self, deadline, text=None):
        (self.root / 'base/.github/merger-publisher').write_text(text or f'use {deadline}\n')

    def wait(self, row_id):
        """The fetch wait key of a stored row (its id and offer)."""
        return writer.wait_key(self.fake.rows[row_id])

    def live_read(self, members, missing=None):
        reply = self.read(members, missing)
        main = writer.git(self.root, 'ls-remote', self.remote.as_uri(), writer.MAIN).split()[0]
        reply['data']['repository']['ref']['target']['oid'] = main
        return reply

    def sole(self, private, order, deadline, **options):
        return writer.SolePublisher(
            self.root, order, private, self.github, deadline, options.pop('read', self.live_read),
            transport=options.pop('transport', lambda *args: writer.git(private, *args, timeout=150)),
            pool=options.pop('pool', writer.PreparePool(private, 0)),
            heartbeat=options.pop('heartbeat', writer.AdmissionHeartbeat(send=self.fake.admission)),
            clock=writer.PushClock(self.root / 'clock'), spacing=lambda: (30, 150), credit=lambda: None, **options)

    def offer(self, row, minute=0):
        return self.fake.offer(row, f'2026-12-13T10:{minute:02d}:00+00:00')

    def spacing(self, function, workspace=None):
        return subprocess.run(['bash', '-c', f'source "$1" && {function}', '_', TOOLS / 'merger_spacing.sh'],
                              cwd=self.root / 'slot', env=dict(os.environ, GITHUB_WORKSPACE=str(workspace or self.root)),
                              capture_output=True, text=True).returncode

    def test_the_publisher_refuses_to_start_unless_its_landings_carry_the_lanes_line(self):
        # Round 8: the lanes decide ownership by the Published-by line alone (a commit without it is a lane's own:
        # credited with no store settle), so the publisher refuses to start (no admission, nothing staged) unless every
        # landing it builds ends with that line and the lanes' copy of it is the same.
        self.assertIsNone(writer.published_by_guard())
        for message in ('[batch] 1 files from @a (#1)\n\nbody', f'x\n{writer.PUBLISHED_BY}\nmore\n'):
            built = writer.landing_message(message).splitlines()
            self.assertEqual((built[-1], built.count(writer.PUBLISHED_BY)), (writer.PUBLISHED_BY, 1))
        other = self.root / 'other'
        (other / 'tools').mkdir(parents=True)
        (other / 'tools/batch_lib.sh').write_text('PUBLISHED_BY="Published-by: someone-else"\n')
        self.assertIn('differs', writer.published_by_guard(other))
        private, order, deadline = self.setup_handoff()
        self.use(deadline)
        opened = []
        publisher = self.sole(private, order, deadline, heartbeat=writer.AdmissionHeartbeat(send=lambda *a: opened.append(a)))
        with patch.object(writer, 'landing_message', lambda message: message):
            with self.assertRaisesRegex(RuntimeError, 'refused to start'):
                publisher.run()
        self.assertEqual(opened, [])
        self.assertFalse((self.root / 'writer-block-main').exists())

    def test_no_ordinary_push_while_use_is_on(self):
        private, order, deadline = self.setup_handoff()  # The dedicated writer's control is on too.
        (self.root / 'slot').mkdir()
        self.assertEqual(self.spacing('merger_publisher_use'), 1)
        self.use(deadline)
        self.assertEqual(writer.publisher_control(self.root, deadline), (60, deadline))
        self.assertIsNone(writer.control(self.root, deadline))  # The dedicated writer yields.
        self.assertEqual(self.spacing('merger_publisher_use'), 0)
        # Writer files no longer gate the clock (merger_spacing.sh ignores them under use).
        (self.root / 'writer-block-main').touch()
        clock = self.root / 'ordinary-clock'
        clock.write_text(f'{int(time.time()) - 600}\n')
        with patch.dict(os.environ, OMA_WRITER_CLOCK=str(clock)):
            self.assertEqual(self.spacing('OMA_WRITER_SPACING=1 writer_pacing_ready'), 0)
        # C1e: a width of 1-200 is use (61 and 200 too, which were off before C1e); a leading zero and 0 are off.
        # Round 1: a wider one (201) is use too, clamped to 200 (forward compatible: never off, a second writer).
        for text, expected, width in ((f'shadow {deadline}\n', 1, None), (f'off {deadline}\n', 1, None),
                                      ('use 1000000000\n', 1, None), (f'use {deadline} 201\n', 0, 200),
                                      (f'use {deadline} 060\n', 1, None), (f'use {deadline} 0\n', 1, None),
                                      (f'use {deadline} 61\n', 0, 61), (f'use {deadline} 200\n', 0, 200),
                                      (f'use {deadline} 40\n', 0, 40)):
            self.use(deadline, text)
            self.assertEqual(self.spacing('merger_publisher_use'), expected, text)
            self.assertEqual(writer.publisher_control(self.root, deadline),
                             (width, deadline) if expected == 0 else None, text)
        self.use(deadline)
        for row in self.rows:
            self.fake.rows[row['id']] = dict(row, lane='pr', ref_key=str(row['pr']), disposition=None,
                                             filing_at=f"2026-12-13T10:0{row['pr']}:00+00:00")
        # A dedicated-writer process still running at the switch only drains: no push, rows go back to review.
        legacy = writer.Publisher(self.root, order, private, self.github, deadline, self.root / 'main.lock',
                                  self.read, lambda: True, lambda *_: self.fail('ordinary transport while use is on'))
        legacy.tick()
        self.assertEqual(writer.remote_tips(private), self.tips)
        self.assertEqual({r['disposition'] for r in self.fake.rows.values()}, {'retry'})
        for row in self.fake.rows.values():
            row['disposition'] = None
        # The sole publisher lands all three as one 2-parent chain, with no writer coordination files.
        publisher = self.sole(private, order, deadline)
        publisher.heartbeat.open(deadline)
        publisher.observe()
        publisher.turn(60, 30, 150)
        publisher.heartbeat.stop()
        remote = writer.remote_tips(private)
        before = self.main
        merges = dict(self.fake.credits)
        self.assertEqual(sorted(merges), [1, 2, 3])
        for row in self.rows:
            self.assertEqual(writer.git(private, 'show', '-s', '--format=%P', merges[row['id']]),
                             f"{before} {row['head']}")
            before = merges[row['id']]
        self.assertEqual(remote[writer.MAIN], before)
        for name in writer.LEGACY_WRITER_FILES:
            self.assertFalse((self.root / name).exists(), name)
        start, end = publisher.clock.read()
        self.assertTrue(start <= end <= time.time())
        self.assertEqual(publisher.clock.due(30), start + 30)  # Start-based gap: the cool-down is gap - push time.
        self.assertEqual(len(list((self.root / 'done').glob('pr.*'))), 3)

    def test_admission_survives_a_300_second_turn(self):
        # Time scaled 1:200. Heartbeat every 60 s for a 15-minute window; the push takes 300 s.
        private, order, deadline = self.setup_handoff()
        self.use(deadline)
        scale = 1 / 200
        heartbeat = writer.AdmissionHeartbeat(interval=60 * scale, window=900 * scale, send=self.fake.admission)
        samples, offers = [], []

        def slow_push(*args):
            start = time.monotonic()
            while time.monotonic() - start < 300 * scale:
                samples.append(self.fake.admitting())
                if not offers and time.monotonic() - start > 250 * scale:
                    late = dict(self.rows[2], id=7)
                    offers.append(self.fake.offer(late, '2026-12-13T11:00:00+00:00'))
                time.sleep(0.01)
            writer.git(private, *args, timeout=150)

        for row in self.rows[:2]:
            self.assertEqual(self.offer(row), 'closed')  # Not yet admitting.
        publisher = self.sole(private, order, deadline, transport=slow_push, heartbeat=heartbeat)
        heartbeat.open(deadline)
        time.sleep(0.05)
        for row in self.rows[:2]:
            self.assertEqual(self.offer(row, row['pr']), 'acknowledged')
        publisher.observe()
        beats = heartbeat.beats
        publisher.turn(60, 30, 150)
        heartbeat.stop()
        self.assertTrue(samples and all(samples), 'admission lapsed during the turn')
        self.assertEqual(offers, ['acknowledged'])
        self.assertGreaterEqual(heartbeat.beats - beats, 4)
        self.assertEqual(sorted(dict(self.fake.credits)), [1, 2])

    def run_offer(self, status, slot):
        tool = slot / 'stub_admission.py'
        tool.write_text(
            'import json, os, shutil, sys\n'
            'action = sys.argv[1]\n'
            'if action == "inspect":\n'
            '    print(json.dumps(dict(pr=int(sys.argv[4]), head=sys.argv[5], path=sys.argv[6], mode=sys.argv[7],\n'
            '          checked_base="c"*40, policy_tree="d"*40, blob="e"*40, queue_row=open(sys.argv[3]).read().strip())))\n'
            'elif action == "offer-lane":\n'
            '    shutil.copy(sys.argv[6], "offered.json")\n'
            '    open("offer-args", "w").write(" ".join(sys.argv[1:6]))\n'
            '    status = os.environ["STUB_STATUS"]\n'
            '    sys.exit(1) if status == "error" else print(status)\n')
        env = dict(os.environ, PR='12', HEAD_SHA='a' * 40, FPATH='proofs/p12.lean', MODE='new', RELINT='relint.json',
                   OMA_ORDER_ROW=str(slot / 'review-rows/101.1'), OMA_WRITER_TURN=str(slot / 'writer-turns/101.1'),
                   PUBLISHER_ADMISSION_TOOL=str(tool), STUB_STATUS=status)
        for name in ('writer-pending.flag', 'offered.json', 'offer-args'):
            (slot / name).unlink(missing_ok=True)
        shutil.rmtree(slot / 'writer-turns', ignore_errors=True)
        return subprocess.run(['bash', '-c', 'source "$1" && publisher_offer', '_', TOOLS / 'publisher_offer.sh'],
                              cwd=slot, env=env, capture_output=True, text=True)

    def test_closed_offer_exits_75_and_keeps_the_row(self):
        slot = self.root / 'work_1'
        (slot / 'review-rows').mkdir(parents=True)
        row = f"101\t{'a' * 40}\t1\turl\ttime\tsuccess\tcheck-proof #12\n"
        (slot / 'review-rows/101.1').write_text(row)
        (slot / 'pr.json').write_text(json.dumps(dict(created_at='2026-12-13T09:30:00Z', draft=False)))
        for status in ('closed', 'full', 'retry', 'error', 'garbled'):
            with self.subTest(status=status):
                result = self.run_offer(status, slot)
                self.assertEqual(result.returncode, 75, result.stdout + result.stderr)
                self.assertIn('publisher offer deferred', result.stdout)
                self.assertEqual((slot / 'review-rows/101.1').read_text(), row)  # The row is kept ...
                self.assertEqual((slot / 'writer-turns/101.1').read_text(), '12\tproofs/p12.lean\n')  # ... with its turn.
                self.assertFalse((slot / 'writer-pending.flag').exists())
        for status, pending in (('acknowledged', True), ('conflict', True), ('merged', False)):
            with self.subTest(status=status):
                result = self.run_offer(status, slot)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertEqual((slot / 'writer-pending.flag').exists(), pending)
        self.assertEqual((slot / 'offer-args').read_text(), f"offer-lane pr 12 {'a' * 40} 2026-12-13T09:30:00Z")
        offered = json.loads((slot / 'offered.json').read_text())
        self.assertEqual((offered['files'], offered['receipts'], offered['parents']),
                         ([dict(path='proofs/p12.lean', blob='e' * 40, mode='new')], [], ['a' * 40]))
        self.assertEqual(offered['checked_base'], 'c' * 40)
        # The request is exactly what the real offer-lane accepts (track A's lane_request rejects unknown fields).
        writer_admission.lane_request('pr', '12', 'a' * 40, '2026-12-13T09:30:00Z', offered)
        # A missing filing time is a deferral too, never an exit 1.
        (slot / 'pr.json').write_text('{}')
        self.assertEqual(self.run_offer('acknowledged', slot).returncode, 75)
        # The dispatcher does not count the deferral against the row's retry back-off.
        self.assertIn('publisher offer deferred', (TOOLS / 'merger_loop.sh').read_text())

    def test_plan_stays_valid_across_turns(self):
        private, order, deadline = self.setup_handoff()
        self.use(deadline)
        self.fake.admission(deadline)
        publisher = self.sole(private, order, deadline)
        for row in self.rows[:2]:
            self.assertEqual(self.offer(row, row['pr']), 'acknowledged')
        with (patch.object(writer, 'inputs_match', wraps=writer.inputs_match) as checks,
              patch.object(writer, 'remote_tips', wraps=writer.remote_tips) as reads):
            publisher.observe()
            self.assertEqual(len(publisher.prepare(60)), 2)  # Between turns.
            self.assertEqual(checks.call_count, 2)
            reads.reset_mock()
            publisher.turn(60, 30, 150)
            self.assertEqual((checks.call_count, reads.call_count, publisher.rebuilds), (2, 1, 0))
            first = publisher.tips[writer.MAIN]
            self.assertEqual(writer.remote_tips(private)[writer.MAIN], first)
            # A new offer arrives; only it is checked, at the publisher's own new main, before the next turn.
            self.assertEqual(self.offer(self.rows[2], 3), 'acknowledged')
            self.assertEqual(len(publisher.prepare(60)), 1)
            self.assertEqual(checks.call_count, 3)
            reads.reset_mock()
            publisher.turn(60, 0, 150)  # Called directly: the push clock has already waited out the gap.
            self.assertEqual((checks.call_count, reads.call_count, publisher.rebuilds), (3, 1, 0))
        self.assertEqual(sorted(dict(self.fake.credits)), [1, 2, 3])
        second = writer.remote_tips(private)[writer.MAIN]
        self.assertEqual(writer.git(private, 'show', '-s', '--format=%P', second), f"{first} {self.rows[2]['head']}")
        # Only another writer moving main invalidates the plan.
        self.git('fetch', '-q', 'origin', writer.MAIN)
        other = self.git('commit-tree', 'FETCH_HEAD^{tree}', '-p', 'FETCH_HEAD', '-m', 'maintainer')
        self.git('push', '-q', 'origin', f'{other}:{writer.MAIN}')
        publisher.turn(60, 0, 150)
        self.assertEqual(publisher.rebuilds, 1)
        self.assertEqual(publisher.tips[writer.MAIN], other)

    def test_pool_prepare_equals_serial_prepare(self):
        private, order, deadline = self.setup_handoff()
        main = self.main
        wrong = dict(self.rows[0], id=9, blob='a' * 40)
        taken = dict(self.rows[1], id=10, mode='replace')  # Not on main: a replacement of nothing.
        rows = [*self.rows, wrong, taken]
        serial = writer.PreparePool(private, 0).check(main, rows)
        pool = writer.PreparePool(private, 2, id_cache=self.root / 'lint-ids')
        try:
            self.assertEqual(serial, [True, True, True, False, False])
            self.assertEqual(pool.check(main, rows), serial)
            self.assertEqual(pool.check(main, list(reversed(rows))), list(reversed(serial)))
            # Same selection through the publisher, pool or serial.
            self.use(deadline)
            self.fake.admission(deadline)
            for row in self.rows:
                self.offer(row, row['pr'])
            ready = {}
            for name, prepare_pool in (('serial', writer.PreparePool(private, 0)), ('pool', pool)):
                publisher = self.sole(private, order, deadline, pool=prepare_pool)
                publisher.owner = self.tips[writer.OWNER]
                publisher.tips = dict(self.tips)
                ready[name] = [row['id'] for row in publisher.prepare(60)]
            self.assertEqual(ready['pool'], ready['serial'])
            self.assertEqual(ready['serial'], [1, 2, 3])
        finally:
            pool.close()
        # Workers check in their own worktrees: the publisher's checkout is untouched.
        self.assertEqual(writer.git(private, '--no-optional-locks', 'status', '--porcelain', '--', 'proofs'), '')

    def test_step_keeps_its_own_clock_and_drains_when_the_control_goes(self):
        private, order, deadline = self.setup_handoff()
        self.use(deadline)
        publisher = self.sole(private, order, deadline)
        clock = publisher.clock
        clock.path.write_text(f'{int(time.time())}\n')  # Another writer's (or a restart's) stamp: end + gap.
        with patch.object(writer.publication_guard, 'planning_subset',
                          side_effect=lambda *_: self.fail('turn before the gap')):
            delay = publisher.step()  # Opens admission, observes, prepares between turns.
        self.assertTrue(0.5 <= delay <= 5)
        self.assertTrue(self.fake.admitting())
        for row in self.rows:
            self.offer(row, row['pr'])
        clock.path.write_text(f'{int(time.time()) - 31}\n')
        self.assertEqual(publisher.step(), 1)
        self.assertEqual(sorted(dict(self.fake.credits)), [1, 2, 3])
        start, end = clock.read()
        self.assertIsNotNone(start)
        # The next turn is due gap seconds after this push's start, whatever the push took.
        self.assertEqual(clock.due(30), max(start + 30, end))
        (self.root / 'base/.github/merger-publisher').unlink()
        late = dict(self.rows[0], id=8, pr=8, queue_row=self.rows[0]['queue_row'].replace('101\t', '108\t', 1))
        self.fake.rows[8] = dict(late, lane='pr', ref_key='8', filing_at='2026-12-13T11:00:00+00:00', disposition=None)
        self.assertIsNone(publisher.step())  # Drained.
        publisher.heartbeat.stop()
        self.assertFalse(self.fake.admitting())
        self.assertEqual(self.fake.rows[8]['disposition'], 'retry')
        self.assertEqual((self.root / 'review-rows/108.1').read_text(), late['queue_row'] + '\n')
        self.assertEqual((self.root / 'writer-turns/108.1').read_text(), f"8\t{late['path']}\n")

    def test_lost_confirm_reply_does_not_wedge_the_publisher(self):
        private, order, deadline = self.setup_handoff()
        self.use(deadline)
        self.fake.admission(deadline)
        publisher = self.sole(private, order, deadline)
        for row in self.rows[:2]:
            self.assertEqual(self.offer(row, row['pr']), 'acknowledged')
        publisher.observe()
        before = publisher.owner
        lost = []

        def lossy(sql):
            answer = self.fake(sql)
            if 'merger_handoff.confirm(' in sql and not lost:
                lost.append(answer)  # confirm() committed; its reply never arrives.
                raise RuntimeError('durable acknowledgement could not be confirmed')
            return answer

        with patch.object(writer, 'store', lossy):
            with self.assertRaises(RuntimeError):
                publisher.turn(60, 30, 150)
        publisher.tips = None  # As run() does after a deferral.
        self.assertEqual(lost, ['t'])
        self.assertIsNone(self.fake.attempt)
        remote = writer.remote_tips(private)
        self.assertNotEqual(remote[writer.OWNER], before)
        self.assertEqual(len(list((self.root / 'done').glob('pr.*'))), 0)
        # The next pass reconciles from main and the journal: no "lost ownership", the landing is settled.
        publisher.observe()
        self.assertEqual(publisher.owner, remote[writer.OWNER])
        self.assertIsNone(publisher.inflight)
        self.assertEqual(len(list((self.root / 'done').glob('pr.*'))), 2)
        self.assertEqual(self.offer(self.rows[2], 3), 'acknowledged')
        publisher.turn(60, 0, 150)
        self.assertEqual(sorted(dict(self.fake.credits)), [1, 2, 3])
        # Another writer's owner is still refused.
        self.git('fetch', '-q', 'origin', writer.OWNER)
        other = self.git('commit-tree', self.git('mktree', data=''), '-p', 'FETCH_HEAD', '-m', 'someone else')
        self.git('push', '-q', '-f', 'origin', f'{other}:{writer.OWNER}')
        with self.assertRaisesRegex(RuntimeError, 'lost ownership'):
            publisher.observe()

    def test_landed_statements_are_recorded_for_filed_early_before_the_reviews_are_done(self):
        # main's filed-early evidence (verdict_one.sh record_publication): a statement the sole publisher lands is
        # appended to publications.tsv with its own merge commit (same lock and format), before restore_completed marks
        # its review done; a landed proof is not recorded, and a torn tail is invalidated first.
        self.git('switch', '-q', '--detach', self.main)
        path = 'statements/s4.lean'
        (self.repo / 'statements').mkdir()
        (self.repo / path).write_text('import Mathlib\n')
        self.git('add', path)
        self.git('commit', '-qm', 'statement 4')
        head = self.git('rev-parse', 'HEAD')
        self.git('switch', '-q', 'main')
        self.rows.append(dict(self.rows[0], id=4, pr=4, head=head, path=path,
                              blob=self.git('rev-parse', f'{head}:{path}')))
        private, order, deadline = self.setup_handoff()
        torn = f'{int(time.time()) - 60}\t{"c" * 40}\tstatements/torn.lean'
        (self.root / 'publications.tsv').write_text(torn)
        self.use(deadline)
        self.fake.admission(deadline)
        publisher = self.sole(private, order, deadline)
        self.assertEqual(self.offer(self.rows[3], 0), 'acknowledged')
        self.assertEqual(self.offer(self.rows[0], 1), 'acknowledged')
        seen, real = [], writer.restore_completed

        def restore(root):
            seen.append((root / 'publications.tsv').read_text())
            return real(root)

        start = int(time.time())
        with patch.object(writer, 'restore_completed', restore), patch.object(writer, 'inputs_match', lambda *a: True):
            publisher.observe()
            publisher.turn(60, 30, 150)
        merges = dict(self.fake.credits)
        self.assertEqual(sorted(merges), [1, 4])
        written = (self.root / 'publications.tsv').read_text()
        self.assertTrue(written.startswith(torn + '\t\n'), written)
        stamp, merge, recorded = written[len(torn) + 2:].rstrip('\n').split('\t')
        self.assertEqual((merge, recorded), (merges[4], path))
        self.assertTrue(start <= int(stamp) <= time.time())
        self.assertEqual(written.count('\n'), 2)  # The proof's landing is not a publication.
        self.assertEqual(seen, [written])  # Recorded before the reviews were marked done.
        self.assertEqual(len(list((self.root / 'done').glob('pr.*'))), 2)
        # A landing that brings no statement or reduction writes nothing.
        self.assertEqual(writer.record_publications(self.root, private, dict(members=[dict(merge=merges[1])])), [])
        self.assertEqual((self.root / 'publications.tsv').read_text(), written)

    def test_filing_order_is_checked_again_right_before_the_push(self):
        private, order, deadline = self.setup_handoff()
        self.use(deadline)
        self.fake.admission(deadline)
        publisher = self.sole(private, order, deadline)
        for row in self.rows:
            self.assertEqual(self.offer(row, row['pr']), 'acknowledged')
        publisher.observe()
        late = self.rows[1]
        real = writer.publication_guard.planning_subset

        def older_review_appears(*args):
            # While the turn reads GitHub and builds the chain, an older ordinary review takes a planned path.
            (self.root / 'writer-turns').mkdir(exist_ok=True)
            (self.root / 'writer-turns/7.1').write_text(f"1\t{late['path']}\n")
            return real(*args)

        with patch.object(writer.publication_guard, 'planning_subset', side_effect=older_review_appears):
            publisher.turn(60, 30, 150)
        # The late row stays behind its older review; the turn builds the push again without it and lands the others
        # (round 3: the filing order and the eligibility read are the last steps, inside publish_chain).
        self.assertEqual(sorted(dict(self.fake.credits)), [1, 3])
        self.assertIsNone(self.fake.rows[2]['disposition'])
        self.assertNotIn(late['path'], writer.git(private, 'ls-tree', '-r', '--name-only',
                                                  writer.remote_tips(private)[writer.MAIN]))

    def test_idle_publisher_reads_the_remote_once_per_turn(self):
        private, order, deadline = self.setup_handoff()
        self.use(deadline)
        publisher = self.sole(private, order, deadline)
        with patch.object(writer, 'remote_tips', wraps=writer.remote_tips) as reads:
            delays = [publisher.step()]  # Observes (and fences), then one empty turn: its one ls-remote.
            first = reads.call_count
            delays += [publisher.step() for _ in range(20)]  # No rows at all: the publisher only waits.
            publisher.heartbeat.stop()
        # Then it sleeps toward the next turn, a gap later: no ls-remote on the passes in between (was one a second).
        self.assertEqual(reads.call_count, first, delays)
        self.assertTrue(all(delay >= 0.5 for delay in delays[1:]), delays)
        self.assertGreater(publisher.not_before, time.time() + 25)

    def test_switch_off_overrides_a_stale_slot_control_and_use_gates_api_merges(self):
        private, order, deadline = self.setup_handoff()
        slot = self.root / 'slot'
        (slot / 'base/.github').mkdir(parents=True)
        (slot / 'base/tools').mkdir()
        (slot / 'base/tools/merge_by_git').touch()
        (slot / 'base/.github/merger-publisher').write_text(f'use {deadline}\n')  # The slot's checkout is stale.
        self.use(deadline)
        self.assertEqual(self.spacing('merger_publisher_use'), 0)
        self.assertEqual(self.spacing('gh() { return 9; }; writer_api_merge pr merge 1'), 75)
        for text in (f'off {deadline}\n', None):
            if text:
                self.use(deadline, text)
            else:
                (self.root / 'base/.github/merger-publisher').unlink()
            self.assertEqual(self.spacing('merger_publisher_use'), 1, text)  # The dispatcher's copy decides.
            self.assertEqual(self.spacing('gh() { return 9; }; writer_api_merge pr merge 1'), 9, text)
        # Nor does a slot that sees use before its dispatcher start a second writer.
        (slot / 'base/.github/merger-publisher').write_text(f'use {deadline}\n')
        self.assertEqual(self.spacing('merger_publisher_use'), 1)
        # Without a dispatcher checkout the slot's own copy decides.
        self.assertEqual(self.spacing('merger_publisher_use', workspace=self.root / 'nowhere'), 0)
        # The backlog pass merges through the API: under use it does nothing at all (not even a listing).
        self.use(deadline)
        shutil.copy(TOOLS / 'merger_spacing.sh', self.root / 'base/tools/merger_spacing.sh')
        stub = self.root / 'bin'
        stub.mkdir()
        (stub / 'gh').write_text(f'#!/bin/sh\ntouch {self.root}/gh-called\nexit 1\n')
        (stub / 'gh').chmod(0o755)
        env = dict(os.environ, PATH=f"{stub}:{os.environ['PATH']}", GITHUB_WORKSPACE=str(self.root), REPO='o/r')
        result = subprocess.run(['bash', TOOLS / 'backlog_pass.sh'], cwd=self.root, env=env,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('backlog pass skipped', result.stdout)
        self.assertFalse((self.root / 'gh-called').exists())

    # --- fetch timeouts degrade the pass instead of ending it (sole publisher) ---------------------------------------

    def cold_publisher(self):
        """A sole publisher on a fresh shallow clone of main (no PR heads, no owner commit), its rows offered."""
        private, order, deadline = self.setup_handoff()
        cold = self.root / 'cold/base'   # (named base: group_commits.py works in <parent>/base, as on a runner)
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        self.use(deadline)
        self.fake.admission(deadline)
        for row in self.rows:
            self.assertEqual(self.offer(row, row['pr']), 'acknowledged')
        publisher = self.sole(cold, order, deadline)
        publisher.owner = self.tips[writer.OWNER]
        publisher.tips = dict(self.tips)
        self.cold_args = (order, deadline)
        return publisher, cold

    def slow_refs(self, *slow, lock=None):
        """fetch_refs that times out (as fetch_refs reports `timeout` exit 124) for any request naming one of `slow`."""
        real, calls = writer.fetch_refs, []

        def fetch(repo, refs, **options):
            calls.append(list(refs))
            if any(ref in slow for ref in refs):
                if lock is not None:
                    lock.touch()
                raise subprocess.TimeoutExpired(['git', 'fetch', *refs], options.get('timeout', 35))
            return real(repo, refs, **options)
        return fetch, calls

    def test_fetch_timeout_holds_back_only_its_rows_and_the_pass_goes_on(self):
        publisher, cold = self.cold_publisher()
        fetch, calls = self.slow_refs('refs/pull/1/head')
        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'FETCH_CHUNK', 1), patch.object(writer, 'fetch_refs', fetch),
              patch('sys.stdout', new_callable=__import__('io').StringIO) as out):
            ready = publisher.prepare(60)
        self.assertEqual([row['id'] for row in ready], [2, 3])
        # Not returned to review: GitHub was slow, nothing is wrong with the row. It waits, undecided, in its place.
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], [None, None, None])
        self.assertIn(writer.Revision(1, self.rows[0]['head']), publisher.deferred)
        # The tips went with the first chunk; when it timed out they were fetched alone, then the other chunks.
        self.assertEqual(calls, [[writer.OWNER, 'refs/pull/1/head'], [writer.OWNER], ['refs/pull/2/head'],
                                 ['refs/pull/3/head']])
        self.assertIn('fetch: 1 refs not fetched (timeout), 0 refused: 1 of 3 rows wait, 0 returned to review, '
                      '2 go on', out.getvalue())
        self.assertEqual((publisher.fetch_timeouts, publisher.fetch_refs_skipped, publisher.fetch_rows_returned),
                         (1, 1, 0))
        # The wait, its deadline and the backoff are kept on disk.
        kept = json.loads((self.root / writer.FETCH_WAITS).read_text())
        self.assertEqual([(item['pr'], item['head'], item['misses']) for item in kept['rows']],
                         [(1, self.rows[0]['head'], 1)])
        self.assertEqual(kept['backoff'], writer.FETCH_BACKOFF_MIN)
        # The rows that went on land on the next turn; the deferred row is not selected meanwhile.
        publisher.turn(60, 0, 150)
        self.assertEqual(sorted(dict(self.fake.credits)), [2, 3])
        self.assertIsNone(self.fake.rows[1]['disposition'])
        # Once its deferral and the backoff expire it is fetched again, and lands; its wait ends.
        publisher.deferred.clear()
        publisher.not_before = publisher.fetch_not_before = 0
        publisher.turn(60, 0, 150)
        self.assertEqual(sorted(dict(self.fake.credits)), [1, 2, 3])
        self.assertEqual(publisher.fetch_waits, {})
        self.assertEqual(json.loads((self.root / writer.FETCH_WAITS).read_text())['rows'], [])

    def test_a_row_never_fetched_goes_back_to_review_after_the_defer_limit(self):
        publisher, cold = self.cold_publisher()
        fetch, calls = self.slow_refs('refs/pull/1/head')
        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'FETCH_CHUNK', 1), patch.object(writer, 'fetch_refs', fetch),
              patch('sys.stdout', new_callable=__import__('io').StringIO) as out):
            publisher.prepare(60)
            self.assertIsNone(self.fake.rows[1]['disposition'])
            member = self.wait(1)
            publisher.fetch_waits[member]['first'] -= writer.FETCH_DEFER_LIMIT
            del calls[:]
            publisher.prepare(60)   # Still deferred: the deadline is processed all the same, before any fetch.
        self.assertEqual(self.fake.rows[1]['disposition'], 'retry')
        self.assertNotIn(['refs/pull/1/head'], calls)
        self.assertEqual(publisher.fetch_rows_returned, 1)
        self.assertNotIn(member, publisher.fetch_waits)
        self.assertIn('returned 1 checked reviews (fetch-missing)', out.getvalue())

    def test_repeated_misses_never_renew_the_wait_deadline(self):
        """Misses at t, t+1000 and t+2800: one deadline, t+900 (round 1 kept entries 1,800 s, then made a new one)."""
        publisher, cold = self.cold_publisher()
        fetch, _ = self.slow_refs('refs/pull/1/head')
        member = self.wait(1)

        def again(shift):
            entry = publisher.fetch_waits[member]
            for key in ('first', 'last', 'next'):
                entry[key] -= shift
            publisher.deferred.clear()
            publisher.fetch_not_before = 0
            publisher.fetch_budget = None
            publisher.prepare(60)

        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'FETCH_CHUNK', 1), patch.object(writer, 'fetch_refs', fetch),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            publisher.prepare(60)
            first = publisher.fetch_waits[member]['first']
            again(500)   # A second miss 500 s later: the same deadline, one more miss (a longer deferral).
            self.assertEqual(publisher.fetch_waits[member]['first'], first - 500)
            self.assertEqual(publisher.fetch_waits[member]['misses'], 2)
            self.assertGreaterEqual(publisher.fetch_waits[member]['next'] - time.time(),
                                    2 * writer.FETCH_DEFER_SECONDS - 5)
            self.assertIsNone(self.fake.rows[1]['disposition'])
            again(2300)  # Its last miss 2,300 s ago (over 1,800 s): still the same wait, now past its deadline.
        self.assertEqual(self.fake.rows[1]['disposition'], 'retry')
        self.assertNotIn(member, publisher.fetch_waits)

    def test_the_wait_deadline_survives_a_restart_and_a_failed_return(self):
        publisher, cold = self.cold_publisher()
        order, deadline = self.cold_args
        fetch, calls = self.slow_refs('refs/pull/1/head')
        member = self.wait(1)
        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'FETCH_CHUNK', 1), patch.object(writer, 'fetch_refs', fetch),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            publisher.prepare(60)
            entry = dict(publisher.fetch_waits[member])
            # A restart: the new process has the same wait (same deadline), its deferral and the backoff.
            restarted = self.sole(cold, order, deadline)
            restarted.owner, restarted.tips = publisher.owner, dict(publisher.tips)
            self.assertEqual(restarted.fetch_waits, {member: entry})
            self.assertIn(writer.Revision(1, self.rows[0]['head']), restarted.deferred)
            self.assertEqual(restarted.fetch_backoff, writer.FETCH_BACKOFF_MIN)
            self.assertGreater(restarted.fetch_not_before, time.time() + writer.FETCH_BACKOFF_MIN - 5)
            # Past its deadline the return is attempted first; the store does not confirm it: the wait stays.
            restarted.fetch_waits[member]['first'] -= writer.FETCH_DEFER_LIMIT
            del calls[:]
            with patch.object(writer, 'return_to_review', side_effect=RuntimeError('writer still owns')):
                with self.assertRaises(RuntimeError):
                    restarted.prepare(60)
            self.assertIn(member, restarted.fetch_waits)
            self.assertEqual(calls, [])   # Nothing fetched before the expired wait was settled.
            self.assertIn('"pr": 1', (self.root / writer.FETCH_WAITS).read_text())
            restarted.prepare(60)
        self.assertEqual(self.fake.rows[1]['disposition'], 'retry')
        self.assertNotIn(member, restarted.fetch_waits)
        self.assertNotIn('"pr": 1', (self.root / writer.FETCH_WAITS).read_text())

    def test_a_new_offer_of_the_same_row_starts_a_new_wait(self):
        """035 offer() updates a row offered again in place (same id): the wait is keyed on (id, offered_at)."""
        publisher, cold = self.cold_publisher()
        head = self.rows[0]['head']
        earlier = (1, '2026-12-13T09:00:00+00:00')   # Row 1's previous offer, its wait long past its deadline.
        publisher.fetch_waits[earlier] = dict(pr=1, head=head, first=time.time() - 2 * writer.FETCH_DEFER_LIMIT,
                                              last=time.time(), misses=3, next=time.time())
        publisher.fetch_waits[(9, 'x')] = dict(pr=9, head='f' * 40, first=0.0,
                                               last=time.time() - 2 * writer.FETCH_DEFER_LIMIT, misses=1, next=0.0)
        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'fetch_refs', side_effect=AssertionError('unexpected network'))):
            publisher.tips[writer.OWNER] = None
            publisher.fetch_not_before = time.time() + 60
            publisher.prepare(60)
        # Neither the previous offer's wait nor a stale one applies: both forgotten, nothing returned.
        self.assertEqual(self.fake.rows[1]['disposition'], None)
        self.assertEqual(sorted(publisher.fetch_waits), sorted(self.wait(n) for n in (1, 2, 3)))
        self.assertEqual(publisher.fetch_waits[self.wait(1)]['misses'], 0)   # Not tried (the backoff): no miss counted.
        self.assertGreater(publisher.fetch_waits[self.wait(1)]['first'], time.time() - 60)

    def test_kept_waits_are_checked_on_load_and_a_failed_save_leaves_no_temp_file(self):
        publisher, cold = self.cold_publisher()
        order, deadline = self.cold_args
        now, head = time.time(), self.rows[0]['head']
        good = dict(id=1, offered_at='a', pr=1, head=head, first=now - 10, last=now - 10, misses=1, next=now + 20)
        rows = [good, dict(good, id=2, last=now - 2 * writer.FETCH_DEFER_LIMIT),   # stale
                dict(good, id=3, first='NaN'), dict(good, id=4, next='Infinity'), dict(good, id=5, first=now + 99),
                dict(good, id=6, head='nope'), dict(good, id=7, misses='x')]
        for backoff, not_before, kept in ((60, now + 60, (60, now + 60)), ('NaN', 'NaN', (0, 0.0)),
                                          (60, 'Infinity', (0, 0.0))):
            (self.root / writer.FETCH_WAITS).write_text(json.dumps(dict(rows=rows, backoff=backoff,
                                                                        not_before=not_before, chunk=4)))
            loaded = self.sole(cold, order, deadline)
            # (r3) Age alone drops nothing: a wait whose row is still undecided keeps its deadline (the store decides).
            self.assertEqual(list(loaded.fetch_waits), [(1, 'a'), (2, 'a')])
            self.assertEqual((loaded.fetch_backoff, loaded.fetch_not_before, loaded.chunk()), kept + (4,))
        with (patch.object(writer.Path, 'replace', side_effect=OSError('disk full')),
              patch('sys.stdout', new_callable=__import__('io').StringIO) as out):
            loaded.fetch_backoff = 30
            loaded.save_fetch_waits()
        self.assertIn('could not keep the fetch waits (OSError)', out.getvalue())
        self.assertEqual([path.name for path in self.root.glob(f'.{writer.FETCH_WAITS}*')], [])

    def test_a_vanished_ref_goes_back_even_when_its_chunk_then_times_out(self):
        publisher, cold = self.cold_publisher()
        calls, real = [], writer.fetch_refs

        def fetch(repo, refs, **options):
            calls.append(list(refs))
            if 'refs/pull/1/head' in refs:
                raise subprocess.CalledProcessError(128, 'git fetch',
                                                    stderr="fatal: couldn't find remote ref refs/pull/1/head\n")
            if 'refs/pull/2/head' in refs:
                raise subprocess.TimeoutExpired(['git', 'fetch', *refs], 35)
            return real(repo, refs, **options)

        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'fetch_refs', fetch),
              patch('sys.stdout', new_callable=__import__('io').StringIO) as out):
            self.assertEqual(publisher.prepare(60), [])
        # One chunk: Git named the vanished ref, the rest was sent again and timed out; the tips then went alone.
        self.assertEqual(calls, [[writer.OWNER, 'refs/pull/1/head', 'refs/pull/2/head', 'refs/pull/3/head'],
                                 [writer.OWNER, 'refs/pull/2/head', 'refs/pull/3/head'], [writer.OWNER]])
        # The vanished ref's row goes back at once; the timeout's rows wait.
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], ['retry', None, None])
        self.assertEqual({entry['pr'] for entry in publisher.fetch_waits.values()}, {2, 3})
        self.assertIn('fetch: 2 refs not fetched (timeout), 1 refused: 2 of 3 rows wait, 1 returned to review',
                      out.getvalue())

    def test_only_a_ref_git_names_is_refused_every_other_error_is_transient(self):
        def error(text):
            return subprocess.CalledProcessError(128, 'git fetch', stderr=text)

        base = 'c' * 40
        self.assertEqual(writer.fetch_error(subprocess.TimeoutExpired('git fetch', 35)), 'timeout')
        self.assertEqual(writer.fetch_error(error('error: RPC failed; HTTP 429 curl 22 The requested URL returned '
                                                  'error: 429\n')), 'rate')
        self.assertEqual(writer.fetch_error(error('fatal: unable to access: The requested URL returned error: 502\n')),
                         'server')
        self.assertEqual(writer.fetch_error(error(b'remote: Too Many Requests\n')), 'rate')
        # The transport (resets, DNS, TLS, HTTP/2, an early EOF): transient, 'network' (never split ref by ref).
        for text in ('error: RPC failed; curl 56 Recv failure: Connection reset by peer\nfatal: early EOF\n',
                     "fatal: unable to access 'https://github.com/o/r/': Could not resolve host: github.com\n",
                     "fatal: unable to access: gnutls_handshake() failed: The TLS connection was non-properly "
                     "terminated.\n",
                     'error: RPC failed; curl 92 HTTP/2 stream 5 was not closed cleanly: INTERNAL_ERROR (err 2)\n',
                     'fatal: the remote end hung up unexpectedly\n'):
            self.assertEqual(writer.fetch_error(error(text), ['refs/pull/2/head', base]), 'network', text)
        # A 403 that is GitHub's secondary rate limit (or abuse detection) is a rate limit.
        for text in ('remote: You have exceeded a secondary rate limit.\nfatal: unable to access: The requested URL '
                     'returned error: 403\n', 'remote: abuse detection mechanism triggered\n'):
            self.assertEqual(writer.fetch_error(error(text)), 'rate', text)
        # Anything else that names no ref (a plain 403, a protocol error): transient 'error' (the chunk is split).
        for text in ('fatal: unable to access: The requested URL returned error: 403\n', 'fatal: protocol error\n',
                     # (named, but not one of the refs asked about)
                     f"fatal: remote error: upload-pack: not our ref {'e' * 40}\n", None):
            self.assertEqual(writer.fetch_error(error(text), ['refs/pull/2/head', base]), 'error', text)
        for text in ("fatal: couldn't find remote ref refs/pull/2/head\n",
                     f"fatal: remote error: upload-pack: not our ref {base}\n",
                     f"error: Server does not allow request for unadvertised object {base}\n"):
            self.assertEqual(writer.fetch_error(error(text), ['refs/pull/2/head', base]), 'refused', text)
            self.assertEqual(writer.fetch_error(error(text)), 'error', text)   # (no refs: nothing is named)
        self.assertEqual(writer.refused_refs(error(f'fatal: remote error: upload-pack: not our ref {base}\n'),
                                             ['refs/pull/1/head', base]), {base})

    def test_chunk_failures_skip_the_fallback_count_together_and_429_stops_the_turn(self):
        repo = self.root / 'cold'
        repo.mkdir()
        refs = {f'refs/pull/{n}/head' for n in range(1, 8)}
        refused = subprocess.CalledProcessError(128, 'git fetch', stderr='fatal: unable to access: '
                                                'The requested URL returned error: 429\n')
        busy = subprocess.CalledProcessError(128, 'git fetch', stderr='The requested URL returned error: 503\n')
        calls = []

        def run(failure, size=16, budget=None):
            del calls[:]

            def fetch(repo, requested, **options):
                calls.append(list(requested))
                if failure is not None:
                    raise failure
            with patch.object(writer, 'fetch_refs', side_effect=fetch):
                return writer.fetch_in_chunks(repo, [], refs, size, budget=budget)

        # HTTP 429 on a chunk: no single-ref fallback; every ref waits (none refused), the turn's fetches stop.
        budget = writer.FetchBudget(calls=8)
        outcome = run(refused, budget=budget)
        self.assertEqual(len(calls), 1)
        self.assertEqual((outcome.waiting, outcome.gone, outcome.failures), (refs, set(), ['rate']))
        self.assertEqual(budget.stopped, 'HTTP 429')
        self.assertFalse(budget.open())
        self.assertEqual(run(None, budget=budget).waiting, refs)   # The same turn: nothing is sent again.
        self.assertEqual(calls, [])
        # 5xx and timeouts count together toward FETCH_CHUNK_TIMEOUTS (never reset by a success in between).
        outcome = run(busy, size=2)
        self.assertEqual(len(calls), writer.FETCH_CHUNK_TIMEOUTS)
        self.assertEqual((outcome.waiting, outcome.failures), (refs, ['server'] * writer.FETCH_CHUNK_TIMEOUTS))
        self.assertEqual(outcome.attempted, set(sorted(refs)[:2 * writer.FETCH_CHUNK_TIMEOUTS]))
        state = {'n': 0}

        def flaky(repo, requested, **options):
            state['n'] += 1
            calls.append(list(requested))
            if state['n'] in (1, 3):
                raise subprocess.TimeoutExpired('git fetch', 35)
        del calls[:]
        with patch.object(writer, 'fetch_refs', side_effect=flaky):
            outcome = writer.fetch_in_chunks(repo, [], refs, 2)
        self.assertEqual(len(calls), 3)   # timeout, success, timeout: two failures end the pass.
        self.assertEqual(outcome.failures, ['timeout', 'timeout'])

    def test_named_refs_go_back_and_an_unnamed_error_waits_without_a_fallback(self):
        repo = self.root / 'cold'
        repo.mkdir()
        base = 'd' * 40
        refs = {f'refs/pull/{n}/head' for n in range(1, 8)} | {base}
        calls = []
        reset = subprocess.CalledProcessError(128, 'git fetch', stderr='error: RPC failed; curl 56 Recv failure: '
                                              'Connection reset by peer\nfatal: early EOF\n')

        def fetch(repo, requested, **options):
            calls.append(list(requested))
            if base in requested:
                raise subprocess.CalledProcessError(
                    128, 'git fetch', stderr=f'fatal: remote error: upload-pack: not our ref {base}\n')
            raise reset

        with patch.object(writer, 'fetch_refs', side_effect=fetch):
            outcome = writer.fetch_in_chunks(repo, [], refs, 16)
        # The named sha goes back at once; the reset connection names nothing: transient, no ref-by-ref fallback.
        self.assertEqual(len(calls), 2)
        self.assertEqual((outcome.gone, outcome.waiting, outcome.failures), ({base}, refs - {base}, ['network']))
        # One ref alone (a halved chunk) that fails without a name waits too; it is not returned.
        del calls[:]
        with patch.object(writer, 'fetch_refs', side_effect=fetch):
            outcome = writer.fetch_in_chunks(repo, [], {'refs/pull/1/head'}, 1)
        self.assertEqual((outcome.gone, outcome.waiting, outcome.attempted),
                         (set(), {'refs/pull/1/head'}, {'refs/pull/1/head'}))

    def test_named_refusals_are_sent_again_only_within_the_budget(self):
        repo = self.root / 'cold'
        repo.mkdir()
        refs = [f'refs/pull/{n}/head' for n in range(1, 5)]
        calls = []

        def fetch(repo, requested, **options):
            calls.append(list(requested))
            raise subprocess.CalledProcessError(128, 'git fetch',
                                                stderr=f"fatal: couldn't find remote ref {requested[0]}\n")

        with patch.object(writer, 'fetch_refs', side_effect=fetch):
            outcome = writer.fetch_in_chunks(repo, [], set(refs), 16, budget=writer.FetchBudget(calls=1))
            self.assertEqual(len(calls), 1)   # A 1-call budget: one fetch, the rest is not sent again now.
            self.assertEqual((outcome.gone, outcome.waiting, outcome.failures), ({refs[0]}, set(refs[1:]), []))
            del calls[:]
            outcome = writer.fetch_in_chunks(repo, [], set(refs), 16, budget=writer.FetchBudget(calls=8))
        self.assertEqual(len(calls), 3)       # Twice again at most; the rest waits for a later pass.
        self.assertEqual((outcome.gone, outcome.waiting), (set(refs[:3]), {refs[3]}))

    def test_fetch_in_chunks_keeps_one_fetch_when_the_refs_fit_and_raises_for_the_tips(self):
        repo = self.root / 'cold'
        repo.mkdir()
        with patch.object(writer, 'fetch_refs') as refs:
            outcome = writer.fetch_in_chunks(repo, [writer.MAIN], {'b', 'a'}, 16, wide=True)
            self.assertEqual((outcome.waiting, outcome.gone, outcome.failures, outcome.sent), (set(), set(), [], 1))
            refs.assert_called_once_with(repo, [writer.MAIN, 'a', 'b'], timeout=writer.scaled(35, 3))
            refs.reset_mock()
            self.assertEqual(writer.fetch_in_chunks(repo, [], set(), 16).sent, 0)
            refs.assert_not_called()
            writer.fetch_in_chunks(repo, [writer.MAIN], set(), 16)
            refs.assert_called_once_with(repo, [writer.MAIN])
        timeout = subprocess.TimeoutExpired('git fetch', 35)
        with patch.object(writer, 'fetch_refs', side_effect=timeout):
            with self.assertRaises(subprocess.TimeoutExpired):  # Without main's objects nothing can be prepared.
                writer.fetch_in_chunks(repo, [writer.MAIN], {'a'}, 16)
            with self.assertRaises(subprocess.TimeoutExpired):
                writer.fetch_in_chunks(repo, [writer.MAIN], set(), 16)
            outcome = writer.fetch_in_chunks(repo, [], {'a', 'b', 'c'}, 1)
        self.assertEqual((outcome.waiting, outcome.attempted), ({'a', 'b', 'c'}, {'a', 'b'}))

    def test_budget_order_and_one_fetch_per_ref_a_turn(self):
        repo = self.root / 'cold'
        repo.mkdir()
        calls = []
        refs = {'a', 'b', 'c', 'd', 'e'}
        with patch.object(writer, 'fetch_refs', side_effect=lambda repo, requested, **o: calls.append(requested)):
            budget = writer.FetchBudget(calls=2)
            # Refs that missed before go last (the caller's order): the same slow refs are not the first chunks.
            outcome = writer.fetch_in_chunks(repo, [writer.MAIN], refs, 2, budget=budget,
                                             order=lambda ref: (ref in ('a', 'b'), ref))
            self.assertEqual(calls, [[writer.MAIN, 'c', 'd'], ['e', 'a']])
            self.assertEqual((outcome.waiting, outcome.sent, outcome.failures), ({'b'}, 2, []))
            del calls[:]
            later = writer.FetchBudget(calls=8, not_before=time.time() + 60)
            outcome = writer.fetch_in_chunks(repo, [], {'c', 'b'}, 2, budget=later)
            self.assertEqual((calls, outcome.waiting), ([], {'b', 'c'}))   # The backoff: nothing sent.
            budget = writer.FetchBudget(calls=8)
            budget.tried.add('c')
            outcome = writer.fetch_in_chunks(repo, [], {'c', 'b'}, 2, budget=budget)
            self.assertEqual((calls, outcome.waiting), ([['b']], {'c'}))   # Tried already this turn: not sent again.
        self.assertEqual(writer.FetchBudget().calls, writer.FETCH_TURN_CALLS)
        with patch.dict(os.environ, OMA_PUBLISHER_FETCH_CALLS='3'):
            self.assertEqual(writer.FetchBudget().calls, 3)

    def test_backoff_grows_halves_the_chunk_and_keeps_never_tried_rows_selectable(self):
        publisher, cold = self.cold_publisher()
        publisher.gap = 45
        with patch('sys.stdout', new_callable=__import__('io').StringIO):
            publisher.note_fetch(['timeout'], 1)
            self.assertEqual((publisher.fetch_backoff, publisher.chunk()), (45, writer.FETCH_CHUNK // 2))
            publisher.note_fetch(['rate'], 1)
            self.assertEqual((publisher.fetch_backoff, publisher.chunk()), (90, writer.FETCH_CHUNK // 2))
            for _ in range(5):
                publisher.note_fetch(['timeout'], 1)
            self.assertEqual((publisher.fetch_backoff, publisher.chunk()), (writer.FETCH_BACKOFF_MAX, 1))
            self.assertGreater(publisher.fetch_not_before, time.time() + writer.FETCH_BACKOFF_MAX - 5)
            publisher.note_fetch([], 0)   # Nothing sent: no news.
            self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MAX)
            publisher.note_fetch([], 1)
            self.assertEqual((publisher.fetch_backoff, publisher.chunk()), (0, 2))
            publisher.fetch_not_before = time.time() + 60
            # Under the backoff nothing is fetched, not even the tips (r3): every row waits, no miss counted, and none
            # is deferred (never tried: each keeps its place for the fetch when the backoff ends).
            calls, real = [], writer.fetch_refs
            with (patch.object(writer, 'import_review_objects', return_value=set()),
                  patch.object(writer, 'fetch_refs', side_effect=lambda repo, refs, **o: [calls.append(refs),
                                                                                         real(repo, refs, **o)])):
                self.assertEqual(publisher.prepare(60), [])
        self.assertEqual(calls, [])
        self.assertEqual(len(publisher.fetch_waits), 3)
        self.assertTrue(all(entry['misses'] == 0 and entry['next'] == entry['last']
                            for entry in publisher.fetch_waits.values()), publisher.fetch_waits)
        self.assertEqual(publisher.deferred, {})
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], [None] * 3)

    def test_fetch_timeouts_in_a_row_stop_the_fetches_but_not_the_publisher(self):
        publisher, cold = self.cold_publisher()
        fetch, calls = self.slow_refs(*(f'refs/pull/{n}/head' for n in (1, 2, 3)))
        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'FETCH_CHUNK', 1), patch.object(writer, 'fetch_refs', fetch)):
            self.assertEqual(publisher.prepare(60), [])
        # Two chunks timed out one after the other: the third ref was not tried, every row waits (none returned).
        self.assertEqual(calls, [[writer.OWNER, 'refs/pull/1/head'], [writer.OWNER], ['refs/pull/2/head']])
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], [None] * 3)
        # Rows 1 and 2 missed (deferred until the backoff ends); row 3 was never tried, so it is not deferred.
        self.assertEqual(sorted(member.pr for member in publisher.deferred), [1, 2])
        self.assertEqual(publisher.fetch_refs_skipped, 3)

    def test_fetch_timeout_with_a_stranded_shallow_lock_still_ends_the_pass(self):
        publisher, cold = self.cold_publisher()
        fetch, _ = self.slow_refs('refs/pull/2/head', lock=cold / '.git/shallow.lock')
        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'FETCH_CHUNK', 1), patch.object(writer, 'fetch_refs', fetch)):
            with self.assertRaises(subprocess.TimeoutExpired):
                publisher.prepare(60)
        self.assertEqual(writer.stale_checkout_lock(cold), 'shallow.lock')  # run() then restarts the publisher.
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], [None] * 3)

    def test_publisher_prepare_reuses_review_checkout_objects(self):
        publisher, cold = self.cold_publisher()
        publisher.tips[writer.OWNER] = None   # (the owner commit is not in the cold clone: only it would be fetched)
        with patch.object(writer, 'fetch_refs', side_effect=AssertionError('unexpected network')), \
                patch.object(writer, 'import_review_objects', wraps=writer.import_review_objects) as imported:
            self.assertEqual([row['id'] for row in publisher.prepare(60)], [1, 2, 3])
        self.assertEqual(imported.call_args.args[1], self.root)
        self.assertFalse((cold / '.git/objects/info/alternates').exists())
        for row in self.rows:
            self.assertEqual(writer.git(cold, '--no-lazy-fetch', 'rev-parse', f"{row['head']}:{row['path']}"),
                             row['blob'])

    def test_lane_fetch_timeouts_leave_rows_missing_instead_of_raising(self):
        rows = [dict(id=n, landing=dict(objects_ref=f'refs/tags/staging/{n}')) for n in range(120)]
        timeout = subprocess.TimeoutExpired('git fetch', 35)
        with (patch.object(writer, 'site_blobs_from_store'),
              patch.object(writer, 'lane_objects_missing', return_value=True),
              patch.object(writer, 'fetch_refs', side_effect=timeout) as fetch):
            self.assertEqual(writer.fetch_lane_objects(self.repo, rows), rows)
        self.assertEqual(fetch.call_count, 2)   # Two 50-ref chunks timed out in a row: the third was not tried.
        (self.repo / '.git/shallow.lock').touch()
        with (patch.object(writer, 'site_blobs_from_store'),
              patch.object(writer, 'lane_objects_missing', return_value=True),
              patch.object(writer, 'fetch_refs', side_effect=timeout)):
            with self.assertRaises(subprocess.TimeoutExpired):
                writer.fetch_lane_objects(self.repo, rows)

    def lane_publisher(self):
        publisher = writer.SolePublisher.__new__(writer.SolePublisher)
        publisher.repo, publisher.tips, publisher.root = self.repo, {}, self.root
        publisher.fetch_waits, publisher.deferred = {}, {}
        return publisher

    def run_lane_rows(self, publisher, rows, fetch, present=frozenset()):
        returned = {}
        with (patch.object(writer, 'checkout_inputs'), patch.object(writer, 'fetch_lane_objects', return_value=[]),
              patch.object(writer, 'local_commits', side_effect=lambda repo, oids: set(oids) & set(present)),
              patch.object(writer, 'fetch_refs', side_effect=fetch) as fetched,
              patch.object(writer, 'flagged_ids', side_effect=ValueError),
              patch.object(writer, 'return_lane', side_effect=lambda group, why: returned.setdefault(why, group)),
              patch('sys.stdout', new_callable=__import__('io').StringIO) as out):
            self.assertEqual(publisher.lane_rows('main', [], rows, []), ([], []))
        return fetched.call_count, returned, out.getvalue()

    def test_lane_checked_bases_wait_within_the_budget_and_backoff_then_go_back(self):
        """(r3) Lane bases go in chunks within the turn's budget (lane calls of their own), the backoff and a stop on
        429; a base that only waits holds its row out of the turn, undecided, until FETCH_DEFER_LIMIT; a base Git names
        as gone sends its row back at once (checked-base-missing)."""
        publisher = self.lane_publisher()
        rows = [dict(id=n, lane='site', checked_base=f'{n:040x}', files=[]) for n in range(5)]
        timeout = subprocess.TimeoutExpired('git fetch', 35)
        calls, returned, _ = self.run_lane_rows(publisher, rows, timeout)
        self.assertEqual((calls, returned), (1, {}))   # One chunk for the five bases; it timed out: they wait.
        self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MIN)
        self.assertEqual(sorted(publisher.lane_waits), sorted(writer.wait_key(row) for row in rows))
        # Under the backoff nothing is sent; the rows still wait.
        calls, returned, out = self.run_lane_rows(publisher, rows, AssertionError('unexpected network'))
        self.assertEqual((calls, returned), (0, {}))
        self.assertIn('5 lane rows wait', out)
        # Past FETCH_DEFER_LIMIT since the first miss they go back.
        for key in publisher.lane_waits:
            publisher.lane_waits[key] -= writer.FETCH_DEFER_LIMIT
        calls, returned, _ = self.run_lane_rows(publisher, rows, AssertionError('unexpected network'))
        self.assertEqual((calls, returned), (0, {'checked-base-missing': rows}))
        self.assertEqual(publisher.lane_waits, {})
        # The PR rows spent their calls (not blocked): the lane calls are still there. A base Git names goes back.
        publisher.fetch_not_before, publisher.fetch_budget = 0.0, writer.FetchBudget(calls=8)
        publisher.fetch_budget.used = 8
        gone = rows[0]['checked_base']
        sent = []

        def named(repo, refs, **options):
            sent.append(list(refs))
            if gone in refs:
                raise subprocess.CalledProcessError(128, 'git fetch',
                                                    stderr=f'fatal: remote error: upload-pack: not our ref {gone}\n')
        calls, returned, _ = self.run_lane_rows(publisher, rows, named,
                                                present={row['checked_base'] for row in rows[1:]})
        self.assertEqual(sent, [[gone]])
        self.assertEqual(returned, {'checked-base-missing': [rows[0]]})
        self.assertEqual(publisher.fetch_budget.used, 9)
        # A timeout that leaves shallow.lock, or an HTTP 429, ends the fetches, not the turn: one call, rows wait.
        for lock, failure in ((True, timeout), (False, subprocess.CalledProcessError(
                128, 'git fetch', stderr='error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429\n'))):
            publisher.lane_waits.clear()
            publisher.fetch_not_before, publisher.fetch_budget = 0.0, None

            def fail(*args, **options):
                if lock:
                    (self.repo / '.git/shallow.lock').touch()
                raise failure
            calls, returned, out = self.run_lane_rows(publisher, rows, fail)
            self.assertEqual((calls, returned), (1, {}))
            self.assertEqual('shallow.lock' in out, lock)
            self.assertEqual(publisher.fetch_budget.stopped, 'shallow.lock' if lock else 'HTTP 429')
            (self.repo / '.git/shallow.lock').unlink(missing_ok=True)

    # --- r3: review of 86ddec7 (Codex, Neon) --------------------------------------------------------------------------

    def run_an_hour(self, refuse_ls_remote):
        """run() for one simulated hour (a fake clock in writer_publish) while GitHub answers HTTP 429 to every fetch
        and, with refuse_ls_remote, to every ls-remote. (ls-remote calls, fetch calls, steps, most waits seen)."""
        publisher, cold = self.cold_publisher()
        start = time.time()
        self.use(int(start) + 7200)

        class Clock:
            now = start

            def time(self):
                return self.now

            def monotonic(self):
                return 1e6 + self.now - start

            def sleep(self, seconds):
                seen.append(len(publisher.fetch_waits))
                self.now += max(0.0, seconds)

        class Heartbeat:
            def open(self, until):
                pass

            def close(self):
                pass

            def stop(self):
                pass

        clock, seen, counts = Clock(), [], dict(ls_remote=0, fetch=0)
        refusal = 'error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429\n'
        real_git = writer.git

        def git(repo, *args, **options):
            if 'ls-remote' in args:
                counts['ls_remote'] += 1
                if refuse_ls_remote:
                    raise subprocess.CalledProcessError(128, ['git', '-C', str(repo), *args], stderr=refusal)
            return real_git(repo, *args, **options)

        def fetch(repo, refs, **options):
            counts['fetch'] += 1
            raise subprocess.CalledProcessError(128, ['timeout', 'git', 'fetch', 'origin', *refs], stderr=refusal)

        publisher.deadline = start + 3600
        publisher.heartbeat = Heartbeat()
        with (patch.object(writer, 'time', clock), patch.object(writer, 'git', git),
              patch.object(writer, 'fetch_refs', fetch),
              patch.object(writer, 'import_review_objects', return_value=set()),
              patch('sys.stdout', new_callable=__import__('io').StringIO) as out):
            publisher.run()
        return publisher, counts, len(seen), max(seen), out.getvalue()

    def test_an_hour_of_http_429_is_bounded_keeps_waits_and_returns_rows_at_their_deadline(self):
        """Codex's simulation of 86ddec7: 1 h of 429s gave 721 fetches, 0 waits, 0 rows returned. Every ls-remote and
        fetch refused: the backoff gates the ls-remote too, waits are recorded with nothing fetched, and the deadlines
        run before any remote read."""
        publisher, counts, steps, most, out = self.run_an_hour(refuse_ls_remote=True)
        self.assertLessEqual(counts['ls_remote'] + counts['fetch'], 24, counts)   # (30, 60, ... 600 s: 10 or so)
        self.assertGreaterEqual(counts['ls_remote'], 5, counts)
        self.assertLess(steps, 1000)                       # No busy loop either (a pass sleeps 1 to 10 s).
        self.assertEqual(most, 3)                          # Each row's wait was recorded, its deadline kept.
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], ['retry'] * 3)
        self.assertEqual(publisher.fetch_rows_returned, 3)
        self.assertIn('returned 3 checked reviews (fetch-missing)', out)
        self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MAX)

    def test_an_hour_of_http_429_on_fetches_alone_sends_a_fetch_once_a_backoff(self):
        """ls-remote answers (one a turn, a gap apart), every fetch is refused: fetches only when the backoff ends,
        never the tips alone after a 429, and the rows go back at their deadline."""
        publisher, counts, steps, most, out = self.run_an_hour(refuse_ls_remote=False)
        self.assertLessEqual(counts['fetch'], 15, counts)
        self.assertLessEqual(counts['ls_remote'], 3600 // 30 + 5, counts)
        self.assertEqual(most, 3)
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], ['retry'] * 3)

    # --- r4: review of b981821 (Codex, Neon): a staged plan's recovery obeys the backoff -----------------------------

    def staged_publisher(self):
        """A sole publisher whose turn pushed rows 1 and 2 but never heard confirm() (not committed): the store keeps
        the staged attempt and the remote has its landing, as when a 429 outage starts during the push's reply."""
        private, order, deadline = self.setup_handoff()
        self.use(deadline)
        self.fake.admission(deadline)
        publisher = self.sole(private, order, deadline)
        for row in self.rows[:2]:
            self.assertEqual(self.offer(row, row['pr']), 'acknowledged')
        publisher.observe()

        def lossy(sql):
            if 'merger_handoff.confirm(' in sql:
                raise RuntimeError('durable acknowledgement could not be confirmed')
            return self.fake(sql)
        with patch.object(writer, 'store', lossy), patch('sys.stdout', new_callable=__import__('io').StringIO):
            with self.assertRaises(RuntimeError):
                publisher.turn(60, 30, 150)
        publisher.tips = None   # As run() does after a deferral.
        plan = self.fake.attempt
        self.assertIsNotNone(plan)
        self.assertEqual(writer.remote_tips(private)[writer.MAIN], plan['main_after'])
        self.staged_args = (private, order, deadline)
        return publisher, plan

    def move_main(self):
        """Another commit on main after the staged landing: landed() must then fetch main to find the plan on it."""
        self.git('fetch', '-q', 'origin', writer.MAIN)
        tree = self.git('rev-parse', 'FETCH_HEAD^{tree}')
        later = self.git('commit-tree', tree, '-p', 'FETCH_HEAD', '-m', 'a later commit on main')
        self.git('push', '-q', 'origin', f'{later}:{writer.MAIN}')

    def run_staged_hour(self, refuse_ls_remote, heal_at=None):
        """run() for one simulated hour with a staged plan (staged_publisher) while GitHub answers HTTP 429 to every
        fetch and, with refuse_ls_remote, to every ls-remote, until heal_at seconds (never: None). Returns the
        publisher, the plan, the remote calls [(seconds, kind)], the store's confirm/release times, and the log."""
        publisher, plan = self.staged_publisher()
        start = time.time()
        self.use(int(start) + 7200)

        class Clock:
            now = start

            def time(self):
                return self.now

            def monotonic(self):
                return 1e6 + self.now - start

            def sleep(self, seconds):
                before = self.now
                self.now += max(0.0, seconds)
                if heal_at is not None and before - start < heal_at <= self.now - start:
                    healed.append(publisher.fetch_not_before - start)   # The backoff left when GitHub heals.

        class Heartbeat:
            def open(self, until):
                pass

            def close(self):
                pass

            def stop(self):
                pass

        clock, calls, settled, healed = Clock(), [], [], []
        refusal = 'error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429\n'
        real_git, real_fetch = writer.git, writer.fetch_refs

        def refused():
            return heal_at is None or clock.now - start < heal_at

        def git(repo, *args, **options):
            for kind in ('ls-remote', 'push'):
                if kind in args:
                    calls.append((clock.now - start, kind))
            if 'ls-remote' in args and refuse_ls_remote and refused():
                raise subprocess.CalledProcessError(128, ['git', '-C', str(repo), *args], stderr=refusal)
            return real_git(repo, *args, **options)

        def fetch(repo, refs, **options):
            calls.append((clock.now - start, 'fetch'))
            if refused():
                raise subprocess.CalledProcessError(128, ['timeout', 'git', 'fetch', 'origin', *refs], stderr=refusal)
            return real_fetch(repo, refs, **options)

        def store(sql, **options):
            for name in ('confirm', 'release_fenced'):
                if f'merger_handoff.{name}(' in sql:
                    settled.append((clock.now - start, name))
            return self.fake(sql)

        publisher.deadline = start + 3600
        publisher.heartbeat = Heartbeat()
        with (patch.object(writer, 'time', clock), patch.object(writer, 'git', git),
              patch.object(writer, 'fetch_refs', fetch), patch.object(writer, 'store', store),
              patch.object(writer, 'import_review_objects', return_value=set()),
              patch('sys.stdout', new_callable=__import__('io').StringIO) as out):
            publisher.run()
        return publisher, plan, calls, settled, healed, out.getvalue()

    def test_an_hour_of_http_429_with_a_staged_plan_is_bounded_and_keeps_the_plan(self):
        """b981821: recover(plan) ran before the backoff gate and run() retried every 5 s, so a staged plan sent 720
        ls-remote calls an hour under 429. Its recovery now waits for the backoff like every other GitHub read; the
        plan stays staged (never released or confirmed without an answer) and nothing is pushed again."""
        publisher, plan, calls, settled, healed, out = self.run_staged_hour(refuse_ls_remote=True)
        kinds = [kind for _, kind in calls]
        self.assertLessEqual(kinds.count('ls-remote'), 15, calls)   # (30, 60, ... 600 s: about 10 an hour)
        self.assertGreaterEqual(kinds.count('ls-remote'), 5, calls)
        self.assertEqual(kinds.count('fetch') + kinds.count('push'), 0, calls)
        self.assertEqual(settled, [])
        self.assertEqual(self.fake.attempt, plan)
        self.assertEqual(publisher.inflight, plan)
        self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MAX)
        self.assertEqual(self.fake.credits, [])
        self.assertEqual(sorted(json.loads((self.root / writer.FETCH_WAITS).read_text())),
                         ['backoff', 'backoff_kind', 'chunk', 'lanes', 'not_before', 'rows'])

    def test_an_hour_of_http_429_on_the_recovery_fetch_alone_is_bounded(self):
        """ls-remote answers but landed()'s fetch of main gets 429 (2 calls a pass, 1,440 an hour in b981821): one
        ls-remote and one fetch a backoff."""
        publisher, plan, calls, settled, healed, out = self.run_staged_hour_moved(refuse_ls_remote=False)
        kinds = [kind for _, kind in calls]
        self.assertLessEqual(kinds.count('ls-remote'), 15, calls)
        self.assertLessEqual(kinds.count('fetch'), 15, calls)
        self.assertGreaterEqual(kinds.count('fetch'), 5, calls)
        self.assertEqual(kinds.count('push'), 0, calls)
        self.assertEqual(settled, [])
        self.assertEqual((self.fake.attempt, publisher.inflight), (plan, plan))
        self.assertIn('GitHub fetch rate: no candidate fetch for 600s', out)

    def run_staged_hour_moved(self, refuse_ls_remote, heal_at=None):
        real = self.staged_publisher

        def staged():
            result = real()
            self.move_main()
            return result
        with patch.object(self, 'staged_publisher', staged):
            return self.run_staged_hour(refuse_ls_remote, heal_at)

    def assert_recovered_once_promptly(self, runner):
        """Refused for 30 minutes, then GitHub answers: confirmed once, as soon as the backoff then left ends."""
        publisher, plan, calls, settled, healed, out = runner(heal_at=1800)
        refused = [kind for at, kind in calls if at < 1800]
        self.assertLessEqual(len(refused), 2 * 8, calls)       # (30 + 60 + ... + 480 + 600 s: 7 passes before 1,800 s)
        self.assertEqual([name for _, name in settled], ['confirm'], settled)
        self.assertLessEqual(settled[0][0], max(1800, healed[0]) + 11, (settled, healed))   # (one 10 s poll at most)
        self.assertIsNone(self.fake.attempt)
        self.assertIsNone(publisher.inflight)
        self.assertEqual(sorted(self.fake.credits), sorted((m['id'], m['merge']) for m in plan['members']))
        self.assertEqual(len(list((self.root / 'done').glob('pr.*'))), 2)
        self.assertEqual([kind for _, kind in calls].count('push'), 0)   # Never pushed again.

    def test_a_staged_plan_is_recovered_once_promptly_when_ls_remote_answers_again(self):
        self.assert_recovered_once_promptly(lambda heal_at: self.run_staged_hour(True, heal_at))

    def test_a_staged_plan_is_recovered_once_promptly_when_its_fetch_answers_again(self):
        self.assert_recovered_once_promptly(lambda heal_at: self.run_staged_hour_moved(False, heal_at))

    def test_a_refused_recovery_records_its_backoff_before_the_raise_and_a_restart_keeps_it(self):
        publisher, plan = self.staged_publisher()
        refusal = subprocess.CalledProcessError(128, ['git', '-C', 'x', 'ls-remote', 'origin'],
                                                stderr='The requested URL returned error: 429\n')
        with (patch.object(writer, 'remote_tips', side_effect=refusal),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            with self.assertRaises(subprocess.CalledProcessError) as raised:
                publisher.step()
        # Recorded before run() sees the error (kept on disk), and run() does not back off a second time.
        kept = json.loads((self.root / writer.FETCH_WAITS).read_text())
        self.assertEqual((kept['backoff'], publisher.fetch_backoff), (writer.FETCH_BACKOFF_MIN,) * 2)
        self.assertGreater(kept['not_before'], time.time() + writer.FETCH_BACKOFF_MIN - 5)
        self.assertTrue(getattr(raised.exception, 'fetch_noted', False))
        publisher.remote_failed(raised.exception)
        self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MIN)
        # Under the backoff: no remote read at all, the plan stays staged, a 1 to 10 s poll.
        with (patch.object(writer, 'remote_tips', side_effect=AssertionError('unexpected ls-remote')),
              patch.object(writer, 'fetch_refs', side_effect=AssertionError('unexpected fetch'))):
            delay = publisher.step()
            self.assertTrue(1 <= delay <= 10, delay)
            self.assertEqual((publisher.inflight, self.fake.attempt), (plan, plan))
            # A restart keeps the remaining wait (FETCH_WAITS), and recovers nothing before it ends either.
            restarted = self.sole(*self.staged_args)
            self.assertEqual(restarted.fetch_not_before, kept['not_before'])
            delay = restarted.step()
            self.assertTrue(1 <= delay <= 10, delay)
            self.assertEqual((restarted.inflight, self.fake.attempt), (plan, plan))
        # Once it ends, the restarted process recovers the plan: confirmed once, settled.
        restarted.fetch_not_before = time.time() - 1
        with patch('sys.stdout', new_callable=__import__('io').StringIO):
            restarted.step()
        restarted.heartbeat.stop()
        publisher.heartbeat.stop()
        self.assertIsNone(self.fake.attempt)
        self.assertIsNone(restarted.inflight)
        self.assertEqual(sorted(self.fake.credits), sorted((m['id'], m['merge']) for m in plan['members']))

    def test_a_turn_stopped_on_http_429_fetches_no_tips_for_its_lanes(self):
        """(r4, item 1) b981821 fetched main's objects for the lane rows twice in a turn whose budget had stopped on
        HTTP 429 (turn() with no PR rows, then lane_rows()): both now go through the turn's budget."""
        publisher, cold = self.cold_publisher()
        self.move_main()   # main moved on GitHub: its objects are not in the publisher's checkout.
        lane = dict(id=50, lane='batch', ref_key='50', head='5' * 40)
        calls = []
        refusal = 'error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429\n'

        def fetch(repo, refs, **options):
            calls.append(list(refs))
            raise subprocess.CalledProcessError(128, ['git', 'fetch', 'origin', *refs], stderr=refusal)

        def prepare(width, refresh=False):
            publisher.fetch_budget.stop('HTTP 429')   # The PR rows' fetch was refused: the turn's fetches stop.
            publisher.lanes = [lane]
            return []
        with (patch.object(writer, 'fetch_refs', side_effect=fetch), patch.object(publisher, 'prepare', prepare),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            self.assertIsNone(publisher.turn(60, 30, 150))
            self.assertEqual(calls, [])
            main = publisher.tips[writer.MAIN]
            self.assertEqual(publisher.lane_rows(main, [lane], [], []), ([], []))
            self.assertEqual(calls, [])
        self.assertIsNone(self.fake.attempt)

    def waiting_rows(self):
        """A cold publisher whose rows 1, 2, 3 each wait (their pull refs timed out), past their deadline."""
        publisher, cold = self.cold_publisher()
        fetch, calls = self.slow_refs(*(f'refs/pull/{n}/head' for n in (1, 2, 3)))
        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'FETCH_CHUNK', 1), patch.object(writer, 'fetch_refs', fetch),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            publisher.prepare(60)
        self.assertEqual(sorted(publisher.fetch_waits), sorted(self.wait(n) for n in (1, 2, 3)))
        return publisher, cold

    def test_expiry_before_observation_checks_the_store_not_the_stale_frontier(self):
        """(r4, item 3) step() settles deadlines before the ls-remote from the last selection's frontier, which may be
        minutes old. b981821 returned a row merged since (writing its writer-turns and review-rows files back) and a row
        offered again under the old offer's deadline. Every due wait is now checked against waiting() first."""
        publisher, cold = self.waiting_rows()
        for entry in publisher.fetch_waits.values():
            entry['first'] -= writer.FETCH_DEFER_LIMIT
        self.fake.rows[1]['disposition'] = 'merged'                    # Merged since the last selection.
        self.fake.rows[2]['offered_at'] = '2026-12-13T12:00:00+00:00'  # Returned and offered again since.
        publisher.tips, publisher.fetch_not_before = None, 0
        with (patch.object(writer, 'remote_tips', side_effect=AssertionError('stop before the ls-remote')),
              patch('sys.stdout', new_callable=__import__('io').StringIO) as out):
            with self.assertRaisesRegex(AssertionError, 'stop before the ls-remote'):
                publisher.step()
            publisher.heartbeat.stop()
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], ['merged', None, 'retry'])
        self.assertIn('returned 1 checked reviews (fetch-missing)', out.getvalue())
        self.assertEqual(sorted(path.name for path in (self.root / 'writer-turns').iterdir()), ['103.1'])
        self.assertEqual(publisher.fetch_waits, {})
        # The new offer of row 2 is not deferred for the old one's misses (r4, item 5).
        self.assertNotIn(writer.Revision(2, self.rows[1]['head']), publisher.deferred)

    def test_a_forgotten_wait_ends_its_deferral(self):
        """(r4, item 5) self.deferred is keyed on the revision: a wait that ends (its return confirmed, its offer gone)
        ends its deferral too, unless another wait (an offer of the same head again) still holds the revision."""
        publisher, cold = self.waiting_rows()
        members = [writer.Revision(row['pr'], row['head']) for row in self.rows]
        self.assertTrue(all(member in publisher.deferred for member in members[:2]))   # (row 3 was never tried)
        publisher.forget_wait(self.wait(1))
        self.assertNotIn(members[0], publisher.deferred)
        twin = dict(publisher.fetch_waits[self.wait(2)])
        publisher.fetch_waits[(2, 'a later offer')] = twin
        publisher.forget_wait(self.wait(2))
        self.assertIn(members[1], publisher.deferred)
        # A row offered again (a new offered_at, no wait of its own yet) is selectable at once, and its old wait is
        # forgotten at the next store read.
        self.fake.rows[3]['offered_at'] = '2026-12-13T12:00:00+00:00'
        with patch('sys.stdout', new_callable=__import__('io').StringIO):
            self.assertIn(3, [row['id'] for row in publisher.select(60, False)])
            self.assertNotIn(members[2], publisher.deferred)
            publisher.waits_read_at = 0
            publisher.expire_fetch_waits([])
        self.assertEqual([key for key in publisher.fetch_waits if key[0] == 3], [])
        self.assertEqual(self.fake.rows[3]['disposition'], None)
        publisher.heartbeat.stop()

    def test_a_legacy_wait_without_its_offer_is_migrated_and_keeps_its_deadline(self):
        """(r4, item 4) 86ddec7 kept waits without offered_at: b981821 loaded them as (id, '') and dropped them at the
        first store read, so a row past its deadline was never returned. They take the offer of the undecided row of
        their id and head."""
        publisher, cold = self.cold_publisher()
        publisher.heartbeat.stop()
        now = time.time()
        legacy = lambda n, first: dict(id=n, pr=n, head=self.rows[n - 1]['head'], misses=2,  # noqa: E731
                                       first=first, last=now - 60, next=now + 60)
        (self.root / writer.FETCH_WAITS).write_text(json.dumps(dict(
            rows=[legacy(1, now - writer.FETCH_DEFER_LIMIT - 5), legacy(2, now - 100),
                  dict(legacy(3, now - 100), head='e' * 40)],
            backoff=0, not_before=0, chunk=None)) + '\n')
        restarted = self.sole(cold, *self.cold_args)
        with patch('sys.stdout', new_callable=__import__('io').StringIO) as out:
            restarted.expire_fetch_waits([])
            restarted.heartbeat.stop()
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], ['retry', None, None])
        self.assertIn('returned 1 checked reviews (fetch-missing)', out.getvalue())
        # Row 2's wait now has its offer and keeps its first miss and misses; row 3's (another head) is gone.
        self.assertEqual(sorted(restarted.fetch_waits), [self.wait(2)])
        self.assertEqual((restarted.fetch_waits[self.wait(2)]['first'], restarted.fetch_waits[self.wait(2)]['misses']),
                         (now - 100, 2))
        restarted.save_fetch_waits()
        kept = json.loads((self.root / writer.FETCH_WAITS).read_text())['rows']
        self.assertEqual([(row['id'], row['offered_at']) for row in kept], [self.wait(2)])

    def first_fetches(self, publisher, eligible):
        """The refs the pass's first FETCH_TURN_CALLS chunks would send, in the order _prepare() hands checkout_inputs."""
        seen = {}

        def checkout(repo, tips, candidates, root=None, report=None, order=None, chunk=None, **options):
            seen['order'], seen['chunk'] = order, chunk
            report.held = True   # (nothing fetched here: the rows only wait)
            return []
        with (patch.object(writer, 'checkout_inputs', side_effect=checkout),
              patch.object(publisher, 'expire_fetch_waits', side_effect=lambda rows: rows),   # (no store rows here)
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            publisher._prepare(len(eligible), eligible)
        refs = {ref for row in eligible for ref in (f"refs/pull/{row['pr']}/head", row['checked_base'])}
        return set(sorted(refs, key=seen['order'])[:writer.FETCH_TURN_CALLS * seen['chunk']])

    def fetch_order_rows(self, count, start=1000):
        return [dict(id=n, pr=n, head=f'{n:040x}', checked_base=f'{n + 50000:040x}', offered_at='o', path=f'p{n}')
                for n in range(start, start + count)]

    def test_fetch_order_goes_by_row_so_fresh_rows_are_not_starved_of_their_bases(self):
        """(r4, item 6) b981821 sorted every pull head before any checked base: 150 fresh rows sent 128 heads and no
        base in a turn's 8 chunks of 16, so no row was ready. A row's head and base now go together."""
        publisher, cold = self.cold_publisher()
        rows = self.fetch_order_rows(150)
        sent = self.first_fetches(publisher, rows)
        complete = [row for row in rows if {f"refs/pull/{row['pr']}/head", row['checked_base']} <= sent]
        self.assertEqual(len(complete), 64)
        self.assertEqual(complete, rows[:64])   # In rank order.

    def test_rows_that_missed_are_retried_in_a_busy_pass_and_a_shared_base_takes_the_earliest_place(self):
        """(r4, item 6) b981821 put every ref that missed before after every fresh one: under a steady supply of fresh
        rows a missed row was never retried before its deadline. And a base shared by a fresh and a missed row took
        the larger miss count, so the fresh row lost its base too."""
        publisher, cold = self.cold_publisher()
        fresh, missed = self.fetch_order_rows(150), self.fetch_order_rows(20, start=5000)
        now = time.time()
        for index, row in enumerate(missed):
            publisher.fetch_waits[writer.wait_key(row)] = dict(pr=row['pr'], head=row['head'], first=now - 600 + index,
                                                               last=now, misses=3, next=now)
        fresh[0]['checked_base'] = missed[-1]['checked_base']   # The first fresh row shares the last missed row's base.
        sent = self.first_fetches(publisher, missed + fresh)
        retried = [row for row in missed if {f"refs/pull/{row['pr']}/head", row['checked_base']} <= sent]
        self.assertEqual(retried, missed[:16])   # One row in four, oldest first miss first.
        self.assertTrue({f"refs/pull/{fresh[0]['pr']}/head", fresh[0]['checked_base']} <= sent)
        self.assertEqual(sum({f"refs/pull/{row['pr']}/head", row['checked_base']} <= sent for row in fresh), 48)

    def test_lane_waits_are_kept_on_disk_and_end_only_once_the_return_is_confirmed(self):
        """(r4, item 2) b981821 kept lane waits in memory only, saved nothing after a lane fetch's backoff, and ended a
        wait before return_lane() was confirmed (a refused return lost the deadline)."""
        publisher = self.lane_publisher()
        rows = [dict(id=n, lane='site', checked_base=f'{n:040x}', files=[]) for n in range(1, 6)]
        timeout = subprocess.TimeoutExpired('git fetch', 35)
        self.run_lane_rows(publisher, rows, timeout)
        kept = json.loads((self.root / writer.FETCH_WAITS).read_text())
        self.assertEqual(kept['backoff'], writer.FETCH_BACKOFF_MIN)
        self.assertEqual(sorted((row['id'], row['offered_at']) for row in kept['lanes']),
                         sorted(writer.wait_key(row) for row in rows))
        for key in publisher.lane_waits:
            publisher.lane_waits[key] -= writer.FETCH_DEFER_LIMIT
        refused = RuntimeError('writer still owns these lane rows')
        with (patch.object(writer, 'checkout_inputs'), patch.object(writer, 'fetch_lane_objects', return_value=[]),
              patch.object(writer, 'local_commits', return_value=set()),
              patch.object(writer, 'fetch_refs', side_effect=AssertionError('unexpected network')),
              patch.object(writer, 'flagged_ids', side_effect=ValueError),
              patch.object(writer, 'return_lane', side_effect=refused),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            with self.assertRaises(RuntimeError):
                publisher.lane_rows('main', [], rows, [])
        self.assertEqual(sorted(publisher.lane_waits), sorted(writer.wait_key(row) for row in rows))
        self.assertEqual(len(json.loads((self.root / writer.FETCH_WAITS).read_text())['lanes']), 5)

    def lane_row(self, n, at):
        """An undecided, well formed [batch] row offered at simulated second `at`, its objects and base not here."""
        pr = 500 + n
        return dict(id=1000 + n, lane='batch', ref_key=str(pr), head=f'{pr:040x}', parents=[f'{pr:040x}'],
                    files=[dict(path=f'proofs/lane{n}.lean', blob=f'{n + 7000:040x}', mode='new')],
                    landing=dict(message=f'[batch] 1 file from @someone (#{pr})', author='someone',
                                 objects_ref=f'refs/pull/{pr}/head'),
                    checked_base=f'{n + 9000:040x}', path=f'proofs/lane{n}.lean', offered_at=f'offer {at}',
                    filing_at=f'2026-12-13T12:{n // 60:02d}:{n % 60:02d}+00:00', disposition=None)

    def test_an_hour_of_http_429_with_120_arriving_lane_rows_keeps_their_waits_and_returns_them(self):
        """(r4, item 2) Codex's simulated hour: 120 [batch] rows arriving while GitHub refuses every read stayed
        undecided with no lane wait in b981821. Each now gets a wait on its first offline pass, kept on disk (a restart
        keeps it), and goes back to its lane at its deadline."""
        publisher, cold = self.cold_publisher()
        start = time.time()
        self.use(int(start) + 7200)

        class Clock:
            now = start

            def time(self):
                return self.now

            def monotonic(self):
                return 1e6 + self.now - start

            def sleep(self, seconds):
                self.now += max(0.0, seconds)
                while len(arrived) < 120 and 15 + 30 * len(arrived) <= self.now - start:
                    at = 15 + 30 * len(arrived)
                    row = test.lane_row(len(arrived), at)
                    test.fake.rows[row['id']] = row
                    arrived.append(at)

        class Heartbeat:
            def open(self, until):
                pass

            def close(self):
                pass

            def stop(self):
                pass

        test, clock, arrived, returned, counts = self, Clock(), [], {}, dict(ls_remote=0, fetch=0)
        refusal = 'error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429\n'
        real_git = writer.git

        def git(repo, *args, **options):
            if 'ls-remote' in args:
                counts['ls_remote'] += 1
                raise subprocess.CalledProcessError(128, ['git', '-C', str(repo), *args], stderr=refusal)
            return real_git(repo, *args, **options)

        def fetch(repo, refs, **options):
            counts['fetch'] += 1
            raise subprocess.CalledProcessError(128, ['timeout', 'git', 'fetch', 'origin', *refs], stderr=refusal)

        def store(sql, **options):
            if 'merger_handoff.return_lane(' in sql:
                for number in _re.search(r'ARRAY\[([0-9,]*)\]', sql)[1].split(','):
                    returned[int(number)] = clock.now - start
            return self.fake(sql)

        publisher.deadline = start + 3600
        publisher.heartbeat = Heartbeat()
        # (no jitter on the HTTP 429 backoff: the 10 s poll grid, the arrivals and the hour's end stay aligned)
        with (patch.object(writer, 'time', clock), patch.object(writer, 'git', git),
              patch.object(writer, 'fetch_refs', fetch), patch.object(writer, 'store', store),
              patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'FETCH_BACKOFF_JITTER', 0.0),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            publisher.run()
        self.assertEqual(len(arrived), 120)
        self.assertLessEqual(counts['ls_remote'] + counts['fetch'], 24, counts)
        # Every row offered by 2,685 s went back at its deadline (900 s after its first offline pass, 10 s polls).
        due = {1000 + n: at for n, at in enumerate(arrived) if at + writer.FETCH_DEFER_LIMIT + 10 < 3600}
        self.assertEqual(sorted(returned), sorted(due))
        for row_id, at in returned.items():
            self.assertTrue(due[row_id] + writer.FETCH_DEFER_LIMIT <= at <= due[row_id] + writer.FETCH_DEFER_LIMIT + 11,
                            (row_id, due[row_id], at))
        self.assertTrue(all(self.fake.rows[row_id]['disposition'] == 'returned' for row_id in due))
        # The others wait, undecided, each with its wait on disk; a restarted process keeps them.
        waiting = sorted(writer.wait_key(self.fake.rows[1000 + n]) for n in range(120) if 1000 + n not in due)
        self.assertEqual(len(waiting), 30)
        self.assertEqual(sorted(publisher.lane_waits), waiting)
        kept = json.loads((self.root / writer.FETCH_WAITS).read_text())['lanes']
        self.assertEqual(sorted((row['id'], row['offered_at']) for row in kept), waiting)
        with patch.object(writer, 'time', clock):   # (the simulated hour's clock: its waits are not in the future)
            restarted = self.sole(cold, *self.cold_args)
        restarted.heartbeat.stop()
        self.assertEqual(restarted.lane_waits, publisher.lane_waits)

    def test_a_global_refusal_stops_the_split_within_the_failure_cap(self):
        """(r4, smaller) b981821 split a chunk that failed with an error naming no ref down to single refs, every
        level within the budget alone: a 403 for every ref cost up to 9 fetches a pass, past FETCH_CHUNK_TIMEOUTS. Both
        halves failing so is now a global refusal: 3 fetches a chunk, and the pass's failure cap holds."""
        repo = self.root / 'cold'
        repo.mkdir()
        calls = []
        forbidden = 'fatal: unable to access the repository: The requested URL returned error: 403\n'

        def fetch(repo, refs, **options):
            calls.append(list(refs))
            raise subprocess.CalledProcessError(128, 'git fetch', stderr=forbidden)
        refs = {f'refs/pull/{n}/head' for n in range(1, 49)}
        with patch.object(writer, 'fetch_refs', side_effect=fetch):
            outcome = writer.fetch_in_chunks(repo, [], refs, 16, budget=writer.FetchBudget(calls=100))
        self.assertEqual(len(calls), 2 * 3)   # Two chunks (the cap), each whole and its two halves; the third waits.
        self.assertEqual((outcome.failures, outcome.waiting, outcome.gone), (['error', 'error'], refs, set()))

    def test_a_split_sends_every_ref_instead_of_inferring_the_last_one_is_bad(self):
        """(r4, smaller) b981821 inferred that the second half held the bad ref once the first came, so after an
        error that passed the last ref waited without ever being sent alone."""
        repo = self.root / 'cold'
        repo.mkdir()
        calls = []
        refs = ['refs/pull/1/head', 'refs/pull/2/head', 'refs/pull/3/head']

        def fetch(repo, requested, **options):
            calls.append(list(requested))
            if len(calls) == 1:
                raise subprocess.CalledProcessError(128, 'git fetch', stderr='error: something went wrong once\n')
        with patch.object(writer, 'fetch_refs', side_effect=fetch):
            outcome = writer.fetch_in_chunks(repo, [], set(refs), 16, budget=writer.FetchBudget(calls=8))
        self.assertEqual(calls, [refs, refs[:1], refs[1:]])
        self.assertEqual((outcome.waiting, outcome.gone, outcome.failures), (set(), set(), []))

    def test_a_ref_named_gone_before_the_tips_failed_still_sends_its_row_back(self):
        """(r4, smaller) A tip fetch that raised lost the pass's partial outcome (b981821 checkout_inputs), so a row
        whose pull ref Git had named as gone only waited instead of going back at once."""
        publisher, cold = self.cold_publisher()
        calls = []

        def fetch(repo, refs, **options):
            calls.append(list(refs))
            if 'refs/pull/1/head' in refs:
                raise subprocess.CalledProcessError(
                    128, ['git', 'fetch'], stderr="fatal: couldn't find remote ref refs/pull/1/head\n")
            raise subprocess.CalledProcessError(128, ['git', 'fetch'], stderr='fatal: early EOF\n')
        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'FETCH_CHUNK', 1), patch.object(writer, 'fetch_refs', side_effect=fetch),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            with self.assertRaises(subprocess.CalledProcessError):
                publisher.prepare(60)
        self.assertEqual(calls, [[writer.OWNER, 'refs/pull/1/head'], [writer.OWNER]])
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], ['retry', None, None])
        self.assertEqual(sorted(publisher.fetch_waits), sorted(self.wait(n) for n in (2, 3)))

    def test_git_failures_carry_their_stderr_so_an_ls_remote_429_is_rate(self):
        """(r4, smaller) git() did not capture stderr, so a refused ls-remote had none and was logged as 'error'."""
        refuse = '!f() { echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; exit 128; }; f'
        with patch('sys.stderr', new_callable=__import__('io').StringIO) as err:
            with self.assertRaises(subprocess.CalledProcessError) as raised:
                writer.git(self.repo, '-c', f'alias.refuse={refuse}', 'refuse', 'ls-remote', 'origin')
        self.assertIn('returned error: 429', err.getvalue())   # (still written to our stderr)
        self.assertEqual(writer.fetch_error(raised.exception), 'rate')
        publisher = self.lane_publisher()
        with patch('sys.stdout', new_callable=__import__('io').StringIO) as out:
            publisher.remote_failed(raised.exception)
        self.assertIn('GitHub fetch rate: no candidate fetch for', out.getvalue())
        self.assertEqual(writer.git(self.repo, 'rev-parse', '--is-inside-work-tree'), 'true')

    def test_the_tips_are_not_fetched_once_the_budget_is_blocked(self):
        repo = self.root / 'cold'
        repo.mkdir()
        calls = []
        refusal = subprocess.CalledProcessError(128, 'git fetch', stderr='The requested URL returned error: 429\n')

        def fetch(repo, refs, **options):
            calls.append(list(refs))
            raise refusal
        with patch.object(writer, 'fetch_refs', side_effect=fetch):
            # The backoff: nothing at all, not the tips either (held: nothing is ready, nothing is returned for it).
            outcome = writer.fetch_in_chunks(repo, [writer.MAIN], {'a'}, 16,
                                             budget=writer.FetchBudget(not_before=time.time() + 60))
            self.assertEqual((calls, outcome.held, outcome.waiting), ([], True, {'a'}))
            outcome = writer.fetch_in_chunks(repo, [writer.MAIN], set(), 16,
                                             budget=writer.FetchBudget(not_before=time.time() + 60))
            self.assertEqual((calls, outcome.held), ([], True))
            # A 429 on the chunk that carried the tips: the tips are not then sent alone (86ddec7 sent them).
            outcome = writer.fetch_in_chunks(repo, [writer.MAIN], {'a', 'b'}, 1, budget=writer.FetchBudget())
            self.assertEqual(calls, [[writer.MAIN, 'a']])
            self.assertEqual((outcome.held, outcome.waiting, outcome.failures), (True, {'a', 'b'}, ['rate']))
        # A NaN backoff (say from a damaged file) never blocks for good.
        self.assertTrue(writer.FetchBudget(not_before=float('nan')).open())
        self.assertFalse(writer.FetchBudget(not_before=float('nan')).blocked())

    def test_a_failed_tip_fetch_records_the_waits_before_it_is_raised_and_backs_off_once(self):
        publisher, cold = self.cold_publisher()
        calls = []
        reset = subprocess.CalledProcessError(128, ['git', 'fetch'], stderr='fatal: early EOF\n')

        def fetch(repo, refs, **options):
            calls.append(list(refs))
            if len(refs) > 1:
                raise subprocess.TimeoutExpired(['git', 'fetch', *refs], 35)
            raise reset
        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'fetch_refs', side_effect=fetch),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            with self.assertRaises(subprocess.CalledProcessError) as raised:
                publisher.prepare(60)
        self.assertEqual(calls, [[writer.OWNER, 'refs/pull/1/head', 'refs/pull/2/head', 'refs/pull/3/head'],
                                 [writer.OWNER]])
        self.assertEqual(sorted(publisher.fetch_waits), sorted(self.wait(n) for n in (1, 2, 3)))
        self.assertEqual(len(json.loads((self.root / writer.FETCH_WAITS).read_text())['rows']), 3)
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], [None] * 3)
        backoff = publisher.fetch_backoff
        self.assertEqual(backoff, writer.FETCH_BACKOFF_MIN)
        publisher.remote_failed(raised.exception)   # run() sees it next: already noted, not backed off twice.
        self.assertEqual(publisher.fetch_backoff, backoff)
        # A failed ls-remote (run()) backs off like a fetch.
        with patch('sys.stdout', new_callable=__import__('io').StringIO):
            publisher.remote_failed(subprocess.CalledProcessError(128, ['git', '-C', 'x', 'ls-remote', 'origin']))
        self.assertEqual(publisher.fetch_backoff, 2 * backoff)

    def test_step_settles_deadlines_and_reads_no_remote_under_the_backoff(self):
        publisher, cold = self.cold_publisher()
        publisher.tips, publisher.fetch_not_before = None, time.time() + 300
        with (patch.object(writer, 'remote_tips', side_effect=AssertionError('unexpected ls-remote')),
              patch.object(writer, 'fetch_refs', side_effect=AssertionError('unexpected fetch')),
              patch.object(writer, 'import_review_objects', return_value=set()),
              patch('sys.stdout', new_callable=__import__('io').StringIO) as out):
            delay = publisher.step()
            self.assertEqual(sorted(publisher.fetch_waits), sorted(self.wait(n) for n in (1, 2, 3)))
            self.assertTrue(1 <= delay <= 10, delay)
            for entry in publisher.fetch_waits.values():
                entry['first'] -= writer.FETCH_DEFER_LIMIT
            publisher.step()
            publisher.heartbeat.stop()
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], ['retry'] * 3)
        self.assertIn('returned 3 checked reviews (fetch-missing)', out.getvalue())
        # Once the backoff ends, the deadlines are settled before the ls-remote (here: none left).
        publisher.fetch_not_before = 0
        with (patch.object(publisher, 'expire_fetch_waits', side_effect=RuntimeError('store down')),
              patch.object(writer, 'remote_tips', side_effect=AssertionError('unexpected ls-remote'))):
            with self.assertRaises(RuntimeError):
                publisher.step()
            publisher.heartbeat.stop()

    # --- Dec 19: a shorter backoff while the merger runs; a fetch not gated on the ls-remote -------------------------

    def test_the_backoff_stops_at_the_merger_ceiling_while_the_merger_runs(self):
        publisher = self.lane_publisher()
        publisher.gap, publisher.fetch_backoff, publisher.fetch_not_before = 180, 0, 0.0
        busy = self.root / writer.MERGER_BUSY
        self.assertFalse(writer.merger_active(self.root))
        with patch('sys.stdout', new_callable=__import__('io').StringIO):
            # No merger (no busy file): as before, from a gap up to FETCH_BACKOFF_MAX.
            publisher.note_fetch(['timeout'], 1)
            self.assertEqual(publisher.fetch_backoff, 180)
            for _ in range(3):
                publisher.note_fetch(['timeout'], 1)
            self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MAX)
            started = publisher.fetch_not_before - writer.FETCH_BACKOFF_MAX
            # The merger's dispatcher runs: the running backoff ends at the ceiling counted from its start.
            busy.write_text('7\n')
            self.assertTrue(writer.merger_active(self.root))
            self.assertEqual(writer.backoff_ceiling(self.root), writer.FETCH_BACKOFF_MERGER)
            publisher.clamp_backoff()
            self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MERGER)
            self.assertAlmostEqual(publisher.fetch_not_before, started + writer.FETCH_BACKOFF_MERGER, delta=1)
            publisher.clamp_backoff()   # (idempotent: passes do not push it back)
            self.assertAlmostEqual(publisher.fetch_not_before, started + writer.FETCH_BACKOFF_MERGER, delta=1)
            for _ in range(4):
                publisher.note_fetch(['timeout'], 1)
            self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MERGER)
            self.assertLess(publisher.fetch_not_before, time.time() + writer.FETCH_BACKOFF_MERGER + 1)
            # A longer backoff another process kept on disk is taken, then ends at the ceiling too.
            far = time.time() + writer.FETCH_BACKOFF_MAX - 5
            (self.root / writer.FETCH_WAITS).write_text(json.dumps(dict(
                rows=[], lanes=[], backoff=writer.FETCH_BACKOFF_MAX, not_before=far, chunk=None)) + '\n')
            publisher.save_fetch_waits()
            self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MERGER)
            self.assertLess(publisher.fetch_not_before, far)
            kept = json.loads((self.root / writer.FETCH_WAITS).read_text())
            self.assertEqual(kept['backoff'], writer.FETCH_BACKOFF_MERGER)
            # The knob, kept within FETCH_BACKOFF_MIN..FETCH_BACKOFF_MAX.
            for value, ceiling in (('45', 45), ('5', writer.FETCH_BACKOFF_MIN), ('9000', writer.FETCH_BACKOFF_MAX),
                                   ('x', writer.FETCH_BACKOFF_MERGER)):
                with patch.dict(os.environ, OMA_PUBLISHER_BACKOFF_MAX_MERGER=value):
                    self.assertEqual(writer.backoff_ceiling(self.root), ceiling, value)
            # A stale busy file (a stopped or napping loop) or one that is not a count: the merger does not run.
            old = time.time() - writer.MERGER_ACTIVE_SECONDS - 60
            os.utime(busy, (old, old))
            self.assertFalse(writer.merger_active(self.root))
            publisher.note_fetch(['timeout'], 1)
            self.assertEqual(publisher.fetch_backoff, 2 * writer.FETCH_BACKOFF_MERGER)
            busy.write_text('?\n')
            self.assertFalse(writer.merger_active(self.root))
            self.assertEqual(writer.backoff_ceiling(self.root), writer.FETCH_BACKOFF_MAX)
            busy.write_text('0\n')
            self.assertTrue(writer.merger_active(self.root))

    # --- Dec 19 review (Codex + Neon, publisher-backoff 82140d2): less GitHub load while GitHub throttles ---------------

    def test_an_http_429_keeps_the_full_backoff_and_jitter_while_the_merger_runs(self):
        """(P1.1) 82140d2 capped every backoff at FETCH_BACKOFF_MERGER while the merger ran, an HTTP 429 too: repeated
        429s went 120/120/120 s (30 probes in the first hour) instead of 180/360/600 (8), all on the same grid. A 429's
        backoff keeps FETCH_BACKOFF_MAX and ends up to FETCH_BACKOFF_JITTER later; a fetch that comes ends it."""
        publisher, cold = self.cold_publisher()
        publisher.heartbeat.stop()
        busy = self.root / writer.MERGER_BUSY
        busy.write_text('7\n')
        publisher.gap, publisher.fetch_backoff, publisher.fetch_not_before = 180, 0, 0.0
        seen, lengths = [], []
        with (patch('sys.stdout', new_callable=__import__('io').StringIO),
              patch('random.uniform', side_effect=lambda low, high: high)):
            for _ in range(4):
                before = time.time()
                publisher.note_fetch(['rate'], 1)
                seen.append(publisher.fetch_backoff)
                lengths.append(publisher.fetch_not_before - before)
            self.assertEqual(seen, [180, 360, writer.FETCH_BACKOFF_MAX, writer.FETCH_BACKOFF_MAX])
            for backoff, length in zip(seen, lengths):   # (the drawn jitter at its top: FETCH_BACKOFF_JITTER later)
                self.assertAlmostEqual(length, backoff * (1 + writer.FETCH_BACKOFF_JITTER), delta=2)
            self.assertEqual(publisher.fetch_backoff_kind, 'rate')
            publisher.note_fetch(['timeout'], 1)   # (another failure while the 429's backoff runs: still no cap)
            self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MAX)
            publisher.note_fetch([], 1)            # A fetch came: the backoff and its class end.
            self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind), (0, None))
            publisher.note_fetch(['timeout'], 1)   # (a timeout keeps the merger ceiling, as before)
            self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MERGER)
        # An hour of 429s on every probe, the merger running all along: 8 probes at most, never closer than a gap.
        start = time.time()

        class Clock:
            now = start

            def time(self):
                return self.now

        clock, probes = Clock(), []
        publisher.fetch_backoff, publisher.fetch_backoff_kind, publisher.fetch_not_before = 0, None, 0.0
        with patch.object(writer, 'time', clock), patch('sys.stdout', new_callable=__import__('io').StringIO):
            while clock.now < start + 3600:
                probes.append(clock.now - start)
                os.utime(busy, (clock.now, clock.now))
                self.assertTrue(writer.merger_active(self.root))
                publisher.note_fetch(['rate'], 1)
                clock.now = max(clock.now + 1, publisher.fetch_not_before)
        self.assertLessEqual(len(probes), 8, probes)
        self.assertTrue(all(later - earlier >= 180 for earlier, later in zip(probes, probes[1:])), probes)

    def test_an_http_429_backoff_is_kept_with_its_class_and_never_clamped_to_the_merger_ceiling(self):
        """(P1.1) clamp_backoff (run on every save) cut a kept 600 s cooldown to the merger ceiling. A 429's backoff is
        kept on disk with its class, a restart keeps both, and neither this process nor another one shortens it."""
        publisher, cold = self.cold_publisher()
        publisher.heartbeat.stop()
        (self.root / writer.MERGER_BUSY).write_text('7\n')
        publisher.gap = 180
        with patch('sys.stdout', new_callable=__import__('io').StringIO):
            for _ in range(3):
                publisher.note_fetch(['rate'], 1)
            publisher.save_fetch_waits()
        self.assertEqual((publisher.fetch_backoff, getattr(publisher, 'fetch_backoff_kind', None)),
                         (writer.FETCH_BACKOFF_MAX, 'rate'))
        kept = json.loads((self.root / writer.FETCH_WAITS).read_text())
        self.assertEqual((kept['backoff'], kept.get('backoff_kind')), (writer.FETCH_BACKOFF_MAX, 'rate'))
        self.assertGreater(kept['not_before'], time.time() + writer.FETCH_BACKOFF_MAX - 5)
        publisher.clamp_backoff()
        self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MAX)
        restarted = self.sole(cold, *self.cold_args)
        restarted.heartbeat.stop()
        self.assertEqual((restarted.fetch_backoff, restarted.fetch_backoff_kind), (writer.FETCH_BACKOFF_MAX, 'rate'))
        restarted.save_fetch_waits()
        self.assertEqual(restarted.fetch_not_before, kept['not_before'])
        # Another process's running 429 backoff is taken whole, with its class.
        other = self.sole(cold, *self.cold_args)
        other.heartbeat.stop()
        other.fetch_backoff, other.fetch_backoff_kind, other.fetch_not_before = 0, None, 0.0
        other.save_fetch_waits()
        self.assertEqual((other.fetch_backoff, other.fetch_backoff_kind), (writer.FETCH_BACKOFF_MAX, 'rate'))
        self.assertEqual(other.fetch_not_before, kept['not_before'])

    def test_the_direct_fetch_asks_nothing_without_the_merger_or_a_missing_ref_and_keeps_a_429_backoff(self):
        """(P1.2) 82140d2's direct_fetch always added main: with no merger, an empty selection or everything here it
        still fetched every DIRECT_FETCH_PACE seconds, and the main fetch that came ended any backoff."""
        publisher, cold = self.cold_publisher()
        publisher.heartbeat.stop()
        publisher.tips = None
        error = self.ls_remote_failure('timeout')
        nothing = patch.object(writer, 'fetch_refs', side_effect=AssertionError('unexpected fetch'))
        with (nothing, patch.object(writer, 'import_review_objects', return_value=set()),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            self.assertFalse(publisher.direct_fetch(60, error))   # (the rows' heads are missing; the merger is off)
        self.assertEqual(publisher.fetch_waits, {})
        writer.fetch_refs(cold, [f'refs/pull/{n}/head' for n in (1, 2, 3)])
        (self.root / writer.MERGER_BUSY).write_text('3\n')
        publisher.fetch_backoff, publisher.fetch_backoff_kind, publisher.fetch_not_before = 360, 'rate', 0.0
        with (nothing, patch.object(writer, 'import_review_objects', return_value=set()),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            self.assertFalse(publisher.direct_fetch(60, error))   # (the merger runs; every input is here)
            self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind), (360, 'rate'))
            publisher.remote_failed(error)                        # run() backs off for the ls-remote, as before
        self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind), (writer.FETCH_BACKOFF_MAX, 'rate'))
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], [None] * 3)

    def test_the_direct_fetch_returns_a_row_whose_pull_head_moved_instead_of_fetching_it_every_pace(self):
        """(P2) A pull request force-pushed since its review: its pull ref comes with another head. 82140d2 counted the
        fetch as come and left the row as it was (no wait, nothing returned), so it was fetched again every pace."""
        publisher, cold = self.cold_publisher()
        publisher.heartbeat.stop()
        publisher.tips = None
        (self.root / writer.MERGER_BUSY).write_text('3\n')
        self.git('push', '-q', '-f', 'origin', f"{self.rows[1]['head']}:refs/pull/1/head")
        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            self.assertTrue(publisher.direct_fetch(60, self.ls_remote_failure('timeout')))
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], ['retry', None, None])
        self.assertEqual(publisher.fetch_waits, {})
        self.assertEqual(publisher.fetch_backoff, 0)
        publisher.fetch_not_before = 0
        with (patch.object(writer, 'fetch_refs', side_effect=AssertionError('unexpected fetch')),
              patch.object(writer, 'import_review_objects', return_value=set()),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            self.assertFalse(publisher.direct_fetch(60, self.ls_remote_failure('timeout')))   # (nothing missing now)

    def test_a_direct_fetch_that_leaves_shallow_lock_backs_off_and_its_rows_wait(self):
        """(P2) A direct fetch whose timeout strands shallow.lock: the rows not here wait (their deadlines run, no miss
        counted against them), the backoff starts, and the run loop restarts in a fresh checkout."""
        publisher, cold = self.cold_publisher()
        publisher.heartbeat.stop()
        publisher.tips = None
        (self.root / writer.MERGER_BUSY).write_text('3\n')
        fetch, calls = self.slow_refs(writer.MAIN, lock=cold / '.git/shallow.lock')
        with (patch.object(writer, 'fetch_refs', fetch),
              patch.object(writer, 'import_review_objects', return_value=set()),
              patch('sys.stdout', new_callable=__import__('io').StringIO) as out):
            self.assertTrue(publisher.direct_fetch(60, self.ls_remote_failure('timeout')))
        self.assertEqual(len(calls), 1)
        self.assertIn('direct fetch left shallow.lock', out.getvalue())
        self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MIN)
        self.assertEqual(sorted(publisher.fetch_waits), sorted(self.wait(n) for n in (1, 2, 3)))
        self.assertTrue(all(entry['misses'] == 0 for entry in publisher.fetch_waits.values()), publisher.fetch_waits)
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], [None] * 3)
        self.assertEqual(writer.stale_checkout_lock(cold), 'shallow.lock')

    def test_rows_are_deferred_until_the_backoff_ends_and_never_tried_rows_not_at_all(self):
        """(P1.3) settle_fetch deferred every waiting row at least a push gap (180 s), past the 120 s backoff and the
        30 s pace, rows never tried (misses 0) too: the publisher woke at the backoff's end to skip them."""
        publisher, cold = self.cold_publisher()
        publisher.heartbeat.stop()
        (self.root / writer.MERGER_BUSY).write_text('3\n')
        publisher.gap = 180
        fetch, calls = self.slow_refs(*(f'refs/pull/{n}/head' for n in (1, 2, 3)))
        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'FETCH_CHUNK', 1), patch.object(writer, 'fetch_refs', fetch),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            publisher.prepare(60)
        # Rows 1 and 2 timed out (a miss each); row 3 was never tried (the pass's failure cap).
        self.assertEqual([publisher.fetch_waits[self.wait(n)]['misses'] for n in (1, 2, 3)], [1, 1, 0])
        self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MERGER)
        ends = publisher.fetch_not_before
        members = [writer.Revision(row['pr'], row['head']) for row in self.rows]
        for member, row_id in zip(members[:2], (1, 2)):
            self.assertAlmostEqual(publisher.deferred[member] - time.monotonic(), ends - time.time(), delta=2)
            entry = publisher.fetch_waits[self.wait(row_id)]
            self.assertAlmostEqual(entry['next'], ends, delta=1)
        self.assertNotIn(members[2], publisher.deferred)
        # An offline pass under the backoff (hold_offline) keeps the never-tried row selectable, the others deferred to
        # the backoff's end at most.
        with patch('sys.stdout', new_callable=__import__('io').StringIO):
            publisher.hold_offline(60)
        self.assertNotIn(members[2], publisher.deferred)
        self.assertEqual(publisher.fetch_waits[self.wait(3)]['next'], publisher.fetch_waits[self.wait(3)]['last'])
        for member in members[:2]:
            self.assertLessEqual(publisher.deferred[member] - time.monotonic(), ends - time.time() + 1)

    def test_a_busy_file_caught_between_its_truncate_and_its_write_still_reads_as_the_merger_running(self):
        """(P2) merger_loop.sh rewrites <root>/busy in place: a read between its truncate and its write found it empty,
        and the merger was taken as stopped for that moment (the backoff ceiling jumped to FETCH_BACKOFF_MAX)."""
        busy = self.root / writer.MERGER_BUSY
        busy.write_text('')
        with patch.object(writer.time, 'sleep', side_effect=lambda seconds: busy.write_text('5\n')) as sleep:
            self.assertTrue(writer.merger_active(self.root))
        self.assertEqual(sleep.call_count, 1)
        busy.write_text('')
        with patch.object(writer.time, 'sleep') as sleep:   # (still empty: not a count, so no merger)
            self.assertFalse(writer.merger_active(self.root))
        self.assertEqual(sleep.call_count, writer.MERGER_BUSY_READS - 1)

    def ls_remote_failure(self, kind):
        command = ['git', '-C', 'x', 'ls-remote', '--refs', '--heads', 'origin']
        if kind == 'timeout':
            return subprocess.TimeoutExpired(command, 25)
        status = {'rate': 429, 'server': 502}[kind]
        stderr = f'error: RPC failed; HTTP {status} curl 22 The requested URL returned error: {status}\n'
        return subprocess.CalledProcessError(128, command, stderr=stderr)

    def test_an_ls_remote_timeout_still_tries_the_fetch_and_only_a_failed_fetch_backs_off(self):
        publisher, cold = self.cold_publisher()
        publisher.tips = None
        (self.root / writer.MERGER_BUSY).write_text('4\n')   # (the merger runs: its review slots offer the rows)
        calls, real = [], writer.fetch_refs
        heads = {row['head'] for row in self.rows}
        self.assertEqual(writer.local_commits(cold, heads), set())
        with (patch.object(writer, 'remote_tips', side_effect=self.ls_remote_failure('timeout')),
              patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'fetch_refs', side_effect=lambda repo, refs, **o: [calls.append(list(refs)),
                                                                                     real(repo, refs, **o)]),
              patch('sys.stdout', new_callable=__import__('io').StringIO) as out):
            with self.assertRaises(subprocess.TimeoutExpired) as raised:
                publisher.step()
            publisher.heartbeat.stop()
            publisher.remote_failed(raised.exception)   # run() next: already decided, no backoff for the ls-remote.
        self.assertTrue(raised.exception.fetch_noted)
        # The fetch went by name and sha alone: main first, then every row's head (and base when not here).
        self.assertEqual(calls[0][0], writer.MAIN)
        self.assertEqual({ref for call in calls for ref in call} - {writer.MAIN},
                         {f"refs/pull/{row['pr']}/head" for row in self.rows})
        self.assertEqual(writer.local_commits(cold, heads), heads)
        # It came: no backoff, the next ls-remote after a fixed pace; nothing returned, no row waits, the tips unread.
        self.assertEqual(publisher.fetch_backoff, 0)
        self.assertAlmostEqual(publisher.fetch_not_before, time.time() + writer.DIRECT_FETCH_PACE, delta=5)
        self.assertEqual(publisher.fetch_waits, {})
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], [None] * 3)
        self.assertIsNone(publisher.tips)
        self.assertIsNone(self.fake.attempt)
        self.assertIn('ls-remote timeout: direct fetch of main and 3 refs came, 3 of 3 rows', out.getvalue())

    def test_an_hour_of_ls_remote_timeouts_fetches_once_then_backs_off_with_nothing_missing(self):
        """Every ls-remote times out (25 s, on the fake clock), the merger runs all hour, every fetch comes: the rows'
        inputs are fetched once; with nothing missing after that no fetch is tried (82140d2 fetched main every
        DIRECT_FETCH_PACE + 25 s for the hour, about 65 fetches, each ending the backoff), and the ls-remote backs off
        up to the merger ceiling. No row goes back."""
        publisher, cold = self.cold_publisher()
        start = time.time()
        self.use(int(start) + 7200)
        busy = self.root / writer.MERGER_BUSY
        busy.write_text('4\n')
        os.utime(busy, (start, start))

        class Clock:
            now = start

            def time(self):
                return self.now

            def monotonic(self):
                return 1e6 + self.now - start

            def sleep(self, seconds):
                self.now += max(0.0, seconds)
                os.utime(busy, (self.now, self.now))   # (the merger's dispatcher rewrites it on every pass)

        class Heartbeat:
            def open(self, until):
                pass

            def close(self):
                pass

            def stop(self):
                pass

        clock, counts, backoffs = Clock(), dict(ls_remote=0, fetch=0), set()
        real_fetch = writer.fetch_refs

        def tips(repo, **options):
            counts['ls_remote'] += 1
            clock.now += 25
            raise self.ls_remote_failure('timeout')

        def fetch(repo, refs, **options):
            counts['fetch'] += 1
            backoffs.add(publisher.fetch_backoff)
            return real_fetch(repo, refs, **options)

        publisher.tips, publisher.deadline, publisher.heartbeat = None, start + 3600, Heartbeat()
        with (patch.object(writer, 'time', clock), patch.object(writer, 'remote_tips', side_effect=tips),
              patch.object(writer, 'fetch_refs', fetch),
              patch.object(writer, 'import_review_objects', return_value=set()),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            publisher.run()
        self.assertEqual(counts['fetch'], 1, counts)
        self.assertEqual(backoffs, {0})
        self.assertLessEqual(counts['ls_remote'], 3600 // (writer.FETCH_BACKOFF_MERGER + 25) + 6, counts)
        self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MERGER)
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], [None] * 3)
        self.assertEqual(publisher.fetch_waits, {})

    def test_a_direct_fetch_that_fails_backs_off_and_a_429_ls_remote_tries_no_fetch(self):
        publisher, cold = self.cold_publisher()
        publisher.tips = None
        (self.root / writer.MERGER_BUSY).write_text('4\n')
        calls = []

        def refuse(repo, refs, **options):
            calls.append(list(refs))
            raise subprocess.CalledProcessError(128, ['git', 'fetch', *refs],
                                                stderr='error: RPC failed; HTTP 503 curl 22 The requested URL '
                                                       'returned error: 503\n')
        with (patch.object(writer, 'remote_tips', side_effect=self.ls_remote_failure('server')),
              patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'fetch_refs', side_effect=refuse),
              patch('sys.stdout', new_callable=__import__('io').StringIO) as out):
            with self.assertRaises(subprocess.CalledProcessError) as raised:
                publisher.step()
            publisher.heartbeat.stop()
            publisher.remote_failed(raised.exception)
        self.assertTrue(raised.exception.fetch_noted)
        self.assertEqual(calls[0][0], writer.MAIN)
        self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MIN)   # (backed off once, not twice)
        self.assertGreater(publisher.fetch_not_before, time.time() + writer.FETCH_BACKOFF_MIN - 5)
        self.assertIn('GitHub fetch server: no candidate fetch for', out.getvalue())
        # The rows wait in their place (none returned), their deadlines running.
        self.assertEqual(sorted(publisher.fetch_waits), sorted(self.wait(n) for n in (1, 2, 3)))
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], [None] * 3)
        # Under that backoff, and after an HTTP 429 on the ls-remote: no fetch is tried, run() backs off as before.
        for not_before in (publisher.fetch_not_before, 0):
            publisher.fetch_not_before = not_before
            backoff = publisher.fetch_backoff
            error = self.ls_remote_failure('rate')
            with patch.object(writer, 'fetch_refs', side_effect=AssertionError('unexpected fetch')):
                self.assertFalse(publisher.direct_fetch(60, error))
            with patch('sys.stdout', new_callable=__import__('io').StringIO):
                publisher.remote_failed(error)
            self.assertEqual(publisher.fetch_backoff, 2 * backoff)
        # The turn's own ls-remote tries the fetch the same way (once the rows' deferral ran out: with no row whose
        # inputs are missing in the selection, nothing is fetched, not even main).
        publisher.tips, publisher.fetch_not_before, calls[:] = dict(self.tips), 0, []
        publisher.deferred.clear()
        with (patch.object(writer, 'remote_tips', side_effect=self.ls_remote_failure('timeout')),
              patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'fetch_refs', side_effect=refuse),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            with self.assertRaises(subprocess.TimeoutExpired) as raised:
                publisher.turn(60, 30, 150)
        self.assertTrue(raised.exception.fetch_noted)
        self.assertEqual(calls[0][0], writer.MAIN)

    def test_a_wait_out_of_the_limited_frontier_keeps_its_deadline_and_is_returned_from_the_store(self):
        publisher, cold = self.cold_publisher()
        fetch, calls = self.slow_refs('refs/pull/1/head')
        member = self.wait(1)
        real = writer.frontier
        without_1 = lambda *args, **options: [row for row in real(*args, **options) if row['id'] != 1]  # noqa: E731
        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'FETCH_CHUNK', 1), patch.object(writer, 'fetch_refs', fetch),
              patch('sys.stdout', new_callable=__import__('io').StringIO) as out):
            publisher.prepare(60)
            first = publisher.fetch_waits[member]['first']
            # Out of the frontier (a deeper backlog) and its last miss long ago: the store still has the offer, so the
            # wait and its deadline stay (86ddec7 dropped it after 1,800 s, so it came back with a fresh 900 s).
            publisher.fetch_waits[member]['last'] -= 3 * writer.FETCH_DEFER_LIMIT
            publisher.fetch_not_before = 0
            with patch.object(writer, 'frontier', side_effect=without_1):
                publisher.waits_read_at = 0
                publisher.prepare(60)
                self.assertEqual(publisher.fetch_waits[member]['first'], first)
                self.assertIsNone(self.fake.rows[1]['disposition'])
                # Past its deadline it goes back from the store's row, though no frontier shows it.
                publisher.fetch_waits[member]['first'] -= writer.FETCH_DEFER_LIMIT
                publisher.prepare(60)
        self.assertEqual(self.fake.rows[1]['disposition'], 'retry')
        self.assertNotIn(member, publisher.fetch_waits)
        self.assertIn('returned 1 checked reviews (fetch-missing)', out.getvalue())
        # A wait whose row is no longer undecided in the store is forgotten (store read, not age).
        publisher.fetch_waits[(99, 'x')] = dict(pr=99, head='f' * 40, first=time.time(), last=time.time(), misses=1,
                                                next=time.time())
        publisher.waits_read_at = 0
        publisher.expire_fetch_waits([])
        self.assertNotIn((99, 'x'), publisher.fetch_waits)

    def test_pull_refs_go_by_number(self):
        self.assertLess(writer.ref_order('refs/pull/9999/head'), writer.ref_order('refs/pull/10000/head'))
        self.assertLess(writer.ref_order('refs/pull/10000/head'), writer.ref_order('a' * 40))
        repo = self.root / 'cold'
        repo.mkdir()
        calls = []
        refs = {'refs/pull/10000/head', 'refs/pull/9999/head', 'refs/pull/123/head', 'b' * 40}
        with patch.object(writer, 'fetch_refs', side_effect=lambda repo, requested, **o: calls.append(requested)):
            writer.fetch_in_chunks(repo, [], refs, 1)
        self.assertEqual(calls, [['refs/pull/123/head'], ['refs/pull/9999/head'], ['refs/pull/10000/head'], ['b' * 40]])
        # The publisher's order: refs that missed before last, then by number.
        publisher, cold = self.cold_publisher()
        seen = {}
        with (patch.object(writer, 'import_review_objects', return_value=set()),
              patch.object(writer, 'checkout_inputs', side_effect=lambda *a, **o: seen.update(order=o['order']) or [])):
            publisher.prepare(60)
        self.assertEqual(sorted(['refs/pull/10000/head', 'refs/pull/9999/head'], key=seen['order']),
                         ['refs/pull/9999/head', 'refs/pull/10000/head'])

    def test_an_unnamed_error_splits_its_chunk_so_one_ref_holds_back_only_itself(self):
        repo = self.root / 'cold'
        repo.mkdir()
        refs = [f'refs/pull/{n}/head' for n in range(1, 9)]
        calls = []

        def fetch(repo, requested, **options):
            calls.append(list(requested))
            if 'refs/pull/5/head' in requested:
                raise subprocess.CalledProcessError(128, 'git fetch',
                                                    stderr='fatal: unable to access: The requested URL returned '
                                                           'error: 403\n')
        with patch.object(writer, 'fetch_refs', side_effect=fetch):
            outcome = writer.fetch_in_chunks(repo, [], set(refs), 8)
        # (r4) Both halves are sent at each level, nothing inferred from the whole's failure.
        self.assertEqual(calls, [refs, refs[:4], refs[4:], refs[4:6], refs[6:], refs[4:5], refs[5:6]])
        # The other seven came; GitHub answered, so no failure is counted (no backoff); the one ref waits.
        self.assertEqual((outcome.waiting, outcome.attempted, outcome.failures, outcome.gone),
                         ({'refs/pull/5/head'}, {'refs/pull/5/head'}, [], set()))
        # Within the budget only: three calls, then the rest waits.
        del calls[:]
        with patch.object(writer, 'fetch_refs', side_effect=fetch):
            outcome = writer.fetch_in_chunks(repo, [], set(refs), 8, budget=writer.FetchBudget(calls=3))
        self.assertEqual(calls, [refs, refs[:4], refs[4:]])
        self.assertEqual(outcome.waiting, set(refs[4:]))
        # Nothing came: the failure counts (the backoff). The transport is never split.
        for text, kind, sent in (('fatal: unable to access: The requested URL returned error: 403\n', 'error', 3),
                                 ('fatal: early EOF\n', 'network', 1)):
            del calls[:]
            with patch.object(writer, 'fetch_refs', side_effect=lambda repo, requested, **o: [
                    calls.append(requested), (_ for _ in ()).throw(
                        subprocess.CalledProcessError(128, 'git fetch', stderr=text))]):
                outcome = writer.fetch_in_chunks(repo, [], set(refs[:2]), 8)
            self.assertEqual((len(calls), outcome.failures, outcome.waiting), (sent, [kind], set(refs[:2])), text)

    def test_lane_objects_go_in_chunks_within_the_budget_without_a_ref_by_ref_fan_out(self):
        rows = [dict(id=n, landing=dict(objects_ref=f'refs/tags/staging/{n}')) for n in range(50)]
        refs = sorted(row['landing']['objects_ref'] for row in rows)
        refusal = subprocess.CalledProcessError(128, 'git fetch', stderr='The requested URL returned error: 429\n')
        budget = writer.FetchBudget(calls=0)   # (the PR rows' calls are spent: the lane calls remain)
        outcome = writer.FetchOutcome()
        with (patch.object(writer, 'site_blobs_from_store'),
              patch.object(writer, 'lane_objects_missing', return_value=True),
              patch.object(writer, 'fetch_refs', side_effect=refusal) as fetch):
            self.assertEqual(writer.fetch_lane_objects(self.repo, rows, budget.lane(), outcome), rows)
            self.assertEqual(fetch.call_count, 1)   # 86ddec7: 51 calls (the chunk, then each of its 50 refs).
            self.assertEqual((outcome.waiting, outcome.failures, budget.stopped), (set(refs), ['rate'], 'HTTP 429'))
            fetch.reset_mock()
            writer.fetch_lane_objects(self.repo, rows, budget.lane())   # Stopped for the turn: nothing sent.
            self.assertEqual(fetch.call_count, 0)
        # A lane that deleted its tag: Git names it, it is gone, the rest is sent again (2 calls, not 1 + 50).
        calls = []

        def fetch(repo, requested, **options):
            calls.append(list(requested))
            if 'refs/tags/staging/3' in requested:
                raise subprocess.CalledProcessError(128, 'git fetch',
                                                    stderr="fatal: couldn't find remote ref refs/tags/staging/3\n")
        outcome = writer.FetchOutcome()
        with (patch.object(writer, 'site_blobs_from_store'),
              patch.object(writer, 'lane_objects_missing', side_effect=lambda repo, row: not calls),
              patch.object(writer, 'fetch_refs', side_effect=fetch)):
            writer.fetch_lane_objects(self.repo, rows, writer.FetchBudget(calls=0).lane(), outcome)
        self.assertEqual(len(calls), 2)
        self.assertEqual((outcome.gone, outcome.waiting), ({'refs/tags/staging/3'}, set()))

    def test_two_processes_on_one_root_merge_their_waits(self):
        publisher, cold = self.cold_publisher()
        order, deadline = self.cold_args
        other = self.sole(cold, order, deadline)
        now, head = time.time(), self.rows[0]['head']
        entry = lambda pr, first: dict(pr=pr, head=head, first=first, last=now, misses=1, next=now)  # noqa: E731
        publisher.fetch_waits[(1, 'a')] = entry(1, now - 100)
        publisher.fetch_waits[(3, 'c')] = entry(3, now - 10)
        publisher.save_fetch_waits()
        other.fetch_waits[(2, 'b')] = entry(2, now - 50)
        other.fetch_waits[(3, 'c')] = entry(3, now - 300)   # The same wait, seen earlier by the other process.
        other.fetch_backoff, other.fetch_not_before = 120, now + 120
        other.save_fetch_waits()
        kept = json.loads((self.root / writer.FETCH_WAITS).read_text())
        self.assertEqual(sorted(row['id'] for row in kept['rows']), [1, 2, 3])   # 86ddec7: the last save won.
        self.assertEqual({row['id']: row['first'] for row in kept['rows']}[3], now - 300)   # The earlier deadline.
        # A wait one process ends is not brought back by the other, and the longer backoff holds for both.
        publisher.forget_wait((1, 'a'))
        publisher.save_fetch_waits()
        other.save_fetch_waits()
        kept = json.loads((self.root / writer.FETCH_WAITS).read_text())
        self.assertEqual(sorted(row['id'] for row in kept['rows']), [2, 3])
        self.assertNotIn((1, 'a'), other.fetch_waits)
        self.assertEqual((publisher.fetch_backoff, kept['backoff']), (120, 120))
        self.assertEqual(publisher.fetch_waits[(3, 'c')]['first'], now - 300)

    # --- r5: review of 100640b (Codex, Neon): the fence push backs off; lane waits expire with tips ------------------

    REFUSAL = 'error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429\n'

    def simulated_hour(self, publisher, start, *, git=None, fetch=None, store=None, tick=None):
        """publisher.run() for one simulated hour from `start` (a fake clock in writer_publish; tick(seconds) after every
        sleep), with git, fetch_refs and the store replaced where given. The log."""
        class Clock:
            now = start

            def time(self):
                return self.now

            def monotonic(self):
                return 1e6 + self.now - start

            def sleep(self, seconds):
                self.now += max(0.0, seconds)
                if tick is not None:
                    tick(self.now - start)

        class Heartbeat:
            beats = failures = 0

            def open(self, until):
                pass

            def close(self):
                pass

            def stop(self):
                pass

        clock = self.clock = Clock()
        publisher.deadline = start + 3600
        publisher.heartbeat = Heartbeat()
        patches = [patch.object(writer, 'time', clock),
                   patch.object(writer, 'import_review_objects', return_value=set())]
        for name, replacement in (('git', git), ('fetch_refs', fetch), ('store', store)):
            if replacement is not None:
                patches.append(patch.object(writer, name, replacement))
        with patch('sys.stdout', new_callable=__import__('io').StringIO) as out:
            for patcher in patches:
                patcher.start()
            try:
                publisher.run()
            finally:
                for patcher in reversed(patches):
                    patcher.stop()
        return out.getvalue()

    def fence_hour(self, mode, heal_at=None):
        """run() for one simulated hour by a publisher that has not fenced yet, while ls-remote and fetch answer and its
        fence push gets HTTP 429 (mode 'refused': nothing lands; 'lost': the push lands, its reply is a 429) until
        heal_at seconds (never: None). The publisher, the remote calls [(seconds, kind)] and the log."""
        publisher, cold = self.cold_publisher()
        publisher.owner = publisher.tips = None
        start = time.time()
        self.use(int(start) + 7200)
        calls, now = [], lambda: self.clock.now - start  # noqa: E731
        real_git, real_fetch = writer.git, writer.fetch_refs

        def git(repo, *args, **options):
            if 'ls-remote' in args:
                calls.append((now(), 'ls-remote'))
            fencing = 'push' in args and '--atomic' not in args and args[-1].endswith(f':{writer.OWNER}')
            if fencing:
                calls.append((now(), 'push'))
                if heal_at is None or now() < heal_at:
                    if mode == 'lost':
                        real_git(repo, *args, **options)
                    raise subprocess.CalledProcessError(128, ['git', '-C', str(repo), *args], stderr=self.REFUSAL)
            return real_git(repo, *args, **options)

        def fetch(repo, refs, **options):
            calls.append((now(), 'fetch'))
            return real_fetch(repo, refs, **options)
        out = self.simulated_hour(publisher, start, git=git, fetch=fetch)
        return publisher, cold, calls, out

    def test_an_hour_of_http_429_on_the_fence_push_alone_is_bounded_and_kept_on_disk(self):
        """(r5, item 1) 100640b: ls-remote and fetch answer, the fence push gets HTTP 429. fence() swallowed the push
        error and raised a plain RuntimeError, so no backoff was recorded and run() fenced again every 5 s: ls-remote,
        fetch, push, ls-remote, 2,880 calls an hour. The push's error is now raised as a transient failure with the
        persisted backoff: about ten fences an hour (30, 60, ... 600 s), never fenced without the remote showing it."""
        publisher, cold, calls, out = self.fence_hour('refused')
        kinds = [kind for _, kind in calls]
        print(f'\n  fence push refused for an hour: {len(calls)} GitHub calls/h (ls-remote {kinds.count("ls-remote")}, '
              f'fetch {kinds.count("fetch")}, push {kinds.count("push")})', file=sys.stderr)
        self.assertLessEqual(len(calls), 4 * 12, calls)          # (four calls a fence, one fence a backoff)
        self.assertLessEqual(kinds.count('push'), 12, calls)
        self.assertGreaterEqual(kinds.count('push'), 5, calls)
        self.assertIsNone(publisher.owner)
        self.assertEqual(writer.remote_tips(cold)[writer.OWNER], self.tips[writer.OWNER])   # Never fenced.
        self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MAX)
        self.assertIn('GitHub fetch rate: no candidate fetch for 600s', out)
        kept = json.loads((self.root / writer.FETCH_WAITS).read_text())
        self.assertEqual((kept['backoff'], kept['not_before']), (publisher.fetch_backoff, publisher.fetch_not_before))
        # The offline passes between fences kept the rows' waits: they went back at their deadline.
        self.assertEqual([self.fake.rows[n]['disposition'] for n in (1, 2, 3)], ['retry'] * 3)
        # A fence a backoff apart: no two pushes closer than FETCH_BACKOFF_MIN.
        pushes = [at for at, kind in calls if kind == 'push']
        self.assertTrue(all(later - earlier >= writer.FETCH_BACKOFF_MIN for earlier, later in zip(pushes, pushes[1:])),
                        pushes)

    def test_a_fence_push_whose_reply_is_lost_is_confirmed_without_a_backoff(self):
        """(r5, item 1) A push that landed although its reply was a 429 is a fence (the remote is read either way): no
        backoff, no second push."""
        publisher, cold, calls, out = self.fence_hour('lost')
        self.assertEqual([kind for _, kind in calls].count('push'), 1, calls)
        self.assertIsNotNone(publisher.owner)
        self.assertEqual(writer.remote_tips(cold)[writer.OWNER], publisher.owner)
        self.assertNotIn('GitHub fetch rate', out)
        self.assertEqual(publisher.fetch_backoff, 0)

    def test_a_refused_fence_push_fences_once_promptly_when_github_answers_again(self):
        """(r5, item 1) Refused for 30 minutes, then the push lands: fenced once, as soon as the backoff then left ends."""
        publisher, cold, calls, out = self.fence_hour('refused', heal_at=1800)
        pushes = [at for at, kind in calls if kind == 'push']
        self.assertLessEqual(len([at for at in pushes if at < 1800]), 8, pushes)
        self.assertEqual(len([at for at in pushes if at >= 1800]), 1, pushes)   # Fenced once, then never again.
        healed = [at for at in pushes if at >= 1800][0]
        self.assertLessEqual(healed, 1800 + writer.FETCH_BACKOFF_MAX * (1 + writer.FETCH_BACKOFF_JITTER) + 11, pushes)
        self.assertEqual(writer.remote_tips(cold)[writer.OWNER], publisher.owner)

    def test_a_fence_push_refused_through_step_backs_off_before_run_sees_it_and_a_restart_keeps_it(self):
        publisher, cold = self.cold_publisher()
        publisher.owner = publisher.tips = None
        real_git = writer.git

        def git(repo, *args, **options):
            if 'push' in args:
                raise subprocess.CalledProcessError(128, ['git', '-C', str(repo), *args], stderr=self.REFUSAL)
            return real_git(repo, *args, **options)
        with patch.object(writer, 'git', git), patch('sys.stdout', new_callable=__import__('io').StringIO):
            with self.assertRaises(subprocess.CalledProcessError) as raised:
                publisher.step()
        self.assertTrue(raised.exception.fence_push)
        self.assertTrue(getattr(raised.exception, 'fetch_noted', False))   # (run() does not back off a second time)
        kept = json.loads((self.root / writer.FETCH_WAITS).read_text())
        self.assertEqual((kept['backoff'], publisher.fetch_backoff), (writer.FETCH_BACKOFF_MIN,) * 2)
        with (patch.object(writer, 'remote_tips', side_effect=AssertionError('unexpected ls-remote')),
              patch.object(writer, 'fetch_refs', side_effect=AssertionError('unexpected fetch')),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            self.assertTrue(1 <= publisher.step() <= 10)
            restarted = self.sole(cold, *self.cold_args)
            self.assertEqual(restarted.fetch_not_before, kept['not_before'])
            self.assertTrue(1 <= restarted.step() <= 10)
        restarted.heartbeat.stop()
        publisher.heartbeat.stop()

    def test_an_hour_of_http_429_on_candidate_fetches_with_main_moving_returns_every_lane_row_at_its_deadline(self):
        """(r5, item 2) 100640b expired lane waits only on a pass without tips. ls-remote answers and main moves, and
        every candidate fetch gets HTTP 429: each turn found main not here under the backoff, held its lane rows and
        kept its tips, so no lane wait expired (90 of 120 went past their deadline, none returned). They now expire
        on every pass: each row goes back FETCH_DEFER_LIMIT after its wait started, give or take a pass."""
        publisher, cold = self.cold_publisher()
        start = time.time()
        self.use(int(start) + 7200)
        test, arrived, started, returned, calls = self, [], {}, {}, dict(ls_remote=0, fetch=0, tips=0)
        moves = []
        real_git, real_fetch = writer.git, writer.fetch_refs

        def git(repo, *args, **options):
            if 'ls-remote' in args:
                calls['ls_remote'] += 1
            return real_git(repo, *args, **options)

        def fetch(repo, refs, **options):
            if set(refs) <= set(writer.REFS):
                calls['tips'] += 1
                return real_fetch(repo, refs, **options)   # main's objects come.
            calls['fetch'] += 1
            raise subprocess.CalledProcessError(128, ['timeout', 'git', 'fetch', 'origin', *refs], stderr=self.REFUSAL)

        def store(sql, **options):
            if 'merger_handoff.return_lane(' in sql:
                for number in _re.search(r'ARRAY\[([0-9,]*)\]', sql)[1].split(','):
                    returned[int(number)] = test.clock.now - start
            return self.fake(sql)

        def tick(seconds):
            for key, first in publisher.lane_waits.items():
                started.setdefault(key[0], first - start)
            while len(arrived) < 120 and 15 + 30 * len(arrived) <= seconds:
                row = test.lane_row(len(arrived), 15 + 30 * len(arrived))
                test.fake.rows[row['id']] = row
                arrived.append(15 + 30 * len(arrived))
            if seconds >= 60 * (len(moves) + 1):   # Another writer moves main every minute.
                test.move_main()
                moves.append(seconds)
        out = self.simulated_hour(publisher, start, git=git, fetch=fetch, store=store, tick=tick)
        late = sorted(n for n, first in started.items() if first + writer.FETCH_DEFER_LIMIT + 20 < 3600
                      and n not in returned)
        overdue = [at - started[n] - writer.FETCH_DEFER_LIMIT for n, at in returned.items()]
        print(f'\n  candidate fetches refused, main moving: {len(started)} lane waits, {len(returned)} returned '
              f'({sum(1 for s in overdue if s > 20)} more than 20 s after their deadline, the latest '
              f'{max(overdue, default=0):.0f} s), {len(late)} past their deadline not returned; GitHub calls/h: '
              f'ls-remote {calls["ls_remote"]}, candidate fetch {calls["fetch"]}, tips fetch {calls["tips"]}',
              file=sys.stderr)
        self.assertEqual(len(arrived), 120)
        self.assertGreaterEqual(len(moves), 50)
        self.assertIn('main moved by another writer', out)
        self.assertEqual(late, [])
        due = {n for n, first in started.items() if first + writer.FETCH_DEFER_LIMIT + 20 < 3600}
        self.assertGreaterEqual(len(due), 80)
        self.assertTrue(due <= set(returned), sorted(due - set(returned)))
        for row_id, at in returned.items():
            first = started[row_id]
            self.assertTrue(first + writer.FETCH_DEFER_LIMIT <= at <= first + writer.FETCH_DEFER_LIMIT + 20,
                            (row_id, first, at))
            self.assertEqual(self.fake.rows[row_id]['disposition'], 'returned')
        self.assertTrue(all(self.fake.rows[row_id]['disposition'] is None
                            for row_id in started if row_id not in returned))
        self.assertLessEqual(calls['fetch'], 30, calls)   # (the backoff still bounds the candidate fetches)

    def test_the_staging_sweep_reads_no_tags_under_the_fetch_backoff(self):
        """(r5, smaller) 100640b's sweep_staging ran its ls-remote of the staging tags on a pass between turns while
        the fetch backoff held (tips kept). It now waits for the backoff to end, and sweeps once then."""
        publisher, cold = self.cold_publisher()
        publisher.lanes_seen = True
        now = time.time()
        publisher.fetch_not_before, publisher.not_before = now + 300, now + 100   # (between turns, under the backoff)
        real_git, reads = writer.git, []

        def git(repo, *args, **options):
            if 'ls-remote' in args or 'push' in args:
                reads.append(args)
            return real_git(repo, *args, **options)
        with (patch.object(writer, 'git', git), patch.object(writer, 'fetch_refs', side_effect=AssertionError('fetch')),
              patch.object(writer, 'import_review_objects', return_value=set()),
              patch('sys.stdout', new_callable=__import__('io').StringIO)):
            delay = publisher.step()
            self.assertTrue(0.5 <= delay <= 5, delay)
            self.assertEqual(reads, [])
            publisher.fetch_not_before = time.time() - 1
            publisher.sweep_staging()
            publisher.sweep_staging()   # (STAGING_SWEEP apart)
        publisher.heartbeat.stop()
        self.assertEqual([args for args in reads if 'ls-remote' in args],
                         [('ls-remote', '--refs', 'origin', writer.STAGING_TAGS + '*')])

    def test_an_ended_backoff_on_disk_does_not_undo_a_reset_after_a_fetch_that_succeeded(self):
        """(r5, smaller) save_fetch_waits took the disk's backoff whenever its end was later than this process's, ended
        or not: a reset after a successful fetch came back as the doubled backoff, and the next failure then waited
        FETCH_BACKOFF_MAX instead of FETCH_BACKOFF_MIN. A backoff still running on disk is still taken."""
        publisher, cold = self.cold_publisher()
        other = self.sole(cold, *self.cold_args)
        now = time.time()
        publisher.fetch_backoff, publisher.fetch_not_before = 480, now - 30
        publisher.save_fetch_waits()
        other.fetch_backoff, other.fetch_not_before = 600, now - 10   # (ended, but later than this process's)
        other.save_fetch_waits()
        with patch('sys.stdout', new_callable=__import__('io').StringIO):
            publisher.note_fetch([], 1)   # A fetch that succeeded: the backoff ends.
            self.assertEqual(publisher.fetch_backoff, 0)
            publisher.save_fetch_waits()
            self.assertEqual(publisher.fetch_backoff, 0)
            self.assertEqual(json.loads((self.root / writer.FETCH_WAITS).read_text())['backoff'], 0)
            publisher.note_fetch(['rate'], 1)
        self.assertEqual(publisher.fetch_backoff, writer.FETCH_BACKOFF_MIN)
        # Another process's backoff that is still running holds for both.
        other.fetch_backoff, other.fetch_not_before = 240, time.time() + 240
        other.save_fetch_waits()
        publisher.save_fetch_waits()
        self.assertEqual((publisher.fetch_backoff, publisher.fetch_not_before), (240, other.fetch_not_before))
        for process in (publisher, other):
            process.heartbeat.stop()

    # --- Dec 20 review (Codex + Neon, publisher-backoff-2 0b021f0): a 429's cooldown kept, a stale one ended --------

    def test_a_running_429_backoff_keeps_its_class_when_merged_with_a_longer_one_of_another_kind(self):
        """(P2) save_fetch_waits took another process's non-rate backoff whenever it ended later, with no class, then
        clamped it to the merger ceiling: a running 429 cooldown of 180 s became 120 s counted from the other's start
        (ending in 20 s), kind None. The 429's class is kept if either side has it, and its cooldown is never cut."""
        publisher, cold = self.cold_publisher()
        publisher.heartbeat.stop()
        busy = self.root / writer.MERGER_BUSY
        busy.write_text('7\n')
        now = time.time()
        far = now + writer.FETCH_BACKOFF_MAX - 100   # (a non-rate 600 s backoff begun 100 s ago, before the merger)
        mine = now + 180
        publisher.fetch_backoff, publisher.fetch_backoff_kind, publisher.fetch_not_before = 180, 'rate', mine
        (self.root / writer.FETCH_WAITS).write_text(json.dumps(dict(
            rows=[], lanes=[], backoff=writer.FETCH_BACKOFF_MAX, not_before=far, chunk=None)) + '\n')
        publisher.save_fetch_waits()
        self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind, publisher.fetch_not_before),
                         (180, 'rate', mine))
        kept = json.loads((self.root / writer.FETCH_WAITS).read_text())
        self.assertEqual((kept['backoff'], kept['backoff_kind'], kept['not_before']), (180, 'rate', mine))
        # No merger (the ceiling is FETCH_BACKOFF_MAX): the other's longer backoff is taken whole, with the 429's class.
        busy.unlink()
        self.assertFalse(writer.merger_active(self.root))
        (self.root / writer.FETCH_WAITS).write_text(json.dumps(dict(
            rows=[], lanes=[], backoff=writer.FETCH_BACKOFF_MAX, not_before=far, chunk=None)) + '\n')
        publisher.save_fetch_waits()
        self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind, publisher.fetch_not_before),
                         (writer.FETCH_BACKOFF_MAX, 'rate', far))
        # The other way round (a 429 on disk, this process's own backoff of another kind) is as before: the 429's.
        other = self.sole(cold, *self.cold_args)
        other.heartbeat.stop()
        other.fetch_backoff, other.fetch_backoff_kind, other.fetch_not_before = 60, None, now + 60
        other.save_fetch_waits()
        self.assertEqual((other.fetch_backoff, other.fetch_backoff_kind, other.fetch_not_before),
                         (writer.FETCH_BACKOFF_MAX, 'rate', far))
        # (r2, Codex) A record with no backoff but a later end (another process's pace after a direct fetch) takes the
        # end, never this process's running 429 backoff's length and class; nor does this process's own pace erase
        # the other's running 429 backoff when written.
        now = time.time()
        publisher.fetch_backoff, publisher.fetch_backoff_kind, publisher.fetch_not_before = 600, 'rate', now + 20
        (self.root / writer.FETCH_WAITS).write_text(json.dumps(dict(
            rows=[], lanes=[], backoff=0, not_before=now + 30, chunk=None)) + '\n')
        publisher.save_fetch_waits()
        self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind, publisher.fetch_not_before),
                         (600, 'rate', now + 30))
        kept = json.loads((self.root / writer.FETCH_WAITS).read_text())
        self.assertEqual((kept['backoff'], kept['backoff_kind']), (600, 'rate'))
        publisher.fetch_backoff, publisher.fetch_backoff_kind, publisher.fetch_not_before = 0, None, now + 40
        (self.root / writer.FETCH_WAITS).write_text(json.dumps(dict(
            rows=[], lanes=[], backoff=600, backoff_kind='rate', not_before=now + 20, chunk=None)) + '\n')
        publisher.save_fetch_waits()
        self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind, publisher.fetch_not_before),
                         (600, 'rate', now + 40))
        kept = json.loads((self.root / writer.FETCH_WAITS).read_text())
        self.assertEqual((kept['backoff'], kept['backoff_kind']), (600, 'rate'))

    def test_a_backoff_that_ran_out_ends_on_a_fetch_or_a_push_kept_on_disk_and_the_tips_never_end_a_429s(self):
        """(r1 P2) Only note_fetch with a fetch sent ended a backoff, and the tips fetched alone did not count: a turn
        whose candidates all came from the review checkouts left a 429's FETCH_BACKOFF_MAX and 'rate' class after it
        ran out. The tips count, for a backoff of another kind; a candidate fetch that comes, or a push, ends a 429's.
        (r2 P2) The tips alone never end a 429's (Neon); a lane-only turn's tip fetch (checkout_main) reaches
        note_fetch (Codex); the reset after a push is kept on disk, so a restart does not take the 600 s back (both)."""
        publisher, cold = self.cold_publisher()
        publisher.heartbeat.stop()
        (self.root / writer.MERGER_BUSY).write_text('7\n')
        repo = self.root / 'tips-only'
        repo.mkdir()
        with patch.object(writer, 'fetch_refs'):
            outcome = writer.fetch_in_chunks(repo, [writer.MAIN], set(), 16)
        self.assertEqual((outcome.sent, outcome.tips), (1, 1))
        stale = lambda kind: (writer.FETCH_BACKOFF_MAX if kind else writer.FETCH_BACKOFF_MERGER,  # noqa: E731
                              kind, time.time() - 1)   # (ran out, never reset)
        publisher.gap = 30
        publisher.fetch_backoff, publisher.fetch_backoff_kind, publisher.fetch_not_before = stale('rate')
        with patch('sys.stdout', new_callable=__import__('io').StringIO):
            # The heads come from the review checkouts; only the owner tip is fetched: the 429's backoff stays.
            self.assertEqual([row['id'] for row in publisher.prepare(60)], [1, 2, 3])
            self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind), (writer.FETCH_BACKOFF_MAX, 'rate'))
            self.assertEqual(json.loads((self.root / writer.FETCH_WAITS).read_text())['backoff_kind'], 'rate')
            # A lane-only turn: main moved, its tip fetched alone (checkout_main). A 429's backoff stays ...
            self.move_main()
            tips = dict(publisher.tips, **{writer.MAIN: writer.remote_tips(cold)[writer.MAIN]})
            self.assertTrue(publisher.checkout_main(tips))
            self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind), (writer.FETCH_BACKOFF_MAX, 'rate'))
            # ... one of another kind ends there, kept on disk.
            publisher.fetch_backoff, publisher.fetch_backoff_kind, publisher.fetch_not_before = stale(None)
            self.move_main()
            tips = dict(publisher.tips, **{writer.MAIN: writer.remote_tips(cold)[writer.MAIN]})
            self.assertTrue(publisher.checkout_main(tips))
            self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind), (0, None))
            self.assertEqual(json.loads((self.root / writer.FETCH_WAITS).read_text())['backoff'], 0)
            # A candidate fetch that comes ends a 429's; a failure later in that turn doubles on from it (r1).
            publisher.fetch_backoff, publisher.fetch_backoff_kind, publisher.fetch_not_before = stale('rate')
            publisher.note_fetch([], 2, 1)
            self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind), (0, None))
            publisher.note_fetch(['timeout'], 1)
            self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind),
                             (writer.FETCH_BACKOFF_MAX, 'rate'))
            # In the next turn, a timeout after such a fetch backs off from FETCH_BACKOFF_MIN, not the 429's 600 s.
            publisher.fetch_backoff, publisher.fetch_backoff_kind, publisher.fetch_not_before = stale('rate')
            publisher.note_fetch([], 2, 1)
            publisher.fetch_budget = writer.FetchBudget()
            publisher.note_fetch(['timeout'], 1)
            self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind), (writer.FETCH_BACKOFF_MIN, None))
        # Nothing fetched at all (every input here, the tips too): the push that lands ends the 429's, on disk too.
        publisher.fetch_backoff, publisher.fetch_backoff_kind, publisher.fetch_not_before = stale('rate')
        publisher.not_before = 0
        nothing = patch.object(writer, 'fetch_refs', side_effect=AssertionError('unexpected fetch'))
        with nothing, patch('sys.stdout', new_callable=__import__('io').StringIO):
            publisher.turn(60, 0, 150)
        self.assertEqual(sorted(dict(self.fake.credits)), [1, 2, 3])
        self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind), (0, None))
        kept = json.loads((self.root / writer.FETCH_WAITS).read_text())
        self.assertEqual((kept['backoff'], kept['backoff_kind']), (0, None))
        restarted = self.sole(cold, *self.cold_args)
        restarted.heartbeat.stop()
        self.assertEqual((restarted.fetch_backoff, restarted.fetch_backoff_kind), (0, None))
        # A backoff still running is left to run.
        publisher.fetch_backoff, publisher.fetch_backoff_kind = writer.FETCH_BACKOFF_MAX, 'rate'
        publisher.fetch_not_before = time.time() + 300
        publisher.note_published()
        self.assertEqual((publisher.fetch_backoff, publisher.fetch_backoff_kind), (writer.FETCH_BACKOFF_MAX, 'rate'))

    def test_a_lane_row_whose_wait_expires_goes_back_before_the_selection_and_is_not_fetched_that_turn(self):
        """(r6, Neon) prepare() expired the lane waits after select(): a row returned at its deadline stayed in
        self.lanes for that turn, so the turn fetched it, and an HTTP 429 on that fetch backed every candidate fetch
        off. The waits now expire before the selection: the row is not in self.lanes and nothing of it is fetched."""
        publisher, cold = self.cold_publisher()
        self.fake.rows.clear()   # No PR rows: the lane row alone.
        row = self.lane_row(0, 0)
        self.fake.rows[row['id']] = row
        publisher.lane_waits = {writer.wait_key(row): time.time() - writer.FETCH_DEFER_LIMIT - 1}
        real_fetch, sent = writer.fetch_refs, []

        def fetch(repo, refs, **options):
            if set(refs) <= set(writer.REFS):
                return real_fetch(repo, refs, **options)   # main's objects come.
            sent.append(list(refs))
            raise subprocess.CalledProcessError(128, ['git', 'fetch', 'origin', *refs], stderr=self.REFUSAL)
        with (patch.object(writer, 'fetch_refs', fetch),
              patch('sys.stdout', new_callable=__import__('io').StringIO) as out):
            publisher.turn(60, 30, 150)
        self.assertEqual(self.fake.rows[row['id']]['disposition'], 'returned')
        self.assertIn('returned 1 lane rows (objects-missing)', out.getvalue())
        self.assertEqual(publisher.lanes, [])
        self.assertEqual(sent, [])
        self.assertEqual((publisher.fetch_backoff, publisher.fetch_not_before), (0, 0.0))
        self.assertNotIn('GitHub fetch', out.getvalue())
        self.assertEqual(publisher.lane_waits, {})   # (no new wait for the returned row)

    def test_status_line_every_interval(self):
        import io
        publisher = writer.SolePublisher.__new__(writer.SolePublisher)
        publisher.turns, publisher.pushes, publisher.inflight = 0, [], None
        with patch('sys.stdout', new_callable=io.StringIO) as out:
            publisher.status_line(now=1000)
            publisher.status_line(now=1050)
            publisher.deferred_pass('timeout: fetch after 35s')
            publisher.last_deferral_at = 1100
            publisher.status_line(now=1120)
            publisher.turns, publisher.pushes, publisher.last_push_at = 1, [(4, 12.0)], 1130
            publisher.fetch_timeouts, publisher.fetch_refs_skipped, publisher.fetch_rows_returned = 2, 9, 5
            publisher.status_line(now=1200)
            publisher.status_line(now=1250)
        lines = out.getvalue().splitlines()
        self.assertEqual(len(lines), 2, lines)
        self.assertTrue(all(' sole publisher: status: ' in line for line in lines))
        self.assertIn('up 120s, passes 2, turns 0, merged 0, last push never, deferred 1 '
                      '(last: timeout: fetch after 35s, 20s ago), fetch timeouts 0', lines[0])
        self.assertIn('passes 4, turns 1, merged 4, last push 120s ago', lines[1])
        self.assertIn('fetch timeouts 2 (refs not fetched 9, rows returned 5), staged no', lines[1])


# The legacy tests run once, in PublisherTest.
for _name in [name for name in vars(PublisherTest) if name.startswith('test_')]:
    setattr(SolePublisherTest, _name, None)


if __name__ == '__main__':
    unittest.main()
