"""Offline regressions for GraphQL transport throttling and cross-ref recovery."""
import ast
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import Mock, patch

sys.path[:0] = [str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parents[1] / 'tools')]
import publication_guard as guard
import test_writer_publish_r10 as fixture
import writer_mirror as mirror
import writer_publish as writer

NOW = fixture.NOW


class PublisherR11Test(unittest.TestCase):
    setUp = fixture.PublisherR10Test.setUp
    publisher = fixture.PublisherR10Test.publisher
    git = fixture.PublisherR10Test.git
    history = fixture.PublisherR10Test.history

    def graphql_pass(self, stdout, stderr, *, indexed=False):
        (self.repo / '.git').mkdir(parents=True)
        tips = dict(zip(writer.REFS, (c * 40 for c in 'abc')))
        prs = [dict(id=n, pr=n, head='d' * 40) for n in range(1, 66)]
        site = dict(id=100, lane='site')
        events = []
        with patch.object(writer.time, 'time', return_value=NOW), \
                patch.object(writer.random, 'uniform', return_value=0), \
                patch.object(writer, 'publisher_control', return_value=(100, NOW + 7200)), \
                patch.object(writer, 'current_plan', return_value=None), \
                patch.object(writer, 'land_stopped', return_value=False), \
                patch.object(guard, 'hold_list', return_value=set()), \
                patch.object(mirror, 'advertised_heads', return_value={row['pr']: row['head'] for row in prs}), \
                patch.object(mirror.HeadIndex, 'load', side_effect=lambda: events.append('index') or Mock(
                    usable=Mock(return_value=indexed), eligible=Mock(side_effect=lambda rows, *a: rows))), \
                patch.object(guard.subprocess, 'run', side_effect=lambda *a, **k: events.append('graphql') or
                             subprocess.CompletedProcess(a[0], 1, stdout, stderr)) as graphql, \
                patch.object(writer, 'publish_chain', side_effect=lambda *a: a[9]()) as publish:
            publisher = self.publisher()
            publisher.read = None
            publisher.drained = False
            publisher.auth_ready = True
            publisher.tips, publisher.owner = tips, tips[writer.OWNER]
            publisher.clock = Mock(due=Mock(return_value=0))
            publisher.transport = Mock(side_effect=AssertionError('pushed after throttling'))
            publisher.spacing = Mock(return_value=(60, 1))
            for name in ('hold_offline', 'retire_packs', 'drain_unknown_filing', 'finalize_confirmed'):
                setattr(publisher, name, Mock())
            publisher.mirror.refresh = Mock(side_effect=lambda: events.append('manifest'))
            publisher.mirror.sync = Mock(side_effect=lambda *a: events.append('refs') or tips)
            publisher.mirror.tips = Mock(return_value=tips)
            publisher.mirror.check_fresh = Mock()
            publisher.prepare = Mock(return_value=prs)
            publisher.land_audit_rows = Mock(side_effect=lambda main, rows: rows)
            publisher.lanes = [site]
            publisher.lane_candidates = Mock(return_value=([], [site]))
            publisher.lane_rows = Mock(return_value=([], [site]))
            publisher.cap_bytes = Mock(side_effect=lambda rows, batch, site: (rows, batch, site, False))
            publisher.build = Mock(side_effect=lambda tips, rows, batch, site, **k:
                                   (dict(members=[]), rows + batch + site))
            publisher.ordinary_order_clear = Mock(return_value=True)
            publisher.return_rows = Mock()
            publisher.return_lanes = Mock()
            publisher.step()  # Real turn/rebuild/final-check flow, including the post-turn backoff reset gate.
            self.assertEqual(events, ['manifest', 'index', 'refs', 'index', 'graphql'])
            graphql.assert_called_once()
            self.assertIn('User-Agent: ' + mirror.USER_AGENT, graphql.call_args.args[0][2])
            publish.assert_called_once()
            publisher.build.assert_called_once()
            publisher.transport.assert_not_called()
            if indexed:
                publisher.return_rows.assert_called_with([], 'pr-changed')
            else:
                publisher.return_rows.assert_not_called()
            saved = json.loads((self.root / writer.FETCH_WAITS).read_text())
            self.assertEqual((saved['backoff_kind'], saved['backoff'], saved['not_before']),
                             ('rate', 300, NOW + 300))
            restarted = self.publisher()
            self.assertEqual(restarted.fetch_not_before, NOW + 300)
            self.assertIsNone(restarted.live_prs(tips[writer.MAIN], [writer.Revision(1, 'd' * 40)], set()))
            graphql.assert_called_once()

    def test_graphql_429_empty_stdout_stops_pass_and_persists(self):
        self.graphql_pass('', 'gh: Too Many Requests (HTTP 429)')

    def test_graphql_429_html_stdout_stops_pass_and_persists(self):
        self.graphql_pass('<html>429</html>', '')

    def test_graphql_429_stderr_only_status_stops_pass_and_persists(self):
        self.graphql_pass('{"errors":[{"message":"unavailable"}]}', 'gh: HTTP 429')

    def test_graphql_403_secondary_limit_stops_pass_and_persists(self):
        self.graphql_pass('<html>Forbidden</html>', 'gh: secondary rate limit (HTTP 403)')

    def test_graphql_stderr_secondary_limit_without_status_stops_pass(self):
        self.graphql_pass('', 'gh: secondary-limit exceeded')

    def test_graphql_guard_429_stops_pass_and_persists(self):
        self.graphql_pass('', 'gh: HTTP 429', indexed=True)

    def test_graphql_failed_invalid_json_keeps_process_failure(self):
        with patch.object(guard.subprocess, 'run', return_value=subprocess.CompletedProcess(
                ['gh'], 1, '<html>unavailable</html>', 'HTTP 503')):
            with self.assertRaises(subprocess.CalledProcessError):
                guard.github_state('fixture/repo', [writer.Revision(1, 'd' * 40)], allow_missing=True)

    def test_graphql_missing_pr_response_is_still_available(self):
        for number in (403, 429):
            message = f'Could not resolve to a PullRequest with the number of {number}'
            response = dict(errors=[dict(type='NOT_FOUND', path=['repository', f'p{number}'], message=message)],
                            data=dict(repository={f'p{number}': None}))
            with self.subTest(number=number), patch.object(guard.subprocess, 'run',
                    return_value=subprocess.CompletedProcess(['gh'], 1, json.dumps(response), 'gh: ' + message)):
                self.assertEqual(guard.github_state('fixture/repo', [writer.Revision(number, 'd' * 40)],
                                                    allow_missing=True), response)

    def test_switch_off_graphql_and_landed_match_5cb9ea8(self):
        def baseline(path, name, namespace):
            result = subprocess.run(['git', '--no-lazy-fetch', '-C', str(Path(__file__).resolve().parents[1]),
                                     'show', '5cb9ea8:' + path], capture_output=True, text=True, timeout=10)
            if result.returncode:
                self.skipTest('5cb9ea8 baseline objects unavailable offline')
            function = next(node for node in ast.parse(result.stdout).body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            scope = dict(namespace)
            exec(compile(ast.Module(body=[function], type_ignores=[]), path, 'exec'), scope)
            return scope[name]

        # Read only committed objects; execute just the two old functions with fixture dependencies.
        old_graphql = baseline('tools/publication_guard.py', 'github_state', vars(guard))
        old_landed = baseline('tools/writer_publish.py', 'landed', vars(writer))
        for switch in (None, '0'):
            with self.subTest(switch=switch), patch.dict(os.environ):
                os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                if switch is not None:
                    os.environ['OMA_PUBLISHER_MIRROR'] = switch
                for allow_missing in (False, True):
                    for code, stdout, stderr in ((0, '{}', ''), (1, '', 'HTTP 429'),
                                                 (1, '<html>429</html>', 'HTTP 429'),
                                                 (1, '{"errors":[{"message":"unavailable"}]}', 'HTTP 403')):
                        outcomes = []
                        for function in (old_graphql, guard.github_state):
                            with patch.object(guard.subprocess, 'run', return_value=subprocess.CompletedProcess(
                                    ['gh'], code, stdout, stderr)) as request:
                                try:
                                    outcome = function('fixture/repo', [writer.Revision(1, 'd' * 40)],
                                                       allow_missing=allow_missing)
                                except Exception as error:
                                    outcome = (type(error), str(error), getattr(error, 'stderr', None))
                                outcomes.append((outcome, request.call_args))
                        self.assertEqual(*outcomes)
                for chain in (['e', 'b'], ['b'] * writer.FIRST_DEPTH, ['x']):
                    outcomes = []
                    for function in (old_landed, writer.landed):
                        calls = Mock()
                        with patch.object(writer, 'fetch_refs', calls.fetch), \
                                patch.object(writer, 'git', calls.git), \
                                patch.dict(old_landed.__globals__, fetch_refs=calls.fetch, git=calls.git):
                            calls.git.return_value = '\n'.join(chain)
                            result = function(self.root, dict(main_before='b', main_after='e',
                                              journal_before='b', journal_after='e'),
                                              {writer.MAIN: 'x', writer.JOURNAL: 'x'}, True)
                        outcomes.append((result, calls.mock_calls))
                    self.assertEqual(*outcomes)

    def recovery_fixture(self, shallow=False):
        chain = self.history(2051)
        # The observed main was force-moved to an unrelated capped/shallow chain.
        with patch.dict(os.environ, GIT_AUTHOR_NAME='Fixture', GIT_AUTHOR_EMAIL='fixture@example.test',
                        GIT_COMMITTER_NAME='Fixture', GIT_COMMITTER_EMAIL='fixture@example.test'):
            before = self.git('commit-tree', chain[0] + '^{tree}', '-m', 'journal before')
            after = self.git('commit-tree', chain[0] + '^{tree}', '-p', before, '-m', 'attempt journal')
            other = self.git('commit-tree', chain[0] + '^{tree}', '-p', before, '-m', 'other journal')
        plan = dict(main_before=before, main_after=after, journal_before=before, journal_after=after,
                    owner_before='d' * 40, owner_after='e' * 40, members=[])
        if shallow:
            (self.root / '.git/shallow').write_text(chain[1] + '\n')
        return plan, {writer.MAIN: chain[0], writer.JOURNAL: other, writer.OWNER: plan['owner_before']}

    def recover_and_drain(self, shallow):
        plan, tips = self.recovery_fixture(shallow)
        self.assertFalse(writer.landed(self.root, plan, tips, True))
        publisher = self.publisher()
        publisher.repo, publisher.drained, publisher.auth_ready = self.root, False, True
        publisher.main_lock = self.root / 'main.lock'
        staged, events = [plan], []

        def fence(repo, observed):
            events.append('fence')
            tips[writer.OWNER] = 'f' * 40
            return tips[writer.OWNER]

        def store(query):
            if 'release_fenced' in query:
                events.append('release')
                staged[0] = None
                return 't'
            return ''

        with patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(writer, 'current_plan', side_effect=lambda: staged[0]), \
                patch.object(publisher.mirror, 'refresh'), patch.object(publisher, 'warm_mirror'), \
                patch.object(publisher.mirror, 'sync', side_effect=lambda *a, **k: dict(tips)), \
                patch.object(writer, 'remote_tips', side_effect=lambda *a: dict(tips)), \
                patch.object(writer, 'fence', side_effect=fence), patch.object(writer, 'store', side_effect=store), \
                patch.object(writer, 'store_members', side_effect=AssertionError('confirmed unlanded attempt')), \
                patch.object(writer, 'fetch_refs', side_effect=AssertionError('unexpected fetch')), \
                patch.object(writer, 'waiting', return_value=[]), patch.object(writer, 'return_lane'), \
                patch.object(writer, 'return_to_review', side_effect=lambda *a: events.append('drain')):
            publisher.step()
            self.assertIsNone(publisher.inflight)
            publisher.step()
        self.assertEqual(events, ['fence', 'release', 'drain'])
        self.assertTrue(publisher.drained)
        self.assertFalse((self.root / 'writer-block-main').exists())
        self.assertFalse((self.root / writer.HANDOFF_DEADLINE).exists())

    def test_capped_main_journal_absent_fences_releases_and_drains(self):
        self.recover_and_drain(False)

    def test_shallow_main_journal_absent_fences_releases_and_drains(self):
        self.recover_and_drain(True)

    def test_main_absent_journal_inconclusive_is_not_landed(self):
        plan, tips = self.recovery_fixture()
        tips[writer.MAIN], tips[writer.JOURNAL] = tips[writer.JOURNAL], tips[writer.MAIN]
        self.assertFalse(writer.landed(self.root, plan, tips, True))

    def test_both_inconclusive_hold_and_either_positive_alone_still_holds(self):
        plan, tips = self.recovery_fixture()
        tips[writer.JOURNAL] = tips[writer.MAIN]
        for positive in (None, writer.MAIN, writer.JOURNAL):
            observed = dict(tips)
            if positive:
                observed[positive] = plan['main_after' if positive == writer.MAIN else 'journal_after']
            with self.subTest(positive=positive), self.assertRaises(mirror.Hold):
                writer.landed(self.root, plan, observed, True)
        tips.update({writer.MAIN: plan['main_after'], writer.JOURNAL: plan['journal_after']})
        self.assertTrue(writer.landed(self.root, plan, tips, True))


if __name__ == '__main__':
    unittest.main()
