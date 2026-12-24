"""Phase B end to end with the real lane producers: tools/batch_pr.sh and tools/site_batch.sh run as the batch job runs
them (a local bare repository as origin, stubbed gh, checker and credit, tests/mock_site.py as the site), with no CLI
stub: their offer-lane / wait / settle-items go through the real tools/writer_admission.py to migration 035 on a real
PostgreSQL, and the real sole publisher (tools/writer_publish.py SolePublisher.step, in this process) lands their rows
on origin's main while they wait.

  1. [batch] PR #50 (statements/new.lean, proofs/new.lean, proofs/s2.lean accepted; proofs/orphan.lean rejected by
     the checker): batch_pr.sh plans ONE row, offers it and waits; the publisher lands it as a 2-parent [batch]
     commit (the PR's head its second parent: GitHub marks the PR merged); the lane comments, credits on the
     publisher's commit and settles exactly the files it credited (credit.settled_paths): proofs/new.lean's credit is
     held (its statement is new), so the row's credit stays unacknowledged for the sweep.
  2. [site] claim with receipts 1 (statements/n1.lean) and 3 (proofs/old.lean): site_batch.sh offers ONE row; the
     publisher lands ONE single-parent [site] commit carrying both receipts; the site is told "landed <commit>" for
     each; the outbox ends "settled" and the store's credit for the row is acknowledged.

Needs PG* for an empty database with 028 and 035 applied (CI: .github/workflows/test.yml) and OMA_TEST_HANDOFF_DB=1.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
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
FAR = 4102444800
BOT = '41898282+github-actions[bot]@users.noreply.github.com'

CHECK = r'''#!/usr/bin/env bash
# stub checker (tools/batch_check.sh commit <dir> <pr> <commit>): a proof without its statement in the checked tree is
# rejected, any other file accepted
echo 'check times: wall=0.50 cpu=0.40 maxrss_mb=12 lint=0.10 total=0.45' >&2
c=$4; f=$(git -C "$WS" diff --name-only "$c^" "$c")
id=$(basename "$f" .lean); pre=""
case "$f" in proofs/*) pre=statements/$id.lean ;; esac
if [[ -n $pre ]] && ! git -C "$WS" cat-file -e "$c:$pre" 2>/dev/null; then echo '{"verdict":"rejected","reason":"no statement"}'; exit 0; fi
echo '{"verdict":"accepted","reason":""}'
'''

GH = r'''#!/usr/bin/env bash
# stub gh: the batch's pull request read, its comment and close recorded; the open-batch search answered
args=" $* "
if [[ $args == *" -X POST "*"/comments "* ]]; then
  for (( i=1; i<=$#; i++ )); do [[ ${!i} == --input ]] && { j=$((i+1)); cp "${!j}" "$FX/comment.json"; }; done; echo '{}'; exit 0
fi
if [[ $args == *" -X PATCH "* ]]; then echo closed >> "$FX/closed"; echo '{}'; exit 0; fi
if [[ $args == *" search/issues "* && -n ${SITE_SEARCH:-} ]]; then jq -r "${!#}" "$FX/search.json"; exit $?; fi
if [[ $args == *"search/issues"* ]]; then echo 50; exit 0; fi
if [[ $args == *"repos/o/r/pulls/50 "* ]]; then cat "$FX/pr.json"; exit 0; fi
echo "unexpected gh $*" >&2; exit 1
'''

CREDIT = '''#!/usr/bin/env bash
f=$(jq -r ".[0].filename" "$CREDIT_FILES")
echo "$1 $f $MERGE_SHA" >> "$FX/credits.log"
echo '{"ok":true}'
'''


def sql(query):
    return writer_admission.store(query if query.rstrip().endswith(';') else query + ';')


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


@unittest.skipUnless(DB, 'needs a PostgreSQL database with 028 and 035 (OMA_TEST_HANDOFF_DB=1)')
class LaneProducersEndToEnd(fixture.PublisherTest):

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
        self.fx = self.root / 'fx'
        (self.fx / 'bin').mkdir(parents=True)
        if os.environ.get('OMA_TEST_KEEP'):  # (a copy of the lanes' files and logs, for a look after a failure)
            self.addCleanup(shutil.copytree, self.fx, os.environ['OMA_TEST_KEEP'], dirs_exist_ok=True, symlinks=True)
        for name, text in (('bin/gh', GH), ('check.sh', CHECK)):
            (self.fx / name).write_text(text)
            (self.fx / name).chmod(0o755)
        # main: the lanes switched on, a credit stub, statements the submissions name
        self.git('switch', '-q', 'main')
        for name, text in (('.github/publisher-lanes', f'use {FAR}\n'), ('tools/credit.sh', CREDIT),
                           ('statements/s2.lean', 's2\n'), ('statements/old.lean', 'old\n')):
            (self.repo / name).parent.mkdir(exist_ok=True)
            (self.repo / name).write_text(text)
            self.git('add', name)
        # (the statements long on main: a proof of one is credited at once, not held for 48 hours)
        subprocess.run(['git', '-C', self.repo, 'commit', '-qm', 'lanes on'], check=True,
                       env=dict(os.environ, GIT_COMMITTER_DATE='2026-11-01T00:00:00Z'))
        self.main = self.git('rev-parse', 'HEAD')
        self.git('push', '-q', 'origin', f'{self.main}:{writer.MAIN}')
        # the lanes' checkout of the tools (ROOT): the producers and the store's CLI
        self.lane_root = self.root / 'lane'
        (self.lane_root / 'tools').mkdir(parents=True)
        for name in ('batch_pr.sh', 'batch_lib.sh', 'gh_get.sh', 'site_batch.sh', 'writer_admission.py'):
            shutil.copy(TOOLS / name, self.lane_root / 'tools' / name)
        # the publisher: its control, a private clone, the open pull requests GitHub reports
        (self.repo / writer.PUBLISHER_CONTROL).write_text(f'use {FAR}\n')
        self.private = self.root / 'publisher/base'
        shutil.copytree(self.repo, self.private)
        self.order = self.root / 'order'
        self.order.mkdir()
        self.open_prs = {}
        self.env = dict(os.environ, FX=str(self.fx), PATH=f"{self.fx / 'bin'}:{os.environ['PATH']}",
                        GIT_AUTHOR_NAME='t', GIT_AUTHOR_EMAIL='t@t', GIT_COMMITTER_NAME='t', GIT_COMMITTER_EMAIL='t@t',
                        REPO='o/r', CHECK=str(self.fx / 'check.sh'), PR_JSON=str(self.fx / 'pr.json'), LANES='2',
                        BATCH_LIST_SHARE='0', BATCH_LIST_GAP='0', BATCH_LIST_RETRY_SLEEP='0',
                        SITE_LIST_RETRY_SECONDS='0', LANE_WAIT_SLICE='1', BATCH_PUSH_GAP='900',
                        BATCH_PUSH_STAMP=str(self.fx / 'stamp'), SITE_OUTBOX=str(self.fx / 'outbox.tsv'),
                        BATCH_ORDER_FILE=str(self.fx / 'order.json'),
                        BATCH_RECEIPTS_FILE=str(self.fx / 'receipts.json'), OMA_SITE='http://127.0.0.1:9')
        for name in ('PUBLISHER_CLI', 'OMA_WRITER_PG_URL', 'CHECK_MEM_ALONE', 'CHECK_MEM'):
            self.env.pop(name, None)  # The real CLI, on the local PG* database.
        (self.fx / 'order.json').write_text('{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}')
        (self.fx / 'receipts.json').write_text('{"earliest": {}}')

    # --- helpers ------------------------------------------------------------------------------------------------------
    def read(self, members, missing=None):
        """GitHub's GraphQL answer for the publication guard: the pull requests as self.open_prs has them."""
        state = {f'p{m.pr}': dict(number=m.pr, state='OPEN' if m.pr in self.open_prs else 'CLOSED', isDraft=False,
                                  baseRefName='main', headRefOid=self.open_prs.get(m.pr, m.head)) for m in members}
        main = writer.git(self.root, 'ls-remote', self.remote.as_uri(), writer.MAIN).split()[0]
        return dict(data=dict(repository=dict(nameWithOwner=self.github, ref=dict(name='main', target=dict(oid=main)),
                                              **state)))

    def workspace(self, name, sparse=True):
        ws = self.fx / name
        writer.git(self.root, 'clone', '-q', '--filter=blob:none', '--no-checkout', self.remote.as_uri(), ws)
        if sparse:
            writer.git(ws, 'sparse-checkout', 'set', 'tools', 'data', 'reductions', 'statements')
        writer.git(ws, 'checkout', '-q', 'main')
        return ws

    def remote_main(self):
        return writer.git(self.root, 'ls-remote', self.remote.as_uri(), writer.MAIN).split()[0]

    def publish_while(self, publisher, process, limit=240):
        """The publisher's loop in this process while the lane runs; the lane's exit code."""
        end = time.monotonic() + limit
        while process.poll() is None:
            if time.monotonic() > end:
                process.kill()
                self.fail('the lane did not finish: ' + Path(process.args[-1]).name)
            wait = publisher.step()
            time.sleep(min(wait or 0.2, 0.3))
        return process.returncode

    def lane(self, argv, env, log):
        with open(log + '.out', 'w') as out, open(log, 'w') as err:
            return subprocess.Popen(['bash', *argv], cwd=self.fx, env=env, stdout=out, stderr=err)

    # --- the test -----------------------------------------------------------------------------------------------------
    def test_batch_and_site_producers_through_the_sole_publisher(self):
        # [batch] PR #50: its head on origin as GitHub keeps it
        self.git('switch', '-q', '--detach', self.main)
        for name, text in (('statements/new.lean', 'new statement\n'), ('proofs/new.lean', 'proof of new\n'),
                           ('proofs/s2.lean', 'proof of s2\n'), ('proofs/orphan.lean', 'orphan\n')):
            (self.repo / name).parent.mkdir(exist_ok=True)
            (self.repo / name).write_text(text)
            self.git('add', name)
        self.git('commit', '-qm', 'batch')
        head = self.git('rev-parse', 'HEAD')
        self.git('switch', '-q', 'main')
        self.git('push', '-q', 'origin', f'{head}:refs/pull/50/head')
        self.open_prs[50] = head
        (self.fx / 'pr.json').write_text(json.dumps(dict(
            number=50, state='open', title='[batch] three files', user=dict(login='carol'), base=dict(ref='main'),
            head=dict(sha=head), html_url='https://github.com/o/r/pull/50', created_at='2026-12-01T00:00:00Z',
            body='')))

        with writer_admission.persistent():
            publisher = writer.SolePublisher(
                self.root, self.order, self.private, self.github, FAR, self.read,
                transport=lambda *args: writer.git(self.private, *args, timeout=150),
                pool=writer.PreparePool(self.private, 0), clock=writer.PushClock(self.root / 'clock'),
                spacing=lambda: (0, 150), credit=lambda: None)
            publisher.step()  # Admission opens: the lanes' offers are taken from here on.

            # --- 1. tools/batch_pr.sh 50 ------------------------------------------------------------------------------
            before = self.remote_main()
            env = dict(self.env, WS=str(self.workspace('ws')), BC=str(self.fx / 'bc'))
            batch = self.lane([str(self.lane_root / 'tools/batch_pr.sh'), '50'], env, str(self.fx / 'batch.err'))
            rc = self.publish_while(publisher, batch)
            err = (self.fx / 'batch.err').read_text()
            self.assertEqual(rc, 0, err[-3000:])
            landed = self.remote_main()
            parents = writer.git(self.private, 'log', '-1', '--format=%P', landed).split()
            self.assertEqual(parents, [before, head], err[-2000:])
            self.assertEqual(writer.git(self.private, 'diff-tree', '-r', '--name-only', before, landed).split(),
                             ['proofs/new.lean', 'proofs/s2.lean', 'statements/new.lean'])
            self.assertTrue(writer.git(self.private, 'log', '-1', '--format=%s', landed).startswith('[batch] '))
            self.assertEqual(sql("SELECT r.disposition || ' ' || c.merge FROM merger_handoff.review r "
                                 "JOIN merger_handoff.credit c ON c.review_id = r.id WHERE r.lane = 'batch'"),
                             f'merged {landed}')
            credits = sorted((self.fx / 'credits.log').read_text().splitlines())
            # (proofs/new.lean's credit is held: its statement is new; the sweep credits it later)
            self.assertEqual(credits, [f'50 proofs/s2.lean {landed}', f'50 statements/new.lean {landed}'])
            self.assertIn(landed, json.loads((self.fx / 'comment.json').read_text())['body'])
            # Settled per credited file, exactly those: the row's credit stays open for the held file.
            self.assertEqual(sql("SELECT array_to_string(ARRAY(SELECT unnest(c.settled_paths) ORDER BY 1), ',') "
                                 "|| ' ' || "
                                 "(c.acknowledged_at IS NOT NULL)::text FROM merger_handoff.credit c "
                                 "JOIN merger_handoff.review r ON r.id = c.review_id WHERE r.lane = 'batch'"),
                             'proofs/s2.lean,statements/new.lean false')

            # --- 2. tools/site_batch.sh -------------------------------------------------------------------------------
            port = free_port()
            site = self.fx / 'site'
            site.mkdir()
            mock = subprocess.Popen([sys.executable, '-I', TESTS / 'mock_site.py', str(port)],
                                    env=dict(os.environ, MOCK_SITE=str(site)))
            self.addCleanup(mock.wait)
            self.addCleanup(mock.kill)
            for _ in range(50):
                try:
                    socket.create_connection(('127.0.0.1', port), 0.2).close()
                    break
                except OSError:
                    time.sleep(0.1)
            (site / 'live').write_text('true\n')
            (self.fx / 'search.json').write_text('{"total_count": 0, "incomplete_results": false, "items": []}')
            receipts = []
            for seq, path, handle, content in ((1, 'statements/n1.lean', 'alice', 'n1-statement'),
                                               (3, 'proofs/old.lean', 'bob', 'proof-of-old')):
                blob = subprocess.run(['git', 'hash-object', '--stdin'], input=content, capture_output=True,
                                      text=True, check=True).stdout.strip()
                entry = hashlib.sha256(f'receipt {seq} {handle} {path} {content}'.encode()).hexdigest()
                receipts.append(dict(
                    seq=seq, path=path, gitBlob=blob, sha256=hashlib.sha256(content.encode()).hexdigest(),
                    content=content, handle=handle, receivedAt=time.strftime(
                        '%Y-%m-%dT%H:%M:%S.000Z', time.gmtime(time.time() - 3600)), submission=f's{seq}',
                    group=[seq], agent='test-agent', model='test-model', entryHash=entry, claims=[]))
            (site / 'claim.json').write_text(json.dumps(receipts))
            before = self.remote_main()
            env = dict(self.env, WS=str(self.workspace('ws-site', sparse=False)), BC=str(self.fx / 'bc-site'),
                       OMA_SITE=f'http://127.0.0.1:{port}', SITE_OIDC='test-oidc', MOCK_SITE=str(site),
                       SITE_SEARCH='1')
            run = self.lane([str(self.lane_root / 'tools/site_batch.sh')], env, str(self.fx / 'site.err'))
            rc = self.publish_while(publisher, run)
            err = (self.fx / 'site.err').read_text()
            self.assertIn(rc, (0, 6), err[-3000:])  # (6: no file left to check, the loop claims again)
            landed = self.remote_main()
            self.assertEqual(writer.git(self.private, 'log', '-1', '--format=%P', landed).split(), [before],
                             err[-2000:])
            self.assertEqual(writer.git(self.private, 'diff-tree', '-r', '--name-only', before, landed).split(),
                             ['proofs/old.lean', 'statements/n1.lean'])
            body = writer.git(self.private, 'log', '-1', '--format=%an|%B', landed)
            self.assertTrue(body.startswith('github-actions[bot]|[site] 2 files (claim'), body)
            self.assertEqual(body.count('Receipt: '), 2, body)
            reports = [json.loads(line) for line in (site / 'reports.log').read_text().splitlines()]
            self.assertEqual(sorted((r['seq'], r['outcome'], r.get('sha')) for r in reports),
                             [(1, 'landed', landed), (3, 'landed', landed)])
            # (round 11: the claim's receipt set is one store row per receipt file, landed in ONE [site] commit)
            self.assertEqual(sql("SELECT split_part(r.ref_key, ':', 2) || ' ' || r.disposition || ' ' || c.merge "
                                 "FROM merger_handoff.review r JOIN merger_handoff.credit c ON c.review_id = r.id "
                                 "WHERE r.lane = 'site' AND r.ref_key = (r.landing->>'claim') || ':' || "
                                 "split_part(r.ref_key, ':', 2) ORDER BY r.ref_key").split('\n'),
                             [f'1 merged {landed}', f'3 merged {landed}'])
            self.assertEqual(sql("SELECT array_to_string(ARRAY(SELECT unnest(c.settled_paths) ORDER BY 1), ',') "
                                 "|| ' ' || "
                                 "(c.acknowledged_at IS NOT NULL)::text FROM merger_handoff.credit c "
                                 "JOIN merger_handoff.review r ON r.id = c.review_id WHERE r.lane = 'site' "
                                 "ORDER BY 1").split('\n'),
                             ['proofs/old.lean true', 'statements/n1.lean true'])
            states = [line.split('\t')[1] for line in (self.fx / 'outbox.tsv').read_text().splitlines()]
            self.assertEqual(states[-1], 'settled', states)
            # Neither lane pushed to main itself: every commit since the lanes went on is the publisher's.
            pushed = writer.git(self.private, 'log', '--first-parent', '--format=%s', f'{self.main}..{landed}')
            self.assertEqual([line.split(' ')[0] for line in pushed.splitlines()], ['[site]', '[batch]'])
            publisher.heartbeat.stop()

    def test_site_proof_goes_back_when_the_proof_admission_rules_change_before_it_lands(self):
        # site_batch.sh offers the rules its plan() checked the files under (landing.rules: tools/lint.py and
        # tools/large_proofs.txt blob ids). Main's rules change after the offer, before the publisher's turn: the proof's
        # row is sent back to be checked again ("proof-rules-changed <path>", as plan() keeps its place), never landed;
        # the statement of the same claim lands.
        port = free_port()
        site = self.fx / 'site'
        site.mkdir()
        mock = subprocess.Popen([sys.executable, '-I', TESTS / 'mock_site.py', str(port)],
                                env=dict(os.environ, MOCK_SITE=str(site)))
        self.addCleanup(mock.wait)
        self.addCleanup(mock.kill)
        for _ in range(50):
            try:
                socket.create_connection(('127.0.0.1', port), 0.2).close()
                break
            except OSError:
                time.sleep(0.1)
        (site / 'live').write_text('true\n')
        (self.fx / 'search.json').write_text('{"total_count": 0, "incomplete_results": false, "items": []}')
        receipts = []
        for seq, path, handle, content in ((1, 'statements/n1.lean', 'alice', 'n1-statement'),
                                           (3, 'proofs/old.lean', 'bob', 'proof-of-old')):
            blob = subprocess.run(['git', 'hash-object', '--stdin'], input=content, capture_output=True,
                                  text=True, check=True).stdout.strip()
            entry = hashlib.sha256(f'receipt {seq} {handle} {path} {content}'.encode()).hexdigest()
            receipts.append(dict(
                seq=seq, path=path, gitBlob=blob, sha256=hashlib.sha256(content.encode()).hexdigest(),
                content=content, handle=handle, receivedAt=time.strftime(
                    '%Y-%m-%dT%H:%M:%S.000Z', time.gmtime(time.time() - 3600)), submission=f's{seq}',
                group=[seq], agent='test-agent', model='test-model', entryHash=entry, claims=[]))
        (site / 'claim.json').write_text(json.dumps(receipts))
        checked = self.remote_main()
        rules = {path: self.git('rev-parse', '-q', '--verify', f'{checked}:{path}') if path == 'tools/lint.py' else ''
                 for path in writer_admission.PROOF_RULES}
        changed = []

        def rules_change():
            # Once the claim's rows are in the store (offered after plan()), main's rules change: a size list appears.
            if changed or sql("SELECT count(*) FROM merger_handoff.review WHERE lane = 'site' "
                              "AND disposition IS NULL") == '0':
                return
            self.git('switch', '-q', '--detach', self.remote_main())
            (self.repo / 'tools/large_proofs.txt').write_text('proofs/old.lean\n')
            self.git('add', 'tools/large_proofs.txt')
            self.git('commit', '-qm', 'proof admission rules change')
            changed.append(self.git('rev-parse', 'HEAD'))
            self.git('push', '-q', 'origin', f'{changed[0]}:{writer.MAIN}')
            self.git('switch', '-q', 'main')

        with writer_admission.persistent(), patch.object(writer, 'relint', lambda *args, **kwargs: True):
            publisher = writer.SolePublisher(
                self.root, self.order, self.private, self.github, FAR, self.read,
                transport=lambda *args: writer.git(self.private, *args, timeout=150),
                pool=writer.PreparePool(self.private, 0), clock=writer.PushClock(self.root / 'clock'),
                spacing=lambda: (0, 150), credit=lambda: None)
            publisher.step()
            real_step = publisher.step

            def step():
                # No turn before the rules changed: an offer stored between rules_change()'s look and the turn's own
                # selection would land under the unchanged rules, rightly (admission stays open: its own thread).
                rules_change()
                return real_step() if changed else 0.2

            publisher.step = step
            env = dict(self.env, WS=str(self.workspace('ws-site', sparse=False)), BC=str(self.fx / 'bc-site'),
                       OMA_SITE=f'http://127.0.0.1:{port}', SITE_OIDC='test-oidc', MOCK_SITE=str(site),
                       SITE_SEARCH='1', SITE_LANE_OFFERS='1')
            run = self.lane([str(self.lane_root / 'tools/site_batch.sh')], env, str(self.fx / 'site.err'))
            rc = self.publish_while(publisher, run)
            publisher.heartbeat.stop()
        err = (self.fx / 'site.err').read_text()
        self.assertIn(rc, (0, 6), err[-3000:])
        self.assertTrue(changed, err[-2000:])
        offered = sql("SELECT DISTINCT landing->'rules' FROM merger_handoff.review WHERE lane = 'site'")
        self.assertEqual(json.loads(offered), rules)
        self.assertEqual(sql("SELECT split_part(ref_key, ':', 2) || ' ' || disposition || ' ' || "
                             "coalesce(returned_reason, '-') FROM merger_handoff.review WHERE lane = 'site' "
                             "ORDER BY ref_key").split('\n'),
                         ['1 merged -', '3 retry proof-rules-changed proofs/old.lean'])
        landed = self.remote_main()
        self.assertEqual(writer.git(self.private, 'log', '-1', '--format=%P', landed).split(), changed)
        self.assertEqual(writer.git(self.private, 'diff-tree', '-r', '--name-only', changed[0], landed).split(),
                         ['statements/n1.lean'])
        self.assertIn('proofs/old.lean (receipt 3): returned by the publisher (proof-rules-changed)', err)


def load_tests(loader, tests, pattern):
    return unittest.TestSuite([LaneProducersEndToEnd('test_batch_and_site_producers_through_the_sole_publisher'),
                               LaneProducersEndToEnd('test_site_proof_goes_back_when_the_proof_admission_rules_'
                                                     'change_before_it_lands')])


if __name__ == '__main__':
    unittest.main()
