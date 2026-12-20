"""Server-side batching step 3 (.github/landing-batch): one-commit landings + PR seals through the real sole publisher.

The fixture of tests/test_publisher_e2e.py (a local bare origin, the real tools/writer_admission.py CLI, migration 035 and
038 on a real PostgreSQL, SolePublisher.step in this process):
  * use: PR rows, a [batch] row and a [site] row of one turn land as ONE single-parent commit S (every file, one File:
    line each, the [site] row's Receipt:/Submitted-by: lines, Published-by last), then ceil(P/SEAL_PARENTS) seals (S's
    tree exactly, parents [previous, heads]); the store credits every member with S; the journal names S and the seals.
  * r2: every PR and [batch] member's head is sealed in the push that lands its files (the heads the chain makes second
    parents), whatever else of that pull request waits: no store read, no other turn; stage() (038) checks the plan's
    heads under its lock.
  * shadow: the chain is pushed exactly as with the switch off; the landing is built beside it, compared, never pushed.
  * use: a landing that cannot be built, a tree that differs, or a store that does not say whether 038 is applied:
    nothing is pushed (never the chain).
  * use on a store without 038 (rolled back) is shadow; the rollback restores 035's stage() and refuses while staged.
And without a database: the lanes' readers of a [land] commit (tools/batch_lib.sh land_files_of, tools/site_batch.sh
site_commits, tools/land_audit.py), the credit reader of a seal (tools/credit_retries.py landed_by_seal), the journal.

Needs PG* for an empty database with 028, 035 and 038 applied and OMA_TEST_HANDOFF_DB=1 for the store cases.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock
from unittest.mock import patch
import uuid

TESTS = Path(__file__).resolve().parent
TOOLS = TESTS.parent / 'tools'
MIGRATIONS = TESTS.parent / 'supabase/pending-review'
sys.path.insert(0, str(TOOLS))
sys.path.insert(0, str(TESTS))
import test_writer_publish as fixture  # noqa: E402
import test_publisher_e2e_lanes as producers  # noqa: E402
import writer_admission  # noqa: E402
import writer_publish as writer  # noqa: E402
import credit_retries  # noqa: E402
import group_receipt  # noqa: E402

DB = os.environ.get('OMA_TEST_HANDOFF_DB') == '1'
CLI = TOOLS / 'writer_admission.py'
ENTRY = 'e1' * 32


def sql(query):
    return writer_admission.store(query if query.rstrip().endswith(';') else query + ';')


def psql_file(path):
    return subprocess.run(['psql', '-Xq', '-1', '-v', 'ON_ERROR_STOP=1', '-f', str(path)], capture_output=True,
                          text=True, timeout=60)


class Lanes(fixture.PublisherTest):
    """Repository helpers shared by the store cases."""

    def cli(self, *args, check=True):
        result = subprocess.run([sys.executable, '-I', CLI, *map(str, args)], capture_output=True, text=True,
                                timeout=60)
        if check:
            self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.strip()

    def request(self, name, **fields):
        path = self.root / f'{name}.json'
        path.write_text(json.dumps(fields))
        return path

    def commit_files(self, files, message='lane files'):
        self.git('switch', '-q', '--detach', self.main)
        for name, text in files.items():
            (self.repo / name).parent.mkdir(exist_ok=True)
            (self.repo / name).write_text(text)
            self.git('add', name)
        self.git('commit', '-qm', message)
        commit = self.git('rev-parse', 'HEAD')
        blobs = {name: self.git('rev-parse', f'{commit}:{name}') for name in files}
        self.git('switch', '-q', 'main')
        return commit, blobs

    def proof(self, n):
        return f'import Example\n\ntheorem OMA.solution{n} : True := by\n  trivial\n'

    def batch_offer(self, number, files, author='carol', at='2026-12-13T10:01:00Z'):
        head, blobs = self.commit_files(files, f'batch head {number}')
        self.git('push', '-q', 'origin', f'{head}:refs/pull/{number}/head')
        message = f'[batch] {len(files)} files from @{author} (#{number})\n\n' + '\n'.join(files)
        request = self.request(f'batch{number}', files=[dict(path=p, blob=b, mode='new') for p, b in blobs.items()],
                               receipts=[], parents=[head], checked_base=self.main, commit=head, message=message,
                               pr=number, author=author, objects_ref=f'refs/pull/{number}/head')
        self.assertEqual(self.cli('offer-lane', 'batch', number, head, at, request), 'acknowledged')
        return head, blobs

    def site_offer(self, claim, at, files, seq):
        commit, blobs = self.commit_files(files, f'[site] {len(files)} files (claim {claim})')
        stage = f'refs/tags/oma-lane/site/{claim}/{commit[:12]}'
        self.git('push', '-q', 'origin', f'{commit}:{stage}')
        receipts = [dict(seq=s, path=p, handle='alice', entry=ENTRY, blob=blobs[p], claim=claim)
                    for p, s in zip(files, seq)]
        message = (f'[site] {len(files)} files (claim {claim})\n\n'
                   + ''.join(f"Receipt: {r['seq']} {r['path']} {r['handle']} {r['entry']}\n" for r in receipts)
                   + 'Submitted-by: alice (agent: a; model: m)\n')
        key = uuid.uuid4().hex[:40].ljust(40, '0')
        request = self.request(f'site-{claim}', files=[dict(path=p, blob=b, mode='new', checker='stock')
                                                       for p, b in blobs.items()],
                               receipts=receipts, parents=[], checked_base=self.main, commit=commit,
                               message=message.rstrip('\n'), claim=claim, objects_ref=stage)
        self.assertEqual(self.cli('offer-lane', 'site', claim, key, at, request), 'acknowledged')
        return key, blobs

    def pr_offer(self, row, created_at):
        """tools/publisher_offer.sh in a review slot (tests/test_publisher_e2e.py slot_offer), one key per PR."""
        slot = self.root / 'slot'
        name = f"{100 + row['pr']}.1"
        (slot / 'review-rows').mkdir(parents=True, exist_ok=True)
        (slot / 'review-rows' / name).write_text(row['queue_row'] + '\n')
        (slot / 'pr.json').write_text(json.dumps(dict(created_at=created_at, draft=False)))
        tool = slot / 'admission.py'
        inspect = dict(pr=row['pr'], head=row['head'], checked_base=row['checked_base'],
                       policy_tree=row['policy_tree'], blob=row['blob'], path=row['path'], mode=row['mode'],
                       queue_row=row['queue_row'])
        tool.write_text('import os, sys\n'
                        'if sys.argv[1] == "inspect":\n'
                        f'    print({json.dumps(json.dumps(inspect))})\n'
                        'else:\n'
                        f'    os.execv(sys.executable, [sys.executable, "-I", {str(CLI)!r}, *sys.argv[1:]])\n')
        env = dict(os.environ, PR=str(row['pr']), HEAD_SHA=row['head'], FPATH=row['path'], MODE=row['mode'],
                   RELINT='relint.json', OMA_ORDER_ROW=str(slot / 'review-rows' / name),
                   OMA_WRITER_TURN=str(slot / 'writer-turns' / name), PUBLISHER_ADMISSION_TOOL=str(tool))
        result = subprocess.run(['bash', '-c', 'source "$1" && publisher_offer', '_', TOOLS / 'publisher_offer.sh'],
                                cwd=slot, env=env, capture_output=True, text=True, timeout=60)
        self.assertIn('publisher offer: acknowledged', result.stdout, result.stdout + result.stderr)

    def read(self, members, missing=None):
        reply = super().read(members, missing)
        reply['data']['repository']['ref']['target']['oid'] = writer.git(
            self.root, 'ls-remote', self.remote.as_uri(), writer.MAIN).split()[0]
        return reply

    def remote_main(self):
        return writer.remote_tips(self.private)[writer.MAIN]

    def first_parents(self, since):
        """[(commit, [parents], message)] newest first, since..main on origin."""
        out = writer.git(self.private, 'log', '--first-parent', '--format=%H %P%x1f%B%x1e', f'{since}..{self.remote_main()}')
        commits = []
        for record in filter(str.strip, out.split('\x1e')):
            ids, message = record.strip('\n').split('\x1f', 1)
            commit, *parents = ids.split()
            commits.append((commit, parents, message))
        return commits

    def ancestor(self, commit, of):
        return subprocess.run(['git', '-C', str(self.private), 'merge-base', '--is-ancestor', commit, of]).returncode == 0

    def start(self, mode=None):
        private, order, deadline = self.setup_handoff()
        self.private = private
        shared = self.root / 'base/.github'
        (shared / 'merger-dedicated-writer').unlink()
        (shared / 'merger-review-order').unlink()
        (shared / 'merger-publisher').write_text(f'use {deadline}\n')
        if mode:
            (shared / 'landing-batch').write_text(f'{mode} {deadline}\n')
        publisher = writer.SolePublisher(
            self.root, order, private, self.github, deadline, self.read,
            transport=lambda *args: writer.git(private, *args, timeout=150),
            pool=writer.PreparePool(private, 0), clock=writer.PushClock(self.root / 'clock'),
            spacing=lambda: (0, 150), credit=lambda: None)
        publisher.heartbeat.open(deadline)
        for _ in range(100):
            if sql('SELECT admit_until > now() FROM merger_handoff.publisher') == 't':
                break
            time.sleep(0.05)
        self.addCleanup(publisher.heartbeat.stop)
        return publisher

    def step(self, publisher):
        for _ in range(3):
            turns = publisher.turns
            publisher.step()
            if publisher.turns > turns:
                return
        self.fail('the publisher made no turn')


@unittest.skipUnless(DB, 'needs a PostgreSQL database with 028, 035 and 038 (OMA_TEST_HANDOFF_DB=1)')
class LandingBatchEndToEnd(Lanes):

    def setUp(self):
        super().setUp()
        if sql("SELECT count(*) FROM merger_handoff.schema_version WHERE migration = '038'") != '1':
            result = psql_file(MIGRATIONS / '038_landing_batch.sql')
            self.assertEqual(result.returncode, 0, result.stderr)
        sql('TRUNCATE merger_handoff.credit, merger_handoff.review_file, merger_handoff.attempt, '
            'merger_handoff.review RESTART IDENTITY CASCADE')
        sql('UPDATE merger_handoff.publisher SET attempted_at = NULL, settled_at = NULL, admit_until = NULL')
        sql('UPDATE merger_handoff.publisher_limits SET in_use = false')
        if fixture.GIT_VERSION < (2, 44):
            patcher = patch.object(writer, 'local_commits', fixture.compat_local_commits)
            patcher.start()
            self.addCleanup(patcher.stop)

    def test_mixed_turn_lands_one_commit_then_seals(self):
        publisher = self.start('use')
        for minute, row in enumerate(self.rows):
            self.pr_offer(row, f'2026-12-13T10:0{minute}:00Z')
        batch_head, batch_blobs = self.batch_offer(50, {'proofs/batchA.lean': self.proof('A'),
                                                        'proofs/batchB.lean': self.proof('B')})
        key, site_blobs = self.site_offer('c1', '2026-12-13T10:05:00Z', {'proofs/site1.lean': self.proof(1)}, [11])
        before = self.remote_main()
        publisher.observe()
        with patch.object(writer, 'SEAL_PARENTS', 3):   # 4 pull requests (3 PR rows, the [batch] one): 2 seals
            self.step(publisher)
        commits = self.first_parents(before)
        self.assertEqual(len(commits), 3, [c[2].splitlines()[0] for c in commits])
        (seal2, seal2_parents, seal2_message), (seal1, seal1_parents, _), (landing, landing_parents, message) = commits
        # ONE content commit: one parent, every file of the turn, the File: lines, the [site] row's lines, Published-by.
        self.assertEqual(landing_parents, [before])
        lines = message.rstrip('\n').split('\n')
        self.assertEqual(lines[0], '[land] 6 files (claim c1)')
        files = [line.split() for line in lines if line.startswith('File: ')]
        self.assertEqual(sorted((f[2], f[3], f[4], f[5]) for f in files), sorted(
            [(r['path'], r['blob'], '-', f"pr#{r['pr']}") for r in self.rows]
            + [(p, b, '@carol', 'pr#50') for p, b in batch_blobs.items()]
            + [('proofs/site1.lean', site_blobs['proofs/site1.lean'], '@alice', 'site#11')]))
        self.assertIn(f'Receipt: 11 proofs/site1.lean alice {ENTRY}', lines)
        self.assertEqual(lines[-2:], ['Submitted-by: alice (agent: a; model: m)', writer.PUBLISHED_BY])
        changed = writer.git(self.private, 'diff-tree', '-r', '--name-only', before, landing).split()
        self.assertEqual(sorted(changed), sorted([r['path'] for r in self.rows] + list(batch_blobs)
                                                 + ['proofs/site1.lean']))
        # Seals: S's tree exactly, [previous, heads...]; every pull request head is now an ancestor of main.
        tree = writer.git(self.private, 'rev-parse', f'{landing}^{{tree}}')
        for seal in (seal1, seal2):
            self.assertEqual(writer.git(self.private, 'rev-parse', f'{seal}^{{tree}}'), tree)
        heads = [r['head'] for r in self.rows] + [batch_head]
        self.assertEqual(seal1_parents, [landing, *heads[:3]])
        self.assertEqual(seal2_parents, [seal1, heads[3]])
        self.assertTrue(seal2_message.startswith(f'[seal] 1 pull requests landed in {landing}\n\nSealed: #50 '))
        for head in heads:
            self.assertTrue(self.ancestor(head, seal2))
        self.assertTrue(publisher.landing_stats['last']['same_tree'])
        self.assertEqual(json.loads((self.root / 'publisher-status.json').read_text())['landing_batch']['seals'], 2)
        # The store: every member credited with S; the lanes' answers name S.
        self.assertEqual(sql('SELECT count(*) || \' \' || count(DISTINCT merge) || \' \' || min(merge) '
                             'FROM merger_handoff.credit'), f'5 1 {landing}')
        self.assertEqual(self.cli('wait', 'batch', 50, batch_head, 0), f'merged {landing}')
        self.assertEqual(self.cli('wait', 'site', 'c1', key, 0), f'merged 11={landing}')
        self.assertEqual(sql(f"SELECT landing || ' ' || state FROM merger_handoff.publisher_landings("
                             f"ARRAY['{landing}'])"), f'{landing} confirmed')
        token = uuid.uuid4()
        claimed = sql(f"SELECT pr || ' ' || merge FROM merger_handoff.claim_credit('{token}', 10) ORDER BY pr")
        self.assertEqual(claimed.splitlines(), [f"{r['pr']} {landing}" for r in self.rows])
        self.assertEqual(self.cli('settle-items', 'batch', landing, '50', 'proofs/batchA.lean'), 'partial')
        # The journal: ONE lane receipt naming S and the seals; no PR credit request (the store's queue is the record).
        journal = writer.remote_tips(self.private)[writer.JOURNAL]
        writer.fetch_refs(self.private, [writer.JOURNAL], depth=2)
        receipt = json.loads(writer.git(self.private, 'show', f'{journal}:group.json'))
        self.assertEqual((receipt['version'], receipt['landing'], receipt['seals'], receipt['tip']),
                         (2, landing, [seal1, seal2], seal2))
        self.assertEqual([e[0] for e in receipt['lanes']], ['pr', 'pr', 'pr', 'batch', 'site'])
        self.assertEqual(group_receipt.read_receipt(str(self.private), journal), [])
        # Filed-early evidence: the statements and reductions S landed (none here), recorded without error.
        self.assertEqual(writer.record_publications(self.root, self.private, dict(members=[dict(merge=landing)])), [])

    def test_a_pull_request_is_sealed_in_the_push_that_lands_it_whatever_waits(self):
        """r2 (blockers 1, 3, 9): PR #2 has a PR row (proofs/known2.lean) and, filed later, a [batch] row of the same
        head (its other file), which waits for the next turn (one revision of a pull request per plan). The PR row's
        push seals #2's head at once, exactly as the chain's 2-parent merge makes it an ancestor of main: the seal never
        waits for (or reads) another row, so it is never in another push than the files (6f0d75f: not sealed, and
        sealed only by a later turn's seal, which credit_retries/credit.sh could never match to the first landing)."""
        publisher = self.start('use')
        known = 'import Example\n\ntheorem OMA.solution : type_of% @Example.target := by\n  exact?\n'
        head, blobs = self.commit_files({'proofs/known2.lean': known, 'proofs/split3.lean': self.proof('s3')},
                                        'split head')
        self.git('push', '-q', '-f', 'origin', f'{head}:refs/pull/2/head')
        row = dict(self.rows[1], head=head, blob=blobs['proofs/known2.lean'])
        row['queue_row'] = f"102\t{head}\t1\turl\ttime\tsuccess\tcheck-proof #2"
        self.pr_offer(row, '2026-12-13T10:00:00Z')
        message = '[batch] 1 files from @dave (#2)\n\nproofs/split3.lean'
        request = self.request('split', files=[dict(path='proofs/split3.lean', blob=blobs['proofs/split3.lean'],
                                                    mode='new')], receipts=[], parents=[head], checked_base=self.main,
                               commit=head, message=message, pr=2, author='dave', objects_ref='refs/pull/2/head')
        self.assertEqual(self.cli('offer-lane', 'batch', 2, head, '2026-12-13T10:01:00Z', request), 'acknowledged')
        before = self.remote_main()
        publisher.observe()
        with patch.object(writer, 'store', wraps=writer.store) as store:
            self.step(publisher)
        self.assertFalse([c for c in store.call_args_list if 'review WHERE lane IN' in str(c)])  # (no sibling read)
        commits = self.first_parents(before)
        self.assertEqual(len(commits), 2, [c[2] for c in commits])
        (seal, seal_parents, seal_text), (first, parents, text) = commits
        self.assertEqual((parents, text.splitlines()[0]), ([before], '[land] 1 files (rows 1..1)'))
        self.assertEqual(seal_parents, [first, head])
        self.assertEqual(seal_text.splitlines()[0], f'[seal] 1 pull requests landed in {first}')
        self.assertTrue(self.ancestor(head, seal))
        self.assertEqual(publisher.landing_stats['last']['seals'], 1)
        # (the [batch] row of #2 still waits: GitHub now shows #2 merged, so the next turn's eligibility read gives it
        # back to its lane, exactly as after the chain's merge with the switch off)
        self.assertEqual(sql("SELECT (disposition IS NULL)::text FROM merger_handoff.review WHERE lane = 'batch'"), 'true')

    def test_landings_are_counted_once_pushed(self):
        """r6 (Codex/Neon 7): publisher-status.json's landing_batch landings and seals count pushed landings only: a
        landing built but not pushed (here the push refused) counts nothing; the next turn's push counts one."""
        publisher = self.start('use')
        self.pr_offer(self.rows[0], '2026-12-13T10:00:00Z')
        before = self.remote_main()
        publisher.observe()
        with patch.object(writer, 'publish_chain', return_value=False):
            publisher.step()
        self.assertEqual(self.remote_main(), before)
        self.assertEqual(publisher.landing_stats['last']['seals'], 1)   # (built)
        self.assertNotIn('landings', publisher.landing_stats)
        self.assertNotIn('seals', publisher.landing_stats)
        self.step(publisher)
        self.assertNotEqual(self.remote_main(), before)
        self.assertEqual((publisher.landing_stats['landings'], publisher.landing_stats['seals']), (1, 1))
        status = json.loads((self.root / 'publisher-status.json').read_text())['landing_batch']
        self.assertEqual((status['landings'], status['seals']), (1, 1))

    def test_stage_checks_the_seal_heads_under_its_lock(self):
        """r2 (blocker 1): stage() (038) takes a landing plan only when landing.heads is exactly the set of distinct
        heads of its PR and [batch] members, each once, with a seal for them (6f0d75f: any heads, or none, staged)."""
        self.start('use')
        row = self.rows[0]
        self.pr_offer(row, '2026-12-13T10:00:00Z')
        member = sql(f"SELECT id FROM merger_handoff.review WHERE head = '{row['head']}'")
        landing, seal, other = 'a' * 40, 'b' * 40, 'c' * 40

        def stage(**landing_fields):
            plan = dict(main_before=self.main, main_after=landing_fields.get('main_after', seal),
                        journal_before=None, journal_after='d' * 40, owner_before='e' * 40, owner_after='f' * 40,
                        members=[dict(id=int(member), head=row['head'], merge=landing)],
                        landing={k: v for k, v in landing_fields.items() if k != 'main_after'})
            wire = json.dumps(plan).replace("'", "''")
            answer = sql(f"SELECT merger_handoff.stage('{wire}'::jsonb, 0)")
            sql('DELETE FROM merger_handoff.attempt')
            sql('UPDATE merger_handoff.publisher SET attempted_at = NULL, settled_at = NULL')
            return answer
        self.assertEqual(stage(commit=landing, seals=[seal], heads=[other]), 'f')            # another head
        self.assertEqual(stage(commit=landing, seals=[seal], heads=[]), 'f')                 # a head left unsealed
        self.assertEqual(stage(commit=landing, seals=[seal], heads=[row['head'], row['head']]), 'f')  # twice
        self.assertEqual(stage(commit=landing, seals=[seal]), 'f')                          # no heads at all
        self.assertEqual(stage(commit=landing, seals=[], heads=[row['head']], main_after=landing), 'f')  # no seal
        self.assertEqual(stage(commit=landing, seals=[seal], heads=[row['head']]), 't')

    def test_use_pushes_nothing_when_the_store_does_not_say_038_is_there(self):
        """r2 (blocker 2): under use, a store that does not answer whether 038 is applied is no push this turn, never
        the chain (6f0d75f: read as "no 038", so shadow, so the chain was pushed)."""
        publisher = self.start('use')
        self.pr_offer(self.rows[0], '2026-12-13T10:00:00Z')
        before = self.remote_main()
        publisher.observe()
        with patch.object(writer, 'landing_store_ready', return_value=None):
            for _ in range(2):
                publisher.step()
        self.assertEqual(self.remote_main(), before)
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.review WHERE disposition IS NULL'), '1')
        self.step(publisher)   # (the store answers again: the landing)
        self.assertEqual(writer.git(self.private, 'log', '-1', '--format=%s', f'{self.remote_main()}^'),
                         '[land] 1 files (rows 1..1)')

    def test_035_rollback_keeps_credits_that_share_a_landing(self):
        """r2 (blocker 4): PR rows landed in one commit S share credit.merge = S; 038's rollback then 035's runs and
        keeps them (6f0d75f: 035's rollback failed restoring 028's unique (merge)). With no shared merge, 035's rollback
        restores unique (merge) as before."""
        name = f'landing_rollback_{os.getpid()}'
        env = dict(os.environ, PGDATABASE=name)

        def psql(*args):
            return subprocess.run(['psql', '-Xq', '-v', 'ON_ERROR_STOP=1', *args], env=env, capture_output=True,
                                  text=True, timeout=120)
        for shared in (True, False):
            subprocess.run(['dropdb', '--if-exists', name], env=env, capture_output=True, timeout=60)
            self.assertEqual(subprocess.run(['createdb', name], env=env, capture_output=True, timeout=60).returncode, 0)
            self.addCleanup(subprocess.run, ['dropdb', '--if-exists', name], env=env, capture_output=True, timeout=60)
            self.assertEqual(psql('-f', MIGRATIONS / '028_merger_handoff.sql').returncode, 0)
            rows = []
            for n in (1, 2):
                head = f'{n}' * 40
                rows.append(f"({n}, '{head}', '{'a' * 40}', '{'b' * 40}', '{'c' * 40}', 'proofs/x{n}.lean', 'new', "
                            f"'1{n}' || chr(9) || '{head}', 'merged')")
            self.assertEqual(psql('-c', 'INSERT INTO merger_handoff.review (pr, head, checked_base, policy_tree, blob, '
                                  'path, mode, queue_row, disposition) VALUES ' + ', '.join(rows)).returncode, 0)
            for migration in ('035_publisher.sql', '038_landing_batch.sql'):
                result = psql('-1', '-f', MIGRATIONS / migration)
                self.assertEqual(result.returncode, 0, result.stderr)
            merges = ("'" + 'd' * 40 + "'", "'" + 'd' * 40 + "'") if shared else ("'" + 'd' * 40 + "'", "'" + 'e' * 40 + "'")
            self.assertEqual(psql('-c', 'INSERT INTO merger_handoff.credit (review_id, merge) VALUES '
                                  f'(1, {merges[0]}), (2, {merges[1]})').returncode, 0)
            for migration in ('038_landing_batch_rollback.sql', '035_publisher_rollback.sql'):
                result = psql('-1', '-f', MIGRATIONS / migration)
                self.assertEqual(result.returncode, 0, result.stderr)
            kept = psql('-At', '-c', 'SELECT count(*) FROM merger_handoff.credit')
            self.assertEqual(kept.stdout.strip(), '2')
            unique = psql('-At', '-c', "SELECT count(*) FROM pg_constraint WHERE conname = 'credit_merge_key'")
            self.assertEqual(unique.stdout.strip(), '0' if shared else '1')

    def test_shadow_builds_the_landing_and_pushes_the_chain(self):
        publisher = self.start('shadow')
        self.pr_offer(self.rows[0], '2026-12-13T10:00:00Z')
        batch_head, _ = self.batch_offer(50, {'proofs/batchA.lean': self.proof('A')})
        before = self.remote_main()
        publisher.observe()
        self.step(publisher)
        commits = self.first_parents(before)
        # Exactly the chain: the PR's 2-parent merge, then the [batch] 2-parent commit; no [land], no [seal].
        self.assertEqual([len(parents) for _, parents, _ in commits], [2, 2])
        self.assertEqual(commits[1][1], [before, self.rows[0]['head']])
        self.assertEqual(commits[0][1], [commits[1][0], batch_head])
        self.assertFalse(any(m.startswith(('[land]', '[seal]')) for _, _, m in commits))
        self.assertEqual(publisher.landing_stats.get('shadow_same'), 1)
        self.assertEqual(publisher.landing_stats['last'], dict(mode='shadow', files=2, seals=1, sealed=2,
                                                               same_tree=True))
        self.assertEqual(sql('SELECT count(DISTINCT merge) FROM merger_handoff.credit'), '2')

    def test_use_without_038_is_shadow_and_the_rollback_restores_035(self):
        before_def = sql("SELECT md5(pg_get_functiondef('merger_handoff.stage(jsonb,integer)'::regprocedure))")
        # The rollback refuses while an attempt is staged.
        sql("INSERT INTO merger_handoff.attempt (main_before, main_after, journal_after, owner_before, owner_after, "
            f"members) VALUES ('{'1' * 40}', '{'2' * 40}', '{'3' * 40}', '{'4' * 40}', '{'5' * 40}', '[]')")
        refused = psql_file(MIGRATIONS / '038_landing_batch_rollback.sql')
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn('038 rollback refused', refused.stderr)
        sql('DELETE FROM merger_handoff.attempt')
        for _ in range(2):   # (idempotent)
            result = psql_file(MIGRATIONS / '038_landing_batch_rollback.sql')
            self.assertEqual(result.returncode, 0, result.stderr)
        self.addCleanup(psql_file, MIGRATIONS / '038_landing_batch.sql')
        self.assertEqual(sql("SELECT count(*) FROM merger_handoff.schema_version WHERE migration = '038'"), '0')
        after_def = sql("SELECT md5(pg_get_functiondef('merger_handoff.stage(jsonb,integer)'::regprocedure))")
        self.assertNotEqual(before_def, after_def)
        # 035's own stage() again: a landing plan (members sharing S, main_after a seal) is refused.
        publisher = self.start('use')
        self.pr_offer(self.rows[0], '2026-12-13T10:00:00Z')
        before = self.remote_main()
        publisher.observe()
        self.step(publisher)
        commits = self.first_parents(before)
        self.assertEqual([len(parents) for _, parents, _ in commits], [2])   # the chain: use without 038 is shadow
        self.assertEqual(publisher.landing_stats.get('shadow_same'), 1)
        # Applied again (twice: idempotent), 038's stage() is back.
        for _ in range(2):
            result = psql_file(MIGRATIONS / '038_landing_batch.sql')
            self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(sql("SELECT md5(pg_get_functiondef('merger_handoff.stage(jsonb,integer)'::regprocedure))"),
                         before_def)


@unittest.skipUnless(DB, 'needs a PostgreSQL database with 028, 035 and 038 (OMA_TEST_HANDOFF_DB=1)')
class LaneProducersThroughOneCommit(producers.LaneProducersEndToEnd):
    """tests/test_publisher_e2e_lanes.py's real producers (tools/batch_pr.sh, tools/site_batch.sh) with the switch on:
    the [batch] lane reads, credits and settles exactly ITS files of the [land] commit (its File: lines), the [site] lane
    reports and settles its receipts at S, and GitHub's view (the head an ancestor of main) comes from the seal."""

    def setUp(self):
        super().setUp()
        if sql("SELECT count(*) FROM merger_handoff.schema_version WHERE migration = '038'") != '1':
            result = psql_file(MIGRATIONS / '038_landing_batch.sql')
            self.assertEqual(result.returncode, 0, result.stderr)
        (self.repo / writer.LANDING_CONTROL).write_text(f'use {producers.FAR}\n')
        shutil.copy(self.repo / writer.LANDING_CONTROL, self.private / writer.LANDING_CONTROL)

    def test_batch_and_site_producers_land_in_one_commit(self):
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
                self.root, self.order, self.private, self.github, producers.FAR, self.read,
                transport=lambda *args: writer.git(self.private, *args, timeout=150),
                pool=writer.PreparePool(self.private, 0), clock=writer.PushClock(self.root / 'clock'),
                spacing=lambda: (0, 150), credit=lambda: None)
            publisher.step()
            before = self.remote_main()
            env = dict(self.env, WS=str(self.workspace('ws')), BC=str(self.fx / 'bc'))
            batch = self.lane([str(self.lane_root / 'tools/batch_pr.sh'), '50'], env, str(self.fx / 'batch.err'))
            rc = self.publish_while(publisher, batch)
            err = (self.fx / 'batch.err').read_text()
            self.assertEqual(rc, 0, err[-3000:])
            seal = self.remote_main()
            landing, *heads = writer.git(self.private, 'log', '-1', '--format=%P', seal).split()
            self.assertEqual(heads, [head])
            self.assertEqual(writer.git(self.private, 'log', '-1', '--format=%P', landing).split(), [before])
            self.assertEqual(writer.git(self.private, 'diff-tree', '-r', '--name-only', before, landing).split(),
                             ['proofs/new.lean', 'proofs/s2.lean', 'statements/new.lean'])
            subject = writer.git(self.private, 'log', '-1', '--format=%s', landing)
            self.assertEqual(subject, '[land] 3 files (rows 1..1)')
            self.assertEqual(sql("SELECT r.disposition || ' ' || c.merge FROM merger_handoff.review r "
                                 "JOIN merger_handoff.credit c ON c.review_id = r.id WHERE r.lane = 'batch'"),
                             f'merged {landing}')
            credits = sorted((self.fx / 'credits.log').read_text().splitlines())
            self.assertEqual(credits, [f'50 proofs/s2.lean {landing}', f'50 statements/new.lean {landing}'])
            self.assertIn(landing, json.loads((self.fx / 'comment.json').read_text())['body'])
            self.assertEqual(sql("SELECT array_to_string(ARRAY(SELECT unnest(c.settled_paths) ORDER BY 1), ',') "
                                 "|| ' ' || (c.acknowledged_at IS NOT NULL)::text FROM merger_handoff.credit c "
                                 "JOIN merger_handoff.review r ON r.id = c.review_id WHERE r.lane = 'batch'"),
                             'proofs/s2.lean,statements/new.lean false')

            # A [site] claim lands in the next [land] commit (no pull request: nothing sealed).
            port = producers.free_port()
            site = self.fx / 'site'
            site.mkdir()
            mock_site = subprocess.Popen([sys.executable, '-I', TESTS / 'mock_site.py', str(port)],
                                         env=dict(os.environ, MOCK_SITE=str(site)))
            self.addCleanup(mock_site.wait)
            self.addCleanup(mock_site.kill)
            for _ in range(50):
                try:
                    producers.socket.create_connection(('127.0.0.1', port), 0.2).close()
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
                entry = producers.hashlib.sha256(f'receipt {seq} {handle} {path} {content}'.encode()).hexdigest()
                receipts.append(dict(
                    seq=seq, path=path, gitBlob=blob, sha256=producers.hashlib.sha256(content.encode()).hexdigest(),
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
            self.assertIn(rc, (0, 6), err[-3000:])
            landed = self.remote_main()
            self.assertEqual(writer.git(self.private, 'log', '-1', '--format=%P', landed).split(), [before])
            body = writer.git(self.private, 'log', '-1', '--format=%an|%B', landed)
            self.assertTrue(body.startswith('github-actions[bot]|[land] 2 files (claim c'), body)
            self.assertEqual(body.count('Receipt: '), 2, body)
            self.assertEqual(body.count('File: '), 2, body)
            reports = [json.loads(line) for line in (site / 'reports.log').read_text().splitlines()]
            self.assertEqual(sorted((r['seq'], r['outcome'], r.get('sha')) for r in reports),
                             [(1, 'landed', landed), (3, 'landed', landed)])
            self.assertEqual(sql("SELECT array_to_string(ARRAY(SELECT unnest(c.settled_paths) ORDER BY 1), ',') "
                                 "|| ' ' || (c.acknowledged_at IS NOT NULL)::text FROM merger_handoff.credit c "
                                 "JOIN merger_handoff.review r ON r.id = c.review_id WHERE r.lane = 'site' "
                                 "ORDER BY 1").split('\n'),
                             ['proofs/old.lean true', 'statements/n1.lean true'])
            pushed = writer.git(self.private, 'log', '--first-parent', '--format=%s', f'{self.main}..{landed}')
            self.assertEqual([line.split(' ')[0] for line in pushed.splitlines()], ['[land]', '[seal]', '[land]'])
            publisher.heartbeat.stop()


class LandingReaders(Lanes):
    """The readers of a [land] commit and its seals, without a database."""

    def land_commit(self, rows_message, extra=(), identity=writer.BOT):
        tree = self.git('rev-parse', f'{self.main}^{{tree}}')
        files = {'proofs/a.lean': self.proof('a'), 'proofs/b.lean': self.proof('b'), 'proofs/c.lean': self.proof('c')}
        head, blobs = self.commit_files(files)
        landing_tree = self.git('rev-parse', f'{head}^{{tree}}')
        self.assertNotEqual(tree, landing_tree)
        message = rows_message(blobs)
        landing = self.git(*identity, 'commit-tree', landing_tree, '-p', self.main, *extra, '-F', '-', data=message)
        return landing, blobs

    def test_batch_lane_reads_only_its_own_files_of_a_landing(self):
        landing, blobs = self.land_commit(lambda b: (
            '[land] 3 files (claim c1)\n\n'
            f"File: 4 proofs/a.lean {b['proofs/a.lean']} @carol pr#50\n"
            f"File: 4 proofs/b.lean {b['proofs/b.lean']} @carol pr#50\n"
            f"File: 5 proofs/c.lean {b['proofs/c.lean']} @alice site#11\n"
            f'Receipt: 11 proofs/c.lean alice {ENTRY}\n{writer.PUBLISHED_BY}\n'))
        lib = TOOLS / 'batch_lib.sh'

        def files_of(commit, number):
            return subprocess.run(['bash', '-c', 'source "$1" && land_files_of "$2" "$3" "$4"', '_', lib,
                                   self.repo, commit, str(number)], capture_output=True, text=True)
        got = files_of(landing, 50)
        self.assertEqual((got.returncode, got.stdout), (0, 'A\tproofs/a.lean\nA\tproofs/b.lean\n'))
        self.assertEqual(files_of(landing, 51).stdout, '')
        self.assertNotEqual(files_of(self.main, 50).returncode, 0)   # (not a [land] commit: the caller's diff)
        # r2 (blocker 7): a PR row's line ("-": its credit is the store's) is never a [batch] file of the same number;
        # a [land] subject on a 2-parent commit, or on one not the bot's, is not a landing.
        mixed, _ = self.land_commit(lambda b: (
            '[land] 2 files (rows 4..5)\n\n'
            f"File: 4 proofs/a.lean {b['proofs/a.lean']} - pr#50\n"
            f"File: 5 proofs/b.lean {b['proofs/b.lean']} @carol pr#50\n{writer.PUBLISHED_BY}\n"))
        self.assertEqual(files_of(mixed, 50).stdout, 'A\tproofs/b.lean\n')
        body = lambda b: f"[land] 1 files (rows 4..4)\n\nFile: 4 proofs/b.lean {b['proofs/b.lean']} @carol pr#50\n"  # noqa: E731
        two, _ = self.land_commit(body, extra=('-p', self.rows[0]['head']))
        self.assertNotEqual(files_of(two, 50).returncode, 0)
        stranger, _ = self.land_commit(body, identity=('-c', 'user.name=someone', '-c', 'user.email=s@example.com'))
        self.assertNotEqual(files_of(stranger, 50).returncode, 0)
        # (r6: the CREDIT_ONLY search finds S through the head's own seal: test_credit_only_finds_s_through_the_heads_seal)
        only_pr_row, _ = self.land_commit(lambda b: (
            f"[land] 1 files (rows 4..4)\n\nFile: 4 proofs/a.lean {b['proofs/a.lean']} - pr#50\n"))
        self.assertEqual(files_of(only_pr_row, 50).stdout, '')
        # The [site] lane's sweep finds the receipt's landing by its subject (tools/site_batch.sh site_commits).
        script = (TOOLS / 'site_batch.sh').read_text()
        pattern = re.search(r"\$7 ~ /(\^\\\[\(site\|land\)\\\][^/]*)/", script)
        self.assertIsNotNone(pattern)
        awk = subprocess.run(['awk', f'$0 ~ /{pattern[1]}/ {{ print "yes" }}'], input='[land] 3 files (claim c1)\n',
                             capture_output=True, text=True)
        self.assertEqual(awk.stdout, 'yes\n')
        # The land audit takes a [land] commit's Land-audit: lines (one parent, the bot's), as a [site] commit's.
        import land_audit
        self.assertTrue(land_audit.LAND_SUBJECT.fullmatch('[land] 3 files (claim c1)'))
        self.assertTrue(land_audit.LAND_SUBJECT.fullmatch('[land] 1 files (rows 4..9)'))

    def test_land_files_of_in_a_blobless_clone(self):
        """r2 (blocker 6): a replaced file is "M" from the first parent's tree, in a blob-less clone whose blob fetch
        fails (6f0d75f: `cat-file -e` fetched the blob, failed, and called it added)."""
        landing, blobs = self.land_commit(lambda b: (
            '[land] 1 files (rows 4..4)\n\n' f"File: 4 proofs/a.lean {b['proofs/a.lean']} @carol pr#50\n"))
        other = self.git('hash-object', '-w', '--stdin', data='other proof\n')
        replaced = writer.lane_commit(self.repo, landing, [dict(path='proofs/a.lean', blob=other, mode='replace')],
                                      f'[land] 1 files (rows 5..5)\n\nFile: 5 proofs/a.lean {other} @carol pr#51')
        self.git('update-ref', 'refs/heads/replaced', replaced)
        source = self.root / 'source.git'
        subprocess.run(['git', 'clone', '-q', '--bare', str(self.repo), str(source)], check=True)
        subprocess.run(['git', '-C', str(source), 'config', 'uploadpack.allowFilter', 'true'], check=True)
        clone = self.root / 'blobless'
        subprocess.run(['git', 'clone', '-q', '--no-checkout', '--filter=blob:none', '--branch', 'replaced',
                        source.as_uri(), str(clone)], check=True)
        shutil.rmtree(source)   # (every lazy fetch now fails)
        got = subprocess.run(['bash', '-c', 'source "$1" && land_files_of "$2" "$3" "$4"', '_', TOOLS / 'batch_lib.sh',
                              clone, replaced, '51'], capture_output=True, text=True)
        self.assertEqual((got.returncode, got.stdout), (0, 'M\tproofs/a.lean\n'), got.stderr)
        # (r3: a [land] commit whose first parent's tree is not readable here (a tree-less clone, its fetch failing) is
        # no landing this can read: never every file "added")
        source = self.root / 'source2.git'
        subprocess.run(['git', 'clone', '-q', '--bare', str(self.repo), str(source)], check=True)
        subprocess.run(['git', '-C', str(source), 'config', 'uploadpack.allowFilter', 'true'], check=True)
        treeless = self.root / 'treeless'
        subprocess.run(['git', 'clone', '-q', '--no-checkout', '--filter=tree:0', '--branch', 'replaced',
                        source.as_uri(), str(treeless)], check=True)
        shutil.rmtree(source)
        got = subprocess.run(['bash', '-c', 'source "$1" && land_files_of "$2" "$3" "$4"', '_', TOOLS / 'batch_lib.sh',
                              treeless, replaced, '51'], capture_output=True, text=True)
        self.assertEqual((got.returncode, got.stdout), (2, ''), got.stderr)   # (r4: 2, "a landing not readable": not 1)

    def seal(self, landing, previous, heads, identity=writer.BOT, tree=None, names=None):
        tree = tree or self.git('rev-parse', f'{landing}^{{tree}}')
        parents = [arg for head in heads for arg in ('-p', head)]
        message = f'[seal] {len(heads)} pull requests landed in {names or landing}\n\n' + ''.join(
            f'Sealed: #{n} {head}\n' for n, head in enumerate(heads, 1))
        return self.git(*identity, 'commit-tree', tree, '-p', previous, *parents, '-F', '-', data=message)

    def test_credit_only_finds_s_through_the_heads_seal(self):
        """r6 (Codex/Neon 1): tools/batch_pr.sh's CREDIT_ONLY fallback finds S only through a bot seal on main's first
        parents that has the head as a parent other than its first, followed down its first-parent chain of seals to S
        (batch_lib.sh seal_landings_of). r5 took the newest first-parent [land] commit naming the pull request once the
        head was anywhere in main's history, whatever head that landing sealed."""
        landing, _ = self.land_commit(lambda b: (
            f"[land] 1 files (rows 4..4)\n\nFile: 4 proofs/a.lean {b['proofs/a.lean']} @carol pr#50\n"))
        h1, h2, h3 = (row['head'] for row in self.rows)
        seal1 = self.seal(landing, landing, [h1])
        seal2 = self.seal(landing, seal1, [h2])

        def landings(tip, head):
            got = subprocess.run(['bash', '-c', 'source "$1" && seal_landings_of "$2" "$3" "$4"', '_',
                                  TOOLS / 'batch_lib.sh', self.repo, tip, head], capture_output=True, text=True)
            self.assertEqual(got.returncode, 0, got.stderr)
            return got.stdout.split()
        self.assertEqual(landings(seal2, h2), [landing])   # (its own seal, one step to S)
        self.assertEqual(landings(seal2, h1), [landing])   # (an earlier seal of the chain)
        self.assertEqual(landings(seal1, h2), [])          # (not sealed on this main)
        self.assertEqual(landings(seal2, h3), [])          # (another head)
        self.assertEqual(landings(seal2, landing), [])     # (a first parent is never a sealed head)
        stranger = ('-c', 'user.name=someone', '-c', 'user.email=s@example.com')
        tree = self.git('rev-parse', f'{landing}^{{tree}}')

        def mixed(author, committer):   # a seal of S sealing h3, its author and committer as given
            env = dict(os.environ, GIT_AUTHOR_NAME='a', GIT_AUTHOR_EMAIL=author, GIT_COMMITTER_NAME='c',
                       GIT_COMMITTER_EMAIL=committer)
            return subprocess.run(['git', '-C', str(self.repo), 'commit-tree', tree, '-p', landing, '-p', h3, '-m',
                                   f'[seal] 1 pull requests landed in {landing}'], env=env, check=True,
                                  capture_output=True, text=True).stdout.strip()
        bot = writer.BOT[3].split('=', 1)[1]
        self.assertEqual(landings(mixed(bot, bot), h3), [landing])
        bad = {
            'author not the bot': mixed('x@example.com', bot),
            'committer not the bot': mixed(bot, 'x@example.com'),
            'neither the bot': self.seal(landing, landing, [h3], identity=stranger),
            'another tree': self.seal(landing, landing, [h3], tree=self.git('rev-parse', f'{self.main}^{{tree}}')),
            'names another S': self.seal(landing, landing, [h3], names='e' * 40),
            # (the chain to S broken: a seal of S whose first parent is a commit that is not a seal of S)
            'chain broken': self.seal(landing, self.git(*writer.BOT, 'commit-tree',
                                                        self.git('rev-parse', f'{landing}^{{tree}}'), '-p', landing,
                                                        '-m', 'not a seal'), [h3]),
            'chain through a stranger': self.seal(landing, self.seal(landing, landing, [h2], identity=stranger), [h3]),
        }
        for why, tip in bad.items():
            self.assertEqual(landings(tip, h3), [], why)
        # The credit-only search itself: the seal's S, never another landing naming the pull request.
        script = (TOOLS / 'batch_pr.sh').read_text()
        self.assertIn('MERGED=$(seal_landings_of "$WS" refs/batch/main "$HEAD_SHA" |', script)
        self.assertNotIn('--grep="^File:', script)

    def test_land_audit_reads_a_landing_by_each_file_origin(self):
        """r2 (blocker 5): a [land] subject of 200 claims (about 5,000 characters) is a landing; a PR or [batch]
        row's Land-audit: line is its pull request's (batch-remote, with the head its seal names, else none: the
        unknown-head rules), a [site] row's a [site] file's (6f0d75f: the subject capped at 4,000 characters, and every
        line taken as a [site] file's)."""
        import land_audit
        claims = ' '.join(f'c20261217000000{i:04d}abcdefgh' for i in range(200))
        self.assertGreater(len(f'[land] 400 files (claims {claims})'), 5000)
        self.assertTrue(land_audit.LAND_SUBJECT.fullmatch(f'[land] 400 files (claims {claims})'))
        self.assertFalse(land_audit.LAND_SUBJECT.fullmatch('[land] 1 files (claims c1)'))   # ("claims": two or more)
        self.assertFalse(land_audit.LAND_SUBJECT.fullmatch('[land] 1 files (anything at all)'))
        landing, head, env = 'a' * 40, 'b' * 40, 'e' * 40
        body = (f"File: 1 proofs/p.lean {'1' * 40} - pr#7\nFile: 2 proofs/q.lean {'2' * 40} @carol pr#8\n"
                f"File: 3 proofs/r.lean {'2' * 40} @carol pr#8\nFile: 4 proofs/s.lean {'3' * 40} @alice site#11\n"
                f"Land-audit: leanfast proofs/p.lean {env}\nLand-audit: leanfast proofs/q.lean\n"
                f"Land-audit: leanfast proofs/r.lean\nLand-audit: leanfast proofs/s.lean {env}\n")
        seal = ('c' * 40, [landing, head], land_audit.BOT_EMAIL, 0,
                f'[seal] 1 pull requests landed in {landing}\n\nSealed: #7 {head}\nSealed: #9 {"d" * 40}\n',
                land_audit.BOT_EMAIL)
        heads = land_audit.sealed_heads([seal])
        self.assertEqual(heads, {(landing, 7): head})   # (#9's head is not a parent of the seal)
        # (r6, Codex/Neon 3: the bot must be the author too, not only the committer)
        self.assertEqual(land_audit.sealed_heads([seal[:5] + ('s@example.com',)]), {})
        self.assertEqual(land_audit.sealed_heads([seal[:5]]), {})
        items, prs = land_audit.land_items(landing, body, heads)
        # (r3: every file of a pull request is its own item: #8's two files both, each audited by its path)
        self.assertEqual(items, [('pr', 7, head, 'proofs/p.lean', env), ('pr', 8, '', 'proofs/q.lean', ''),
                                 ('pr', 8, '', 'proofs/r.lean', ''), ('site', 'proofs/s.lean', env)])
        self.assertEqual(prs, [(7, head), (8, '')])

    def test_land_audit_believes_only_the_bots_own_commits(self):
        """r6 (Codex/Neon 3): tools/land_audit.py reads the author email (%ae) beside the committer's: a [land], [site]
        or [seal] commit is the publisher's only when the bot authored AND committed it (r5: committer only)."""
        import land_audit
        body = lambda b: f"[land] 1 files (rows 4..4)\n\nFile: 4 proofs/a.lean {b['proofs/a.lean']} @carol pr#50\n"  # noqa: E731
        own, _ = self.land_commit(body)
        env = dict(os.environ, GIT_AUTHOR_NAME='x', GIT_AUTHOR_EMAIL='x@example.com',
                   GIT_COMMITTER_NAME='github-actions[bot]', GIT_COMMITTER_EMAIL=land_audit.BOT_EMAIL)
        tree = self.git('rev-parse', f'{own}^{{tree}}')
        forged = subprocess.run(['git', '-C', str(self.repo), 'commit-tree', tree, '-p', self.main, '-F', '-'],
                                input=self.git('log', '-1', '--format=%B', own), env=env, check=True,
                                capture_output=True, text=True).stdout.strip()
        self.assertEqual(land_audit.land_commit_files(str(self.repo), own), {50: ['proofs/a.lean']})
        self.assertIsNone(land_audit.land_commit_files(str(self.repo), forged))
        scanned = land_audit.commits(str(self.repo), self.main, forged)
        self.assertEqual([(c[0], c[2], c[5]) for c in scanned], [(forged, land_audit.BOT_EMAIL, 'x@example.com')])
        self.assertFalse(land_audit.bot_made(scanned[0]))
        self.assertTrue(land_audit.bot_made(land_audit.commits(str(self.repo), self.main, own)[0]))
        # the plan's scan: the bot's own [land] commit is read, the one only committed by the bot is not
        script = (TOOLS / 'land_audit.py').read_text()
        self.assertIn("if LAND_SUBJECT.fullmatch(subject) and bot_made(commit) and len(parents) == 1:", script)
        self.assertIn("if SITE_SUBJECT.fullmatch(subject) and bot_made(commit) and len(parents) == 1:", script)

    def test_credit_reads_the_landing_through_its_seal(self):
        repo, landing, seal, head, tree = 'o/r', 'a' * 40, 'b' * 40, 'c' * 40, 'd' * 40
        number = b'17'
        bot = credit_retries.BOT_EMAIL
        row = dict(number=17, merged=True, mergedAt='2026-12-13T10:00:00Z', createdAt='2026-12-13T09:00:00Z',
                   baseRefName='main', mergeCommit={'oid': seal}, url=f'https://github.com/{repo}/pull/17',
                   author={'__typename': 'User', 'login': 'author'}, body='', changedFiles=1, headRefOid=head,
                   files={'totalCount': 1, 'nodes': [{'path': 'proofs/x.lean', 'changeType': 'ADDED'}]})
        first = dict(data=dict(rateLimit=dict(remaining=4000), repository=dict(nameWithOwner=repo, p17=row)))

        def commit(message, tree=tree, parents=(landing, '9' * 40), author=bot, committer=bot,
                   at='2026-12-13T08:00:00Z'):
            return dict(message=message, tree=dict(oid=tree), committedDate=at, author=dict(email=author),
                        committer=dict(email=committer),
                        parents=dict(totalCount=len(parents), nodes=[dict(oid=p) for p in parents[:1]]))

        def answer(**commits):
            return mock.Mock(stdout=json.dumps(dict(data=dict(rateLimit=dict(remaining=4000), repository=dict(
                nameWithOwner=repo, **commits)))))

        def second(message='[land] 3 files (rows 1..3)\n\nFile: ...', parents=1, at='2026-12-13T08:00:00+01:00',
                   seal_message=f'[seal] 2 pull requests landed in {landing}\n\nSealed: #16 {"9" * 40}\n',
                   seal_parents=(landing, '9' * 40), land_author=bot, land_committer=bot, **seal):
            # (r2: GitHub may name a later seal of the push than the one with the head as a parent: no head check; the
            # seal's whole message is read, as GitHub may cut a headline over 72 characters)
            return answer(c0=commit(seal_message, parents=seal_parents, **seal),
                          c1=commit(message, parents=['e' * 40] * parents, author=land_author, committer=land_committer,
                                    at=at))
        with mock.patch.dict(os.environ, REPO=repo), mock.patch.object(credit_retries, 'run_capped') as gh:
            gh.side_effect = [mock.Mock(stdout=json.dumps(first)), second()]
            entries = credit_retries.batch_inputs([number], exact={number: (head, landing)})
            self.assertEqual(entries[number][0]['merge_commit_sha'], landing)
            # (r6, Codex/Neon 4: S's own committedDate, in UTC, never GitHub's merged_at for the pull request)
            self.assertEqual(entries[number][0]['merged_at'], '2026-12-13T07:00:00Z')
            self.assertEqual(entries[number][1], [{'filename': 'proofs/x.lean', 'status': 'added'}])
            asked = json.loads(gh.call_args.kwargs['input'])
            self.assertEqual((asked['variables']['c0'], asked['variables']['c1']), (seal, landing))
            for bad in (second(message='[site] 1 files (claim c1)'), second(parents=2), second(tree='e' * 40),
                        second(seal_message=f'[seal] 1 pull requests landed in {"f" * 40}'),
                        second(seal_message=f'Merge {landing}'),
                        # (r6, Codex/Neon 2: the bot as author AND committer, at least two parents; S's time known)
                        second(author='x@example.com'), second(committer='x@example.com'),
                        second(seal_parents=(landing,)), second(at=None), second(at='yesterday'),
                        # (r9, Codex/Neon 7: S itself the bot's as author AND committer, as credit.sh's REST check)
                        second(land_author='x@example.com'), second(land_committer='x@example.com')):
                gh.side_effect = [mock.Mock(stdout=json.dumps(first)), bad]
                self.assertEqual(credit_retries.batch_inputs([number], exact={number: (head, landing)}), {})
            # (r6: the seal GitHub names is followed down its first-parent chain of seals to S, one read per step)
            seal1 = '6' * 40
            chain = second(seal_parents=(seal1, '9' * 40))
            gh.side_effect = [mock.Mock(stdout=json.dumps(first)), chain,
                              answer(c0=commit(f'[seal] 1 pull requests landed in {landing}\n', parents=(landing, head)))]
            got = credit_retries.batch_inputs([number], exact={number: (head, landing)})
            self.assertEqual(got[number][0]['merge_commit_sha'], landing)
            self.assertEqual(json.loads(gh.call_args.kwargs['input'])['variables'], dict(owner='o', name='r', c0=seal1))
            for link in (commit('[land] 1 files (rows 1..1)', parents=(landing,)),             # not a seal
                         commit(f'[seal] 1 pull requests landed in {landing}', author='x@example.com',
                                parents=(landing, head)),                                     # not the bot's
                         commit(f'[seal] 1 pull requests landed in {"f" * 40}', parents=(landing, head)),
                         commit(f'[seal] 1 pull requests landed in {landing}', tree='e' * 40, parents=(landing, head))):
                gh.side_effect = [mock.Mock(stdout=json.dumps(first)), second(seal_parents=(seal1, '9' * 40)),
                                  answer(c0=link)]
                self.assertEqual(credit_retries.batch_inputs([number], exact={number: (head, landing)}), {}, link)
            # (a chain that never reaches S within SEAL_CHAIN_READS reads: no entry)
            loop = commit(f'[seal] 1 pull requests landed in {landing}', parents=(seal1, head))
            with patch.object(credit_retries, 'SEAL_CHAIN_READS', 3):
                gh.side_effect = [mock.Mock(stdout=json.dumps(first)), second(seal_parents=(seal1, '9' * 40))] + [
                    answer(c0=loop) for _ in range(3)]
                self.assertEqual(credit_retries.batch_inputs([number], exact={number: (head, landing)}), {})
            # Another head: no second read at all.
            gh.side_effect = [mock.Mock(stdout=json.dumps(first))]
            self.assertEqual(credit_retries.batch_inputs([number], exact={number: ('f' * 40, landing)}), {})
            # Two pull requests of one landing named by one seal: each commit read once (one alias each).
            row2 = dict(row, number=18, url=f'https://github.com/{repo}/pull/18', headRefOid='8' * 40)
            both = dict(data=dict(rateLimit=dict(remaining=4000), repository=dict(nameWithOwner=repo, p17=row, p18=row2)))
            gh.side_effect = [mock.Mock(stdout=json.dumps(both)), second()]
            got = credit_retries.batch_inputs([b'17', b'18'], exact={b'17': (head, landing), b'18': ('8' * 40, landing)})
            self.assertEqual(sorted(got), [b'17', b'18'])
            asked = json.loads(gh.call_args.kwargs['input'])
            self.assertEqual(sorted(k for k in asked['variables'] if k[0] == 'c'), ['c0', 'c1'])

    def test_lane_landed_from_takes_the_landings_status(self):
        """r7 (C): lane_landed_from (tools/batch_pr.sh: the files of the publisher's commit) sets each landed file's
        STATUS from the landing (A: added), not from the pull request's head diff (M when the head touched it again), as
        r6 did for CREDIT_ONLY; a file of the landing the plan did not have is added with the landing's status."""
        landing, _ = self.land_commit(lambda b: (
            '[land] 2 files (rows 4..5)\n\n'
            f"File: 4 proofs/a.lean {b['proofs/a.lean']} @carol pr#50\n"
            f"File: 5 proofs/b.lean {b['proofs/b.lean']} @carol pr#50\n"))
        script = (TOOLS / 'batch_pr.sh').read_text()
        functions = ''.join(re.search(rf'(?ms)^{name}\(\) {{.*?^}}\n', script)[0] for name in ('lane_landed_from',))
        functions += re.search(r'(?m)^index_of\(\) .*\n', script)[0]
        out = subprocess.run(['bash', '-c', 'set -u; source "$1"; eval "$2"; WS=$3; PR=50; G=(git -C "$WS")\n'
                              'PATHS=(proofs/a.lean proofs/z.lean); STATUS=(M A); KIND=(proofs proofs); VERDICT=(accepted accepted)\n'
                              'REASON=("" ""); N=2; LANDED=()\n'
                              'lane_landed_from "$4" || exit 9\n'
                              'for i in "${!PATHS[@]}"; do echo "${PATHS[$i]} ${STATUS[$i]} ${VERDICT[$i]}"; done',
                              '_', TOOLS / 'batch_lib.sh', functions, self.repo, landing], capture_output=True, text=True)
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertEqual(out.stdout.split('\n')[:3], ['proofs/a.lean A accepted', 'proofs/z.lean A rejected',
                                                       'proofs/b.lean A accepted'])

    def test_recovered_landings_are_counted(self):
        """r7 (C), r8, r10: a landing pushed but only recovered as landed after a lost confirmation reply (adopt_confirmed,
        this process's own plan, with its "landing") counts one landing and its seals, as a push confirmed at once does;
        a chain plan (no landing) counts nothing. r10 (Codex/Neon, r8's item 7 still open): a staged attempt reconciled
        by _recover (at once or after the fence) counts too: its plan is the store's (current_plan: 028's attempt row,
        no "landing"), so its landing and seals are read back from main (recovered_landing): the one [land] commit by
        the publisher between main_before and main_after, and its seals. r8/r9 counted none of them."""
        bot = '41898282+github-actions[bot]@users.noreply.github.com'
        repo = self.root / 'recovered'
        run = lambda *a, **env: subprocess.run(['git', '-C', str(repo), *a], check=True, capture_output=True, text=True,
                                                env={**os.environ, **env}).stdout.strip()
        subprocess.run(['git', 'init', '-q', '-b', 'main', str(repo)], check=True)
        as_bot = dict(GIT_AUTHOR_NAME='github-actions[bot]', GIT_AUTHOR_EMAIL=bot, GIT_COMMITTER_NAME='github-actions[bot]',
                      GIT_COMMITTER_EMAIL=bot)
        someone = dict(GIT_AUTHOR_NAME='t', GIT_AUTHOR_EMAIL='t@t', GIT_COMMITTER_NAME='t', GIT_COMMITTER_EMAIL='t@t')
        run('commit', '-q', '--allow-empty', '-m', 'base', **someone)
        before = run('rev-parse', 'HEAD')
        run('commit', '-q', '--allow-empty', '-m', '[land] 3 files (pull requests #1, #2)', **as_bot)
        landing_oid = run('rev-parse', 'HEAD')
        for k in (1, 2):
            run('commit', '-q', '--allow-empty', '-m', f'[seal] {k} pull requests landed in {landing_oid}', **as_bot)
        after = run('rev-parse', 'HEAD')
        run('commit', '-q', '--allow-empty', '-m', 'merge pull request #3', **someone)
        chain_after = run('rev-parse', 'HEAD')
        seals = [{'commit': 'b' * 40, 'heads': ['c' * 40]}, {'commit': 'd' * 40, 'heads': ['e' * 40]}]
        landing = dict(owner_before='1' * 40, owner_after='2' * 40, landing=dict(commit='a' * 40, seals=seals))
        chain = dict(owner_before='1' * 40, owner_after='2' * 40)
        # (the store's plans: no "landing"; main_before and main_after only)
        stored = dict(owner_before='1' * 40, owner_after='2' * 40, main_before=before, main_after=after)
        stored_chain = dict(owner_before='1' * 40, owner_after='2' * 40, main_before=after, main_after=chain_after)

        def publisher():
            p = writer.SolePublisher.__new__(writer.SolePublisher)
            p.repo, p.root, p.landing_stats, p.owner, p.inflight, p.tips = repo, self.root, {}, None, None, None
            p.log = lambda *a: None
            return p
        tips = {writer.MAIN: '3' * 40, writer.JOURNAL: '4' * 40, writer.OWNER: '2' * 40}
        with patch.object(writer.SolePublisher, 'settled') as settled, \
                patch.object(writer, 'remote_tips', return_value=tips), patch.object(writer, 'store', return_value='t'):
            for plan, expected in ((stored, {'landings': 1, 'seals': 2}), (stored_chain, {})):
                # (_recover: reconciled at once; r8/r9: never counted)
                with patch.object(writer, 'reconcile', return_value=True):
                    p = publisher()
                    p._recover(plan)
                    self.assertEqual(p.landing_stats, expected)
                # (reconciled only after the fence)
                with patch.object(writer, 'reconcile', side_effect=[False, True]), \
                        patch.object(writer, 'fence', return_value='2' * 40):
                    p = publisher()
                    p._recover(dict(plan, owner_after='2' * 40))
                    self.assertEqual(p.landing_stats, expected)
            for plan, expected in ((landing, {'landings': 1, 'seals': 2}), (chain, {})):
                # (a lost confirmation reply)
                with patch.object(writer, 'current_plan', return_value=None), patch.object(writer, 'landed', return_value=True):
                    p = publisher()
                    p.inflight, p.owner = plan, plan['owner_before']
                    p.adopt_confirmed(tips)
                    self.assertEqual(p.landing_stats, expected)
            # (a range that cannot be read here, even after a fetch: not counted, and said)
            with patch.object(writer, 'reconcile', return_value=True), patch.object(writer, 'fetch_refs'):
                p = publisher()
                p._recover(dict(stored, main_after='9' * 40))
                self.assertEqual(p.landing_stats, {'recovered_unread': 1})
            self.assertEqual(settled.call_count, 7)
        if DB:
            # (the store's attempt row has no column for the landing: what _recover reads cannot name it, so it is read
            # from main)
            columns = sql("select string_agg(column_name, ' ') from information_schema.columns "
                          "where table_schema = 'merger_handoff' and table_name = 'attempt';").split()
            self.assertIn('members', columns)
            self.assertNotIn('landing', columns)

    def test_throttled_seal_reads_keep_what_was_verified(self):
        """r7 (Codex/Neon A): a GraphQL read GitHub throttles (HTTP 403, 429 or 5xx, a timeout, RATE_LIMITED, too few
        points left) is told apart from a missing merge (report["throttled"]), starts a backoff (no further read in the
        process for THROTTLE_SECONDS), and never discards the seal recoveries already verified in the pass; every read
        ends by the caller's deadline; the chain walk reads at most SEAL_CHAIN_READS times, never on its last step."""
        repo, landing, seal, seal1, head, tree = 'o/r', 'a' * 40, 'b' * 40, '6' * 40, 'c' * 40, 'd' * 40
        bot = credit_retries.BOT_EMAIL

        def row(number, h):
            return dict(number=number, merged=True, mergedAt='2026-12-13T10:00:00Z', createdAt='2026-12-13T09:00:00Z',
                        baseRefName='main', mergeCommit={'oid': seal}, url=f'https://github.com/{repo}/pull/{number}',
                        author={'__typename': 'User', 'login': 'author'}, body='', changedFiles=1, headRefOid=h,
                        files={'totalCount': 1, 'nodes': [{'path': 'proofs/x.lean', 'changeType': 'ADDED'}]})

        def commit(message, parents, author=bot):
            return dict(message=message, tree=dict(oid=tree), committedDate='2026-12-13T08:00:00Z',
                        author=dict(email=author), committer=dict(email=author),
                        parents=dict(totalCount=len(parents), nodes=[dict(oid=p) for p in parents[:1]]))

        def answer(remaining=4000, **objects):
            return mock.Mock(stdout=json.dumps(dict(data=dict(rateLimit=dict(remaining=remaining), repository=dict(
                nameWithOwner=repo, **objects)))))
        sealed = f'[seal] 1 pull requests landed in {landing}\n'
        land = commit('[land] 2 files (rows 1..2)\n', ['e' * 40])

        def reset():
            credit_retries._throttled_until[0] = 0.0
        self.addCleanup(reset)
        for error in (subprocess.CalledProcessError(1, 'gh', stderr='gh: HTTP 429: too many requests'),
                      subprocess.CalledProcessError(1, 'gh', stderr='HTTP 502: Bad Gateway'),
                      subprocess.CalledProcessError(1, 'gh', stderr='HTTP 403: You have exceeded a secondary rate limit'),
                      subprocess.TimeoutExpired('gh', 15),
                      answer(remaining=10),
                      mock.Mock(stdout=json.dumps(dict(errors=[dict(type='RATE_LIMITED', message='slow down')])))):
            reset()
            with mock.patch.dict(os.environ, REPO=repo), mock.patch.object(credit_retries, 'run_capped') as gh:
                # (#17's seal names S as its first parent: verified on the first commit read; #18 names a seal whose
                # chain needs one more read, which GitHub throttles)
                first = answer(p17=row(17, head), p18=dict(row(18, '8' * 40), mergeCommit={'oid': seal1}))
                gh.side_effect = [first, answer(c0=commit(sealed, (landing, head)), c1=land,
                                                c2=commit(sealed, ('5' * 40, '8' * 40))), error]
                report = {}
                got = credit_retries.batch_inputs([b'17', b'18'], exact={b'17': (head, landing), b'18': ('8' * 40, landing)},
                                                  report=report)
                self.assertEqual(sorted(got), [b'17'], error)
                self.assertEqual(got[b'17'][0]['merge_commit_sha'], landing)
                self.assertEqual(report, {'throttled': True}, error)
                self.assertEqual(gh.call_count, 3)
                # (the backoff: the next read of the process is not sent, and says throttled)
                report = {}
                self.assertEqual(credit_retries.batch_inputs([b'17'], exact={b'17': (head, landing)}, report=report), {})
                self.assertEqual((report, gh.call_count), ({'throttled': True}, 3))
        reset()
        with mock.patch.dict(os.environ, REPO=repo), mock.patch.object(credit_retries, 'run_capped') as gh:
            # (a failure that is not throttling: "missing", as before, no backoff)
            gh.side_effect = [subprocess.CalledProcessError(1, 'gh', stderr='HTTP 404: Not Found')]
            report = {}
            self.assertEqual(credit_retries.batch_inputs([b'17'], exact={b'17': (head, landing)}, report=report), {})
            self.assertEqual(report, {})
            # (the deadline: each read's own timeout cut to it; none sent within a second of it)
            gh.reset_mock()
            gh.side_effect = [answer(p17=row(17, head)), answer(c0=commit(sealed, (landing, head)), c1=land)]
            got = credit_retries.batch_inputs([b'17'], exact={b'17': (head, landing)}, deadline=time.monotonic() + 5)
            self.assertEqual(sorted(got), [b'17'])
            self.assertTrue(all(call.args[1] <= 5 for call in gh.call_args_list))   # (r11: run_capped(command, seconds))
            gh.reset_mock()
            self.assertEqual(credit_retries.batch_inputs([b'17'], exact={b'17': (head, landing)},
                                                         deadline=time.monotonic() + 0.5), {})
            gh.assert_not_called()
            # (the off-by-one: SEAL_CHAIN_READS reads after the first, all of them used: a chain that needs exactly
            # that many is followed to S; one that needs more stops after exactly that many, never one more)
            links = [f'{k}' * 40 for k in (1, 2, 3)]
            with patch.object(credit_retries, 'SEAL_CHAIN_READS', 2):
                gh.reset_mock()
                gh.side_effect = [answer(p17=dict(row(17, head), mergeCommit={'oid': links[0]})),
                                  answer(c0=commit(sealed, (links[1], head)), c1=land),
                                  answer(c0=commit(sealed, (links[2], head))),
                                  answer(c0=commit(sealed, (landing, head)))]
                self.assertEqual(sorted(credit_retries.batch_inputs([b'17'], exact={b'17': (head, landing)})), [b'17'])
                self.assertEqual(gh.call_count, 4)
                gh.reset_mock()
                gh.side_effect = [answer(p17=dict(row(17, head), mergeCommit={'oid': links[0]})),
                                  answer(c0=commit(sealed, (links[1], head)), c1=land),
                                  answer(c0=commit(sealed, (links[2], head))),
                                  answer(c0=commit(sealed, ('4' * 40, head))),
                                  AssertionError('a read on the last step')]
                self.assertEqual(credit_retries.batch_inputs([b'17'], exact={b'17': (head, landing)}), {})
                self.assertEqual(gh.call_count, 4)

    def test_credit_sh_credits_the_landing_a_seal_merged(self):
        """tools/credit.sh with the store's merge (CREDIT_EXPECT_MERGE = S) when GitHub names the seal: S is credited (the
        file read at S), only for a one-parent "[land]" commit whose tree is the seal's, the head a parent of the seal.
        r6 (Codex/Neon 2): the seal GitHub names and every commit down its first-parent chain to S are seals of S,
        authored AND committed by the bot, with at least two parents."""
        landing, seal, seal1, head, tree = 'a' * 40, 'b' * 40, '6' * 40, 'c' * 40, 'd' * 40
        bot = credit_retries.BOT_EMAIL
        stub = self.root / 'stub'
        stub.mkdir()
        pr = dict(number=17, merged=True, base=dict(ref='main'), head=dict(sha=head), merge_commit_sha=seal,
                  changed_files=1, user=dict(login='author'), html_url='https://github.com/o/r/pull/17', body='',
                  created_at='2026-12-13T09:00:00Z', merged_at='2026-12-13T10:00:00Z')
        (stub / 'pr.json').write_text(json.dumps(pr))
        (stub / 'files.json').write_text(json.dumps([dict(filename='proofs/x.lean', status='added')]))
        (stub / 'gh').write_text('#!/bin/bash\nd=$(dirname "$0")\ncase "$2" in\n'
                                 '  repos/o/r/pulls/17) cat "$d/pr.json" ;;\n'
                                 '  repos/o/r/pulls/17/files) cat "$d/files.json" ;;\n'
                                 f'  repos/o/r/git/commits/{seal}) cat "$d/seal.json" ;;\n'
                                 f'  repos/o/r/git/commits/{seal1}) cat "$d/seal1.json" ;;\n'
                                 f'  repos/o/r/git/commits/{landing}) cat "$d/landing.json" ;;\n'
                                 '  *) echo "{}" ;;\nesac\n')
        (stub / 'gh').chmod(0o755)

        def seal_commit(name, sha, parents, message=f'[seal] 1 pull requests landed in {landing}\n\nSealed: #16 x\n',
                        author=bot, committer=bot, seal_tree=tree):
            (stub / name).write_text(json.dumps(dict(
                sha=sha, tree=dict(sha=seal_tree), message=message, author=dict(email=author, name='a'),
                committer=dict(email=committer, name='c'), parents=[dict(sha=p) for p in parents])))
        # (r2: a later seal of the push, the head not among its parents: its subject names S; r6: its first parent is S)
        seal_commit('seal.json', seal, [landing, '8' * 40])

        def credit(message='[land] 1 files (rows 1..1)\n', parents=1, landing_tree=tree, landing_author=bot,
                   landing_committer=bot, **extra):
            (stub / 'landing.json').write_text(json.dumps(dict(sha=landing, tree=dict(sha=landing_tree), message=message,
                                                               parents=[dict(sha='e' * 40)] * parents,
                                                               author=dict(email=landing_author),
                                                               committer=dict(date='2026-12-13T08:00:00Z',
                                                                              email=landing_committer))))
            work = Path(tempfile.mkdtemp(dir=self.root))
            prepared = work / 'item.json'
            env = {k: v for k, v in os.environ.items() if not k.startswith(('CREDIT_', 'LEDGER_', 'ACTIONS_'))}
            env.update(PATH=f"{stub}:{os.environ['PATH']}", REPO='o/r', OMA_CREDIT_BATCH='1', CREDIT_PREPARE=str(prepared),
                       CREDIT_EXPECT_HEAD=head, CREDIT_EXPECT_MERGE=landing, CREDIT_RETRY_FILE=os.devnull, **extra)
            result = subprocess.run(['bash', TOOLS / 'credit.sh', '17'], cwd=work, env=env, capture_output=True,
                                    text=True, timeout=60)
            return result.returncode, json.loads(prepared.read_text()) if prepared.exists() else None
        code, item = credit('[land] 3 files (rows 1..3)\n\nFile: 1 proofs/x.lean ' + 'f' * 40 + ' - pr#17\n')
        self.assertEqual((code, item['mergeSha'], item['pr'], item['files']),
                         (0, landing, 17, [dict(filename='proofs/x.lean', status='added')]))
        self.assertEqual(item['mergedAt'], '2026-12-13T08:00:00Z')   # (r4: S's own time, not the PR's merged_at)
        for bad in (dict(message='[site] 1 files (claim c1)'), dict(message='[land] 1 files (rows 1..1)', parents=2),
                    dict(message='[land] 1 files (rows 1..1)', landing_tree='9' * 40),
                    # (r7, C: S itself is identity-checked: authored AND committed by the bot, a "[land] N files (" subject)
                    dict(landing_author='x@example.com'), dict(landing_committer='x@example.com'),
                    dict(message='[land] something else\n')):
            self.assertEqual(credit(**bad), (1, None), bad)
        # (r7, A: every GitHub read ends by the caller's deadline: none left, nothing read and nothing credited)
        self.assertEqual(credit(CREDIT_PREPARE_UNTIL_US=str(int(time.time() * 1_000_000))), (1, None))
        self.assertEqual(credit(CREDIT_DEADLINE=str(int(time.time()) - 5)), (1, None))
        self.assertEqual(credit(CREDIT_DEADLINE=str(int(time.time()) + 120))[0], 0)
        # A seal of another landing: refused.
        seal_commit('seal.json', seal, [landing, head], message=f'[seal] 1 pull requests landed in {"7" * 40}\n')
        self.assertEqual(credit(), (1, None))
        # r6: not the bot's as author, or as committer; fewer than two parents: refused.
        for bad in (dict(author='x@example.com'), dict(committer='x@example.com')):
            seal_commit('seal.json', seal, [landing, head], **bad)
            self.assertEqual(credit(), (1, None), bad)
        seal_commit('seal.json', seal, [landing])
        self.assertEqual(credit(), (1, None))
        # r6: a later seal whose first parent is an earlier seal of S: followed to S, each link checked.
        seal_commit('seal.json', seal, [seal1, '8' * 40])
        seal_commit('seal1.json', seal1, [landing, head])
        self.assertEqual(credit()[0], 0)
        for bad in (dict(author='x@example.com'), dict(committer='x@example.com'), dict(seal_tree='9' * 40),
                    dict(message='[land] 1 files (rows 1..1)\n'), dict(message=f'[seal] 1 pull requests landed in {"7" * 40}')):
            seal_commit('seal1.json', seal1, [landing, head], **bad)
            self.assertEqual(credit(), (1, None), bad)
        seal_commit('seal1.json', seal1, [landing])                    # (one parent: not a seal)
        self.assertEqual(credit(), (1, None))
        seal_commit('seal1.json', seal1, ['5' * 40, head])             # (a chain that never reaches S)
        self.assertEqual(credit(), (1, None))

    def test_credit_sh_scores_a_landing_at_its_own_time(self):
        """r4: tools/credit.sh given the pull request (CREDIT_PR, GitHub's one merged_at for it: here S2's) and a [land]
        commit S1 (MERGE_SHA: the sweep's child for S1) credits S1 at S1's own commit time; any other merge keeps the
        pull request's merged_at, as before (f737ea6: S1 recovered at S2's time, lib/points.ts scores by it)."""
        checkout = self.root / 'credit-checkout'
        (checkout / 'tools').mkdir(parents=True)
        shutil.copy(TOOLS / 'credit.sh', checkout / 'tools' / 'credit.sh')
        run = lambda *a, **env: subprocess.run(['git', '-C', str(checkout), *a], check=True, capture_output=True,  # noqa: E731
                                               text=True, env={**os.environ, **env}).stdout.strip()
        run('init', '-q')
        (checkout / 'statements').mkdir()
        (checkout / 'statements' / 'x.lean').write_text('x\n')
        run('add', '-A')
        tree = run('write-tree')
        base = run('commit-tree', tree, '-m', 'base', GIT_COMMITTER_DATE='2026-12-13T07:00:00Z')
        when = dict(GIT_COMMITTER_DATE='2026-12-13T08:00:00Z', GIT_AUTHOR_DATE='2026-12-13T08:00:00Z')
        s1 = run(*writer.BOT, 'commit-tree', tree, '-p', base, '-m', '[land] 1 files (rows 1..1)', **when)
        other = run(*writer.BOT, 'commit-tree', tree, '-p', base, '-m', '[batch] 1 files from @a (#17)', **when)
        pr = dict(number=17, merged=True, base=dict(ref='main'), head=dict(sha='c' * 40), user=dict(login='a'),
                  html_url='https://github.com/o/r/pull/17', body='', created_at='2026-12-13T06:00:00Z',
                  merged_at='2026-12-13T10:00:00Z')
        (checkout / 'pr.json').write_text(json.dumps(pr))
        (checkout / 'files.json').write_text(json.dumps([dict(filename='statements/x.lean', status='added')]))

        def merged_at(merge):
            work = Path(tempfile.mkdtemp(dir=self.root))
            env = {k: v for k, v in os.environ.items() if not k.startswith(('CREDIT_', 'LEDGER_', 'ACTIONS_'))}
            env.update(REPO='o/r', OMA_CREDIT_BATCH='1', CREDIT_PREPARE=str(work / 'item.json'), MERGE_SHA=merge,
                       CREDIT_PR=str(checkout / 'pr.json'), CREDIT_FILES=str(checkout / 'files.json'),
                       CREDIT_RETRY_FILE=os.devnull)
            result = subprocess.run(['bash', checkout / 'tools' / 'credit.sh', '17'], cwd=work, env=env,
                                    capture_output=True, text=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stderr)
            item = json.loads((work / 'item.json').read_text())
            self.assertEqual(item['mergeSha'], merge)
            return item['mergedAt']
        self.assertEqual(merged_at(s1), '2026-12-13T08:00:00Z')
        self.assertEqual(merged_at(other), '2026-12-13T10:00:00Z')

    def landing_with_statements(self):
        files = {'statements/x.lean': 'statement x\n', 'reductions/y.lean': 'reduction y\n', 'proofs/z.lean': 'z\n'}
        head, blobs = self.commit_files(files)
        landing = writer.lane_commit(self.repo, self.main, [dict(path=p, blob=b, mode='new') for p, b in blobs.items()],
                                     '[land] 3 files (rows 1..3)\n')
        return landing, head

    def test_a_head_of_two_pull_requests_is_one_seal_parent(self):
        """r2 (non-blocker): a head shared by two pull requests is one parent of one seal, both named on its Sealed:
        lines (6f0d75f: a duplicate parent, the read-back failed, and the chain was pushed instead)."""
        landing, head = self.landing_with_statements()
        other = self.rows[0]['head']
        with patch.object(writer, 'SEAL_PARENTS', 1):
            seals = writer.seal_commits(self.repo, landing, [(1, head), (2, head), (3, other)])
        self.assertEqual([[pr for pr, _ in named] for _, named in seals], [[1, 2], [3]])
        self.assertEqual(self.git('log', '-1', '--format=%P', seals[0][0]).split(), [landing, head])
        self.assertEqual(self.git('log', '-1', '--format=%P', seals[1][0]).split(), [seals[0][0], other])
        self.assertEqual(self.git('log', '-1', '--format=%B', seals[0][0]),
                         f'[seal] 2 pull requests landed in {landing}\n\nSealed: #1 {head}\nSealed: #2 {head}')

    def test_publications_name_the_landing_and_its_seals(self):
        """r2 (blocker 8): each statement or reduction S landed is recorded in publications.tsv under S and under every
        seal of S (GitHub names a seal as the pull request's merge commit, verdict_one.sh reads it; 6f0d75f recorded S
        only), also for a plan read back from the store (no "landing" key)."""
        landing, head = self.landing_with_statements()
        other = self.rows[0]['head']
        with patch.object(writer, 'SEAL_PARENTS', 1):
            seals = writer.seal_commits(self.repo, landing, [(1, head), (3, other)])
        first, second = seals[0][0], seals[1][0]
        plan = dict(main_before=self.main, main_after=second, members=[dict(id=1, head=head, merge=landing),
                                                                       dict(id=3, head=other, merge=landing)])
        lines = writer.record_publications(self.root, self.repo, plan, now=1_700_000_000)
        self.assertEqual(sorted(line.split('\t', 1)[1] for line in lines), sorted(
            f'{commit}\t{path}\n' for commit in (landing, first, second)
            for path in ('reductions/y.lean', 'statements/x.lean')))
        # A chain plan: its merges only, as before.
        chain = dict(main_before=self.main, main_after=landing, members=[dict(id=1, head=head, merge=landing)])
        self.assertEqual(len(writer.record_publications(self.root, self.repo, chain, now=1_700_000_000)), 2)

    def test_a_batch_row_without_a_valid_author_is_refused(self):
        """r6 (Codex/Neon 6): a [batch] row's landing.author becomes its File: lines' "@<author>" (land_message):
        lane_problem refuses a row whose author is missing, not a GitHub login, or not the one its subject names (r5
        landed it with "-", read as a PR row's line by the lanes, or wrote a broken File: line)."""
        head = self.rows[0]['head']
        row = dict(id=4, lane='batch', ref_key='50', head=head, parents=[head],
                   files=[dict(path='proofs/a.lean', blob='1' * 40, mode='new')],
                   landing=dict(message='[batch] 1 files from @carol (#50)\n\nproofs/a.lean',
                                objects_ref='refs/pull/50/head', author='carol'))
        self.assertIsNone(writer.lane_problem(row))
        self.assertIn(f"File: 4 proofs/a.lean {'1' * 40} @carol pr#50\n", writer.land_message([row]))
        bot = dict(row, landing=dict(row['landing'], author='dependabot[bot]',
                                     message='[batch] 1 file from @dependabot[bot] (#50)\n\nproofs/a.lean'))
        self.assertIsNone(writer.lane_problem(bot))
        landing = row['landing']
        for why, bad in (('missing', {k: v for k, v in landing.items() if k != 'author'}),
                         ('empty', dict(landing, author='')), ('none', dict(landing, author=None)),
                         ('not a string', dict(landing, author=7)), ('a space', dict(landing, author='car ol')),
                         ('a newline', dict(landing, author='carol\nFile: 9 proofs/z.lean')),
                         ('a leading dash', dict(landing, author='-carol')),
                         ('too long', dict(landing, author='c' * 40)),
                         ('another author than the subject', dict(landing, author='dave'))):
            self.assertEqual(writer.lane_problem(dict(row, landing=bad)), 'invalid', why)

    def test_land_is_the_chain_or_the_landing_never_a_fallback(self):
        """r2 (blockers 2, 10): off and shadow return the chain's own plan object (shadow builds, compares and logs
        beside it; nothing it raises reaches the turn, and it reads nothing from the store); use returns the landing,
        or None (no push) when it cannot be built or its tree is not the chain's (6f0d75f: the chain was pushed then, and
        a shadow error other than ValueError/OSError/RuntimeError stopped the chain's turn)."""
        logs = []
        fake = mock.Mock(landing_stats={}, repo=self.repo, audit_marks={}, log=logs.append)
        plan, merged = dict(main_after=self.main), [dict(id=1, path='proofs/a.lean', blob='1' * 40, mode='new')]
        landing = (dict(landing=dict(commit=self.main)), [dict(id=1)], [])
        for mode in (None, 'shadow', 'use'):
            fake.landing = mode
            for error in (KeyError('landing'), TypeError('x'), ValueError('x'), subprocess.CalledProcessError(1, 'git')):
                with patch.object(writer, 'land_plan', side_effect=error), \
                        patch.object(writer, 'store', side_effect=AssertionError('no store read')):
                    got = writer.SolePublisher.land(fake, {}, plan, merged)
                if mode == 'use':
                    self.assertIsNone(got)
                else:
                    self.assertIs(got[0], plan)
                    self.assertIs(got[1], merged)
            with patch.object(writer, 'land_plan', return_value=landing):
                got = writer.SolePublisher.land(fake, {}, plan, merged)
                self.assertIs(got[0], landing[0] if mode == 'use' else plan)
                # (a tree that is not the chain tip's: shadow logs it, use pushes nothing)
                got = writer.SolePublisher.land(fake, {}, dict(main_after=self.rows[0]['head']), merged)
                self.assertIsNone(got) if mode == 'use' else self.assertIsNot(got[0], landing[0])
        self.assertTrue(any('nothing is pushed this turn' in line for line in logs))

    def test_switch_journal_and_turn_bytes(self):
        root = self.root
        (root / 'base/.github').mkdir(exist_ok=True)
        control = root / 'base' / writer.LANDING_CONTROL
        self.assertIsNone(writer.landing_batch_mode(root))
        future, past = int(time.time()) + 600, int(time.time()) - 1
        for text, mode in ((f'use {future}\n', 'use'), (f'shadow {future}', 'shadow'), (f'use {past}\n', None),
                           ('off\n', None), (f'use {future} 5\n', None), (f'USE {future}\n', None), ('', None),
                           (f'use  {future}\n', None), (f'use\t{future}\n', None), (f' use {future}\n', None),
                           (f'use {future} \n', None)):
            control.write_text(text)
            self.assertEqual(writer.landing_batch_mode(root), mode, text)
        with mock.patch.dict(os.environ, {'OMA_PUBLISHER_TURN_BYTES': ''}):
            self.assertEqual((writer.turn_bytes(), writer.turn_bytes(True)), (40_000_000, 80_000_000))
        with mock.patch.dict(os.environ, {'OMA_PUBLISHER_TURN_BYTES': '123'}):
            self.assertEqual(writer.turn_bytes(True), 123)
        # A landing receipt: PR entries allowed only with landing; every entry names S; tip the last seal (or S).
        s, seal, head = self.main, 'b' * 40, 'c' * 40
        base = self.git('commit-tree', self.git('mktree', data=''), '-m', 'base')
        lanes = [['pr', '1', head, s], ['site', 'c1:1', head, s]]
        journal = group_receipt.write_lane_receipt(str(self.repo), base, seal, lanes, None, seals=[seal], landing=s)
        self.assertEqual(json.loads(self.git('show', f'{journal}:group.json'))['seals'], [seal])
        self.assertEqual(group_receipt.read_receipt(str(self.repo), journal), [])
        for bad in (dict(seals=[seal], landing=None), dict(seals=[], landing=s)):
            with self.assertRaises(ValueError):
                group_receipt.write_lane_receipt(str(self.repo), base, seal, lanes, None, **bad)
        self.assertTrue(group_receipt.write_lane_receipt(str(self.repo), base, s, lanes, None, seals=[], landing=s))

    # --- r8: the landing report, owed by the landing itself (tools/batch_lib.sh) -------------------------------------
    def lib(self, script, *args, env=None, data=None):
        return subprocess.run(['bash', '-c', 'source "$1"; shift; ' + script, '_', TOOLS / 'batch_lib.sh', *map(str, args)],
                              capture_output=True, input=data, env=env)

    def test_land_message_carries_the_rows_own_unlanded_line(self):
        """r8: S carries a [batch] row's "Unlanded: #<PR> <head> <count> <sha256>" line (the report its landing owes),
        only the one naming that row's own pull request and head; a [site] row's, or one naming another, is dropped."""
        head = self.rows[0]['head']
        # (r9: the 5-field line, with the merge base of the check, is copied as the 4-field r8 line is)
        for own in (f'Unlanded: #50 {head} 2 {"a" * 64}', f'Unlanded: #50 {head} 2 {"a" * 64} {"e" * 40}'):
            row = dict(id=4, lane='batch', ref_key='50', head=head, parents=[head],
                       files=[dict(path='proofs/a.lean', blob='1' * 40, mode='new')],
                       landing=dict(message=f'[batch] 1 files from @carol (#50)\n\nproofs/a.lean\n\n{own}\n'
                                            f'Unlanded: #51 {head} 2 {"b" * 64}\nUnlanded: #50 {"9" * 40} 1 {"c" * 64}\n'
                                            f'Unlanded: #50 {head} 2 {"a" * 64} zz\n',
                                    objects_ref='refs/pull/50/head', author='carol'))
            self.assertIsNone(writer.lane_problem(row))
            message = writer.land_message([row])
            self.assertTrue(message.endswith(f'{own}\n'), message)
            self.assertEqual([line for line in message.splitlines() if line.startswith('Unlanded:')], [own])

    def test_landing_obligations(self):
        """r8: the reports main's landings owe, read from main's log alone: a [batch] commit (its Unlanded: line, else
        "- -"), a bot [land] commit's Unlanded: lines, and a [batch]-lane row of a [land] commit without one through the
        head a bot seal names; never a PR-lane row (File: ... - pr#N), a seal's other Sealed: lines, a [land] commit
        that is not the bot's, or a [batch] subject on a one-parent commit."""
        bot, s, s2, seal, b, x = writer.BOT[3].split('=', 1)[1], 'a' * 40, 'f' * 40, 'b' * 40, 'c' * 40, 'e' * 40
        h7, h8, h9, h10, base = '7' * 40, '8' * 40, '9' * 40, '1' * 40, '0' * 40
        dig = 'd' * 64

        def entry(commit, parents, body, author=bot, at=1000):
            return f'\x01{commit} {" ".join(parents)}\t{author}\t{author}\t{at}\n{body}\n'
        log = ''.join((
            entry(seal, [s, h9, h10], f'[seal] 2 pull requests landed in {s}\n\nSealed: #9 {h9}\nSealed: #10 {h10}', at=1003),
            entry(s, [base], f'[land] 3 files (rows 1..3)\n\nFile: 1 proofs/a.lean {b} @carol pr#8\n'
                             f'File: 2 proofs/b.lean {b} @dave pr#9\nFile: 3 proofs/c.lean {b} - pr#10\n'
                             f'Unlanded: #8 {h8} 2 {dig}', at=1002),
            entry(s2, [base], f'[land] 1 files (rows 4..4)\n\nFile: 4 proofs/d.lean {b} @eve pr#11\n'
                              f'Unlanded: #11 {h8} 1 {dig}', author='x@example.com', at=1001),
            # (r9: the 5th field, the merge base of the check; a 4-field line (r8) is still read, a bad 5th field is no line)
            entry(b, [base, h7], f'[batch] 2 files from @alice (#7)\n\nproofs/x.lean\n\nUnlanded: #7 {h7} 3 {dig} {base}', at=1000),
            entry(x, [base, h7], f'[batch] 1 files from @alice (#12)\n\nproofs/y.lean\n\nUnlanded: #12 {h7} 1 {dig} zz', at=999),
            entry('2' * 40, [base], '[batch] 1 files from @alice (#13)\n\nproofs/z.lean', at=998)))
        out = self.lib('landing_obligations', data=log.encode())
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertEqual(sorted(out.stdout.decode().splitlines()), sorted([
            f'1002 {s} 8 {h8} 2 {dig} -', f'1002 {s} 9 {h9} - - -', f'1000 {b} 7 {h7} 3 {dig} {base}',
            f'999 {x} 12 {h7} - - -']))

    def test_a_land_and_its_seal_are_joined_in_one_log(self):
        """r11 (Codex 5, r10 review b): a [land] commit without an Unlanded: line (before r8) owes its [batch]-lane pull
        request's report through the head its seal names, so the two must be read in one log. r12 (Codex 6): the
        sweep reads the [land] commit each seal names into the seal's log (notify_found), wherever a chunk ends:
        r11's notify_chunk_end kept them in one chunk only when the seals came right after S (tests/test_batch_pr.sh
        18s, 18af). r10 carried S in <pending> and dropped it after 7 days."""
        bot, s, b, h9, base = writer.BOT[3].split('=', 1)[1], 'a' * 40, 'c' * 40, '9' * 40, '0' * 40
        seal, sealed = 'b' * 40, f'[seal] 1 pull requests landed in {s}'

        def entry(commit, parents, body, at):
            return f'\x01{commit} {" ".join(parents)}\t{bot}\t{bot}\t{at}\n{body}\n'
        older = entry(s, [base], f'[land] 1 files (rows 1..1)\n\nFile: 1 proofs/b.lean {b} @dave pr#9', at=1002)
        newer = entry(seal, [s, h9], f'{sealed}\n\nSealed: #9 {h9}', at=1003)
        whole = self.lib('landing_obligations', data=(newer + older).encode())
        self.assertEqual(whole.stdout.decode().splitlines(), [f'1002 {s} 9 {h9} - - -'])
        # (a log that holds S without its seal owes nothing from it: the seal's log, which reads S too, does)
        self.assertEqual(self.lib('landing_obligations', data=older.encode()).stdout, b'')

    def test_report_parts_are_deterministic_and_split_long_lines(self):
        """r8: report_py parts cuts a report into parts under the limit, at line boundaries, a line longer than a part
        split into pieces (never cut: every character is in some part, in order); the same report always gives the same
        parts and manifest (M binds head, landing, n and each part's hash); another split gives another manifest.
        report_py posted counts a part only when its body hashes to its marker, and a manifest only whole."""
        work = Path(tempfile.mkdtemp(dir=self.root))
        long_line = ''.join(f'{i:05d}' for i in range(3000))   # (15,000 characters: more than one part)
        rows = [f'| `proofs/P{i:03d}.lean` | not merged | reason {i} |' for i in range(200)]
        (work / 'r.md').write_text('**Batch #7**: 200 files\n\n| File | Verdict | Reason |\n|---|---|---|\n'
                                   + '\n'.join(rows[:100]) + '\n' + long_line + '\n' + '\n'.join(rows[100:]) + '\n')
        head, landing = '7' * 40, 'a' * 40

        def parts(directory, limit):
            got = self.lib('report_py parts "$1" "$2" "$3" "$4" "$5"', work / 'r.md', work / directory, limit, head, landing)
            self.assertEqual(got.returncode, 0, got.stderr)
            n = int(got.stdout)
            texts = [(work / directory / f'part.{k}').read_text() for k in range(1, n + 1)]
            manifest = (work / directory / 'manifest').read_text().split('\n')
            return n, texts, manifest
        n, texts, manifest = parts('a', 4000)
        self.assertGreater(n, 4)
        self.assertTrue(all(len(text) <= 4000 - 800 for text in texts))
        joined = ''.join(line for text in texts for line in text.split('\n') if line not in ('(continued)', ''))
        self.assertIn(long_line, joined.replace('| File | Verdict | Reason ||---|---|---|', ''))
        for row in rows:
            self.assertEqual(sum(text.split('\n').count(row) for text in texts), 1, row)
        self.assertEqual(parts('b', 4000)[2], manifest)
        other = parts('c', 6000)[2]
        self.assertNotEqual(other[0], manifest[0])
        hashes = [line.split()[1] for line in manifest[1:] if line]
        self.assertEqual(len(hashes), n)

        def comment(k, text, author='github-actions[bot]', receipt='0f'):
            line = '' if n == 1 else f'\n_Part {k} of {n}._\n'
            return dict(id=k, user=dict(login=author), body=text + line + f'\n<!-- batch-report {receipt} -->'
                        + f'\n<!-- batch-landed {head} {landing} {manifest[0]} part {k}/{n} {hashes[k - 1]} -->')
        comments = [comment(k, text) for k, text in enumerate(texts, 1)]

        def posted(items):
            (work / 'c.json').write_text(json.dumps(items))
            got = self.lib('report_py posted "$1" "$2" "$3" "github-actions[bot]"', work / 'c.json', head, landing)
            self.assertEqual(got.returncode, 0, got.stderr)
            return got.stdout.decode().splitlines()
        self.assertIn(f'complete {manifest[0]}', posted(comments))
        self.assertEqual(len([line for line in posted(comments) if line.startswith('part ')]), n)
        # (a part missing, another's author, a body that is not the part its marker names, CRLF as GitHub may answer)
        self.assertNotIn(f'complete {manifest[0]}', posted(comments[1:]))
        self.assertNotIn(f'complete {manifest[0]}', posted([comment(1, texts[0], author='mallory')] + comments[1:]))
        self.assertNotIn(f'complete {manifest[0]}', posted([comment(1, texts[0] + 'x')] + comments[1:]))
        crlf = [dict(c, body=c['body'].replace('\n', '\r\n')) for c in comments]
        self.assertIn(f'complete {manifest[0]}', posted(crlf))
        # (the parts of another landing or head never count for this one)
        self.assertEqual(posted([dict(c, body=c['body'].replace(landing, 'b' * 40)) for c in comments]), [])

    def test_read_errors_are_never_no_landing(self):
        """r8: a first-parent history that cannot be read is "unreadable" (seal_landings_of) and status 2 (notify_landing:
        the landing cannot be read, deferred), never "no seal" or "landed another way" (status 3): r7 swallowed both."""
        shim = Path(tempfile.mkdtemp(dir=self.root))
        (shim / 'git').write_text('#!/usr/bin/env bash\n[[ " $* " == *" log --first-parent "* ]] && exit 128\n'
                                  f'exec {shutil.which("git")} "$@"\n')
        (shim / 'git').chmod(0o755)
        env = dict(os.environ, PATH=f'{shim}:{os.environ["PATH"]}')
        got = self.lib('seal_landings_of "$1" "$2" "$3"', self.repo, self.main, self.main, env=env)
        self.assertEqual(got.stdout.decode(), 'unreadable\n')
        got = self.lib('notify_landing "$1" "$2" 7 "$3"; echo "status $?"', self.repo, self.main, self.main, env=env)
        self.assertEqual(got.stdout.decode().splitlines()[-1], 'status 2')
        # (readable: the head on main by no landing of a batch is status 3, as before)
        got = self.lib('notify_landing "$1" "$2" 7 "$3"; echo "status $?"', self.repo, self.main, self.main)
        self.assertEqual(got.stdout.decode().splitlines()[-1], 'status 3')


def load_tests(loader, tests, pattern):
    # Only this module's tests: the fixture's own (inherited from PublisherTest) run in tests/test_writer_publish.py.
    return unittest.TestSuite(case(name) for case in (LandingBatchEndToEnd, LaneProducersThroughOneCommit,
                                                      LandingReaders)
                              for name in vars(case) if name.startswith('test_'))


if __name__ == '__main__':
    unittest.main()
