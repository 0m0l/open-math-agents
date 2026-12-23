"""Exercise exact-head handoff evidence and a retry after a lost storage reply."""
import json
import os
from pathlib import Path
import ssl
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from uuid import uuid4

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import writer_admission
from writer_admission import (checked_request, database_environment, filing_time, lane_request, offer,
                              persistent, restore_request, review_state, snapshot, store, waiting)

PSQL = ['psql', '-XAtq', '-v', 'ON_ERROR_STOP=1']
HANDOFF_DB = os.environ.get('OMA_TEST_HANDOFF_DB') == '1'


def sql(query):
    return subprocess.check_output(PSQL, input=query, text=True).strip()


def has_035():
    return HANDOFF_DB and sql("select to_regclass('merger_handoff.review_file') is not null;") == 't'


# A real CA certificate (self-signed, CN oma-test-ca, P-256): made by openssl when there is one, else this one.
EMBEDDED_CA = '''-----BEGIN CERTIFICATE-----
MIIBgTCCASegAwIBAgIUGwKaI7nF/Hv+LzK4GfcMzp+oSV8wCgYIKoZIzj0EAwIw
FjEUMBIGA1UEAwwLb21hLXRlc3QtY2EwHhcNMjYxMjE5MDA0MTA3WhcNMzYxMjE2
MDA0MTA3WjAWMRQwEgYDVQQDDAtvbWEtdGVzdC1jYTBZMBMGByqGSM49AgEGCCqG
SM49AwEHA0IABKuP1IcNeHymXuC2aOa66mqK9WtUpPCXMBwOYa8o3WecpmgDGuCk
GZkIM4WUFg4VyJ9SBdVsDullBTEJ0y++BZujUzBRMB0GA1UdDgQWBBQ6HvBaWekN
HqUaJJY6qck36ll8fzAfBgNVHSMEGDAWgBQ6HvBaWekNHqUaJJY6qck36ll8fzAP
BgNVHRMBAf8EBTADAQH/MAoGCCqGSM49BAMCA0gAMEUCIQD6p1L0cbIur8ZdyrAG
C3fFb1fBxezsgdrSChKQ5+zcPQIgdH4W18glOHO/lRPwiB6jfPmR4HR938izc7gf
OGPRNHE=
-----END CERTIFICATE-----
'''


def real_ca(directory):
    out = Path(directory) / 'made.pem'
    try:
        subprocess.run(['openssl', 'req', '-x509', '-newkey', 'ec', '-pkeyopt', 'ec_paramgen_curve:P-256', '-nodes',
                        '-keyout', os.devnull, '-subj', '/CN=oma-test-ca', '-days', '2', '-out', str(out)],
                       capture_output=True, timeout=60, check=True)
        text = out.read_text()
        ssl.PEM_cert_to_DER_cert(text)
        return text
    except (OSError, subprocess.SubprocessError, ValueError):
        return EMBEDDED_CA


def oid(n):
    return f'{n:040x}'


def site_request(claim, files, base, seqs=None):
    """A [site] lane request as tools/site_batch.sh writes it: files are (path, blob[, filing time]), one receipt each
    (seq 1, 2, ... unless given), the claim's Receipt:/Submitted-by: lines and its staging tag."""
    receipts, lines, items = [], [], []
    for n, (path, blob, *filed) in enumerate(files):
        seq = seqs[n] if seqs else n + 1
        receipts.append(dict(seq=seq, path=path, handle='h', entry='', blob=blob, claim=claim,
                             submitted='Submitted-by: h (agent: a; model: m)'))
        lines.append(f'Receipt: {seq} {path} h')
        items.append(dict(path=path, blob=blob, mode='new', **({'filing_at': filed[0]} if filed else {})))
    message = f'[site] {len(files)} files (claim {claim})\n\n' + ''.join(f'{line}\n' for line in lines)
    return dict(files=items, receipts=receipts, checked_base=base, commit=oid(0xfeed), message=message + 'Submitted-by: h (agent: a; model: m)\n',
                claim=claim, objects_ref=f'refs/tags/oma-lane/site/{claim}/{"0" * 12}')


class Fixture(unittest.TestCase):
    def git(self, *args):
        return subprocess.check_output(['git', '-C', self.repo, *args], text=True).strip()

    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.work = Path(temporary.name)
        self.repo = self.work / 'base'
        self.repo.mkdir()
        self.git('init', '-q')
        self.git('config', 'user.name', 'Writer fixture')
        self.git('config', 'user.email', 'writer@example.invalid')
        (self.repo / 'tools').mkdir()
        (self.repo / 'tools/lint.py').write_text('# trusted lint fixture\n')
        (self.repo / 'data').mkdir()
        (self.repo / 'data/catalog.json').write_text('{"problems": []}\n')
        self.git('add', 'tools', 'data')
        self.git('commit', '-qm', 'trusted base')
        self.base = self.git('rev-parse', 'HEAD')
        self.path = 'proofs/exact.lean'
        self.proof = self.repo / self.path
        self.proof.parent.mkdir()
        self.proof.write_text('-- original checked submission\n')
        self.git('add', self.path)
        self.git('commit', '-qm', 'submitted revision')
        self.head = self.git('rev-parse', 'HEAD')
        self.git('reset', '-q', '--mixed', self.base)
        self.artifact = self.work / 'artifact'
        self.artifact.mkdir()
        (self.artifact / 'pr.txt').write_text('19\n')
        (self.artifact / 'verdict.json').write_text('{"verdict":"accepted"}\n')
        self.lint = self.work / 'relint.json'
        self.lint.write_text(json.dumps(dict(ok=True, file=self.path)))
        (self.work / 'writer-lint-base').write_text(self.base + '\n')
        self.row = self.row_path = self.work / '50.1'
        self.queue_row = f'50\t{self.head}\t1\turl\ttime\tsuccess\tReviewer’s proof'
        self.row.write_text(self.queue_row + '\n')

    def request(self):
        return checked_request(self.work, self.row, '19', self.head, self.path, 'new', self.lint)


class AdmissionTest(Fixture):
    def test_exact_blob_and_original_row(self):
        request = self.request()
        self.assertEqual(request['head'], self.head)
        self.assertEqual(request['checked_base'], self.base)
        self.assertEqual(request['blob'], self.git('rev-parse', f'{self.head}:{self.path}'))
        self.assertEqual(request['queue_row'], self.queue_row)
        self.proof.write_text('-- different content\n')
        with self.assertRaisesRegex(ValueError, 'differs from the head'):
            self.request()

    def test_api_evidence_stands_for_a_head_not_fetched(self):
        # Review of ef24b96, item 2: git reads paused (or the head fetch failed), the review read its file through
        # GitHub's API pinned to the head, verified against the blob id GitHub named (tools/verdict_one.sh api-evidence).
        # Accepted only when the linted bytes hash to that blob, the object is here, and it names this head and path
        unfetched = 'f' * 40
        blob = self.git('rev-parse', f'{self.head}:{self.path}')
        self.row.write_text(self.queue_row.replace(self.head, unfetched) + '\n')
        evidence = self.work / 'api-evidence'
        request = lambda: checked_request(self.work, self.row, '19', unfetched, self.path, 'new', self.lint)
        with self.assertRaises(subprocess.CalledProcessError):   # no evidence, no head: nothing to name the blob
            request()
        evidence.write_text(f'{unfetched}\t{self.path}\t{blob}\n')
        made = request()
        self.assertEqual((made['head'], made['blob'], made['path']), (unfetched, blob, self.path))
        for wrong in (f'{self.head}\t{self.path}\t{blob}\n', f'{unfetched}\tproofs/other.lean\t{blob}\n',
                      f'{unfetched}\t{self.path}\t{blob}\textra\n', f'{unfetched}\t{self.path}\tnot-an-oid\n'):
            evidence.write_text(wrong)
            with self.assertRaisesRegex(ValueError, 'API evidence'):
                request()
        # bytes that do not hash to the blob, or a blob object this checkout does not have
        evidence.write_text(f'{unfetched}\t{self.path}\t{blob}\n')
        self.proof.write_text('-- different content\n')
        with self.assertRaisesRegex(ValueError, 'differs from the head'):
            request()
        self.proof.write_text('-- original checked submission\n')
        evidence.write_text(f'{unfetched}\t{self.path}\t{"e" * 40}\n')
        with self.assertRaises((ValueError, subprocess.CalledProcessError)):
            request()
        # once the head is here its own tree decides, whatever the evidence says
        self.row.write_text(self.queue_row + '\n')
        evidence.write_text(f'{self.head}\t{self.path}\t{"e" * 40}\n')
        self.assertEqual(self.request()['blob'], blob)

    def test_intake_evidence_stands_for_a_head_not_fetched(self):
        # C1f: the review did not fetch the head (tools/merger_intake.sh intake_head_evidence); the intake's (head, path,
        # blob) is accepted only when the linted bytes hash to that blob, the object is here, and it names this head/path
        unfetched = 'f' * 40
        blob = self.git('rev-parse', f'{self.head}:{self.path}')
        self.row.write_text(self.queue_row.replace(self.head, unfetched) + '\n')
        evidence = self.work / 'intake-evidence'
        request = lambda: checked_request(self.work, self.row, '19', unfetched, self.path, 'new', self.lint)
        with self.assertRaises(subprocess.CalledProcessError):   # no evidence, no head: nothing to name the blob
            request()
        evidence.write_text(f'{unfetched}\t{self.path}\t{blob}\n')
        made = request()
        self.assertEqual((made['head'], made['blob'], made['path']), (unfetched, blob, self.path))
        for wrong in (f'{self.head}\t{self.path}\t{blob}\n', f'{unfetched}\tproofs/other.lean\t{blob}\n',
                      f'{unfetched}\t{self.path}\t{blob}\textra\n', f'{unfetched}\t{self.path}\tnot-an-oid\n'):
            evidence.write_text(wrong)
            with self.assertRaisesRegex(ValueError, 'intake evidence'):
                request()
        # bytes that do not hash to the intake's blob, or a blob object this checkout does not have
        evidence.write_text(f'{unfetched}\t{self.path}\t{blob}\n')
        self.proof.write_text('-- different content\n')
        with self.assertRaisesRegex(ValueError, 'differs from the head'):
            request()
        self.proof.write_text('-- original checked submission\n')
        evidence.write_text(f'{unfetched}\t{self.path}\t{"e" * 40}\n')
        with self.assertRaises((ValueError, subprocess.CalledProcessError)):
            request()
        # once the head is here its own tree decides (a fetch after a refusal), whatever the evidence says
        self.row.write_text(self.queue_row + '\n')
        evidence.write_text(f'{self.head}\t{self.path}\t{"e" * 40}\n')
        self.assertEqual(self.request()['blob'], blob)

    def test_rejected_or_missing_evidence(self):
        (self.artifact / 'verdict.json').write_text('{"verdict":"rejected"}\n')
        with self.assertRaisesRegex(ValueError, 'acceptance or trusted lint'):
            self.request()
        (self.artifact / 'verdict.json').write_text('{"verdict":"accepted"}\n')
        (self.work / 'writer-lint-base').unlink()
        with self.assertRaises(FileNotFoundError):
            self.request()
        self.row.write_text(self.queue_row.replace(self.head, '0' * 40) + '\n')
        with self.assertRaisesRegex(ValueError, 'original review row'):
            self.request()

    def test_changed_lint_inputs_are_deferred(self):
        (self.repo / 'data/catalog.json').write_text('{}\n')
        with self.assertRaisesRegex(ValueError, 'lint inputs differ'):
            self.request()

    def test_writer_database_requires_verified_transport(self):
        url = 'postgresql://worker%40pool:secret%3Aencoded@writer.example:6543/dedicated?sslmode=require'
        with patch.dict(os.environ, OMA_WRITER_PG_URL=url, PGHOSTADDR='wrong', PGSERVICE='wrong'):
            env = database_environment()
        self.assertNotIn('OMA_WRITER_PG_URL', env)
        self.assertNotIn('PGHOSTADDR', env)
        self.assertNotIn('PGSERVICE', env)
        self.assertEqual((env['PGHOST'], env['PGPORT'], env['PGDATABASE'], env['PGUSER']),
                         ('writer.example', '6543', 'dedicated', 'worker@pool'))
        self.assertEqual((env['PGPASSWORD'], env['PGSSLMODE']), ('secret:encoded', 'verify-full'))
        with patch.dict(os.environ, OMA_WRITER_PG_URL=url.replace('require', 'disable')):
            with self.assertRaisesRegex(ValueError, 'invalid dedicated writer database URL'):
                database_environment()

        ca = self.work / 'supabase-ca.pem'
        ca.touch()
        with patch.dict(os.environ, OMA_WRITER_PG_URL=url, OMA_WRITER_PG_CA_FILE=str(ca),
                        PGSSLROOTCERT='overridden.pem', PGSSLMODE='disable'):
            env = database_environment()
        self.assertEqual((env['PGSSLROOTCERT'], env['PGSSLMODE']), (str(ca), 'verify-full'))
        with patch.dict(os.environ, OMA_WRITER_PG_URL=url, OMA_WRITER_PG_CA_FILE='missing.pem'):
            with self.assertRaisesRegex(ValueError, 'invalid dedicated writer CA file'):
                database_environment()

    @unittest.skipUnless(HANDOFF_DB, 'requires isolated Postgres fixture')
    def test_a_store_without_035_names_no_landing_after_one_catalog_read(self):
        # Round 6: on a 028-only store (or with 035 applied) the first question reads the catalog; on 028 the answer is
        # "store 028" and nothing else is asked (the lanes then keep it for their run: no further call).
        out = subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'publisher-landings'],
                             input=oid(0x97) + '\n', capture_output=True, text=True, check=True).stdout.split('\n')[0]
        self.assertEqual(out, 'store 035' if has_035() else 'store 028')

    @unittest.skipUnless(os.environ.get('OMA_TEST_HANDOFF_DB') == '1', 'requires isolated Postgres fixture')
    def test_committed_request_survives_lost_acknowledgement(self):
        sql = "select count(*) from merger_handoff.review where pr = 19;"
        psql = ['psql', '-XAtq', '-v', 'ON_ERROR_STOP=1']
        self.assertEqual(subprocess.check_output(psql, input=sql, text=True).strip(), '0')
        request = self.request()
        self.assertEqual(offer(request, 2), 'closed')
        subprocess.run(psql, input="SELECT merger_handoff.admission(now() + interval '1 minute');",
                       text=True, check=True, stdout=subprocess.DEVNULL)
        # Only the reply is lost. The fixture forwards the exact SQL to the real database.
        import shutil

        wrapper = self.work / 'psql'
        real_psql = shutil.which('psql')
        wrapper.write_text(f'#!{sys.executable}\nimport subprocess, sys\n'
                           f'subprocess.run([{real_psql!r}, *sys.argv[1:]], '
                           'stdin=sys.stdin, stdout=subprocess.DEVNULL, check=True)\nraise SystemExit(1)\n')
        wrapper.chmod(0o755)
        with patch.dict(os.environ, PATH=f'{self.work}:{os.environ["PATH"]}'):
            with self.assertRaisesRegex(RuntimeError, 'could not be confirmed'):
                offer(request, 2)
        self.assertEqual(subprocess.check_output(psql, input=sql, text=True).strip(), '1')
        self.assertEqual(offer(request, 2), 'acknowledged')
        self.assertEqual(offer(dict(request, blob='0' * 40), 2), 'conflict')
        self.assertEqual(subprocess.check_output(psql, input=sql, text=True).strip(), '1')
        pending = 'select row_to_json(r) from merger_handoff.pending(2) r;'
        row = json.loads(subprocess.check_output(psql, input=pending, text=True))
        self.assertEqual({key: row[key] for key in request}, request)
        self.assertIsNone(row['disposition'])
        self.assertEqual(review_state(19, self.head), 'pending')
        self.assertEqual(review_state(20, self.head, self.path), 'blocked')
        self.assertEqual(review_state(20, self.head, 'proofs/different.lean'), 'ordinary')
        self.assertEqual(review_state(18, self.head, self.path), 'ordinary')
        sibling = dict(request, pr=20, queue_row=request['queue_row'].replace('50\t', '51\t', 1))
        self.assertEqual(offer(sibling, 2), 'acknowledged')
        self.assertEqual([r['pr'] for r in waiting()], [19, 20])
        cold = self.work / 'cold'
        (cold / 'review-rows').mkdir(parents=True)
        (cold / 'done').mkdir()
        snapshot(cold, restore=True)
        self.assertEqual((cold / 'review-rows/50.1').read_text(), request['queue_row'] + '\n')
        self.assertEqual((cold / 'writer-turns/50.1').read_text(), f'19\t{self.path}\n')
        self.assertIn(f'19.{self.head}\t50.1\n', (cold / 'writer-pending.tsv').read_text())
        (cold / 'review-rows/50.1').write_text('existing row\n')
        with self.assertRaisesRegex(ValueError, 'saved queue row disagree'):
            snapshot(cold, restore=True)
        self.assertEqual((cold / 'review-rows/50.1').read_text(), 'existing row\n')
        # A restart in place (resume) refuses it too: not a queue row of this review. The dispatcher's later queue form
        # of the same review (same run, head and attempt) is restored from the store on resume only (18 Dec outage).
        with self.assertRaisesRegex(ValueError, 'saved queue row disagree'):
            snapshot(cold, restore=True, resume=True)
        later = request['queue_row'].replace('\turl\ttime\t', '\turl2\t2026-12-18T14:40:00Z\t') + '\t'
        (cold / 'review-rows/50.1').write_text(later + '\n')
        with self.assertRaisesRegex(ValueError, 'saved queue row disagree'):
            snapshot(cold, restore=True)
        snapshot(cold, restore=True, resume=True)
        self.assertEqual((cold / 'review-rows/50.1').read_text(), request['queue_row'] + '\n')
        self.assertEqual(offer(dict(sibling, pr=21), 2), 'full')
        subprocess.run(psql, input="UPDATE merger_handoff.review SET disposition = 'retry' WHERE pr = 19;",
                       text=True, check=True)
        self.assertEqual(offer(request, 2), 'retry')
        self.assertEqual(review_state(19, self.head, self.path), 'ordinary')
        self.assertEqual([r['pr'] for r in waiting()], [20])
        # A returned review stays in replay(): a warm restart restores it over a later form, a cold one refuses.
        (cold / 'review-rows/50.1').write_text(later + '\n')
        with self.assertRaisesRegex(ValueError, 'saved queue row disagree'):
            snapshot(cold, restore=True)
        snapshot(cold, restore=True, resume=True)
        self.assertEqual((cold / 'review-rows/50.1').read_text(), request['queue_row'] + '\n')
        self.assertEqual((cold / 'writer-turns/50.1').read_text(), f'19\t{self.path}\n')
        # Round 2: the row's title is not ASCII (Reviewer’s proof). The restore reads it from the real store and writes
        # it back as UTF-8 under a C locale with Python's UTF-8 mode off, cold and warm.
        c_locale = self.work / 'c-locale'
        (c_locale / 'review-rows').mkdir(parents=True)
        (c_locale / 'done').mkdir()
        env = dict(os.environ, LC_ALL='C', LANG='C')
        for flags in ([], ['--resume']):
            answer = subprocess.run([sys.executable, '-I', '-X', 'utf8=0', str(ROOT / 'tools/writer_admission.py'),
                                     'restore', str(c_locale), *flags], capture_output=True, env=env)
            self.assertEqual(answer.returncode, 0, answer.stderr)
            self.assertEqual((c_locale / 'review-rows/50.1').read_bytes(), request['queue_row'].encode() + b'\n')


class WarmRestoreTest(unittest.TestCase):
    """restore_request on a restart in place (no database). 18 Dec, 15:07Z: the new version, exec'd by the old one,
    found review-rows/<run>.<attempt> rewritten by the dispatcher with a later queue form of a stored review and exited
    (writer admission deferred (ValueError)); no merger ran for 80 minutes."""

    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        (self.root / 'review-rows').mkdir()
        self.head = oid(7)
        self.stored = f'b19-{"0" * 12}\t{self.head}\t3\thttps://x/runs/101#pr-19\t2026-12-18T14:00:00Z\tsuccess\tbatch #19\tbatch'
        self.row = dict(pr=19, head=self.head, path='proofs/x.lean', queue_row=self.stored)
        self.file = self.root / 'review-rows' / f'b19-{"0" * 12}.3'

    def later(self, **changes):
        fields = dict(zip(('run', 'head', 'attempt', 'url', 'updated', 'conclusion', 'title', 'mode'),
                          self.stored.split('\t')))
        fields.update(url='https://x/runs/202#pr-19', updated='2026-12-18T14:40:00Z', **changes)
        return '\t'.join(fields.values())

    def test_a_later_queue_form_of_the_same_review_is_restored_from_the_store_on_resume_only(self):
        for live in (self.later(), self.later(conclusion='failure'), self.later(mode=''),
                     '\t'.join(self.later().split('\t')[:7])):
            self.file.write_text(live + '\n')
            (self.root / 'writer-turns' / self.file.name).unlink(missing_ok=True)
            with self.assertRaisesRegex(ValueError, 'saved queue row disagree'):
                restore_request(self.root, self.row)
            self.assertEqual(self.file.read_text(), live + '\n')
            self.assertFalse((self.root / 'writer-turns' / self.file.name).exists())
            restore_request(self.root, self.row, resume=True)
            self.assertEqual(self.file.read_text(), self.stored + '\n')
            self.assertEqual((self.root / 'writer-turns' / self.file.name).read_text(), '19\tproofs/x.lean\n')

    def test_another_review_or_a_malformed_file_is_refused_on_resume_too(self):
        for live in (self.later(head=oid(8)) + '\n', self.later(run='b19-111111111111') + '\n',
                     self.later(attempt='4') + '\n', self.later(), self.later() + '\n\n',
                     self.later() + '\n' + self.stored + '\n', 'existing row\n', '',
                     '\t'.join(self.later().split('\t')[:6]) + '\n', self.later() + '\textra\n'):
            self.file.write_text(live)
            with self.assertRaisesRegex(writer_admission.Refusal, '^durable request and saved queue row disagree$'):
                restore_request(self.root, self.row, resume=True)
            self.assertEqual(self.file.read_text(), live)

    def test_no_live_file_or_the_identical_row(self):
        restore_request(self.root, self.row)
        self.assertEqual(self.file.read_text(), self.stored + '\n')
        restore_request(self.root, self.row, resume=True)
        restore_request(self.root, self.row)
        self.assertEqual(self.file.read_text(), self.stored + '\n')

    def test_only_fixed_refusals_are_printed(self):
        def cli(*args, env=None):
            return subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), *args],
                                  capture_output=True, text=True, env=env)
        # (restore: a refusal exits 3, which tools/merger_loop.sh never retries; any other error exits 1)
        answer = cli('restore', str(self.root), '--warm')
        self.assertEqual((answer.returncode, answer.stderr),
                         (writer_admission.REFUSED_EXIT, 'writer admission deferred (ValueError): invalid admission command\n'))
        self.assertEqual(cli('snapshot', str(self.root), '--resume').returncode, 1)
        # An error that can carry connection details is still named by its type only.
        # (round 3: a URL that does not parse is a configuration error, final for restore, and still unnamed)
        url = 'postgresql://user:s3cret@db.invalid:notaport/db'
        for action, code in (('restore', writer_admission.REFUSED_EXIT), ('snapshot', 1)):
            answer = cli(action, str(self.root), env=dict(os.environ, OMA_WRITER_PG_URL=url))
            self.assertEqual((answer.returncode, answer.stderr),
                             (code, 'writer admission deferred (ValueError): invalid dedicated writer database URL\n'))


    def test_a_live_return_keeps_the_dispatchers_later_form(self):
        # Round 2: the publisher's return_to_review runs while the merger's dispatcher can rewrite this file at any
        # moment (save_merger_turn), so the same review in another form is kept as it is (the store row stays the
        # authority) and the turn is written; another review is still refused, and nothing is touched.
        from contextlib import redirect_stderr
        from io import StringIO
        # (round 4: only a form the merger would dispatch as this review: a [batch] row stays one, and its conclusion
        # is one the merger dispatches)
        for live in (self.later(), self.later(conclusion='failure'), self.later(conclusion='timed_out')):
            self.file.write_text(live + '\n')
            (self.root / 'writer-turns' / self.file.name).unlink(missing_ok=True)
            with redirect_stderr(StringIO()) as err:
                restore_request(self.root, self.row, live=True)
            self.assertEqual(self.file.read_text(), live + '\n')
            self.assertEqual((self.root / 'writer-turns' / self.file.name).read_text(), '19\tproofs/x.lean\n')
            self.assertEqual(err.getvalue(), f'writer admission: review row {self.file.name} kept: the dispatcher '
                                             'holds a later queue form of it\n')
        for live in (self.later(head=oid(8)) + '\n', self.later(attempt='4') + '\n', 'existing row\n',
                     self.later() + '\n' + self.stored + '\n',
                     # round 4: another lane (a [batch] review as an ordinary check-proof row), or a conclusion the
                     # merger never dispatches
                     self.later(mode='') + '\n', '\t'.join(self.later().split('\t')[:7]) + '\n',
                     self.later(mode='site') + '\n', self.later(conclusion='') + '\n',
                     self.later(conclusion='skipped') + '\n', self.later(conclusion='action_required') + '\n',
                     self.later(conclusion='cancelled') + '\n'):
            self.file.write_text(live)
            (self.root / 'writer-turns' / self.file.name).unlink(missing_ok=True)
            with self.assertRaisesRegex(writer_admission.Refusal, '^durable request and saved queue row disagree$'):
                restore_request(self.root, self.row, live=True)
            self.assertEqual(self.file.read_text(), live)
            self.assertFalse((self.root / 'writer-turns' / self.file.name).exists())

    def test_a_live_return_of_a_check_proof_review_keeps_its_lane_too(self):
        # Round 4 (Codex, Neon): parity the other way. A check-proof review (7 fields, or 8 with an empty mode) is kept
        # in either of those forms, and refused as a [batch] row or with a conclusion the merger never dispatches.
        from contextlib import redirect_stderr
        from io import StringIO
        stored = f'101\t{self.head}\t1\thttps://x/runs/101\t2026-12-18T14:00:00Z\tsuccess\tcheck-proof #19'
        row = dict(self.row, queue_row=stored)
        path = self.root / 'review-rows' / '101.1'
        fields = stored.split('\t')
        later = '\t'.join(fields[:4] + ['2026-12-18T14:40:00Z'] + fields[5:])
        for live, kept in ((later, True), (later + '\t', True), ('\t'.join(fields[:5] + ['failure'] + fields[6:]), True),
                           (later + '\tbatch', False), ('\t'.join(fields[:5] + ['skipped'] + fields[6:]), False),
                           ('\t'.join(fields[:5] + ['action_required'] + fields[6:]), False),
                           ('\t'.join(fields[:5] + [''] + fields[6:]), False)):
            with self.subTest(live=live):
                path.write_text(live + '\n')
                (self.root / 'writer-turns' / path.name).unlink(missing_ok=True)
                with redirect_stderr(StringIO()):
                    if kept:
                        restore_request(self.root, row, live=True)
                    else:
                        with self.assertRaisesRegex(writer_admission.Refusal, 'saved queue row disagree'):
                            restore_request(self.root, row, live=True)
                self.assertEqual(path.read_text(), live + '\n')
                self.assertEqual((self.root / 'writer-turns' / path.name).exists(), kept)
                # a restart in place replaces any same-review form by the stored row, so it does not ask this
                restore_request(self.root, row, resume=True)
                self.assertEqual(path.read_text(), stored + '\n')

    def fake_store(self, row, fails=0):
        """A stand-in psql on PATH: its first `fails` calls fail, then it answers replay() with row (raw UTF-8, as
        row_to_json gives non-ASCII text)."""
        bin_dir = self.root / 'bin'
        bin_dir.mkdir(exist_ok=True)
        (bin_dir / 'psql').write_text(
            f'#!{sys.executable}\nimport os, sys\ncount = {str(bin_dir / "calls")!r}\n'
            'n = int(open(count).read()) if os.path.exists(count) else 0\nopen(count, "w").write(str(n + 1))\n'
            f'if n < {fails}:\n    sys.exit(2)\n'
            f'if "replay()" in sys.stdin.read():\n    sys.stdout.buffer.write({json.dumps(row, ensure_ascii=False).encode() + b"\n"!r})\n')
        (bin_dir / 'psql').chmod(0o755)
        return dict({k: v for k, v in os.environ.items()
                     if k not in ('OMA_WRITER_PG_URL', 'OMA_WRITER_PG_CA_FILE', 'OMA_DEDICATED_WRITER_STORE')},
                    PATH=f'{bin_dir}:{os.environ["PATH"]}')

    def test_restore_exits_3_on_a_configuration_or_usage_error_before_any_store_read(self):
        # Round 3 (Codex): these were retried for the whole window as store failures. Each is final now (exit 3), and
        # the store is never asked. Anything restore cannot tell apart (a store or network failure) stays exit 1.
        row = dict(self.row, id=1, lane='pr', disposition='retry')
        cli = [sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'restore', str(self.root)]
        url = 'postgresql://merger:pw@store.invalid/handoff'
        ca = self.root / 'ca.pem'
        # (round 4: a real certificate, parsed by OpenSSL; the round 3 "good" one, a bare DER SEQUENCE, is refused now)
        good = real_ca(self.root)
        der = ssl.PEM_cert_to_DER_cert(good)
        spaced = ''.join(line if line.startswith('-----') else line.replace('\n', '   \n')
                         for line in good.splitlines(keepends=True))
        cases = [
            ('no dedicated writer database configured', dict(OMA_DEDICATED_WRITER_STORE='1'), cli),
            ('invalid dedicated writer database URL', dict(OMA_WRITER_PG_URL=url.replace('/handoff', ':99999/handoff')), cli),
            ('invalid dedicated writer database URL', dict(OMA_WRITER_PG_URL=url + '?sslmode'), cli),
            ('invalid dedicated writer database URL', dict(OMA_WRITER_PG_URL=url.replace('postgresql', 'mysql')), cli),
            ('invalid dedicated writer CA file', dict(OMA_WRITER_PG_URL=url, OMA_WRITER_PG_CA_FILE='ca.pem'), cli),
            ('invalid dedicated writer CA file', dict(OMA_WRITER_PG_URL=url, OMA_WRITER_PG_CA_FILE=str(ca)), cli),
            ('invalid admission command', {}, cli[:-1]),
        ]
        for text in ('', 'not a certificate\n', good.replace(good.splitlines()[1], good.splitlines()[1][:-1] + '*'),
                     ssl.DER_cert_to_PEM_cert(bytes.fromhex('3003020101')), ssl.DER_cert_to_PEM_cert(der[:-3]),
                     ssl.DER_cert_to_PEM_cert(der[:len(der) // 2]), good + ssl.DER_cert_to_PEM_cert(der[:-3]),
                     '-----BEGIN CERTIFICATE-----\nnot*base64\n-----END CERTIFICATE-----\n'):
            cases.append(('invalid dedicated writer CA file', dict(OMA_WRITER_PG_URL=url, OMA_WRITER_PG_CA_FILE=str(ca)),
                          cli, text))
        for why, extra, command, *text in cases:
            with self.subTest(why=why, extra=extra, text=text):
                if text:
                    ca.write_text(text[0])
                calls = self.root / 'bin' / 'calls'
                env = dict(self.fake_store(row), **extra)
                calls.unlink(missing_ok=True)
                answer = subprocess.run(command, capture_output=True, text=True, env=env)
                self.assertEqual((answer.returncode, answer.stderr),
                                 (writer_admission.REFUSED_EXIT, f'writer admission deferred (ValueError): {why}\n'))
                self.assertFalse(calls.exists())
        # a well-formed CA (one or two blocks, CRLF too), and a store run with its URL: the store is asked, a failure
        # of it stays transient (exit 1) and a later answer restores
        for text in (good, good + good, good.replace('\n', '\r\n'), spaced, EMBEDDED_CA):
            ca.write_text(text, newline='')
            env = dict(self.fake_store(row, fails=1), OMA_WRITER_PG_URL=url, OMA_WRITER_PG_CA_FILE=str(ca),
                       OMA_DEDICATED_WRITER_STORE='1')
            (self.root / 'bin' / 'calls').unlink(missing_ok=True)
            answer = subprocess.run(cli, capture_output=True, text=True, env=env)
            self.assertEqual((answer.returncode, answer.stderr), (1, 'writer admission deferred (RuntimeError)\n'))
            self.assertEqual(subprocess.run(cli, capture_output=True, text=True, env=env).returncode, 0)

    def test_an_unreadable_ca_file_is_transient_and_an_unparsable_one_final(self):
        # Round 4 (Codex): a read error (OSError) is told apart from a parse error (ssl.SSLError, itself an OSError).
        ca = self.root / 'ca.pem'
        ca.write_text(real_ca(self.root))
        env = dict(OMA_WRITER_PG_URL='postgresql://merger:pw@store.invalid/handoff', OMA_WRITER_PG_CA_FILE=str(ca))
        with patch.dict(os.environ, env):
            writer_admission.restore_configuration()
            with patch.object(Path, 'read_bytes', side_effect=PermissionError(13, 'denied')):
                with self.assertRaises(PermissionError) as raised:
                    writer_admission.restore_configuration()
                self.assertNotIsInstance(raised.exception, writer_admission.Refusal)
            with patch.object(ssl.SSLContext, 'load_verify_locations', side_effect=ssl.SSLError(1, 'PEM lib')):
                with self.assertRaisesRegex(writer_admission.Refusal, '^invalid dedicated writer CA file$'):
                    writer_admission.restore_configuration()

    def test_teardown_takes_the_dispatchers_later_form_of_a_stored_review_as_its_claim(self):
        # Round 3 (Neon): the checkpoint's queue.tsv can hold the dispatcher's later form of a stored review (the form
        # restore_request keeps live); verify_teardown required the stored text exactly and blocked the teardown.
        row = dict(self.row, id=1, lane='pr', disposition='retry')
        checkpoint = self.root / 'checkpoint'
        checkpoint.mkdir()
        key = self.file.name
        (checkpoint / 'done.list').write_text('', encoding='utf-8')
        (checkpoint / 'writer-turns.tsv').write_text(f'{key}\t19\tproofs/x.lean\n', encoding='utf-8')
        views = dict(completed=[], replay=[row])
        missing = 'checkpoint is missing the retry or filing-order claim for PR #19'
        with patch.object(writer_admission, 'store', return_value='t'), \
                patch.object(writer_admission, 'saved_requests', side_effect=lambda source: views[source]):
            # (round 4: the later form must be one the merger would dispatch as this review: a [batch] row stays one,
            # and its conclusion is one the merger dispatches)
            for queued, issue in ((self.stored, None), (self.later(), None), (self.later(conclusion='failure'), None),
                                  (self.later(mode=''), missing), ('\t'.join(self.later().split('\t')[:7]), missing),
                                  (self.later(conclusion='skipped'), missing),
                                  (self.later(conclusion='action_required'), missing),
                                  (self.later(conclusion=''), missing),
                                  (self.later(title='Lemme d’Érdős'), None),
                                  (self.later(head=oid(8)), missing), (self.later(attempt='4'), missing),
                                  (self.later(run='b20-' + '0' * 12), missing), ('', missing)):
                with self.subTest(queued=queued):
                    (checkpoint / 'queue.tsv').write_text(f'other\trow\n{queued}\n', encoding='utf-8')
                    self.assertEqual(writer_admission.verify_teardown(checkpoint), issue)
            # the turn must still be there
            (checkpoint / 'queue.tsv').write_text(self.later() + '\n', encoding='utf-8')
            (checkpoint / 'writer-turns.tsv').write_text('', encoding='utf-8')
            self.assertEqual(writer_admission.verify_teardown(checkpoint), missing)

    def test_restore_exits_3_on_a_refusal_and_1_on_a_store_failure(self):
        row = dict(self.row, id=1, lane='pr', disposition='retry')
        cli = [sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'restore', str(self.root)]
        answer = subprocess.run(cli, capture_output=True, text=True, env=self.fake_store(row, fails=1))
        self.assertEqual((answer.returncode, answer.stderr), (1, 'writer admission deferred (RuntimeError)\n'))
        answer = subprocess.run(cli, capture_output=True, text=True, env=self.fake_store(row, fails=1))
        self.assertEqual(answer.returncode, 0, answer.stderr)
        self.assertEqual(self.file.read_text(), self.stored + '\n')
        self.file.write_text(self.later(head=oid(8)) + '\n')
        answer = subprocess.run(cli, capture_output=True, text=True, env=self.fake_store(row))
        self.assertEqual((answer.returncode, answer.stderr),
                         (writer_admission.REFUSED_EXIT,
                          'writer admission deferred (ValueError): durable request and saved queue row disagree\n'))
        # other commands keep exit 1 for a refusal
        self.assertEqual(subprocess.run([*cli[:3], 'snapshot', str(self.root), '--resume'], capture_output=True,
                                        env=self.fake_store(row)).returncode, 1)

    def test_a_non_ascii_row_under_a_c_locale(self):
        # A title can be any text. Under LC_ALL=C, Python's UTF-8 mode (on for a C locale) is forced off here, as on a
        # runner whose locale is not UTF-8: the store's answer and the saved files are still read and written as UTF-8.
        stored = self.stored.replace('batch #19', 'Lemme d’Érdős — ∀ε')
        row = dict(self.row, id=1, lane='pr', disposition='retry', queue_row=stored)
        env = dict(self.fake_store(row), LC_ALL='C', LANG='C')
        env.pop('PYTHONUTF8', None)
        cli = [sys.executable, '-I', '-X', 'utf8=0', str(ROOT / 'tools/writer_admission.py'), 'restore', str(self.root)]
        probe = subprocess.run([*cli[:4], '-c', 'import locale; print(locale.getpreferredencoding(False))'],
                               capture_output=True, text=True, env=env, check=True).stdout.strip()
        self.assertNotIn(probe.lower().replace('-', ''), ('utf8',))
        for resume, live in ((False, None), (False, stored), (True, stored), (True, stored.replace('/101#', '/202#'))):
            if live is None:
                self.file.unlink(missing_ok=True)
            else:
                self.file.write_bytes(live.encode() + b'\n')
            answer = subprocess.run([*cli, *(['--resume'] if resume else [])], capture_output=True, env=env)
            self.assertEqual(answer.returncode, 0, answer.stderr)
            self.assertEqual(self.file.read_bytes(), stored.encode() + b'\n')


class LaneContractTest(unittest.TestCase):
    """035 request validation (no database)."""

    def test_lane_request_validation(self):
        files = [dict(path='proofs/a.lean', blob=oid(1), mode='new'),
                 dict(path='statements/b.lean', blob=oid(2), mode='new')]
        item = lane_request('site', 'claim-7', oid(9), '2026-12-13T10:00:00Z',
                            dict(files=files, receipts=[{'seq': 7}], checked_base=oid(3)))
        # A [site] row is one single-parent commit: no parents of its own (integration: phaseb-integrated).
        self.assertEqual((item['lane'], item['ref_key'], item['parents']), ('site', 'claim-7', []))
        self.assertNotIn('landing', item)
        # The lanes' landing fields (PB4): kept in `landing`, validated per lane.
        tag = f'refs/tags/oma-lane/site/c7/{oid(5)[:12]}'
        site = lane_request('site', 'c7', oid(9), '2026-12-13T10:00:00Z',
                            dict(files=files, receipts=[], parents=[], checked_base=oid(3), commit=oid(5),
                                 message='[site] 2 files (claim c7)\n\nReceipt: 1 proofs/a.lean h', claim='c7',
                                 objects_ref=tag))
        self.assertEqual(site['landing']['objects_ref'], tag)
        batch = lane_request('batch', '5', oid(9), '2026-12-13T10:00:00Z',
                             dict(files=files, parents=[oid(9)], checked_base=oid(3), commit=oid(5), pr=5,
                                  author='someone', message='[batch] 2 files from @someone (#5)',
                                  objects_ref='refs/pull/5/head'))
        self.assertEqual(batch['landing']['pr'], 5)
        # The proof admission rules a [site] row was checked under (landing.rules): every rule file, a blob id or ''.
        rules = {'tools/lint.py': oid(6), 'tools/large_proofs.txt': ''}
        ruled = lane_request('site', 'c7', oid(9), '2026-12-13T10:00:00Z',
                             dict(files=files, receipts=[], parents=[], checked_base=oid(3), commit=oid(5),
                                  message='[site] 2 files (claim c7)\n\nReceipt: 1 proofs/a.lean h', claim='c7',
                                  objects_ref=tag, rules=rules))
        self.assertEqual(ruled['landing']['rules'], rules)
        for wrong in ({'tools/lint.py': oid(6)}, dict(rules, **{'tools/lint.py': 'HEAD'}), [oid(6)],
                      dict(rules, **{'tools/other.py': oid(7)})):
            with self.assertRaises(ValueError, msg=wrong):
                lane_request('site', 'c7', oid(9), '2026-12-13T10:00:00Z',
                             dict(files=files, checked_base=oid(3), message='m', objects_ref=tag, rules=wrong))
        with self.assertRaises(ValueError):  # (a [batch] row carries none)
            lane_request('batch', '5', oid(9), '2026-12-13T10:00:00Z',
                         dict(files=files, parents=[oid(9)], checked_base=oid(3), message='m',
                              objects_ref='refs/pull/5/head', rules=rules))
        for lane, key, extra in (('batch', '5', dict(objects_ref='refs/pull/6/head', message='m')),
                                 ('batch', '5', dict(objects_ref='refs/pull/5/head')),
                                 ('site', 'c7', dict(objects_ref='refs/tags/oma-lane/site/c8/0123456789ab', message='m')),
                                 ('site', 'c7', dict(objects_ref=tag, message='m', pr=5)),
                                 ('pr', '19', dict(objects_ref='refs/pull/19/head', message='m'))):
            with self.assertRaises(ValueError, msg=(lane, extra)):
                lane_request(lane, key, oid(9), '2026-12-13T10:00:00Z',
                             dict(files=files[:1], checked_base=oid(3), policy_tree=oid(4),
                                  queue_row=f'50\t{oid(9)}\t1', **extra) if lane == 'pr' else
                             dict(files=files, checked_base=oid(3), **extra))
        self.assertEqual(item['filing_at'], '2026-12-13T10:00:00+00:00')
        self.assertNotIn('pr', item)
        bad = [
            ('mail', 'claim-7', oid(9), '2026-12-13T10:00:00Z', dict(files=files, checked_base=oid(3))),
            ('site', '-x', oid(9), '2026-12-13T10:00:00Z', dict(files=files, checked_base=oid(3))),
            ('site', 'c', 'HEAD', '2026-12-13T10:00:00Z', dict(files=files, checked_base=oid(3))),
            ('site', 'c', oid(9), '2026-12-13T10:00:00', dict(files=files, checked_base=oid(3))),
            ('site', 'c', oid(9), '2026-12-13T10:00:00Z', dict(files=files)),
            ('site', 'c', oid(9), '2026-12-13T10:00:00Z', dict(files=[], checked_base=oid(3))),
            ('site', 'c', oid(9), '2026-12-13T10:00:00Z', dict(files=files + files[:1], checked_base=oid(3))),
            ('site', 'c', oid(9), '2026-12-13T10:00:00Z',
             dict(files=[dict(files[1], mode='replace')], checked_base=oid(3))),
            ('site', 'c', oid(9), '2026-12-13T10:00:00Z',
             dict(files=[dict(files[0], path='tools/x.lean')], checked_base=oid(3))),
            ('site', 'c', oid(9), '2026-12-13T10:00:00Z', dict(files=files, checked_base=oid(3), extra=1)),
            ('batch', '5', oid(9), '2026-12-13T10:00:00Z', dict(files=files, checked_base=oid(3), queue_row='x')),
            # The PR lane needs its PR number, exactly one file, the policy tree and the original row.
            ('pr', '19', oid(9), '2026-12-13T10:00:00Z', dict(files=files, checked_base=oid(3), policy_tree=oid(4),
                                                             queue_row=f'50\t{oid(9)}\t1')),
            ('pr', '19', oid(9), '2026-12-13T10:00:00Z', dict(files=files[:1], checked_base=oid(3),
                                                             queue_row=f'50\t{oid(9)}\t1')),
            ('pr', 'c7', oid(9), '2026-12-13T10:00:00Z', dict(files=files[:1], checked_base=oid(3),
                                                             policy_tree=oid(4), queue_row=f'50\t{oid(9)}\t1')),
        ]
        for args in bad:
            with self.assertRaises(ValueError, msg=args[:2]):
                lane_request(*args)
        pr = lane_request('pr', '19', oid(9), '2026-12-13T11:00:00+01:00',
                          dict(files=files[:1], checked_base=oid(3), policy_tree=oid(4),
                               queue_row=f'50\t{oid(9)}\t1'))
        self.assertEqual((pr['pr'], pr['path'], pr['blob'], pr['mode']), (19, 'proofs/a.lean', oid(1), 'new'))
        self.assertEqual(pr['filing_at'], '2026-12-13T10:00:00+00:00')
        self.assertRaises(ValueError, filing_time, '13 Dec 2026')

    def test_cli_rejects_malformed_offer_options(self):
        for options in (['--shadow', '--shadow'], ['128', '256'], ['--fast'], ['0'], ['--filing-at=yesterday']):
            result = subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'offer',
                                     'w', 'r', '19', oid(1), 'proofs/a.lean', 'new', 'l', *options],
                                    capture_output=True, text=True, env=dict(os.environ, PATH='/nonexistent'))
            self.assertEqual(result.returncode, 1, options)
            self.assertEqual(result.stdout, '')

    def test_site_offered_answer_ends_with_done(self):
        # Review round 6: the site-offered answer always ends with the line done, also when nothing is pending, so
        # that the site gate can tell "nothing pending" from an answer lost or cut short (the store itself mocked).
        import io
        asked = f'5 statements/x.lean {oid(1)}\n7 proofs/y.lean {oid(2)}\n'
        for answer, lines in (('', ['done']), ('5', ['5', 'done']), ('5 7', ['5', '7', 'done'])):
            out = io.StringIO()
            with patch.object(writer_admission, 'store', return_value=answer), \
                    patch('sys.stdin', io.StringIO(asked)), patch('sys.stdout', out):
                writer_admission.main(['site-offered', 'c2'])
            self.assertEqual(out.getvalue().splitlines(), lines, answer)
        # (an answer the store did not give as it should: no line at all, not even done)
        out = io.StringIO()
        with patch.object(writer_admission, 'store', return_value='5 x'), \
                patch('sys.stdin', io.StringIO(asked)), patch('sys.stdout', out), self.assertRaises(RuntimeError):
            writer_admission.main(['site-offered', 'c2'])
        self.assertEqual(out.getvalue(), '')


@unittest.skipUnless(has_035(), 'requires isolated Postgres fixture with migration 035')
class PublisherStoreTest(Fixture):
    """Migration 035: lanes, filing order across lanes, limits, shadow rows."""

    def setUp(self):
        super().setUp()
        self.reset()
        self.addCleanup(self.reset)

    @staticmethod
    def reset():
        sql("""TRUNCATE merger_handoff.review_file, merger_handoff.credit, merger_handoff.attempt,
                        merger_handoff.review RESTART IDENTITY CASCADE;
               UPDATE merger_handoff.publisher SET attempted_at = NULL, settled_at = NULL, admit_until = NULL;
               DELETE FROM merger_handoff.publisher_limits;
               INSERT INTO merger_handoff.publisher_limits DEFAULT VALUES;""")

    def open_admission(self):
        # The sole publisher's admission (publisher_limits in use).
        self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '10 minutes', true);"), 't')

    def close_admission(self):
        self.assertEqual(sql('SELECT merger_handoff.admission(NULL);'), 't')

    def cli(self, *args):
        return subprocess.check_output([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), *args],
                                       text=True).strip()

    def lane_file(self, name, **request):
        path = self.work / name
        path.write_text(json.dumps(request))
        return str(path)

    def pending_ids(self, width=50):
        return [int(n) for n in sql(f'SELECT id FROM merger_handoff.pending({width});').split()]

    def stage(self, *members, main=None):
        main = main or members[-1][2]
        plan = dict(main_before=oid(0xa), main_after=main, journal_before=None, journal_after=oid(0xb),
                    owner_before=oid(0xc), owner_after=oid(0xd),
                    members=[dict(id=i, head=h, merge=m) for i, h, m in members])
        return sql(f"SELECT merger_handoff.stage('{json.dumps(plan)}'::jsonb);")

    def stored(self, lane, key):
        return json.loads(sql(f"SELECT row_to_json(r) FROM merger_handoff.review r "
                              f"WHERE lane = '{lane}' AND ref_key = '{key}';"))

    def site(self, claim, key, at, files, seqs=None, shadow=False, limit=None):
        """A [site] lane offer (writer_admission.offer: one row per receipt file, round 11)."""
        return offer(lane_request('site', claim, key, at, site_request(claim, files, self.base, seqs)), limit, shadow)

    def site_ids(self, claim):
        """{path: row id} of a claim's [site] rows (the latest row of each path)."""
        return {path: int(item) for path, item in (line.split('|') for line in sql(
            "SELECT f.path, r.id FROM merger_handoff.review r JOIN merger_handoff.review_file f ON f.review_id = r.id "
            f"WHERE r.lane = 'site' AND r.landing->>'claim' = '{claim}' ORDER BY r.id;").splitlines())}

    def test_lane_filing_order_across_lanes(self):
        self.open_admission()
        request = dict(self.request(), filing_at=filing_time('2026-12-13T10:05:00Z'))
        self.assertEqual(offer(request), 'acknowledged')
        pr_row = self.stored('pr', '19')
        self.assertEqual((pr_row['lane'], pr_row['parents'], pr_row['files']),
                         ('pr', [self.head], [dict(path=self.path, blob=request['blob'], mode='new')]))
        # A site claim filed earlier on the same path goes first, whatever lane.
        site = self.lane_file('site.json', **site_request('c7', [(self.path, oid(0x51)),
                                                                ('statements/other.lean', oid(0x52))],
                                                          self.base, seqs=[7, 8]))
        self.assertEqual(self.cli('offer-lane', 'site', 'c7', oid(0x50), '2026-12-13T10:00:00Z', site),
                         'acknowledged')
        self.assertEqual(self.cli('offer-lane', 'site', 'c7', oid(0x50), '2026-12-13T10:00:00Z', site),
                         'acknowledged')
        # Unique key (lane, ref_key, head): the same key in another lane is another row.
        batch = self.lane_file('batch.json', files=[dict(path='proofs/batch.lean', blob=oid(0x61), mode='new')],
                               parents=[oid(0x60)], checked_base=self.base)
        self.assertEqual(self.cli('offer-lane', 'batch', '19', self.head, '2026-12-13T10:10:00Z', batch),
                         'acknowledged')
        # Round 11: one row per receipt file (ref_key <claim>:<seq>, head its blob), the statement first.
        site_row, other_row = self.stored('site', 'c7:7'), self.stored('site', 'c7:8')
        batch_row = self.stored('batch', '19')
        self.assertIsNone(site_row['pr'])
        self.assertEqual((site_row['head'], [r['seq'] for r in site_row['receipts']]), (oid(0x51), [7]))
        self.assertEqual(site_row['landing']['message'], '[site] 1 files (claim c7)\n\nReceipt: 7 proofs/exact.lean h\n'
                         'Submitted-by: h (agent: a; model: m)\n')
        self.assertEqual(site_row['landing']['unit'], {self.path: oid(0x51), 'statements/other.lean': oid(0x52)})
        self.assertEqual(sql(f"SELECT string_agg(path, ',' ORDER BY path) FROM merger_handoff.review_file "
                             f"WHERE review_id = {site_row['id']};"), self.path)
        self.assertLess(other_row['id'], site_row['id'])
        self.assertEqual(self.pending_ids(), [other_row['id'], site_row['id'], batch_row['id']])
        self.assertEqual(review_state(19, self.head, self.path), 'pending')
        self.assertEqual(review_state(30, oid(0x30), self.path), 'blocked')
        five = "SELECT merger_handoff.review_state('pr', '31', '{}', '{}', '{}');"
        self.assertEqual(sql(five.format(oid(0x31), self.path, '2026-12-13T09:00:00Z')), 'ordinary')
        self.assertEqual(sql(five.format(oid(0x31), self.path, '2026-12-13T10:01:00Z')), 'blocked')
        self.assertEqual(sql(five.format(oid(0x31), 'proofs/free.lean', '2026-12-13T10:01:00Z')), 'ordinary')
        # stage() refuses a member with an older undecided same-path row in another lane.
        self.assertEqual(self.stage((pr_row['id'], self.head, oid(0x70))), 'f')
        self.assertEqual(self.cli('wait', 'site', 'c7', oid(0x50), '0'), 'timeout')
        self.assertEqual(self.stage((other_row['id'], oid(0x52), oid(0x71)), (site_row['id'], oid(0x51), oid(0x71)),
                                    (batch_row['id'], self.head, oid(0x72))), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{oid(0x72)}', '{oid(0xb)}');"), 't')
        self.assertEqual(self.cli('wait', 'site', 'c7', oid(0x50), '5'), f'merged 7={oid(0x71)} 8={oid(0x71)}')
        self.assertEqual(self.cli('wait', 'site', 'c8', oid(0x50), '5'), 'returned missing')
        self.assertEqual(self.pending_ids(), [pr_row['id']])
        self.assertEqual(review_state(18, oid(0x18), self.path), 'ordinary')  # the site claim has landed
        self.assertEqual(review_state(30, oid(0x30), self.path), 'blocked')  # PR 19 is still undecided
        # PR-lane credits stay with writer_credit.py; the other lanes claim their own.
        self.assertEqual(sql(f"SELECT count(*) FROM merger_handoff.claim_credit('{uuid4()}', 32);"), '0')
        claimed = sql(f"SELECT lane || ' ' || ref_key FROM merger_handoff.claim_credit_lane('site', '{uuid4()}', 32);")
        self.assertEqual(claimed, 'site c7:8\nsite c7:7')
        self.assertEqual([r['pr'] for r in waiting()], [19])

    def test_each_path_is_ordered_by_its_own_file_filing_time(self):
        self.open_admission()
        other = 'proofs/other.lean'
        # A [site] claim filed at 10:00 (its earliest receipt) whose receipt for `other` was filed at 10:20.
        site = lane_request('site', 'c1', oid(0x41), '2026-12-13T10:00:00Z', site_request('c1', [
            (self.path, oid(0x42), '2026-12-13T10:00:00Z'), (other, oid(0x43), '2026-12-13T10:20:00+00:00')], self.base))
        self.assertEqual(offer(site), 'acknowledged')
        self.assertEqual(offer(site), 'acknowledged')  # the same request again (normalised times) is the same rows
        request = self.request()
        # A PR on `other` filed at 10:10 goes before the receipt filed at 10:20 there (the row's 10:00 does not count) ...
        late = dict(request, pr=20, queue_row=self.queue_row.replace('50\t', '60\t', 1), path=other,
                    filing_at=filing_time('2026-12-13T10:10:00Z'))
        # ... and a PR on the first path filed at 10:05 waits behind that path's receipt (10:00).
        early = dict(request, filing_at=filing_time('2026-12-13T10:05:00Z'))
        self.assertEqual(offer(late), 'acknowledged')
        self.assertEqual(offer(early), 'acknowledged')
        ids = {key: self.stored(*key)['id'] for key in (('site', 'c1:1'), ('site', 'c1:2'), ('pr', '20'), ('pr', '19'))}
        frontier = [int(n) for n in sql('SELECT id FROM merger_handoff.frontier(50);').split()]
        # (round 11: the receipt filed at 10:00 is a row of its own, first on its path; the 10:20 one waits behind PR 20)
        self.assertEqual(frontier, [ids['site', 'c1:1'], ids['pr', '20']])
        self.assertEqual(sql(f"SELECT filing_at = '2026-12-13T10:20:00Z' FROM merger_handoff.review_file "
                             f"WHERE review_id = {ids['site', 'c1:2']} AND path = '{other}';"), 't')
        five = "SELECT merger_handoff.review_state('pr', '31', '{}', '{}', '{}');"
        self.assertEqual(sql(five.format(oid(0x31), other, '2026-12-13T10:15:00Z')), 'blocked')  # PR 20 at 10:10
        self.assertEqual(sql(five.format(oid(0x31), other, '2026-12-13T10:05:00Z')), 'ordinary')  # nothing before
        with self.assertRaises(ValueError):  # the PR lane's one file has the row's own time only
            lane_request('pr', '19', self.head, '2026-12-13T10:00:00Z', dict(
                files=[dict(path=self.path, blob=oid(0x42), mode='new', filing_at='2026-12-13T10:00:00Z')],
                checked_base=self.base, policy_tree=self.base, queue_row=self.queue_row))

    def test_site_members_share_one_aggregated_commit(self):
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        ids = []
        for n in (1, 2):
            self.assertEqual(self.site(f'c{n}', oid(0x90 + n), '2026-12-13T10:00:00Z',
                                       [(f'proofs/s{n}.lean', oid(0x80 + n))]), 'acknowledged')
            ids.append(self.stored('site', f'c{n}:1')['id'])
        self.assertEqual(offer(dict(self.request(), filing_at=filing_time('2026-12-13T10:00:00Z'))), 'acknowledged')
        pr_id = self.stored('pr', '19')['id']
        # A site commit cannot be shared with a PR member, and PR merges stay distinct.
        self.assertEqual(self.stage((ids[0], oid(0x81), oid(0x99)), (pr_id, self.head, oid(0x99))), 'f')
        self.assertEqual(self.stage((ids[0], oid(0x81), oid(0x99)), (ids[1], oid(0x82), oid(0x99))), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{oid(0x99)}', '{oid(0xb)}');"), 't')
        self.assertEqual(sql(f"SELECT count(*) FROM merger_handoff.credit WHERE merge = '{oid(0x99)}';"), '2')

    def test_closed_admission_keeps_a_retry_row_and_decided_rows_pass(self):
        self.close_admission()
        request = self.request()
        self.assertEqual(offer(request, 128), 'closed')
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.review;'), '0')
        # The slot keeps its decision as an ordinary retry row (review-rows plus writer-turns) and exits 75.
        root = self.work / 'state'
        (root / 'review-rows').mkdir(parents=True)
        restore_request(root, request)
        self.assertEqual((root / 'review-rows/50.1').read_text(), self.queue_row + '\n')
        self.assertEqual((root / 'writer-turns/50.1').read_text(), f'19\t{self.path}\n')
        self.open_admission()
        self.assertEqual(offer(request, 128), 'acknowledged')
        # Already decided: answered while admission is closed.
        self.close_admission()
        self.assertEqual(offer(request), 'acknowledged')
        self.assertEqual(offer(dict(request, checked_base=oid(5))), 'conflict')
        self.assertEqual(offer(dict(request, pr=20, queue_row=self.queue_row.replace('50\t', '51\t', 1))), 'closed')
        row_id = self.stored('pr', '19')['id']
        self.assertEqual(sql(f'SELECT merger_handoff.return_to_review(ARRAY[{row_id}]::bigint[]);'), 't')
        self.assertEqual(offer(request), 'retry')
        self.assertEqual(self.cli('wait', 'pr', '19', self.head, '0'), 'returned retry')
        # The sole publisher: one admission call lasts until its own end (at most admit_window_seconds).
        self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '10 minutes', true);"), 't')
        self.assertEqual(sql("SELECT admit_until > now() + interval '9 minutes' FROM merger_handoff.publisher;"), 't')
        self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '2 hours', true);"), 't')
        self.assertEqual(sql("SELECT admit_until <= now() + interval '15 minutes' FROM merger_handoff.publisher;"),
                         't')
        # The dedicated writer's 028 call keeps 028's 75 s window.
        self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '2 hours');"), 't')
        self.assertEqual(sql("SELECT admit_until <= now() + interval '75 seconds' FROM merger_handoff.publisher;"),
                         't')

    def test_switch_off_keeps_028_limits(self):
        # Applied with the switch off (no sole publisher admission yet), or switched off again (admission(NULL), the
        # dedicated writer's admission): 028's limits whatever publisher_limits holds.
        sql('UPDATE merger_handoff.publisher_limits SET pending = 1, credit_stop = 1;')
        self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '10 minutes');"), 't')
        request = self.request()
        sibling = lambda n: dict(request, pr=n, queue_row=self.queue_row.replace('50\t', f'{n + 40}\t', 1),
                                 path=f'proofs/p{n}.lean')
        self.assertEqual(offer(request, 128), 'acknowledged')
        self.assertEqual(offer(sibling(20), 128), 'acknowledged')  # pending 1 does not apply
        with self.assertRaisesRegex(RuntimeError, 'could not be confirmed'):
            offer(sibling(21), 513)  # 028's 512 cap
        self.open_admission()
        self.assertEqual(offer(sibling(21)), 'full')  # in use: pending 1
        self.close_admission()
        self.open_admission()
        sql("SELECT merger_handoff.admission(now() + interval '10 minutes');")
        self.assertEqual(offer(sibling(21), 128), 'acknowledged')
        # A 028-era row (no createdAt) and a lane row never share a path while undecided.
        sql('UPDATE merger_handoff.publisher_limits SET pending = 20000, credit_stop = 5000;')
        sql('UPDATE merger_handoff.review SET filing_known = false WHERE pr = 19;')
        self.open_admission()
        self.assertEqual(self.site('c1', oid(0x41), '2026-12-13T10:00:00Z', [(self.path, oid(0x42))]), 'closed')
        self.assertEqual(self.site('c1', oid(0x41), '2026-12-13T10:00:00Z', [('proofs/elsewhere.lean', oid(0x42))]),
                         'acknowledged')
        # ... nor does a PR offer without a filing time join a path with a known one.
        late = dict(sibling(22), path='proofs/elsewhere.lean')
        self.assertEqual(offer(late), 'closed')
        self.assertEqual(offer(dict(late, filing_at=filing_time('2026-12-13T11:00:00Z'))), 'acknowledged')

    def test_a_pr_row_of_unknown_filing_time_is_never_ordered_by_time(self):
        # Round 3: review_state(pr, head, path) compared a lane row's real filing time with the PR row's own, which for a
        # 028-era row (filing_known false) is to_timestamp(pr), 1970: every lane row looked younger, so the PR passed it.
        self.open_admission()
        self.assertEqual(offer(self.request()), 'acknowledged')  # no filing time: filing_known false
        self.assertEqual(sql("SELECT filing_known FROM merger_handoff.review WHERE pr = 19;"), 'f')
        row = self.stored('pr', '19')
        self.assertEqual(sql(f"SELECT merger_handoff.return_to_review(ARRAY[{row['id']}]::bigint[]);"), 't')
        self.assertEqual(self.site('c1', oid(0x41), '2026-12-13T10:00:00Z', [(self.path, oid(0x42))]),
                         'acknowledged')  # The PR row is decided (retry): the path is free to offer on.
        self.assertEqual(review_state(19, self.head, self.path), 'blocked')
        # A row with a known filing time is still compared by time.
        sql("UPDATE merger_handoff.review SET filing_known = true, filing_at = '2026-12-13T09:00:00Z' WHERE pr = 19;")
        self.assertEqual(review_state(19, self.head, self.path), 'ordinary')

    def test_shadow_rows_are_never_staged(self):
        self.close_admission()
        request = self.request()
        self.assertEqual(offer(request, shadow=True), 'shadow')
        self.assertEqual(offer(dict(request, checked_base=oid(6)), shadow=True), 'shadow')
        row = self.stored('pr', '19')
        self.assertEqual((row['disposition'], row['checked_base']), ('shadow', oid(6)))
        self.assertEqual(waiting(), [])
        self.assertEqual(self.pending_ids(), [])
        self.assertEqual(review_state(19, self.head, self.path), 'ordinary')
        self.assertEqual(review_state(20, oid(0x20), self.path), 'ordinary')
        self.assertEqual(self.stage((row['id'], self.head, oid(0x70))), 'f')
        self.assertEqual(sql('SELECT merger_handoff.cooled_down() AND NOT EXISTS (SELECT FROM merger_handoff.waiting());'),
                         't')
        self.assertEqual(self.cli('wait', 'pr', '19', self.head, '0'), 'returned shadow')
        # The CLI form a slot runs.
        args = [str(self.work), str(self.row_path), '19', self.head, self.path, 'new', str(self.lint)]
        self.assertEqual(self.cli('offer', *args, '--shadow', '--filing-at=2026-12-13T10:00:00Z'), 'shadow')
        self.assertEqual(self.stored('pr', '19')['filing_at'][:19], '2026-12-13T10:00:00')
        # A real offer of the same head turns the shadow row into a pending one, under admission.
        self.assertEqual(offer(request, 128), 'closed')
        self.open_admission()
        self.assertEqual(offer(request, 128), 'acknowledged')
        self.assertEqual(self.stored('pr', '19')['id'], row['id'])
        self.assertIsNone(self.stored('pr', '19')['disposition'])
        # A shadow offer never changes a real row.
        self.assertEqual(offer(request, shadow=True), 'acknowledged')
        self.assertIsNone(self.stored('pr', '19')['disposition'])
        self.assertEqual(self.cli('offer', *args, '--shadow', '--filing-at=2026-12-13T10:00:00Z'), 'conflict')
        # Shadow rows do not count against the pending limit; prune removes old ones.
        sql('UPDATE merger_handoff.publisher_limits SET pending = 1;')
        self.assertEqual(self.site('c1', oid(0x41), '2026-12-13T10:00:00Z', [('proofs/s.lean', oid(0x42))],
                                   shadow=True), 'shadow')
        self.assertEqual(self.site('c1', oid(0x41), '2026-12-13T10:00:00Z', [('proofs/s.lean', oid(0x42))]), 'full')
        self.assertEqual(sql("SELECT merger_handoff.prune_shadow(interval '0 seconds');"), '1')

    def test_036_raises_only_the_sole_publishers_limits(self):
        # C1e: 036 (data only) raises stage_members 500 -> 1500 and credit_stop 5000 -> 25000 in the limits row; with the
        # switch off the limits in force are still 028's, in use they are 036's; its rollback puts 035's back.
        def run(name):
            subprocess.run(['psql', '-XAtq', '-1', '-v', 'ON_ERROR_STOP=1', '-f',
                            str(ROOT / 'supabase/pending-review' / name)], check=True, capture_output=True, timeout=60)

        def limits():
            return sql("SELECT (l).stage_members || ' ' || (l).credit_stop || ' ' || (l).in_use "
                       "FROM (SELECT merger_handoff.effective_limits() l) s;")

        self.assertEqual(sql('SELECT stage_members || \' \' || credit_stop FROM merger_handoff.publisher_limits;'),
                         '500 5000')
        run('036_publisher_widen.sql')
        self.assertEqual(limits(), '64 256 false')
        self.open_admission()
        self.assertEqual(limits(), '1500 25000 true')
        self.close_admission()
        self.assertEqual(limits(), '64 256 false')
        run('036_publisher_widen_rollback.sql')
        self.open_admission()
        self.assertEqual(limits(), '500 5000 true')
        self.assertEqual(sql("SELECT revision FROM merger_handoff.schema_version WHERE migration = '035';"), '12')

    def test_limits_come_from_publisher_limits(self):
        self.open_admission()
        sql('UPDATE merger_handoff.publisher_limits SET pending = 2, stage_members = 1, credit_stop = 1, '
            'credit_claim_batch = 1, cooldown_seconds = 0;')
        request = self.request()
        sibling = lambda n: dict(request, pr=n, queue_row=self.queue_row.replace('50\t', f'{n + 40}\t', 1),
                                 path=f'proofs/p{n}.lean')
        self.assertEqual(offer(request), 'acknowledged')
        self.assertEqual(offer(sibling(20)), 'acknowledged')
        self.assertEqual(offer(sibling(21)), 'full')
        with self.assertRaisesRegex(RuntimeError, 'could not be confirmed'):
            offer(sibling(21), 3)  # A caller's limit can only tighten the table's.
        first, second = map(int, sql('SELECT id FROM merger_handoff.review ORDER BY id;').split())
        self.assertEqual(self.pending_ids(50), [first])  # stage_members caps the selection
        self.assertEqual(self.stage((first, self.head, oid(0x71)), (second, self.head, oid(0x72))), 'f')
        self.assertEqual(self.stage((first, self.head, oid(0x71))), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{oid(0x71)}', '{oid(0xb)}');"), 't')
        sql('UPDATE merger_handoff.publisher_limits SET pending = 20000;')
        self.assertEqual(offer(sibling(21)), 'full')  # one unacknowledged credit reaches credit_stop
        sql('UPDATE merger_handoff.publisher_limits SET credit_stop = 5000;')
        self.assertEqual(offer(sibling(21)), 'acknowledged')
        self.assertEqual(self.stage((second, self.head, oid(0x73))), 't')  # no cool-down when it is 0
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{oid(0x73)}', '{oid(0xb)}');"), 't')
        self.assertEqual(sql(f"SELECT count(*) FROM merger_handoff.claim_credit('{uuid4()}', 32);"), '1')

    def stage_gap(self, *members, gap=0):
        plan = dict(main_before=oid(0xa), main_after=members[-1][2], journal_before=None, journal_after=oid(0xb),
                    owner_before=oid(0xc), owner_after=oid(0xd),
                    members=[dict(id=i, head=h, merge=m) for i, h, m in members])
        return sql(f"SELECT merger_handoff.stage('{json.dumps(plan)}'::jsonb, {gap});")

    def test_pr_row_given_back_is_offered_again_under_the_sole_publisher(self):
        # Round 2: under use a PR row the publisher gave back to review (return_to_review) is re-offered by the
        # re-review; the offer replaces it (pending again), or the slot would exit 75 on 'retry' for ever.
        self.open_admission()
        request = dict(self.request(), filing_at=filing_time('2026-12-13T10:00:00Z'))
        self.assertEqual(offer(request), 'acknowledged')
        row_id = self.stored('pr', '19')['id']
        self.assertEqual(sql(f'SELECT merger_handoff.return_to_review(ARRAY[{row_id}]::bigint[]);'), 't')
        self.assertIsNotNone(self.stored('pr', '19')['decided_at'])
        self.assertEqual(offer(request), 'acknowledged')
        row = self.stored('pr', '19')
        self.assertEqual((row['id'], row['disposition'], row['decided_at']), (row_id, None, None))
        self.assertEqual(self.pending_ids(), [row_id])
        # With the switch off (028's semantics) a retry row stays retry.
        self.assertEqual(sql(f'SELECT merger_handoff.return_to_review(ARRAY[{row_id}]::bigint[]);'), 't')
        sql("SELECT merger_handoff.admission(now() + interval '10 minutes');")
        self.assertEqual(offer(request, 128), 'retry')

    def test_a_sole_publisher_attempt_keeps_its_310_s_fence_after_the_switch_goes_off(self):
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        self.assertEqual(offer(dict(self.request(), filing_at=filing_time('2026-12-13T10:00:00Z'))), 'acknowledged')
        row_id = self.stored('pr', '19')['id']
        self.assertEqual(self.stage_gap((row_id, self.head, oid(0x70))), 't')
        self.close_admission()  # the switch goes off: in_use is cleared, the staged push may still land
        release = f"SELECT merger_handoff.release_fenced('{oid(0xe)}', NULL);"
        sql("UPDATE merger_handoff.publisher SET attempted_at = now() - interval '100 seconds';")
        self.assertEqual(sql(release), 'f')
        sql("UPDATE merger_handoff.publisher SET attempted_at = now() - interval '311 seconds';")
        self.assertEqual(sql(release), 't')
        # The dedicated writer's attempt (028's stage) keeps 028's 90 s.
        sql("UPDATE merger_handoff.publisher SET attempted_at = NULL, settled_at = NULL;")
        self.assertEqual(self.stage((row_id, self.head, oid(0x71))), 't')
        sql("UPDATE merger_handoff.publisher SET attempted_at = now() - interval '100 seconds';")
        self.assertEqual(sql(release), 't')

    def test_stage_refuses_a_member_without_its_merge(self):
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        ids = []
        for n in (1, 2):
            self.assertEqual(self.site(f'c{n}', oid(0x90 + n), '2026-12-13T10:00:00Z',
                                       [(f'proofs/s{n}.lean', oid(0x80 + n))]), 'acknowledged')
            ids.append(self.stored('site', f'c{n}:1')['id'])
        plan = dict(main_before=oid(0xa), main_after=oid(0x99), journal_before=None, journal_after=oid(0xb),
                    owner_before=oid(0xc), owner_after=oid(0xd),
                    members=[dict(id=ids[0], head=oid(0x81)), dict(id=ids[1], head=oid(0x82), merge=oid(0x99))])
        for call in ('stage(%s::jsonb)', 'stage(%s::jsonb, 0)'):
            self.assertEqual(sql(f"SELECT merger_handoff.{call % repr(json.dumps(plan))};"), 'f')
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.attempt;'), '0')

    def test_lane_credit_is_settled_per_landed_file(self):
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        files = {'c1': ['proofs/a.lean', 'proofs/b.lean'], 'c2': ['proofs/c.lean']}
        members = []
        for n, (claim, paths) in enumerate(files.items()):
            self.assertEqual(self.site(claim, oid(0x90 + n), '2026-12-13T10:00:00Z',
                                       [(p, oid(0x80 + 2 * n + k)) for k, p in enumerate(paths)]), 'acknowledged')
            members += [(self.stored('site', f'{claim}:{k + 1}')['id'], oid(0x80 + 2 * n + k)) for k in range(len(paths))]
        merge = oid(0x99)
        self.assertEqual(self.stage_gap(*[(i, h, merge) for i, h in members]), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{merge}', '{oid(0xb)}');"), 't')
        self.assertIsNotNone(self.stored('site', 'c1:1')['decided_at'])
        unsettled = 'SELECT count(*) FROM merger_handoff.credit WHERE acknowledged_at IS NULL;'
        # Round 11: each receipt file is a row with its own credit: one file credited, that row is settled. Round 12: by
        # the row's key (the receipt number) too: c1's receipts are 1 and 2, c2's 1 (ref_key <claim>:<seq>; the
        # fixture numbers each claim's receipts from 1), all-or-nothing.
        self.assertEqual(self.cli('settle-items', 'site', merge, '2', 'proofs/a.lean'), 'none')  # another row's file
        self.assertEqual(sql(unsettled), '3')
        self.assertEqual(self.cli('settle-items', 'site', merge, '1', 'proofs/a.lean'), 'settled')
        self.assertEqual(sql(unsettled), '2')
        # (not every named file is that row's: nothing settled, not even the one that is)
        self.assertEqual(self.cli('settle-items', 'site', merge, '2', 'proofs/b.lean', 'proofs/z.lean'), 'none')
        self.assertEqual(sql(unsettled), '2')
        self.assertEqual(self.cli('settle-items', 'site', merge, '2', 'proofs/b.lean'), 'settled')
        self.assertEqual(sql(unsettled), '1')
        self.assertEqual(self.cli('settle-items', 'batch', merge, '1', 'proofs/c.lean'), 'none')  # another lane's
        self.assertEqual(self.cli('settle-items', 'site', oid(0x98), '1', 'proofs/c.lean'), 'none')  # another commit
        out = subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'settle-items', 'site',
                              '-'], input=f'{merge} 1 proofs/c.lean\n{merge} 7 proofs/c.lean\n', capture_output=True,
                             text=True, check=True)
        self.assertEqual(out.stdout.strip().splitlines(), [f'{merge} 1 settled', f'{merge} 7 none'])
        self.assertEqual(sql(unsettled), '0')
        self.assertEqual(self.cli('settle-items', 'site', merge, '1', 'proofs/a.lean'), 'settled')  # again: no change
        # Round 8: a [site] settle is not final at the site (D1) until the lane says so (finalize-items, after the site
        # took the receipts' credit states); the rollback requires both.
        final = "SELECT count(*) FROM merger_handoff.credit WHERE cardinality(final_paths) > 0;"
        self.assertEqual(sql(final), '0')
        self.assertEqual(self.cli('finalize-items', 'site', merge, '2', 'proofs/a.lean'), 'none')  # another row's file
        self.assertEqual(sql(final), '0')
        self.assertEqual(self.cli('finalize-items', 'site', merge, '1', 'proofs/a.lean'), 'final')
        out = subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'finalize-items', 'site',
                              '-'], input=f'{merge} 2 proofs/b.lean\n{merge} 1 proofs/c.lean\n', capture_output=True,
                             text=True, check=True)
        self.assertEqual(out.stdout.strip().splitlines(), [f'{merge} 2 final', f'{merge} 1 final'])
        self.assertEqual(self.cli('finalize-items', 'batch', merge, '1', 'proofs/c.lean'), 'none')  # another lane's
        # An unsettled lane credit older than 72 h (its runner lost with its outbox) no longer stops admission.
        sql("UPDATE merger_handoff.credit SET acknowledged_at = NULL, created_at = now() - interval '73 hours';")
        sql('UPDATE merger_handoff.publisher_limits SET credit_stop = 1;')
        self.assertEqual(offer(dict(self.request(), filing_at=filing_time('2026-12-13T10:00:00Z'))), 'acknowledged')

    def test_the_store_names_the_publishers_landings_staged_and_confirmed(self):
        # Round 6: the durable record that a commit on main is the sole publisher's [batch]/[site] landing is the store
        # (publisher_landings), not a GitHub read. A landing pushed while its confirm() was lost (the attempt still
        # staged) is the publisher's too, and its settle answers none (no credit yet: the lane keeps it owed), until
        # confirm() runs; then settled. A lane's own commit, a PR-lane merge, any other commit: not named.
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        ids = []
        request = dict(files=[dict(path='proofs/l0.lean', blob=oid(0x80), mode='new')],
                       checked_base=self.base, parents=[oid(0x90)])
        self.assertEqual(offer(lane_request('batch', '61', oid(0x90), '2026-12-13T10:00:00Z', request)), 'acknowledged')
        ids.append(self.stored('batch', '61')['id'])
        self.assertEqual(self.site('c61', oid(0x91), '2026-12-13T10:00:00Z', [('proofs/l1.lean', oid(0x91))]),
                         'acknowledged')
        ids.append(self.stored('site', 'c61:1')['id'])
        self.assertEqual(offer(dict(self.request(), filing_at=filing_time('2026-12-13T10:00:00Z'))), 'acknowledged')
        pr_id = self.stored('pr', '19')['id']
        batch_merge, site_merge, pr_merge, other = oid(0x97), oid(0x98), oid(0x96), oid(0x95)

        def landings(*commits):
            out = subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'publisher-landings'],
                                 input=''.join(c + '\n' for c in commits), capture_output=True, text=True, check=True)
            return out.stdout.strip().splitlines()

        self.assertEqual(landings(batch_merge, site_merge, other), ['store 035'])
        self.assertEqual(self.stage_gap((pr_id, self.head, pr_merge), (ids[0], oid(0x90), batch_merge),
                                        (ids[1], oid(0x91), site_merge)), 't')
        # (pushed, confirm() lost: staged)
        self.assertEqual(landings(batch_merge, site_merge, pr_merge, other),
                         ['store 035', f'{batch_merge} staged', f'{site_merge} staged'])
        self.assertEqual(self.cli('settle-items', 'site', site_merge, '1', 'proofs/l1.lean'), 'none')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{site_merge}', '{oid(0xb)}');"), 't')
        self.assertEqual(landings(other, site_merge, batch_merge, pr_merge),
                         ['store 035', f'{batch_merge} confirmed', f'{site_merge} confirmed'])
        self.assertEqual(self.cli('settle-items', 'site', site_merge, '1', 'proofs/l1.lean'), 'settled')
        self.assertEqual(self.cli('settle-items', 'batch', batch_merge, '61', 'proofs/l0.lean'), 'settled')
        self.assertEqual(landings(), ['store 035'])
        # (the CLI refuses anything but commit ids, before asking the store)
        bad = subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'publisher-landings'],
                             input="x'; drop table merger_handoff.review; --\n", capture_output=True, text=True)
        self.assertNotEqual(bad.returncode, 0)

    def test_publisher_landings_names_the_schema_explicitly(self):
        # Round 7: which schema answers is read explicitly (035's schema_version row, revision >= 7, and
        # publisher_landings()), never inferred from the function alone: a store with 035's tables but without the
        # function, the row or that revision is an earlier 035 ("store unknown"; the lanes keep such a landing's credit
        # owed), never "store 028" (a9a927c answered 028 for an earlier 035 that lacked the function).
        def first():
            out = subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'publisher-landings'],
                                 input=oid(0x97) + '\n', capture_output=True, text=True, check=True)
            return out.stdout.split('\n')[0]

        self.assertEqual(first(), 'store 035')
        sql('ALTER FUNCTION merger_handoff.publisher_landings(text[]) RENAME TO publisher_landings_hidden;')
        try:
            self.assertEqual(first(), 'store unknown')
        finally:
            sql('ALTER FUNCTION merger_handoff.publisher_landings_hidden(text[]) RENAME TO publisher_landings;')
        try:
            sql("UPDATE merger_handoff.schema_version SET revision = 6 WHERE migration = '035';")
            self.assertEqual(first(), 'store unknown')
            sql("DELETE FROM merger_handoff.schema_version;")
            self.assertEqual(first(), 'store unknown')
            sql('ALTER TABLE merger_handoff.schema_version RENAME TO schema_version_hidden;')
            try:
                self.assertEqual(first(), 'store unknown')
            finally:
                sql('ALTER TABLE merger_handoff.schema_version_hidden RENAME TO schema_version;')
        finally:
            sql("INSERT INTO merger_handoff.schema_version VALUES ('035', 12) "
                "ON CONFLICT (migration) DO UPDATE SET revision = 12;")
        self.assertEqual(first(), 'store 035')

    def frontier_ids(self, function='frontier'):
        return [int(n) for n in sql(f'SELECT id FROM merger_handoff.{function}(50);').split()]

    def site_row(self, claim, path, at, blob, seq=1, key=None):
        # One receipt of a [site] claim (one row, round 11): its id.
        self.assertEqual(self.site(claim, key or oid(0x9000 + seq), at, [(path, blob, at)], seqs=[seq]), 'acknowledged')
        return self.stored('site', f'{claim}:{seq}')['id']

    def batch_row(self, key, paths, at, head, blobs=None):
        # One [batch] row: every file filed when the pull request was opened.
        request = dict(files=[dict(path=p, blob=(blobs or {}).get(p, oid(0x500 + n)), mode='new')
                              for n, p in enumerate(paths)], checked_base=self.base)
        self.assertEqual(offer(lane_request('batch', key, head, at, request)), 'acknowledged')
        return int(sql(f"SELECT id FROM merger_handoff.review WHERE lane = 'batch' AND ref_key = '{key}' "
                       f"AND head = '{head}';"))

    def land(self, *items, merge=None):
        # The publisher's push of these rows, confirmed: [site] rows share one commit, every other row its own.
        rows = [json.loads(sql(f'SELECT row_to_json(r) FROM merger_handoff.review r WHERE id = {i};')) for i in items]
        self.merges = getattr(self, 'merges', 0)
        members, site_merge = [], None
        for row in rows:
            self.merges += 1
            if row['lane'] == 'site':
                site_merge = site_merge or merge or oid(0x600000 + self.merges)
                members.append((row['id'], row['head'], site_merge))
            else:
                members.append((row['id'], row['head'], oid(0x600000 + self.merges)))
        members.sort(key=lambda m: m[2] == site_merge)   # (the [site] commit last, as the publisher builds it)
        self.assertEqual(self.stage_gap(*members), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{members[-1][2]}', '{oid(0xb)}');"), 't')
        return members[-1][2]

    def test_every_row_has_one_rank_so_rows_never_wait_for_each_other(self):
        # Round 11: rounds 8-10 split [site] rows whose receipts were filed at different times (S {x 10:00, y 10:30}
        # and B {x, y 10:10} waited for each other) and held the split row's places until its lane offered again; a
        # hold its lane never took over stayed for ever. Now each receipt file is a row of its own: S.x lands, then B,
        # then S.y, each path in its own filing order, and nothing is ever split or held.
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        x, y, z = 'proofs/x.lean', 'proofs/y.lean', 'proofs/z.lean'
        self.assertEqual(self.site('c1', oid(0x501), '2026-12-13T10:00:00Z',
                                   [(x, oid(0x511), '2026-12-13T10:00:00Z'), (y, oid(0x512), '2026-12-13T10:30:00Z')]),
                         'acknowledged')
        sx, sy = self.stored('site', 'c1:1')['id'], self.stored('site', 'c1:2')['id']
        b = self.batch_row('5', [x, y], '2026-12-13T10:10:00Z', oid(0x502))
        # (a third row on a longer chain of crossings: A {y 10:05, z 10:40} and C {z 10:20})
        self.assertEqual(self.site('c2', oid(0x503), '2026-12-13T10:05:00Z',
                                   [(y, oid(0x513), '2026-12-13T10:05:00Z'), (z, oid(0x514), '2026-12-13T10:40:00Z')]),
                         'acknowledged')
        ay, az = self.stored('site', 'c2:1')['id'], self.stored('site', 'c2:2')['id']
        c = self.site_row('c3', z, '2026-12-13T10:20:00Z', oid(0x515))
        for crossed in ('crossed', 'split_crossed', 'release_held', 'reserves'):
            self.assertEqual(sql(f"SELECT count(*) FROM pg_proc WHERE proname = '{crossed}' "
                                 "AND pronamespace = 'merger_handoff'::regnamespace;"), '0')
        order = []
        for _ in range(10):
            frontier = self.frontier_ids()
            if not frontier:
                break
            order.append(sorted(frontier))
            self.land(*frontier)
        self.assertEqual(order, [sorted([sx, ay, c]), sorted([b, az]), [sy]])
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.review WHERE disposition IS NULL;'), '0')
        # The store keeps it so: a [site] row is one file, and no file of any row has a filing time of its own.
        one = dict(lane='site', ref_key='c9:1', head=oid(0x520), filing_at='2026-12-13T10:00:00Z', checked_base=self.base,
                   files=[dict(path=x, blob=oid(0x520), mode='new'), dict(path=y, blob=oid(0x521), mode='new')],
                   parents=[])
        with self.assertRaisesRegex(subprocess.CalledProcessError, ''):
            sql(f"SELECT merger_handoff.offer('{json.dumps(one)}'::jsonb);")
        two = dict(one, lane='batch', ref_key='9', parents=[oid(0x520)],
                   files=[dict(path=x, blob=oid(0x520), mode='new', filing_at='2026-12-13T10:05:00Z')])
        with self.assertRaisesRegex(subprocess.CalledProcessError, ''):
            sql(f"SELECT merger_handoff.offer('{json.dumps(two)}'::jsonb);")
        with self.assertRaises(ValueError):
            lane_request('batch', '9', oid(0x520), '2026-12-13T10:00:00Z', dict(
                files=[dict(path=x, blob=oid(0x520), mode='new', filing_at='2026-12-13T10:05:00Z')],
                checked_base=self.base))
        self.assertEqual(sql("SELECT revision FROM merger_handoff.schema_version WHERE migration = '035';"), '12')

    def test_a_returned_receipt_never_keeps_its_path(self):
        # Round 11 (both reviewers, blocker 1): a split hold never ended when the site later rejected or dropped the
        # given-back file (already on main, not shorter, a week waited, filed early, an unmerged prerequisite, a purge, a
        # batch PR closed while split): every later filing of its path, and every multi-file row on it, waited for ever.
        # Now a row that goes back is decided: the next filing of its path is first there at once, whether its lane
        # offers it again or never does.
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        x, y, w = 'proofs/x.lean', 'proofs/y.lean', 'proofs/w.lean'
        self.assertEqual(self.site('c1', oid(0x531), '2026-12-13T10:00:00Z',
                                   [(x, oid(0x541), '2026-12-13T10:00:00Z'), (y, oid(0x542), '2026-12-13T10:30:00Z')]),
                         'acknowledged')
        sx, sy = self.stored('site', 'c1:1')['id'], self.stored('site', 'c1:2')['id']
        b = self.batch_row('7', [x, y], '2026-12-13T10:10:00Z', oid(0x532))
        d = self.batch_row('8', [y, w], '2026-12-13T11:00:00Z', oid(0x533))
        self.assertEqual(self.frontier_ids(), [sx])
        first = self.land(sx)
        self.assertEqual(self.frontier_ids(), [b])
        self.land(b)
        self.assertEqual(self.frontier_ids(), [sy])
        # The publisher returns S's y (its path landed meanwhile); the site then drops the receipt: never offered again.
        self.assertEqual(sql(f"SELECT merger_handoff.return_lane(ARRAY[{sy}]::bigint[], 'path-on-main {y}');"), 't')
        # (the set's answer, round 12: per receipt, x landed in its commit, y returned; a19d591 answered "merged
        # <first>" for the whole set, and the lane took y as landed wherever a commit held its bytes)
        self.assertEqual(self.cli('wait', 'site', 'c1', oid(0x531), '1'), f'merged 1={first} 2=returned:path-on-main')
        self.assertEqual(self.frontier_ids(), [d])   # (D, on y and an unrelated w, is not held up)
        self.land(d)
        self.assertEqual(self.frontier_ids(), [])
        five = "SELECT merger_handoff.review_state('pr', '31', '{}', '{}', '2026-12-13T12:00:00Z');"
        self.assertEqual(sql(five.format(oid(0x31), y)), 'ordinary')

    def test_a_re_offer_keeps_its_same_second_tie_break(self):
        # Round 10 (Codex P2): equal filing times were ordered by review id and a re-offer gets a new id. Each file keeps
        # the seq of its first offer: the same receipt row, or the same receipt under a later claim (round 11: the
        # receipt is a row of its own, ref_key <claim>:<seq>).
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        x, y = 'proofs/x.lean', 'proofs/y.lean'
        s = self.site_row('c1', x, '2026-12-13T10:00:00Z', oid(0x7c1))
        c = self.site_row('c3', x, '2026-12-13T10:00:00Z', oid(0x7c3))   # (the same second as S's x)
        self.assertEqual(self.frontier_ids(), [s])
        self.assertEqual(sql(f"SELECT merger_handoff.return_lane(ARRAY[{s}]::bigint[], 'check-error');"), 't')
        self.assertEqual(self.frontier_ids(), [c])
        # S's receipt comes back under a later claim: it keeps its tie against C.
        s2 = self.site_row('c4', x, '2026-12-13T10:00:00Z', oid(0x7c1))
        self.assertGreater(s2, c)
        self.assertEqual(sql(f"SELECT seq FROM merger_handoff.review_file WHERE review_id = {s2};"), str(s))
        self.assertEqual(self.frontier_ids(), [s2])
        # A [batch] pull request offered again under a new head keeps its place on every path too.
        self.reset()
        self.open_admission()
        early = self.batch_row('5', [x], '2026-12-13T10:00:00Z', oid(0x721))
        late = self.batch_row('6', [x], '2026-12-13T10:00:00Z', oid(0x722))
        self.assertEqual(self.frontier_ids(), [early])
        sql(f"SELECT merger_handoff.return_lane(ARRAY[{early}]::bigint[], 'lint');")
        again = self.batch_row('5', [x, y], '2026-12-13T10:00:00Z', oid(0x723))
        self.assertGreater(again, late)
        self.assertEqual(self.frontier_ids(), [again])

    def test_a_same_second_re_offer_never_overtakes_a_staged_row(self):
        # Round 11 (Codex P2, blocker 2): the staged-admission guard compared filing_at alone while a re-offer kept its
        # first seq, so a same-second re-offer ranked before a staged member of its path and was admitted; the push then
        # landed the staged one after it. Codex's repro: B (#5, x 10:00) returned, #6 (x 10:00, later id) staged, #5
        # offered again under a new head.
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        x = 'proofs/x.lean'
        early = self.batch_row('5', [x], '2026-12-13T10:00:00Z', oid(0x731))
        late = self.batch_row('6', [x], '2026-12-13T10:00:00Z', oid(0x732))
        sql(f"SELECT merger_handoff.return_lane(ARRAY[{early}]::bigint[], 'lint');")
        self.assertEqual(self.frontier_ids(), [late])
        merge = oid(0x7e1)
        self.assertEqual(self.stage_gap((late, oid(0x732), merge)), 't')
        request = dict(files=[dict(path=x, blob=oid(0x533), mode='new')], checked_base=self.base)
        self.assertEqual(offer(lane_request('batch', '5', oid(0x733), '2026-12-13T10:00:00Z', request)), 'closed')
        # (one second later, or on another path: no conflict with the push)
        self.assertEqual(offer(lane_request('batch', '7', oid(0x734), '2026-12-13T10:00:01Z', request)),
                         'acknowledged')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{merge}', '{oid(0xb)}');"), 't')
        self.assertEqual(offer(lane_request('batch', '5', oid(0x733), '2026-12-13T10:00:00Z', request)),
                         'acknowledged')
        # The same for a [site] receipt that comes back under a later claim while a same-second row is staged.
        self.reset()
        self.open_admission()
        s = self.site_row('c1', x, '2026-12-13T10:00:00Z', oid(0x741))
        c = self.site_row('c2', x, '2026-12-13T10:00:00Z', oid(0x742))
        sql(f"SELECT merger_handoff.return_lane(ARRAY[{s}]::bigint[], 'check-error');")
        self.assertEqual(self.stage_gap((c, oid(0x742), merge)), 't')
        self.assertEqual(self.site('c3', oid(0x9001), '2026-12-13T10:00:00Z', [(x, oid(0x741))]), 'closed')
        self.assertEqual(sql("SELECT count(*) FROM merger_handoff.review WHERE landing->>'claim' = 'c3';"), '0')

    def test_site_offered_answers_by_receipt_not_claim(self):
        # Review round 3 (the site gate): a receipt offered under one claim and not decided yet is named to any other
        # claim that holds it (same seq, path and blob), never to its own claim, and no longer once decided.
        self.open_admission()
        x = 'statements/x.lean'
        self.assertEqual(self.site('c1', oid(0x781), '2026-12-13T10:00:00Z', [(x, oid(0x791))], seqs=[5]), 'acknowledged')
        def ask(claim, *lines):   # (round 6: the answer always ends with the line done)
            out = subprocess.run(
                [sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'site-offered', claim],
                input=''.join(f'{line}\n' for line in lines), text=True, capture_output=True, check=True).stdout
            self.assertEqual(out.splitlines()[-1:], ['done'])
            return out.splitlines()[:-1]
        self.assertEqual(ask('c2', f'5 {x} {oid(0x791)}', f'6 proofs/y.lean {oid(0x792)}'), ['5'])
        self.assertEqual(ask('c1', f'5 {x} {oid(0x791)}'), [])
        self.assertEqual(ask('c2', f'5 {x} {oid(0x793)}'), [])   # (another blob: another receipt)
        self.assertEqual(ask('c2', f'7 {x} {oid(0x791)}'), [])
        sql(f"SELECT merger_handoff.return_lane(ARRAY[{self.site_ids('c1')[x]}]::bigint[], 'check-error');")
        self.assertEqual(ask('c2', f'5 {x} {oid(0x791)}'), [])

    def test_a_site_set_is_offered_whole_and_answered_as_a_set(self):
        # Round 11: the lane's receipt set is stored as one row per file in one transaction (offer_site), and answered
        # as the set (outcome): pending while any file is undecided; merged with each receipt's own decision (round 12:
        # "<seq>=<commit>" or "<seq>=returned:<reason>"); returned with a reason of its own first.
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        x, y, z = 'proofs/x.lean', 'proofs/y.lean', 'statements/z.lean'
        b = self.batch_row('5', [y], '2026-12-13T09:00:00Z', oid(0x751))
        # A PR row of unknown filing time on z: a set with a file on z is refused whole, nothing of it is stored.
        sql('UPDATE merger_handoff.review SET filing_known = false WHERE id = %d;' % b)
        sql(f"UPDATE merger_handoff.review_file SET path = '{z}' WHERE review_id = {b};")
        files = [(x, oid(0x761), '2026-12-13T10:00:00Z'), (z, oid(0x762), '2026-12-13T10:00:00Z')]
        self.assertEqual(self.site('c1', oid(0x771), '2026-12-13T10:00:00Z', files), 'closed')
        self.assertEqual(self.site_ids('c1'), {})
        sql(f"UPDATE merger_handoff.review_file SET path = '{y}' WHERE review_id = {b};")
        sql('UPDATE merger_handoff.review SET filing_known = true WHERE id = %d;' % b)
        self.assertEqual(self.site('c1', oid(0x771), '2026-12-13T10:00:00Z', files + [(y, oid(0x763), '2026-12-13T10:00:00Z')]),
                         'acknowledged')
        ids = self.site_ids('c1')
        wait = lambda: self.cli('wait', 'site', 'c1', oid(0x771), '0')  # noqa: E731
        self.assertEqual(wait(), 'timeout')
        first = self.land(ids[x], ids[z])
        self.assertEqual(wait(), 'timeout')   # (y waits behind #5)
        self.land(b)
        second = self.land(ids[y])
        self.assertEqual(wait(), f'merged 1={first} 2={first} 3={second}')
        # Returned: the reason of the file itself before the one that follows from it.
        self.assertEqual(self.site('c2', oid(0x772), '2026-12-13T10:00:00Z',
                                   [('statements/s.lean', oid(0x764)), ('proofs/s.lean', oid(0x765))]), 'acknowledged')
        two = self.site_ids('c2')
        sql(f"SELECT merger_handoff.return_lane(ARRAY[{two['proofs/s.lean']}]::bigint[], "
            "'prerequisite-dropped proofs/s.lean');")
        sql(f"SELECT merger_handoff.return_lane(ARRAY[{two['statements/s.lean']}]::bigint[], 'lint statements/s.lean');")
        self.assertEqual(self.cli('wait', 'site', 'c2', oid(0x772), '1'), 'returned lint statements/s.lean')
        # Offered again (the same set): the same rows, undecided again; one file merged before stays merged.
        self.assertEqual(self.site('c2', oid(0x772), '2026-12-13T10:00:00Z',
                                   [('statements/s.lean', oid(0x764)), ('proofs/s.lean', oid(0x765))]), 'acknowledged')
        self.assertEqual(self.site_ids('c2'), two)
        self.assertEqual(self.cli('wait', 'site', 'c2', oid(0x772), '0'), 'timeout')
        self.assertEqual(self.site('c1', oid(0x773), '2026-12-13T10:00:00Z', files[:1]), 'merged')
        self.assertEqual(self.cli('wait', 'site', 'c1', oid(0x773), '1'), f'merged 1={first}')

    def test_a_set_is_answered_per_receipt_and_settled_by_its_own_row(self):
        # Round 12 (Neon P1, Codex P2): Bob's receipt 2 (claim c2) on p and Alice's receipt 1 (claim c1) on a land in ONE
        # aggregated [site] commit C; Alice's receipt 3 is the same file p with the same bytes, and is returned. a19d591
        # answered Alice's set "merged C", her lane took receipt 3 as landed (C holds that blob at p), credited it and
        # settled / finalized Bob's credit by (site, C, p). Now the answer names each receipt's own decision, and a settle
        # or finalize by Alice's receipt number matches nothing of Bob's row.
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        a, p = 'proofs/a.lean', 'proofs/p.lean'
        self.assertEqual(self.site('c2', oid(0x7a2), '2026-12-13T09:00:00Z', [(p, oid(0x7b0))], seqs=[2]), 'acknowledged')
        self.assertEqual(self.site('c1', oid(0x7a1), '2026-12-13T10:00:00Z', [(a, oid(0x7b1)), (p, oid(0x7b0))],
                                   seqs=[1, 3]), 'acknowledged')
        bob, alice_a, alice_p = (self.stored('site', k)['id'] for k in ('c2:2', 'c1:1', 'c1:3'))
        self.assertEqual(sql(f"SELECT merger_handoff.return_lane(ARRAY[{alice_p}]::bigint[], 'path-on-main {p}');"), 't')
        merge = self.land(bob, alice_a)
        self.assertEqual(self.cli('wait', 'site', 'c1', oid(0x7a1), '1'), f'merged 1={merge} 3=returned:path-on-main')
        self.assertEqual(self.cli('wait', 'site', 'c2', oid(0x7a2), '1'), f'merged 2={merge}')
        open_credit = f'SELECT acknowledged_at IS NULL FROM merger_handoff.credit WHERE review_id = {bob};'
        final = f'SELECT cardinality(final_paths) FROM merger_handoff.credit WHERE review_id = {bob};'
        # (Alice's lane, had it taken receipt 3 as landed: nothing of Bob's is settled or finalized)
        self.assertEqual(self.cli('settle-items', 'site', merge, '3', p), 'none')
        self.assertEqual(self.cli('finalize-items', 'site', merge, '3', p), 'none')
        self.assertEqual((sql(open_credit), sql(final)), ('t', '0'))
        # (a settle that names a file of the row and one that is not: nothing, and not "settled")
        self.assertEqual(self.cli('settle-items', 'site', merge, '1', a, p), 'none')
        self.assertEqual(sql(f'SELECT acknowledged_at IS NULL FROM merger_handoff.credit WHERE review_id = {alice_a};'), 't')
        self.assertEqual(self.cli('settle-items', 'site', merge, '1', a), 'settled')
        self.assertEqual(self.cli('settle-items', 'site', merge, '2', p), 'settled')
        self.assertEqual(self.cli('finalize-items', 'site', merge, '2', p), 'final')
        self.assertEqual((sql(open_credit), sql(final)), ('f', '1'))

    def test_resolution_always_progresses_and_keeps_each_paths_order(self):
        # Round 11, reworked from rounds 8-10: random [site] receipts and [batch] rows on a few paths, filed in whole
        # minutes from a narrow range (many ties), offered over several turns (some arrive late). Each turn, as the
        # publisher: every frontier row lands, except one now and then that goes back for a reason of its own
        # ('lint'); its lane offers it again 0-8 turns later (a [site] receipt under a later claim, a [batch] PR under a
        # new head, the same filing time), or never (withdrawn). Asserted: something moves every turn while rows wait;
        # at each landing no live earlier filing of its path is passed (the test's own model, by first-offer rank);
        # every path's never-returned filings land in their filing order; every filing that is not withdrawn lands
        # exactly once; and nothing is left over.
        import random
        generator = random.Random(11)
        paths = [f'proofs/p{n}.lean' for n in range(5)]

        def at(minute):
            return f'2026-12-13T10:{minute:02d}:00Z'

        for trial in range(20):
            self.reset()
            sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
            self.open_admission()
            serial = [0]
            rank = {}        # receipt (path, minute, blob) -> (minute, first offer order)
            receipts_of = {}  # row id -> its receipts
            lane_of = {}     # row id -> ('site', claim, seq) or ('batch', pr)
            live = set()     # receipts offered and undecided (the test's own model)
            returned = set()
            withdrawn = set()
            landed = {p: [] for p in paths}
            order = [0]

            def offer_entry(lane, key, receipts, serial=serial, receipts_of=receipts_of, lane_of=lane_of, live=live,
                            rank=rank, order=order, trial=trial):
                serial[0] += 1
                head = oid(0x100000 * (trial + 1) + serial[0])
                for receipt in receipts:
                    if receipt not in rank:
                        order[0] += 1
                        rank[receipt] = (receipt[1], order[0])
                if lane == 'site':
                    seq = key[1]
                    path, minute, blob = receipts[0]
                    item = self.site_row(key[0], path, at(minute), blob, seq=seq, key=head)
                    lane_of[item] = ('site', key)
                else:
                    item = self.batch_row(key, [p for p, _, _ in receipts], at(receipts[0][1]), head,
                                          blobs={p: b for p, _, b in receipts})
                    lane_of[item] = ('batch', key)
                receipts_of[item] = list(receipts)
                live.update(receipts)

            later = []   # [turn due, lane, key, receipts]
            claims = [0]
            initial = set()   # (offered at the start: their order on each path is known from the start)
            for n in range(9):
                lane = 'batch' if generator.random() < 0.35 else 'site'
                chosen = generator.sample(paths, generator.randint(1, 3))
                minute = generator.randrange(12)
                due = 0 if generator.random() < 0.7 else generator.randint(1, 4)   # (some arrive late)
                if lane == 'batch':
                    receipts = [(p, minute, oid(0x200000 + trial * 100 + n * 10 + k)) for k, p in enumerate(chosen)]
                    later.append([due, 'batch', f'{n + 1}', receipts])
                else:
                    claims[0] += 1
                    receipts = [(p, generator.randrange(12), oid(0x200000 + trial * 100 + n * 10 + k))
                                for k, p in enumerate(chosen)]
                    for k, receipt in enumerate(receipts):
                        later.append([due, 'site', (f'c{trial}0{claims[0]}', k + 1), [receipt]])
                if not due:
                    initial.update(receipts)
            for turn in range(300):
                for entry in sorted((e for e in later if e[0] <= turn), key=lambda e: str(e[2])):
                    later.remove(entry)
                    offer_entry(*entry[1:])
                frontier = self.frontier_ids()
                undecided = int(sql('SELECT count(*) FROM merger_handoff.review WHERE disposition IS NULL;'))
                if not undecided and not later:
                    break
                self.assertTrue(frontier or later, f'trial {trial} turn {turn}: rows wait and nothing moves')
                self.assertEqual(sorted(frontier), sorted(set(frontier)))
                if not frontier:
                    continue
                back = [i for i in frontier if generator.random() < 0.15]
                if back:
                    self.assertEqual(sql(f"SELECT merger_handoff.return_lane(ARRAY[{','.join(map(str, back))}]"
                                         "::bigint[], 'lint');"), 't')
                for item in back:
                    receipts = receipts_of.pop(item)
                    live.difference_update(receipts)
                    returned.update(receipts)
                    lane, key = lane_of[item]
                    if generator.random() < 0.2:
                        withdrawn.update(receipts)   # (never offered again)
                    elif lane == 'site':
                        claims[0] += 1
                        later.append([turn + generator.randint(0, 8), 'site', (f'c{trial}0{claims[0]}', key[1]),
                                      receipts])
                    else:
                        later.append([turn + generator.randint(0, 8), 'batch', key, receipts])
                landing = [i for i in frontier if i not in back]
                if not landing:
                    continue
                self.land(*landing)
                for item in landing:
                    for receipt in receipts_of.pop(item):
                        path = receipt[0]
                        earlier = sorted(rank[r] for r in live if r[0] == path and rank[r] < rank[receipt])
                        self.assertEqual(earlier, [], f'trial {trial} turn {turn}: {receipt} passes {earlier}')
                        self.assertFalse(any(receipt in v for v in landed.values()),
                                         f'trial {trial}: {receipt} landed twice')
                        landed[path].append(receipt)
                live.difference_update(r for p in landed.values() for r in p)
            else:
                self.fail(f'trial {trial}: not done in 300 turns')
            self.assertEqual(live, set())
            for path in paths:
                expected = sorted((r for r in rank if r[0] == path and r not in withdrawn), key=rank.get)
                self.assertEqual(sorted(landed[path], key=rank.get), expected, f'trial {trial}: {path} lost a file')
                kept = [r for r in landed[path] if r not in returned and r in initial]
                self.assertEqual(kept, sorted(kept, key=rank.get), f'trial {trial}: {path} landed out of order')

    def test_a_return_reason_names_a_file_of_any_accepted_length(self):
        # Round 4: the store accepts any path the lanes may offer (no length cap: 028's path check), so a returned reason
        # naming one file has no cap either. 9702379 capped the stem at 200: return_lane raised for a 201-char stem, and
        # the row failed every turn.
        self.open_admission()
        long = 'proofs/' + 'a' * 250 + '.lean'
        self.assertEqual(self.site('c1', oid(0x90), '2026-12-13T10:00:00Z', [(long, oid(0x81))]), 'acknowledged')
        row = self.stored('site', 'c1:1')
        self.assertEqual(sql(f"SELECT merger_handoff.return_lane(ARRAY[{row['id']}]::bigint[], 'lint {long}');"), 't')
        self.assertEqual(self.cli('wait', 'site', 'c1', oid(0x90), '1'), f'returned lint {long}')

    def test_persistent_session_reuses_one_connection(self):
        with persistent():
            first = store('SELECT pg_backend_pid();')
            self.assertEqual(store('SET synchronous_commit = on;\nSELECT pg_backend_pid();'), first)
            self.assertEqual(store("SELECT 'a\nb';"), 'a\nb')
            with self.assertRaisesRegex(RuntimeError, 'could not be confirmed'):
                store('SELECT no_such_function();')
            self.assertNotEqual(store('SELECT pg_backend_pid();'), first)
        self.assertIsNone(writer_admission._session)


class PersistentSessionTest(unittest.TestCase):
    """The persistent psql session (no database needed): its write never blocks past the deadline, and a session
    left unused longer than persistent(idle=...) is not reused (tools/pr_ledger.py sweep speed, review fix 4)."""
    def test_a_large_query_to_a_psql_that_reads_nothing_times_out(self):
        # a blocking stdin.write() of more than the pipe holds (64 KB) never returned: the timeout loop came after it
        import threading
        session = writer_admission.Session.__new__(writer_admission.Session)
        session.process = subprocess.Popen(['sleep', '60'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.addCleanup(lambda: session.process.poll() is None and session.process.kill())
        got = []

        def run():
            try:
                session.run('SELECT ' + 'x' * (1 << 20) + ';', timeout=0.5)
            except RuntimeError as error:
                got.append(str(error))
        worker = threading.Thread(target=run, daemon=True)
        worker.start()
        worker.join(5)
        alive = worker.is_alive()
        if alive:
            session.process.kill()   # unblocks the write (broken pipe)
            worker.join(5)
        self.assertFalse(alive, 'the write blocked past the timeout')
        self.assertEqual(got, ['durable acknowledgement could not be confirmed'])
        self.assertIsNotNone(session.process.poll())   # the session is discarded

    def test_a_session_idle_too_long_is_reopened(self):
        opened, clock = [], [100.0]

        class Session:
            def __init__(self):
                self.process, self.used, self.closed = self, clock[0], False
                opened.append(self)

            def poll(self):
                return 0 if self.closed else None

            def run(self, query, timeout=8):
                self.used = clock[0]
                return 'ok'

            def close(self):
                self.closed = True
        with patch.object(writer_admission, 'Session', Session), patch.object(writer_admission, '_session', None), \
                patch.object(writer_admission.time, 'monotonic', lambda: clock[0]):
            with persistent(idle=20):
                store('SELECT 1;')
                clock[0] += 10
                store('SELECT 1;')
                self.assertEqual(len(opened), 1)
                clock[0] += 30   # a long wait (a slow GitHub read) between two statements
                store('SELECT 1;')
                self.assertEqual(len(opened), 2)
                self.assertTrue(opened[0].closed)
                writer_admission.release()   # before a pause: closed now, reopened by the next store()
                self.assertTrue(opened[1].closed)
                store('SELECT 1;')
                self.assertEqual(len(opened), 3)
            with persistent():   # no idle limit: reused whatever the wait (the publisher's own loop)
                store('SELECT 1;')
                clock[0] += 3600
                store('SELECT 1;')
                self.assertEqual(len(opened), 4)

    def test_an_answer_that_is_not_utf8_closes_the_session(self):
        # P2 (sweep speed r14 review): the answer was decoded after the try, so a UnicodeDecodeError escaped with the
        # session left open (and reused); it is "not confirmed" like any other broken answer
        echo = ("import sys\n"
                "for line in sys.stdin.buffer:\n"
                "    if line.startswith(b'\\\\echo '):\n"
                "        sys.stdout.buffer.write(b'\\xff\\xfe\\n' + line[6:]); sys.stdout.buffer.flush()\n")
        session = writer_admission.Session.__new__(writer_admission.Session)
        session.process = subprocess.Popen([sys.executable, '-c', echo], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.addCleanup(lambda: session.process.poll() is None and session.process.kill())
        with self.assertRaisesRegex(RuntimeError, 'could not be confirmed'):
            session.run('SELECT 1;', timeout=5)
        self.assertIsNotNone(session.process.poll())   # closed, not left for the next store()

    def test_the_last_block_closes_its_session_under_the_lock(self):
        # P2 (sweep speed r14 review): persistent()'s exit closed the shared session without _session_lock, while the
        # publisher's admission thread may be running a statement on it
        held, closed = [False], []

        class Lock:
            def __enter__(self):
                held[0] = True

            def __exit__(self, *exc):
                held[0] = False

        class Session:
            def __init__(self):
                self.process, self.used = self, 0

            def poll(self):
                return None

            def run(self, query, timeout=8):
                return 'ok'

            def close(self):
                closed.append(held[0])
        with patch.object(writer_admission, 'Session', Session), patch.object(writer_admission, '_session', None), \
                patch.object(writer_admission, '_session_lock', Lock()):
            with persistent():
                store('SELECT 1;')
        self.assertEqual(closed, [True])


if __name__ == '__main__':
    unittest.main()
